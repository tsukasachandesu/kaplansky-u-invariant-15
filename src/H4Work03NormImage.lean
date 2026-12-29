import H4Work03ProperNorm

/-! # 関数体のノルムを像の一般点の剰余体のノルムに移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
namespace H4.Work.T03
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type} [Field k] {X Y S : Scheme.{0}}

def atPoint [IsIntegral Y] (y : Y) (h : y = genericPoint Y) :
    Y.functionField ≃+* Y.residueField y := by
  subst y
  exact RingEquiv.ofBijective (Y.residue _).hom
    ⟨RingHom.injective (show Y.functionField →+* _ from (Y.residue _).hom),Y.residue_surjective _⟩

theorem atPoint_div [IsIntegral Y] (y : Y) (h : y = genericPoint Y)
    (u : Y.functionFieldˣ) {z : Z Y} (hz : DivOf (genericPoint Y) u z) :
    DivisorAt y (atPoint y h u.val) z := by
  subst y
  exact divOf_iff_at.mp hz

theorem atPoint_map [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (x : X) (y : Y) (hy : y = genericPoint Y) (e : f x = y) (a : Y.functionField) :
    (f.residueFieldMap x).hom (atPoint (f x) (e.trans hy) a) =
      (X.residue x).hom (((e.trans hy) ▸ f.stalkMap x).hom a) := by
  subst y
  have map (b : LocalRing (f x)) :
      (f.residueFieldMap x).hom ((Y.residue _).hom b) =
        (X.residue x).hom ((f.stalkMap x).hom b) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap f x)) b
  have E (z : Y) (hz : z = genericPoint Y) :
      atPoint z hz a = (Y.residue z).hom
        ((eqToHom (congrArg Y.presheaf.stalk hz.symm)).hom a) := by
    subst z
    rfl
  rw [E,map,← Stacks.Chow.stalkMap_eqToHom_eq_cast]
  rfl

theorem norm_dominant [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] : NormAt f (genericPoint X) := by
  intro a z ha dim
  obtain ⟨u,rfl,hu⟩ := unit_lift ha
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  let x := genericPoint X
  have he := generic_eq f
  rw [he] at dim
  let := (dominantFunctionFieldMap f).toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let v : Y.functionFieldˣ := Units.map (Algebra.norm Y.functionField) (u : X.functionFieldˣ)
  have hv : DivOf (genericPoint Y) v (directImage f z) := by
    apply (divOf_iff_ord p v _).mpr
    intro y
    rw [rational_apply,push_ord p f dim u z hu (RingHom.algebraMap_toAlgebra _) y]
    rfl
  let e := atPoint (f x) he
  let d := atPoint x rfl
  have sq : (algebraMap (Y.residueField (f x)) (X.residueField x)).comp e.toRingHom =
      d.toRingHom.comp (algebraMap Y.functionField X.functionField) := by
    ext a
    exact atPoint_map f x _ rfl he a
  have eq : e v.val = residueNorm f x (IsLocalRing.residue _ u.val) :=
    (congrArg e (Algebra.norm_eq_of_equiv_equiv e d sq (u.val : X.functionField))).trans
      (e.apply_symm_apply _)
  rw [← eq]
  exact atPoint_div _ he v hv

theorem norm_closed_comp (f : X ⟶ Y) (i : Y ⟶ S) [IsClosedImmersion i]
    (x : X) (a : kappa x) :
    residueNorm (f ≫ i) x a = residueNorm i (f x) (residueNorm f x a) := by
  let := (f.residueFieldMap x).hom.toAlgebra
  letI : Algebra (S.residueField (i (f x))) (X.residueField x) :=
    ((f ≫ i).residueFieldMap x).hom.toAlgebra
  let e := RingEquiv.ofBijective (i.residueFieldMap (f x)).hom
    (residueBijectiveOfStalkSurjective i _ (i.stalkMap_surjective _))
  let d := RingEquiv.refl (X.residueField x)
  have sq : (algebraMap (Y.residueField (f x)) (X.residueField x)).comp e.toRingHom =
      d.toRingHom.comp (algebraMap (S.residueField (i (f x))) (X.residueField x)) := by
    exact congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f i x).symm
  refine (Algebra.norm_eq_of_equiv_equiv e d sq a).trans ?_
  let := (i.residueFieldMap (f x)).hom.toAlgebra
  have h (b : Y.residueField (f x)) : e.symm b = residueNorm i (f x) b := by
    change _ = Algebra.norm (S.residueField (i (f x))) b
    have eq : Algebra.norm (S.residueField (i (f x))) (e (e.symm b)) = e.symm b := by
      change Algebra.norm _ (algebraMap (S.residueField (i (f x))) (Y.residueField (f x))
        (e.symm b)) = _
      rw [Algebra.norm_algebraMap,show Module.finrank (S.residueField (i (f x)))
        (Y.residueField (f x)) = 1 from residueDegree_closed i _,pow_one]
    rwa [e.apply_symm_apply,eq_comm] at eq
  exact h _

/-- A1. 像の正規性は仮定しない。 -/
theorem norm_at [IsIntegral X] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [IsProper f] : NormAt f (genericPoint X) := by
  have := image_integral f
  have : IsProper (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have := IsProper.of_comp f.toImage f.imageι
  have hn := norm_dominant (f.imageι ≫ p) f.toImage
  suffices ∀ {S : Scheme.{0}} (g : X ⟶ S) [IsProper g] (i : S ⟶ Y) [IsClosedImmersion i],
      NormAt g (genericPoint X) → NormAt (g ≫ i) (genericPoint X) by
    simpa only [f.toImage_imageι] using this f.toImage f.imageι hn
  intro S g _ i _ h a z ha dim
  rw [Scheme.Hom.comp_apply,← height_closed i] at dim
  rw [directImage_comp,AddMonoidHom.comp_apply,norm_closed_comp]
  exact norm_closed i _ _ _ (h a z ha dim) (height_closed i _)

theorem norm_formula (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [IsProper f] : NormFormula f := by
  intro x a z ha h
  obtain ⟨u,rfl,hu⟩ := unit_lift ha
  obtain ⟨D,i,hD,hi,rfl⟩ := existsIntegralClosure x
  obtain ⟨w,hw,ew⟩ := restrict_divisor i (genericPoint D) u z hu
  rw [← height_closed i] at h
  have e := norm_at p (i ≫ f) _ w (divOf_iff_at.mp hw) h
  change DivisorAt _ (unitResidueNorm (i ≫ f) _ (pullUnit i _ u)) _ at e
  rw [unitResidueNorm_precomp_closed,directImage_comp,AddMonoidHom.comp_apply,ew] at e
  exact e

#print axioms norm_formula
end H4.Work.T03
end
