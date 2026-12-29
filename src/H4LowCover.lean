import H4FlagDescent
import H4GenericResolution
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! The covering condition for pullback on Chow groups follows from
the reduced-closure condition. Use a parameter on the local curve,
preservation of colength and Krull's principal ideal theorem. Geometric
reducedness gives the required ideal equality by base change to the
local ring of the reduced closure, followed by flat preimmersion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
namespace H4.Generic.Cycles.Flag
variable {X Y : Scheme.{0}} {x y z : X}

/-- The point of Spec O_y corresponding to a generalization of y. -/
private def branch (h : x ⤳ y) : Spec (LocalRing y) :=
  Spec.map (X.presheaf.stalkSpecializes h) (IsLocalRing.closedPoint (LocalRing x))

private theorem branch_image (h : x ⤳ y) : X.fromSpecStalk y (branch h) = x := by
  unfold branch
  erw [← Scheme.Hom.comp_apply,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.fromSpecStalk_closedPoint]

private theorem branch_lt (h : z < x) (k : z ⤳ y) :
    vanishing (Specializes.trans (show x ⤳ z from h.le) k) < vanishing k := by
  have lt : branch k < branch (Specializes.trans (show x ⤳ z from h.le) k) := by
    have e : X.fromSpecStalk y (branch k) < X.fromSpecStalk y (branch (Specializes.trans (show x ⤳ z from h.le) k)) := by
      rw [branch_image,branch_image]; exact h
    exact (and_congr (X.fromSpecStalk y).isEmbedding.toIsInducing.specializes_iff
      (not_congr (X.fromSpecStalk y).isEmbedding.toIsInducing.specializes_iff)).mp e
  exact (show (branch (Specializes.trans (show x ⤳ z from h.le) k) : PrimeSpectrum (LocalRing y)).asIdeal <
    (branch k : PrimeSpectrum (LocalRing y)).asIdeal from
    lt_of_le_not_ge ((PrimeSpectrum.le_iff_specializes _ _).mpr lt.1)
      (fun e => lt.2 ((PrimeSpectrum.le_iff_specializes _ _).mp e)))

private theorem branch_max (h : y < x) :
    vanishing h.le < maximalIdeal (LocalRing y) := by
  simpa only [vanishing,germ,TopCat.Presheaf.stalkSpecializes_refl,
    CommRingCat.hom_id,Ideal.comap_id] using branch_lt h (specializes_refl y)

private theorem height_le {R : Type} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} [I.IsPrime] {a : R} (ha : a ∈ I) (ho : Ring.ord R a ≠ ⊤) : I.height ≤ 1 := by
  have hfin := Module.length_ne_top_iff.mp ho
  have ha' := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  have hart : IsArtinianRing (R ⧸ Ideal.span {a}) := isArtinian_of_tower R ha'
  have dim := isArtinianRing_iff_krullDimLE_zero.mp hart
  rw [Ring.KrullDimLE,Order.krullDimLE_iff,Nat.cast_zero] at dim
  have he := (Ideal.height_le_ringKrullDim_quotient_add_one ha).trans
    (add_le_add_left dim 1)
  rw [zero_add] at he
  exact WithBot.coe_le_coe.mp he

private theorem not_between {R : Type} [CommRing R] [IsNoetherianRing R]
    {p q m : Ideal R} [p.IsPrime] [q.IsPrime] [m.IsPrime]
    (h : p < q) (k : q < m) (a : R) (ha : a ∈ m)
    (hf : Ring.ord (R ⧸ p) (Ideal.Quotient.mk p a) ≠ ⊤) : False := by
  let f := Ideal.Quotient.mk p
  have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
  have comp {I : Ideal R} (hi : p ≤ I) : Ideal.comap f (I.map f) = I := by
    rw [Ideal.comap_map_of_surjective f sur,← RingHom.ker_eq_comap_bot,
      show RingHom.ker f = p from Ideal.mk_ker,sup_eq_left.mpr hi]
  have strict {I J : Ideal R} (hi : p ≤ I) (lt : I < J) : I.map f < J.map f := by
    refine lt_of_le_not_ge (Ideal.map_mono lt.le) fun e => lt.not_ge ?_
    simpa only [comp hi,comp (hi.trans lt.le)] using Ideal.comap_mono (f:=f) e
  have : (q.map f).IsPrime := Ideal.map_isPrime_of_surjective sur (by rw [Ideal.mk_ker]; exact h.le)
  have : (m.map f).IsPrime := Ideal.map_isPrime_of_surjective sur
    (by rw [Ideal.mk_ker]; exact h.le.trans k.le)
  have lo : (⊥ : Ideal (R ⧸ p)) < q.map f := lt_of_le_of_lt bot_le (strict le_rfl h)
  have le := Ideal.height_add_one_le_of_lt_of_isPrime lo
  have bound := (Ideal.height_add_one_le_of_lt_of_isPrime (strict h.le k)).trans
    (height_le (Ideal.mem_map_of_mem f ha) hf)
  have bad : (2 : ℕ∞) ≤ 1 := le_trans
    (add_le_add_left (le_trans (show (1:ℕ∞) ≤ (⊥ : Ideal (R ⧸ p)).height + 1 by simp) le) 1) bound
  norm_num at bad

theorem cover_of_colength [IsLocallyNoetherian X] (h : y < x) {a : LocalRing y}
    (ha : a ∈ maximalIdeal (LocalRing y)) (hf : colength h.le a ≠ ⊤) : y ⋖ x := by
  refine ⟨h,fun z hy hx => ?_⟩
  rw [colength_ord] at hf
  exact not_between (branch_lt hx hy.le) (branch_max hy) a ha hf

variable (p : X ⟶ Y) [∀ t, IrreducibleSpace (p.fiber t)]
    [Flat p] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- The equality of the extension of the ideal of a reduced closure suffices.
No separate codimension-preservation hypothesis. -/
theorem conditions_of_reduced
    (e : ∀ {s t : X}, liftPoint p (p s) = s → liftPoint p (p t) = t →
      ∀ h : s ⤳ t, Extends p h) : FiberConditions p := by
  refine ⟨?_,e⟩
  intro y x h
  have hl := lift_lt p h.1
  have hp : p (liftPoint p y) ⋖ p (liftPoint p x) := by simpa only [projection]
  have ht (z : Y) : liftPoint p (p (liftPoint p z)) = liftPoint p z := by rw [projection]
  have hm := e (ht y) (ht y) (specializes_refl _)
  have eq : (maximalIdeal _).map (p.stalkMap (liftPoint p y)).hom = maximalIdeal _ := by
    simpa [Extends,vanishing,germ] using hm
  obtain ⟨a,ha,hn⟩ := SetLike.exists_of_lt (branch_max hp.1)
  have unit : IsUnit (germ hp.1.le a) := not_not.mp hn
  apply cover_of_colength hl (a:=(p.stalkMap (liftPoint p y)).hom a)
  · rw [←eq]; exact Ideal.mem_map_of_mem _ ha
  · rw [colength_flat p hl.le (e (ht x) (ht y) _) eq]
    exact colength_finite hp unit

section BaseChange
omit [∀ t, IrreducibleSpace (p.fiber t)] [IsLocallyNoetherian X]
open CategoryTheory.Limits
local infixr:80 " ≫ₛ " => CategoryStruct.comp

private theorem reduced_pre {T U : Scheme.{0}} (i : T ⟶ U)
    [Flat i] [IsPreimmersion i] [AlgebraicGeometry.IsReduced U] :
    AlgebraicGeometry.IsReduced T := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro t
  have := H4.Generic.stalkIso i t
  exact isReduced_of_injective (inv (i.stalkMap t)).hom
    (asIso (i.stalkMap t)).symm.commRingCatIsoToRingEquiv.injective

omit [IsLocallyNoetherian Y] in
private theorem reduced_square {T W : Scheme.{0}} {t : X}
    {a : T ⟶ Spec (LocalRing t)} {b : T ⟶ W} {g : W ⟶ Spec (LocalRing (p t))}
    [AlgebraicGeometry.IsReduced W] [IsLocallyNoetherian W] [GeometricallyReduced p]
    (e : IsPullback a b (Spec.map (p.stalkMap t)) g) : AlgebraicGeometry.IsReduced T := by
  let i := Y.fromSpecStalk (p t)
  let j := X.fromSpecStalk t
  have outer : IsPullback a b (j ≫ₛ p) (g ≫ₛ i) := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk p (x:=t)]
    refine IsPullback.mk' (by rw [← Category.assoc, e.w, Category.assoc]) ?_ ?_
    · exact fun _ _ _ h k => e.hom_ext h k
    · intro Z u v h
      have hc : u ≫ₛ Spec.map (p.stalkMap t) = v ≫ₛ g :=
        (cancel_mono i).mp (by rw [Category.assoc,Category.assoc]; exact h)
      exact ⟨e.lift u v hc,e.lift_fst _ _ _,e.lift_snd _ _ _⟩
  obtain ⟨u,h⟩ : ∃ u : T ⟶ pullback p (g ≫ₛ i), IsPullback a u j (pullback.fst p (g ≫ₛ i)) :=
    ⟨_,IsPullback.of_bot' outer (IsPullback.of_hasPullback p (g ≫ₛ i))⟩
  have : Flat j := H4.Generic.flatStalk X t
  have : Flat u := MorphismProperty.of_isPullback h this
  have : IsPreimmersion u := MorphismProperty.of_isPullback h inferInstance
  exact reduced_pre u

theorem radical_map [GeometricallyReduced p] (t : X) (I : Ideal (LocalRing (p t)))
    [I.IsPrime] : (I.map (p.stalkMap t).hom).IsRadical := by
  let A := LocalRing (p t)
  let B := LocalRing t
  let := (p.stalkMap t).hom.toAlgebra
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct A B (A ⧸ I))
  have red := reduced_square p (t:=t) h
  have ring := (affine_isReduced_iff _).mp red
  apply (Ideal.isRadical_iff_quotient_reduced _).mpr
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  exact isReduced_of_injective e e.injective

end BaseChange

omit [IsLocallyNoetherian X] in
/-- At the generic point of a fiber the entire inverse image of its
reduced closure is generically represented by the lifted point. -/
theorem extends_of_geometricallyReduced [GeometricallyReduced p] {s t : X}
    (hs : liftPoint p (p s) = s) (h : s ⤳ t) : Extends p h := by
  let k := h.map p.continuous
  let f := (p.stalkMap t).hom
  have heq (w : Spec (LocalRing t)) :
      (vanishing k).map f ≤ (w : PrimeSpectrum (LocalRing t)).asIdeal ↔
        vanishing h ≤ (w : PrimeSpectrum (LocalRing t)).asIdeal := by
    have left : (vanishing k).map f ≤ (w : PrimeSpectrum (LocalRing t)).asIdeal ↔
        (p s ⤳ p (X.fromSpecStalk t w)) := by
      rw [Ideal.map_le_iff_le_comap]
      refine (PrimeSpectrum.le_iff_specializes (branch k) (Spec.map (p.stalkMap t) w)).trans ?_
      change (branch k ⤳ Spec.map (p.stalkMap t) w) ↔ (p s ⤳ p (X.fromSpecStalk t w))
      rw [← (Y.fromSpecStalk (p t)).isEmbedding.toIsInducing.specializes_iff, branch_image]
      rw [← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.comp_apply]
    rw [left]
    refine Iff.trans ?_ (PrimeSpectrum.le_iff_specializes (branch h) w).symm
    change (p s ⤳ p (X.fromSpecStalk t w)) ↔ (branch h ⤳ w)
    rw [← (X.fromSpecStalk t).isEmbedding.toIsInducing.specializes_iff,branch_image]
    have e := le_lift p (X.fromSpecStalk t w) (p s)
    rw [hs] at e
    exact e.symm
  have : (vanishing k).IsPrime := (branch k : PrimeSpectrum (LocalRing (p t))).isPrime
  refine le_antisymm ((heq (branch h)).mpr le_rfl) ?_
  change vanishing h ≤ (vanishing k).map f
  rw [← (radical_map p t (vanishing k)).radical,Ideal.radical_eq_sInf]
  exact le_sInf fun J hJ => (heq ⟨J,hJ.2⟩).mp hJ.1

theorem conditions_of_geometricallyReduced [GeometricallyReduced p] : FiberConditions p :=
  conditions_of_reduced p fun hs _ => extends_of_geometricallyReduced p hs

omit [∀ t, IrreducibleSpace (p.fiber t)] [IsLocallyNoetherian X] in
/-- 正則体拡大に使う。射の局所有限表示性は不要。 -/
theorem principal_of_geometricallyIntegral [GeometricallyIntegral p]
    [AlgebraicGeometry.IsNoetherian X] (z : Cycle Y) (hz : Principal z) :
    Principal (H4.LM.BaseChange.pullCycle p z) :=
  pull_principal p (conditions_of_geometricallyReduced p) z hz

#print axioms principal_of_geometricallyIntegral
#print axioms conditions_of_geometricallyReduced
end H4.Generic.Cycles.Flag
end
