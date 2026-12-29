import H4DeformIntegral

/-! # Extending a tuple of generic projective coordinates by homogeneous forms -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open Segre ProjectiveIdeal ProjectiveBaseChange HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {m n : ℕ} {X Y : Scheme.{0}}

theorem glue_centers {ι : Type} [Finite ι] (U : ι → Scheme.{0}) (j : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] [∀ i, QuasiCompact (j i)] (D : ∀ i, (U i).IdealSheafData)
    (h : ∀ a b, (D a).comap (pullback.fst (j a) (j b)) = (D b).comap (pullback.snd (j a) (j b))) :
    ∃ J : X.IdealSheafData, ∀ i, J.comap (j i) = D i := by
  refine ⟨⨅ i, (D i).map (j i),fun i => ?_⟩
  rw [CoverContactGeom.comap_iInf]
  refine le_antisymm (iInf_le_of_le i ?_) (le_iInf fun l => ?_)
  · exact Scheme.IdealSheafData.comap_map_le _ _
  · rw [comap_map_of_hasPullback,Scheme.IdealSheafData.le_map_iff_comap_le,h l i]

theorem tuple_center {d : ℕ} (F : Fin (n+1) → Poly k m)
    (hF : ∀ l, F l ∈ totalDegreeGrading k m d) :
    ∃ J : (projectiveSpace k m).IdealSheafData, ∀ {T : Scheme.{0}} [IsAffine T]
      {i : Fin (m+1)} (a : T ⟶ Spec (.of (RingAt k i))),
      globalIdeal (J.comap (a ≫ₘ chart k i)) =
        Ideal.span (Set.range fun l => Segre.read a (dehom k i (F l))) := by
  have := properProjectiveMap k m
  have := isNoetherian_of_locallyOfFiniteType (projectiveMap k m)
  let U (i : Fin (m+1)) := Spec (.of (RingAt k i))
  let D (i : Fin (m+1)) : (U i).IdealSheafData := Scheme.IdealSheafData.ofIdealTop
    (Ideal.span (Set.range fun l => Segre.read (𝟙 (U i)) (dehom k i (F l))))
  have eq {T : Scheme.{0}} [IsAffine T] {i : Fin (m+1)} (a : T ⟶ U i) :
      (D i).comap a = Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range fun l => Segre.read a (dehom k i (F l)))) := by
    unfold D
    rw [Scheme.IdealSheafData.comap_ofIdealTop,Ideal.map_span,← Set.range_comp]
    congr 3
  have le {T : Scheme.{0}} [IsAffine T] {i j : Fin (m+1)} (a : T ⟶ U i) (b : T ⟶ U j)
      (e : a ≫ₘ chart k i = b ≫ₘ chart k j) : (D i).comap a ≤ (D j).comap b := by
    rw [eq,eq]
    apply Scheme.IdealSheafData.le_def.mpr
    intro R
    apply Ideal.map_mono
    apply Ideal.span_le.mpr
    rintro _ ⟨l,rfl⟩
    dsimp only
    rw [eval_transition a b e (hF l)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l,rfl⟩)
  have ha (i : Fin (m+1)) : IsAffineHom (chart k i) := IsAffineHom.of_comp _ (projectiveMap k m)
  have h (i j : Fin (m+1)) : (D i).comap (pullback.fst (chart k i) (chart k j)) =
      (D j).comap (pullback.snd (chart k i) (chart k j)) := by
    have := isAffine_of_isAffineHom (pullback.fst (chart k i) (chart k j))
    exact le_antisymm (le _ _ pullback.condition) (le _ _ pullback.condition.symm)
  obtain ⟨J,hJ⟩ := glue_centers U (chart k) D h
  refine ⟨J,?_⟩
  intro T _ i a
  rw [Scheme.IdealSheafData.comap_comp,hJ,eq]
  exact Scheme.IdealSheafData.ofIdealTop_ideal_top _

theorem ratio [IsIntegral X] {R : Type} [CommRing R] (a : X ⟶ Spec (.of R))
    [SurjectiveOnStalks a] (v : Γ(X,⊤)) :
    ∃ b c : R, Segre.read a c ≠ 0 ∧ Segre.read a b = v * Segre.read a c := by
  let S := Spec (.of R)
  let x := genericPoint X
  let z : (⊤ : S.Opens) := ⟨a x,trivial⟩
  let r := X.presheaf.germ ⊤ x trivial
  let g := S.presheaf.germ ⊤ (a x) trivial
  let M := ((isAffineOpen_top S).primeIdealOf z).asIdeal.primeCompl
  let := g.hom.toAlgebra
  have : IsLocalization M (S.presheaf.stalk (a x)) := (isAffineOpen_top S).isLocalization_stalk z
  obtain ⟨t,ht⟩ := a.stalkMap_surjective x (r v)
  obtain ⟨⟨b,c⟩,he⟩ := IsLocalization.surj M t
  have hu : IsUnit (g c.val) := IsLocalization.map_units (S.presheaf.stalk (a x)) c
  let e := Scheme.ΓSpecIso (.of R)
  have h (s : Γ(S,⊤)) : r.hom (Segre.read a (e.hom s)) = (a.stalkMap x).hom (g.hom s) := by
    have ha : Segre.read a (e.hom s) = a.appTop s := by
      change (e.hom ≫ₘ e.inv ≫ₘ a.appTop).hom s = _
      rw [Iso.hom_inv_id_assoc]
    rw [ha]
    exact (a.germ_stalkMap_apply ⊤ x trivial s).symm
  refine ⟨e.hom b,e.hom c.val,?_,?_⟩
  · intro h0
    have hh := h c.val
    rw [h0,map_zero] at hh
    exact (hu.map (a.stalkMap x).hom).ne_zero hh.symm
  · apply germ_injective_of_isIntegral X x (show x ∈ (⊤ : X.Opens) from trivial)
    change r.hom _ = r.hom (_ * _)
    change t * g.hom c.val = g.hom b at he
    rw [map_mul,h,h,← he,map_mul]
    exact congrArg (· * _) ht

theorem common_denominator [IsIntegral X] {R : Type} [CommRing R] (a : X ⟶ Spec (.of R))
    [SurjectiveOnStalks a] (v : Fin (n+1) → Γ(X,⊤)) :
    ∃ (b : Fin (n+1) → R) (u : Γ(X,⊤)), u ≠ 0 ∧ ∀ j, Segre.read a (b j) = u * v j := by
  choose b c hc he using fun j => ratio a (v j)
  refine ⟨fun j => b j * ∏ r ∈ Finset.univ.erase j, c r,
    ∏ r, Segre.read a (c r),Finset.prod_ne_zero_iff.mpr (fun i _ => hc i),fun j => ?_⟩
  rw [map_mul,map_prod,he,mul_assoc,Finset.mul_prod_erase _ (fun i => Segre.read a (c i)) (Finset.mem_univ j),mul_comm]

theorem equal_degree {i : Fin (m+1)} (b : Fin (n+1) → RingAt k i) :
    ∃ (d : ℕ) (F : Fin (n+1) → Poly k m),
      (∀ l, F l ∈ totalDegreeGrading k m d) ∧ ∀ l, dehom k i (F l) = b l := by
  have h (l : Fin (n+1)) : ∃ d : ℕ, ∃ p : Poly k m,
      p ∈ totalDegreeGrading k m d ∧ dehom k i p = b l := by
    obtain ⟨d,p,hp,e⟩ := Away.mk_surjective _ (X_mem_totalDegreeGrading_one k m i) (b l)
    have hm : p ∈ totalDegreeGrading k m d := by simpa using hp
    exact ⟨d,p,hm,(dehomogenize_eq_mk _ _ _ hm).trans e⟩
  choose d p hp e using h
  let D := Finset.univ.sup d
  refine ⟨D,fun l => p l * MvPolynomial.X i ^ (D-d l),fun l => ?_,fun l => ?_⟩
  · have hle : d l ≤ D := Finset.le_sup (f := d) (Finset.mem_univ l)
    have hx := SetLike.mul_mem_graded (hp l)
      (SetLike.pow_mem_graded (D-d l) (X_mem_totalDegreeGrading_one k m i))
    simpa [Nat.add_sub_of_le hle] using hx
  · rw [map_mul,map_pow,e,show dehom k i (MvPolynomial.X i) = 1 from dehomogenize_self _ _ _,
      one_pow,mul_one]

#print axioms glue_centers
#print axioms tuple_center
#print axioms common_denominator
#print axioms equal_degree
end H4.LM.Corrected.Pencil.Deformation
end
