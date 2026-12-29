import H4Eq8Binary

/-! # Algebraic adjunction: the image equation computes the value

Choose the actual frame pivots on the base and on the parameter line. In these
frames the binary section has the exact two generators of the image ideal, not
merely the same vanishing set. Neither end coefficient need be a local unit.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.Stacks433
open H4.Generic.Cycles H4.LM.LogModel H4.LM.Bertini Hironaka
open H4.Work.T04.Hyperplane H4.Stacks433.Homogeneous
namespace H4.LM.Corrected.Pencil.Deformation
open ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {n : ℕ} {P X Y : Scheme.{0}} {p : P ⟶ Spec (.of k)}

open H4.Stacks433.Exceptional IntermediateField
variable {K L : Type} [Field K] [Field L]

theorem pivot_germ (b : X ⟶ projectiveSpace k n) {x : X} {j : Fin (n+1)}
    (hj : idx b x = j) {U : X.Opens} (hx : x ∈ U) (e : U ≤ b ⁻¹ᵁ window k j)
    (l : Fin (n+1)) :
    X.presheaf.germ U x hx ((b.appLE _ U e).hom (ImageChart.ratio k j l)) = std b l x := by
  subst j
  exact std_germ b x hx e l

/-- One coefficient chart suffices, even at the branch locus. -/
theorem binary_stalk (π : Y ⟶ X) (g : Y ⟶ projectiveSpace k 1)
    (b : X ⟶ projectiveSpace k n) (y : Spec (.of L) ⟶ Y) (z : Y)
    {D : X.Opens} (hz : π z ∈ D) (e : D ≤ b ⁻¹ᵁ window k (idx b (π z)))
    (h : let F := Equation.row fun t => (b.appLE _ D e).hom (ImageChart.ratio k (idx b (π z)) t)
         PrincipalOn y π g D 0 1 F ∧ PrincipalOn y π g D 1 0 (Polynomial.reflect n F)) :
    stalkIdeal y.ker z = Ideal.span {binary (Homogeneous.read π (std b)) (std g 0) (std g 1) z} := by
  let a := fun t => (b.appLE _ D e).hom (ImageChart.ratio k (idx b (π z)) t)
  have eq {V : Y.Opens} (hv : z ∈ V) (ev : V ≤ π ⁻¹ᵁ D) (i : Fin (n+1)) :
      (Y.presheaf.germ V z hv).hom ((π.appLE _ V ev).hom (a i)) =
        Homogeneous.read π (std b) i z := by
    exact (germ_pull π ev z hv (a i)).trans
      (congrArg (π.stalkMap z).hom (std_germ b (π z) hz e i))
  have hj := idx_in g z
  have u := std_pivot g z
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) (idx g z) with j|j
  · rw [j] at hj u
    obtain ⟨hv,he⟩ := h.1
    let V := π ⁻¹ᵁ D ⊓ g ⁻¹ᵁ window k (0 : Fin 2)
    have hm : z ∈ V := ⟨hz,hj⟩
    rw [stalkIdeal_eq_map_germ _ z ⟨V,hv⟩ hm,he,Ideal.map_span,Set.image_singleton]
    apply congrArg (fun t => Ideal.span {t})
    rw [binary_finite,binary,u]
    exact Finset.sum_congr rfl fun l _ => by
      rw [eq hm inf_le_left l,pivot_germ g j hm inf_le_right 1]

  · rw [j] at hj u
    obtain ⟨hv,he⟩ := h.2
    let V := π ⁻¹ᵁ D ⊓ g ⁻¹ᵁ window k (1 : Fin 2)
    have hm : z ∈ V := ⟨hz,hj⟩
    rw [stalkIdeal_eq_map_germ _ z ⟨V,hv⟩ hm,he,Ideal.map_span,Set.image_singleton]
    apply congrArg (fun t => Ideal.span {t})
    rw [binary_infinite,binary,u]
    exact Finset.sum_congr rfl fun l _ => by
      rw [eq hm inf_le_left l,pivot_germ g j hm inf_le_right 0]

theorem equiv_dual [IsIntegral X] {I : X.IdealSheafData} (G : Gens I) {l : Line X}
    {s : Values X} (hs : l.IsSection s) (he : ∀ z, stalkIdeal I z = Ideal.span {s z}) :
    (A3.dual (idealLine G)).Equiv l := by
  obtain ⟨u,hu,eu⟩ := dual_section G
  refine equiv_of_span hu hs ?_ (fun z => (eu z).symm.trans (he z))
  let z := genericPoint X
  rw [← Ideal.span_singleton_eq_top,← eu,stalkIdeal_eq_map_germ I z (G.V z) (G.mem z),
    G.span,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_eq_top]
  exact isUnit_iff_ne_zero.mpr (germ_gen_ne G z)

/-- The base line is the coordinate line of the principalized coefficient row. -/
theorem binary_line (A : Source p) (b : A.Y ⟶ projectiveSpace k n)
    (y : Spec (.of L) ⟶ total A) (G : Gens y.ker)
    (chart : ∀ (l : Fin (n+1)) (D : A.Y.Opens), IsAffineOpen D →
      ∀ e : D ≤ b ⁻¹ᵁ window k l, Nonempty D →
      let F := Equation.row fun t => (b.appLE _ D e).hom (ImageChart.ratio k l t)
      PrincipalOn y (down A) (param A) D 0 1 F ∧
      PrincipalOn y (down A) (param A) D 1 0 (Polynomial.reflect n F)) :
    (A3.dual (idealLine G)).Equiv
      (twist (Line.pull (down A) (axis b)) (infinityPrime A).line n) := by
  refine Line.Equiv.trans ?_ (twist_equiv _ (infinity_axis A).symm n)
  have hc : ∀ i, (Line.pull (down A) (axis b)).IsSection
      (Homogeneous.read (down A) (std b) i) := fun i => section_pull _ (std_regular b i)
  apply equiv_dual G (binary_section hc (std_regular (param A) 0) (std_regular (param A) 1))
  intro z
  obtain ⟨D,hd,hz,e⟩ := exists_isAffineOpen_mem_and_subset
    (show down A z ∈ b ⁻¹ᵁ window k (idx b (down A z)) from idx_in b (down A z))
  exact binary_stalk (down A) (param A) b y z hz e (chart _ D hd e ⟨⟨_,hz⟩⟩)

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] [Algebra K L]

theorem algebraic_model (T : Source p) (x : Spec (.of K) ⟶ T.Y) [SurjectiveOnStalks x] (d : ℤ)
    (hx : x (IsLocalRing.closedPoint K) = genericPoint T.Y)
    {c : L} (hc : _root_.IsIntegral K c) (hne : c ≠ 0) :
    ∃ (W : Source p) (w : Spec (.of K⟮c⟯) ⟶ W.Y),
      SurjectiveOnStalks w ∧ (∀ t, w t = genericPoint W.Y) ∧
      w ≫ₘ W.f = Spec.map (CommRingCat.ofHom (algebraMap K K⟮c⟯)) ≫ₘ x ≫ₘ T.f ∧
      bareValue d W = (minpoly K c).natDegree • bareValue d T := by
  obtain ⟨A,b,y,G,W,w,hw,gw,ew,ea,_,ev,chart⟩ := algebraic_cut T x d hx hc hne
  refine ⟨W,w,hw,gw,ew,?_⟩
  have line := binary_line A b y G (fun l D hd e h => (chart l D hd e h).2.2)
  rw [ev,← ea]
  have c₁ := EulerGeometry.Polar.ambient_charts
    (IsPullback.of_hasPullback (A.f ≫ₘ p) (projectiveMap k 1)).flip
  exact bundle_cut d (ambient A) (Z := A) (down A) rfl _ c₁ (by decide) (axis b)
    (infinityPrime A) _ line

#print axioms pivot_germ
#print axioms binary_stalk
#print axioms equiv_dual
#print axioms binary_line
#print axioms algebraic_model
end H4.LM.Corrected.Pencil.Deformation
end
