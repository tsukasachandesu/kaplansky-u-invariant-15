import H4Eq8MixedCenter

/-! # Blowing up the smooth fixed centre with the specified field point

Proportionality determines the actual row of cross products on the blowup.
The comparison uses only the smooth-centre chain.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

open Desingularization.Blowup
variable {p : P ⟶ Spec (.of k)} {v : Fin (n+1) → L} {w : Fin (n+1) → ℤ}

theorem smooth_graph [CharZero k] (D : Source p) (I : D.Y.IdealSheafData)
    (sm : Smooth (I.subschemeι ≫ₘ D.f ≫ₘ p)) (off : genericPoint D.Y ∉ I.support)
    (x : Spec (.of L) ⟶ D.Y) (hx : ∀ t, x t = genericPoint D.Y) :
    ∃ (A : Source p) (π : A.Y ⟶ D.Y) (z : Spec (.of L) ⟶ A.Y),
      π ≫ₘ D.f = A.f ∧ IsBlowupAlongIdealSheaf π I ∧ IsProper π ∧
      z ≫ₘ π = x ∧ (∀ t, z t = genericPoint A.Y) ∧ PC A D := by
  obtain ⟨W,π,hb⟩ := exists_isBlowupAlongIdealSheaf D.Y I
  have := Hironaka.isNoetherian_of_locallyOfFiniteType (D.f ≫ₘ p)
  have hn : (I.support : Set D.Y) ≠ Set.univ := fun eq => off (show genericPoint D.Y ∈ (I.support : Set D.Y) by rw [eq]; trivial)
  obtain ⟨hi,U,hu,_,iso⟩ := isIntegral_and_exists_dense_isIso_restrict _ _ π _ hb hn
  have hp := isProper_of_isBlowupAlongIdealSheaf hb
  have hc := Hironaka.hasSNCWith_nil_of_smooth (D.f ≫ₘ p) I
  have hm := Hironaka.smooth_comp_of_isBlowup_nil hc hb
  let A : Source p :=
    { Y := W
      f := π ≫ₘ D.f
      smooth := by rw [Category.assoc]; exact hm
      compact := by rw [Category.assoc]; infer_instance
      qp := by rw [Category.assoc]; exact blowupPreservesQP k _ π _ hb D.qp }
  obtain ⟨y,hy⟩ := hu.nonempty
  have hz (t) : x t ∈ U := by rw [hx]; exact (genericPoint_specializes y).mem_open U.isOpen hy
  let η := IsLocalRing.closedPoint L
  obtain ⟨z,ez,gz⟩ := lift_generic π U x hz η (hx η)
  refine ⟨A,π,z,rfl,hb,hp,ez,fun t => ?_,?_⟩
  · exact (congrArg z (Subsingleton.elim t η)).trans gz
  · exact snc_chain (U := A) (V := D) π rfl hb (snc_of_smooth (D.f ≫ₘ p) I) []

theorem reads_from_chart {i : Fin (n+1)} (a : Spec (.of L) ⟶ Spec (.of (RingAt k i)))
    (hi : v i ≠ 0) (he : ∀ l, (Scheme.ΓSpecIso (.of L)).hom.hom (coord a l) = v l / v i) :
    Reads v (a ≫ₘ chart k i) := by
  have ht : ⊤ ≤ (a ≫ₘ chart k i) ⁻¹ᵁ window k i := fun t _ => chart_into k i (show a t ∈ _ from trivial)
  have q (l) : atPoint (a ≫ₘ chart k i) _ ht (ImageChart.ratio k i l) = v l / v i := by
    rw [← he,← ratio_read a ht l]
    rfl
  intro j hj
  obtain ⟨ne,e⟩ := ratio_change (a ≫ₘ chart k i) i j ht hj
  refine ⟨fun z => ne ((q j).trans (by rw [z,zero_div])),fun l => ?_⟩
  exact (e l).trans ((congrArg₂ (· / ·) (q l) (q j)).trans (div_div_div_cancel_right₀ hi _ _))

def crossRow (e : Fin (m+1) ≃ Pair w) (v : Fin (n+1) → L) (l : Fin (m+1)) : L :=
  v (e l).1.1 * v (e l).2.1

theorem mixed_ratios (e : Fin (m+1) ≃ Pair w) (mix : Mixed v w) {i : Fin (n+1)}
    (hi : v i ≠ 0) {j : Fin (m+1)} (b : Spec (.of L) ⟶ Spec (.of (RingAt k j)))
    (h : ∀ l, crossRow e v l / (v i * v i) = (crossRow e v j / (v i * v i)) *
      (Scheme.ΓSpecIso (.of L)).hom.hom (coord b l)) : Reads (crossRow e v) (b ≫ₘ chart k j) := by
  have hn := mul_ne_zero hi hi
  have hj : crossRow e v j ≠ 0 := by
    intro hz
    obtain ⟨p,q,hp,hq,wp,wq⟩ := mix
    obtain ⟨l,hl⟩ := e.surjective (⟨p,wp⟩,⟨q,wq⟩)
    have eq := h l
    rw [hz,zero_div,zero_mul,crossRow,hl] at eq
    exact div_ne_zero (mul_ne_zero hp hq) hn eq
  apply reads_from_chart b hj
  intro l
  rw [← div_div_div_cancel_right₀ hn (crossRow e v l) (crossRow e v j),h l]
  rw [mul_div_cancel_left₀ _ (div_ne_zero hj hn)]

theorem mixed_point {g : X ⟶ projectiveSpace k n} {I : X.IdealSheafData}
    (h : MixedIdeal g w I) (e : Fin (m+1) ≃ Pair w) (mix : Mixed v w)
    {q : X ⟶ Spec (.of k)} (hq : g ≫ₘ projectiveMap k n = q)
    {π : Y ⟶ X} (r : Y ⟶ projectiveSpace k m) (hr : (h.system e hq).Proportional π r)
    (z : Spec (.of L) ⟶ Y) (hz : Reads v (z ≫ₘ π ≫ₘ g)) : Reads (crossRow e v) (z ≫ₘ r) := by
  obtain ⟨i,a,ha⟩ := point_chart (z ≫ₘ π ≫ₘ g)
  obtain ⟨j,b,hb⟩ := point_chart (z ≫ₘ r)
  rw [ha] at hz
  obtain ⟨ne,eq⟩ := hz.coord a
  rw [hb]
  apply mixed_ratios e mix ne b
  intro l
  have t := hr z a ha b hb l
  change Segre.read a (dehom k i (mixedForm k (e l))) =
    Segre.read a (dehom k i (mixedForm k (e j))) * coord b l at t
  rw [mixed_read,mixed_read] at t
  have d := congrArg (Scheme.ΓSpecIso (.of L)).hom.hom t
  simp only [map_mul,eq] at d
  simp only [crossRow,mul_div_mul_comm]
  exact d

variable [Algebra k L] [CharZero k] {ρ : L →ₐ[k] L} {u : k}

/-- The fixed centre, its smooth blowup and the closed graph of the mixed row. -/
theorem mixed_graph [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (D : Source p) (a : S ⟶ Spec (.of k)) (f : D.Y ⟶ S) (ef : f ≫ₘ a = D.f ≫ₘ p)
    (g : D.Y ⟶ projectiveSpace k n) (e : f ≫ₘ a = g ≫ₘ projectiveMap k n)
    (hc : IsClosedImmersion (pullback.lift f g e)) (x : Spec (.of L) ⟶ D.Y)
    (hx : ∀ t, x t = genericPoint D.Y)
    (ex : x ≫ₘ f ≫ₘ a = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (fixed : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ x ≫ₘ f = x ≫ₘ f)
    (row : Reads v (x ≫ₘ g)) (scale : Scaled ρ v u w) (hu : u ≠ 0)
    (inj : Function.Injective fun j : ℤ => u ^ j) (mix : Mixed v w) (d : ℤ) :
    ∃ (m : ℕ) (r : Fin (m+1) ≃ Pair w) (I : D.Y.IdealSheafData) (A : Source p)
      (π : A.Y ⟶ D.Y) (H : A.Y ⟶ projectiveSpace k m) (z : Spec (.of L) ⟶ A.Y)
      (baseEq : π ≫ₘ D.f ≫ₘ p = H ≫ₘ projectiveMap k m),
      MixedIdeal g w I ∧ Smooth (I.subschemeι ≫ₘ D.f ≫ₘ p) ∧ genericPoint D.Y ∉ I.support ∧
      IsBlowupAlongIdealSheaf π I ∧ π ≫ₘ D.f = A.f ∧ IsClosedImmersion (pullback.lift π H baseEq) ∧
      z ≫ₘ π = x ∧ (∀ t, z t = genericPoint A.Y) ∧ Reads (crossRow r v) (z ≫ₘ H) ∧
      bareValue d A = bareValue d D := by
  obtain ⟨m,⟨r⟩⟩ := mix.enumerate
  obtain ⟨I,hI⟩ := mixed_ideal g r
  have : Smooth (f ≫ₘ a) := by rw [ef]; infer_instance
  have sm := hI.smooth f e hc x hx ex fixed row scale hu inj
  rw [ef] at sm
  have off := hI.avoids x hx row mix
  obtain ⟨A,π,z,baseEq,hb,pr,ez,gz,ca⟩ := smooth_graph D I sm off x hx
  have eq := e.symm.trans ef
  obtain ⟨H,he,hH⟩ := (hI.system r eq).toProjective π hb.1
  refine ⟨m,r,I,A,π,H,z,he.symm,hI,sm,off,hb,baseEq,?_,ez,gz,?_,value_chain d ca⟩
  · have := Hironaka.isNoetherian_of_locallyOfFiniteType (A.f ≫ₘ p)
    exact graph_closed (D.f ≫ₘ p) π H he.symm (hH.graph_immersion hb he)
  · apply mixed_point hI r mix eq H hH z
    rw [← Category.assoc,ez]
    exact row

#print axioms smooth_graph
#print axioms reads_from_chart
#print axioms mixed_ratios
#print axioms mixed_point
#print axioms mixed_graph
end H4.LM.Corrected.Pencil.Diagonal
end
