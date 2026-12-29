import H4Eq8Cartier

/-! # Homogeneous binary forms on a line bundle

The coefficient row and both variables are sections. The sum is a section of the
actual iterated `twist`; chart reversal always uses the prescribed length.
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

theorem add_sections {l : Line X} {s t : Values X} (hs : l.IsSection s) (ht : l.IsSection t) :
    l.IsSection (fun z => s z + t z) := by
  intro x
  obtain ⟨U,hu,u,eu⟩ := hs x
  obtain ⟨V,hv,v,ev⟩ := ht x
  refine ⟨U ⊓ V,⟨hu,hv⟩,X.presheaf.map (homOfLE inf_le_left).op u +
    X.presheaf.map (homOfLE inf_le_right).op v,?_⟩
  intro z hz
  rw [map_add,X.presheaf.germ_res_apply,X.presheaf.germ_res_apply,eu,ev]
  exact (add_mul _ _ _).symm

theorem sum_sections {ι : Type} {l : Line X} (s : ι → Values X)
    (hs : ∀ i, l.IsSection (s i)) (t : Finset ι) :
    l.IsSection (fun z => ∑ i ∈ t, s i z) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro x
    exact ⟨⊤,trivial,0,fun z hz => by simp⟩
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_sections (hs i) ih

theorem twist_sections {l H : Line X} {s t : Values X} (hs : l.IsSection s)
    (ht : H.IsSection t) (m : ℕ) :
    (twist l H m).IsSection (fun z => s z * t z ^ m) := by
  induction m with
  | zero => simpa only [twist,pow_zero,mul_one] using hs
  | succ m ih =>
    simp only [twist,pow_succ,← mul_assoc]
    exact section_tensor ih ht

theorem twist_add (l H : Line X) (r s : ℕ) : twist l H (r+s) = twist (twist l H r) H s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc,twist,ih,twist]

def binary (c : Homogeneous.Family X n) (u v : Values X) : Values X := fun z =>
  ∑ i : Fin (n+1), c i z * u z ^ (n - i.val) * v z ^ i.val

theorem binary_section {l H : Line X} {c : Homogeneous.Family X n} {u v : Values X}
    (hc : ∀ i, l.IsSection (c i)) (hu : H.IsSection u) (hv : H.IsSection v) :
    (twist l H n).IsSection (binary c u v) := by
  apply sum_sections (fun i z => c i z * u z ^ (n - i.val) * v z ^ i.val)
  intro i
  have eq := twist_sections (twist_sections (hc i) hu (n-i.val)) hv i.val
  rw [← twist_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)] at eq
  exact eq

section
open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem reflect_row (a : Fin (n+1) → R) :
    reflect n (Equation.row a) = ∑ i, C (a i) * Polynomial.X ^ (n - i.val) := by
  let f : R[X] →+ R[X] := ⟨⟨reflect n,reflect_zero⟩,fun p q => reflect_add p q n⟩
  change f (∑ i, C (a i) * Polynomial.X ^ i.val) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (reflect_C_mul_X_pow n i.val).trans (by rw [revAt_le (Nat.le_of_lt_succ i.isLt)])

theorem binary_finite (a : Fin (n+1) → R) (b : R →+* S) (g : S →+* T) (z : S) :
    g (eval₂ b z (Equation.row a)) =
      ∑ i, g (b (a i)) * (1:T) ^ (n - i.val) * g z ^ i.val := by
  simp [Equation.row,eval₂_finsetSum,eval₂_mul]

theorem binary_infinite (a : Fin (n+1) → R) (b : R →+* S) (g : S →+* T) (z : S) :
    g (eval₂ b z (reflect n (Equation.row a))) =
      ∑ i, g (b (a i)) * g z ^ (n - i.val) * (1:T) ^ i.val := by
  simp [reflect_row,eval₂_finsetSum,eval₂_mul]

end

/-- The coordinate line of a projective row. -/
abbrev axis (b : X ⟶ projectiveSpace k n) := Work.T04.asLine (Work.T04.Hyperplane.bundle b)

theorem ratio_coeff (b : X ⟶ projectiveSpace k n) {U : X.Opens} {i : Fin (n+1)}
    (e : U ≤ b ⁻¹ᵁ window k i) (h : U ≤ patch b i) (l : Fin (n+1)) :
    (b.appLE _ U e).hom (ImageChart.ratio k i l) = coeff b h l := by
  have hu : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.property
  have hv : ⊤ ≤ (U.ι ≫ₘ b) ⁻¹ᵁ window k i := fun z _ => e z.property
  have hh : ⊤ ≤ (lift b h ≫ₘ Segre.chart k i) ⁻¹ᵁ window k i := by rw [lift_chart]; exact hv
  have q := ratio_read (lift b h) hh l
  simp only [lift_chart] at q
  rw [← Scheme.Hom.appLE_comp_appLE U.ι b _ U ⊤ e hu,EulerGeometry.Affine.open_top] at q
  unfold coeff
  rw [← q]
  exact (CommRingCat.hom_inv_apply _ _).symm

theorem std_germ (b : X ⟶ projectiveSpace k n) (x : X) {U : X.Opens} (hx : x ∈ U)
    (e : U ≤ b ⁻¹ᵁ window k (idx b x)) (l : Fin (n+1)) :
    X.presheaf.germ U x hx ((b.appLE _ U e).hom (ImageChart.ratio k (idx b x) l)) = std b l x := by
  have h : U ≤ patch b (idx b x) := by
    rw [window,Scheme.Hom.image_top_eq_opensRange] at e
    exact e
  rw [ratio_coeff b e h]
  exact at_point b hx le_rfl h l

theorem germ_pull (π : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (e : V ≤ π ⁻¹ᵁ U)
    (y : Y) (hy : y ∈ V) (s : Γ(X,U)) :
    Y.presheaf.germ V y hy ((π.appLE U V e).hom s) =
      (π.stalkMap y).hom (X.presheaf.germ U (π y) (e hy) s) := by
  exact (Y.presheaf.germ_res_apply (homOfLE e) y hy (π.app U s)).trans
    (π.germ_stalkMap_apply U y (e hy) s).symm

theorem idx_in (b : X ⟶ projectiveSpace k n) (x : X) : b x ∈ window k (idx b x) := by
  rw [window,Scheme.Hom.image_top_eq_opensRange]
  exact (Work.T04.Hyperplane.bundle b).mem x

theorem std_pivot (b : X ⟶ projectiveSpace k n) (x : X) : std b (idx b x) x = 1 := by
  change X.presheaf.germ (patch b (idx b x)) _ _ (coeff b le_rfl (idx b x)) = _
  rw [self,map_one]

/-- Identify the two lines without requiring their chosen pivots to coincide. -/
theorem infinity_axis (A : Source p) : (infinityPrime A).line.Equiv (axis (param A)) := by
  apply equiv_of_span (infinityPrime A).isSection (std_regular (param A) 0) (infinityPrime A).nonzero
  intro z
  rw [← prime_stalk]
  change stalkIdeal (infinitySection A).ker z = Ideal.span {std (param A) 0 z}
  have hz : z ∈ patch (param A) (idx (param A) z) := (Work.T04.Hyperplane.bundle (param A)).mem z
  change _ = Ideal.span {(total A).presheaf.germ _ z hz (coeff (param A) le_rfl 0)}
  generalize idx (param A) z = j at hz ⊢
  rcases (show j = 0 ∨ j = 1 from (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) j) with rfl|rfl
  · have off : z ∉ (infinitySection A).ker.support := by
      change z ∉ ((infinitySection A).ker.support : Set (total A))
      rw [Scheme.Hom.support_ker,(infinitySection A).isClosedMap.isClosed_range.closure_eq]
      rintro ⟨t,rfl⟩
      exact infinity_not_zero A t hz
    rw [self,map_one,Ideal.span_singleton_one]
    exact not_ne_iff.mp (mt (mem_support_iff_stalkIdeal_ne_top _ _).mpr off)
  · change z ∈ patch (param A) 1 at hz
    obtain ⟨U,hu,hm,hs⟩ := exists_isAffineOpen_mem_and_subset hz
    have h : U ≤ patch (param A) 1 := hs
    rw [stalkIdeal_eq_map_germ _ _ ⟨U,hu⟩ hm,infinity_fibre_ideal A hu h,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun r => Ideal.span {r}) (at_point (param A) hm le_rfl h 0)

theorem tensor_equiv {a b c d : Line X} (e : a.Equiv b) (f : c.Equiv d) :
    (a.tensor c).Equiv (b.tensor d) := by
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,hv⟩ := f
  refine ⟨u*v,fun x => ?_⟩
  have h := (hu x).mul (hv x)
  change RegularUnit x (u * v * (a.frame x * c.frame x / (b.frame x * d.frame x)))
  rw [mul_div_mul_comm,mul_mul_mul_comm]
  exact h

theorem twist_equiv {a b : Line X} (l : Line X) (e : a.Equiv b) (r : ℕ) :
    (twist l a r).Equiv (twist l b r) := by
  induction r with
  | zero => exact Line.Equiv.refl l
  | succ r ih => exact tensor_equiv ih e

#print axioms add_sections
#print axioms sum_sections
#print axioms twist_sections
#print axioms twist_add
#print axioms binary_section
#print axioms reflect_row
#print axioms binary_finite
#print axioms binary_infinite
#print axioms ratio_coeff
#print axioms std_germ
#print axioms germ_pull
#print axioms idx_in
#print axioms std_pivot
#print axioms infinity_axis
#print axioms tensor_equiv
#print axioms twist_equiv
end H4.LM.Corrected.Pencil.Deformation
end
