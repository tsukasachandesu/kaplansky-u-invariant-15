import H4Eq8ChartRing
import H4Eq8Mixed
import H4DeformWeights

/-! # The two equations and smoothness of the lower ratio chart

Only the ambient field carries an action. The embeddings of both chart rings
need not induce isomorphisms of their fraction fields with that field.
-/
noncomputable section
open Polynomial
namespace H4.LM.Corrected.Pencil.Diagonal
open Parity Equation
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {k A B L : Type} [Field k] [CommRing A] [CommRing B] [Field L]
    [Algebra k A] [Algebra k B] [Algebra k L]

theorem ratio [CharZero k] [Algebra.FiniteType k A] [Algebra.Smooth k B]
    (i : A →ₐ[k] L) (hi : Function.Injective i) (j : B →ₐ[k] L) (hj : Function.Injective j)
    (z : L) (hz : z ≠ 0) (w : A) (hw : i w = z ^ 2)
    (gen : j.range = Algebra.adjoin k (Set.range i ∪ {z}))
    (ρ : L →ₐ[k] L) (u : k) (hu : u ≠ 0) (inj : Function.Injective fun a : ℤ => u ^ a)
    (ev : ∀ a, i a ∈ weights ρ u 0) (od : z ∈ weights ρ u 1) :
    Algebra.Smooth k A ∧ Defines i.toRingHom z (X ^ 2 - C w) ∧
      Defines i.toRingHom z⁻¹ (1 - C w * X ^ 2) := by
  let f := eval₂RingHom i.toRingHom z
  let J := RingHom.ker f
  obtain ⟨e,_⟩ := presentation i j hj z gen
  have : IsDomain A := hi.isDomain i
  have : J.IsPrime := RingHom.ker_isPrime f
  have : Algebra.Smooth k (A[X] ⧸ J) := Algebra.Smooth.of_equiv e.symm
  have hx : X ∉ J := by
    change X ∉ RingHom.ker (eval₂RingHom i.toRingHom z)
    rw [RingHom.mem_ker, coe_eval₂RingHom, eval₂_X]
    exact hz
  have hs : ∀ p ∈ J, aeval (-X : A[X]) p ∈ J := by
    intro p hp
    refine sign_kernel ρ u hu inj f ?_ ?_ p hp
    · intro a
      change eval₂ i.toRingHom z (C a) ∈ _
      rw [eval₂_C]
      exact ev a
    · change eval₂ i.toRingHom z X ∈ _
      rw [eval₂_X]
      exact od
  obtain ⟨sm,he,_⟩ := smooth_ratio (k := k) J hx hs
  refine ⟨?_, double_chart (i := i.toRingHom) hi hw hz he⟩
  have eq : downIdeal J = Ideal.span {X - C w} := contraction (i := i.toRingHom) hi hw
  rw [eq] at sm
  exact Algebra.Smooth.of_equiv ((quotientSpanXSubCAlgEquiv w).restrictScalars k)

variable {ι : Type} {u : k} {ρ : L →ₐ[k] L} {p : ι → L} {w : ι → ℤ} {a b : ι}

/-- Ratios of the product and square rows with pivots `a*b` and `a²`. -/
def lower (S : Set L) (p : ι → L) (w : ι → ℤ) (a b : ι) : Set L :=
  S ∪ {x | ∃ l m, w l % 2 ≠ w m % 2 ∧ x = p l * p m / (p a * p b)} ∪
    Set.range (fun l => p l ^ 2 / p a ^ 2)

theorem Scaled.lower_even (h : Scaled ρ p u w) (hu : u ≠ 0) (hab : w a % 2 ≠ w b % 2)
    {S : Set L} (hs : ∀ s ∈ S, ρ s = s) :
    ∀ x ∈ lower S p w a b, x ∈ weights ρ u 0 := by
  rintro x ((hx | ⟨l,m,hlm,rfl⟩) | ⟨l,rfl⟩)
  · exact eigen_mem ρ u (i := 0) rfl (by simp [hs x hx])
  · apply eigen_mem ρ u (i := (w l + w m) - (w a + w b)) (by omega)
    rw [map_div₀, map_mul, map_mul, h, h, h, h, zpow_sub₀ hu, zpow_add₀ hu, zpow_add₀ hu,
      ← mul_smul_mul_comm, ← mul_smul_mul_comm]
    simp only [Algebra.smul_def, map_mul, map_div₀, mul_div_mul_comm]
  · apply eigen_mem ρ u (i := 2 * (w l - w a)) (by omega)
    dsimp only
    have e : ρ (p l / p a) = u ^ (w l - w a) • (p l / p a) := h.divide hu a l
    rw [← div_pow, map_pow, e, smul_pow, mul_comm (2 : ℤ), zpow_mul, zpow_ofNat]

theorem upper_range (k : Type) [Field k] [Algebra k L] (S : Set L)
    (ha : p a ≠ 0) (hb : p b ≠ 0) (hab : w a % 2 ≠ w b % 2) :
    let U := lower S p w a b
    Algebra.adjoin k (U ∪ Set.range (fun l => p l / p a)) =
      Algebra.adjoin k (↑(Algebra.adjoin k U) ∪ {p b / p a} : Set L) := by
  intro U
  let D := Algebra.adjoin k (↑(Algebra.adjoin k U) ∪ {p b / p a} : Set L)
  have base {x} (hx : x ∈ U) : x ∈ D := Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin hx))
  apply le_antisymm <;> apply Algebra.adjoin_le
  · rintro _ (h | ⟨l,rfl⟩)
    · exact base h
    · change p l / p a ∈ D
      by_cases e : w l % 2 = w a % 2
      · apply base
        exact Or.inl (Or.inr ⟨l,b,by omega, (mul_div_mul_right _ _ hb).symm⟩)
      · have mem : p l / p b ∈ D := base (Or.inl (Or.inr
          ⟨a,l,Ne.symm e, (mul_div_mul_left _ _ ha).symm⟩))
        have z : p b / p a ∈ D := Algebra.subset_adjoin (Or.inr rfl)
        rw [← div_mul_div_cancel₀ hb]
        exact mul_mem mem z
  · rintro x (hx | hx)
    · exact Algebra.adjoin_mono (Set.subset_union_left (s := U) (t := Set.range (fun l => p l / p a))) hx
    · obtain rfl : x = p b / p a := hx
      exact Algebra.subset_adjoin (Or.inr ⟨b,rfl⟩)

/-- Either parity may be chosen for `a`. Only the generic ratio is inverted,
not its square in the lower chart ring. -/
theorem Scaled.charts [CharZero k] [Algebra.FiniteType k A] [Algebra.Smooth k B]
    (h : Scaled ρ p u w) (hu : u ≠ 0) (inj : Function.Injective fun a : ℤ => u ^ a)
    (ha : p a ≠ 0) (hb : p b ≠ 0) (hab : w a % 2 ≠ w b % 2)
    (S : Set L) (hs : ∀ s ∈ S, ρ s = s)
    (i : A →ₐ[k] L) (hi : Function.Injective i) (j : B →ₐ[k] L) (hj : Function.Injective j)
    (lo : i.range = Algebra.adjoin k (lower S p w a b))
    (up : j.range = Algebra.adjoin k (lower S p w a b ∪ Set.range (fun l => p l / p a))) :
    Algebra.Smooth k A ∧ ∃ c : A, i c = (p b / p a) ^ 2 ∧ c ≠ 0 ∧
      Defines i.toRingHom (p b / p a) (X ^ 2 - C c) ∧
      Defines i.toRingHom (p b / p a)⁻¹ (1 - C c * X ^ 2) := by
  have mem : (p b / p a) ^ 2 ∈ i.range := by
    rw [lo, div_pow]
    exact Algebra.subset_adjoin (Or.inr ⟨b,rfl⟩)
  obtain ⟨c,hc⟩ := i.mem_range.mp mem
  have gen : j.range = Algebra.adjoin k (Set.range i ∪ {p b / p a}) := by
    rw [← AlgHom.coe_range, lo, up, upper_range k S ha hb hab]
  have ev (x : A) : i x ∈ weights ρ u 0 := by
    apply even_adjoin ρ u hu (h.lower_even hu hab hs)
    rw [← lo]
    exact ⟨x,rfl⟩
  have od : p b / p a ∈ weights ρ u 1 :=
    eigen_mem ρ u (i := w b - w a) (by omega) (h.divide hu a b)
  have hz := div_ne_zero hb ha
  obtain ⟨sm,eq⟩ := ratio i hi j hj _ hz c hc gen ρ u hu inj ev od
  refine ⟨sm,c,hc,?_,eq⟩
  exact fun e => pow_ne_zero 2 hz (by rw [← hc, e, map_zero])

#print axioms ratio
#print axioms Scaled.lower_even
#print axioms upper_range
#print axioms Scaled.charts
end H4.LM.Corrected.Pencil.Diagonal
end
