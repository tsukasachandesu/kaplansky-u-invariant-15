import AxisCoordinates
import ConeBaseDomain
import FixedFactor

/-! Descending factoriality of a quadric cone by the quadratic involution. -/
noncomputable section
namespace Kap15.Moving.Cone
open scoped TensorProduct
namespace Descent
variable {F A : Type} [Field F] [CommRing A] [Algebra F A]
  (d : F) [Fact (∀ r : F, r^2 ≠ d + 0*r)]
local notation "E" => QuadraticAlgebra F d 0

def involution : E →ₐ[F] E where
  toFun := star
  map_add' := star_add
  map_zero' := star_zero _
  map_one' := star_one _
  map_mul' x y := by rw [star_mul,mul_comm]
  commutes' r := by ext <;> simp

variable (A) in
def swap : (E ⊗[F] A) →ₐ[F] (E ⊗[F] A) :=
  Algebra.TensorProduct.map (involution d) (AlgHom.id F A)

theorem swap_pure (x : E) (t : A) :
    swap A d (x ⊗ₜ[F] t) = star x ⊗ₜ[F] t := rfl

theorem involutive : Function.Involutive (swap A d) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul x y => rw [swap_pure,swap_pure,star_star]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem trace (z : E ⊗[F] A) : ∃ y, injR F E A y = swap A d z + z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,by rw [map_zero,map_zero,add_zero]⟩
  | tmul x y =>
    refine ⟨(x.re+x.re) • y,?_⟩
    have hx : star x + x = algebraMap F E (x.re+x.re) := by ext <;> simp
    rw [swap_pure,←TensorProduct.add_tmul,hx]
    change (1:E) ⊗ₜ[F] _ = _
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    refine ⟨p+q,?_⟩
    rw [map_add,map_add,hp,hq]
    abel

theorem fixed [CharZero F] (z : E ⊗[F] A) :
    swap A d z = z ↔ ∃ y, injR F E A y = z := by
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := trace d z
    refine ⟨(2:F)⁻¹ • y,?_⟩
    rw [map_smul,hy,hz,←two_smul F,inv_smul_smul₀ (two_ne_zero (α:=F))]
  · rintro ⟨y,rfl⟩
    change swap A d ((1:E) ⊗ₜ[F] y) = _
    rw [swap_pure,star_one]
    rfl

theorem anti : ∃ t : E ⊗[F] A, IsUnit t ∧ swap A d t = -t := by
  let w : E := QuadraticAlgebra.omega
  have h0 : w ≠ 0 := by
    intro h
    have hh := congrArg QuadraticAlgebra.im h
    simp [w] at hh
  have hw : star w = -w := by ext <;> simp [w]
  refine ⟨algebraMap E (E ⊗[F] A) w,h0.isUnit.map _,?_⟩
  change swap A d (w ⊗ₜ[F] (1:A)) = -(w ⊗ₜ[F] 1)
  rw [swap_pure,hw,TensorProduct.neg_tmul]

theorem down [CharZero F] [IsDomain A] [IsDomain (E ⊗[F] A)]
    [UniqueFactorizationMonoid (E ⊗[F] A)] {σ : Type} [Finite σ] {x : σ → A}
    (D : Dilation F x) : UniqueFactorizationMonoid A := by
  haveI := D.noetherian
  apply FixedFactor.descent (f := (injR F E A).toRingHom) (σ := (swap A d).toRingHom)
  · exact Algebra.TensorProduct.includeRight_injective (algebraMap F E).injective
  · exact fixed d
  · exact involutive d
  · exact fun _ hu hn => (D.extend E).plus_unit hu hn
  · exact anti d
end Descent

variable {F A : Type} [Field F] [CommRing A] [Algebra F A] [CharZero F]
  {n : ℕ} {a : Fin (n+2) → F} {x : Fin (n+2) → A}

theorem Universal.factorial [IsDomain A] (hx : Universal a x) (D : Dilation F x)
    (hn : 3 ≤ n) (ha : ∀ i, a i ≠ 0) : UniqueFactorizationMonoid A := by
  let d := -a 1 / a 0
  have he : a 1 = -a 0 * d := by
    unfold d
    field_simp [ha]
  by_cases hs : ∃ t : F, t^2 = d
  · obtain ⟨t,ht⟩ := hs
    exact split_factorial hx D hn ha (t:=t) (by rw [ht,←he])
  haveI : Fact (∀ r : F, r^2 ≠ d + 0*r) :=
    ⟨fun r hr => hs ⟨r,by simpa only [zero_mul,add_zero] using hr⟩⟩
  let E := QuadraticAlgebra F d 0
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : IsDomain (E ⊗[F] A) := hx.geom E D (by rw [Fintype.card_fin];omega) ha
  have hw : (QuadraticAlgebra.omega : E)^2 = algebraMap F E d := by
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp [E]
  haveI : UniqueFactorizationMonoid (E ⊗[F] A) :=
    split_factorial (hx.base E) (D.extend E) hn (fun i => (map_ne_zero _).mpr (ha i))
      (t := (QuadraticAlgebra.omega : E)) (by
        change algebraMap F E (a 1) = -algebraMap F E (a 0) * _
        rw [hw,he,map_mul,map_neg])
  exact Descent.down d D

#print axioms Universal.factorial
end Kap15.Moving.Cone
end
