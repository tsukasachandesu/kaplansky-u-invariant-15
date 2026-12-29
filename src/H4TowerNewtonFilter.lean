import H4TowerNewtonWord
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Group.Hom.End

/-! # 交点次数の法 64 の商

全ての入力で次数が消える作用素を零にする。作用素自体が 64 で
割れることも、Chow 群の捩れの消滅も使わない。
-/
namespace H4.Tower.Newton
variable {R G : Type} [CommRing R] [AddCommGroup G]
set_option maxHeartbeats 840000

def tests (ρ : R →+* AddMonoid.End G) (d : G →+ ℤ) : Ideal R where
  carrier := {a | ∀ z : G, (64:ℤ) ∣ d (ρ a z)}
  zero_mem' := by intro z; simp
  add_mem' := by
    intro a b ha hb z
    rw [map_add]
    change (64:ℤ) ∣ d (ρ a z + ρ b z)
    rw [map_add]
    exact dvd_add (ha z) (hb z)
  smul_mem' := by
    intro a b hb z
    rw [smul_eq_mul,mul_comm,map_mul]
    exact hb (ρ a z)

theorem degree_mod (ρ : R →+* AddMonoid.End G) (d : G →+ ℤ)
    (a b : R) (h : Ideal.Quotient.mk (tests ρ d) a = Ideal.Quotient.mk (tests ρ d) b)
    (z : G) : (64:ℤ) ∣ d (ρ a z) - d (ρ b z) := by
  have k : a - b ∈ tests ρ d := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,h,sub_self])
  change ∀ x : G, (64:ℤ) ∣ d (ρ (a - b) x) at k
  rw [← map_sub]
  have h' := k z
  rw [map_sub] at h'
  exact h'

theorem term_map {T : Type} [CommRing T] (φ : R →+* T) (a : ℕ → R) (i : ℕ) :
    φ (term a i) = term (φ ∘ a) i := by
  simp only [term,map_add,map_mul,map_sub,map_pow,map_natCast,map_ofNat,Function.comp_apply]

theorem change_map {T : Type} [CommRing T] (φ : R →+* T) (a : ℕ → R) :
    φ (changeNine a) = changeNine (φ ∘ a) := by
  simp only [changeNine,map_mul,map_add,term_map,Function.comp_apply]

/-- 分裂後に二倍となる作用を I に入れる。 -/
theorem reduce (J : Ideal R) (a : ℕ → R) (I : Set R)
    (hI : (2:R) ∈ I) (h : ∀ i, 2 ≤ i → a i ∈ I)
    (zero : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, ∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I, x*y*z*u*v*w ∈ J)
    (p7 : 2*(a 5*a 6*a 7) ∈ J) (p8 : 2*(a 5*a 6*a 8) ∈ J)
    (stop : ∀ i, 9 ≤ i → a i = 0)
    (v : a 3 ^ 2 = 2 * (a 6 - a 1 * a 5 + a 2 * a 4))
    (w : a 4 ^ 2 = 2 * (a 1 * a 7 - a 8 - a 2 * a 6 + a 3 * a 5))
    (t : a 5 ^ 2 = 2 * (a 2 * a 8 - a 3 * a 7 + a 4 * a 6))
    (p : a 6 ^ 2 = 2 * (a 5 * a 7 - a 4 * a 8))
    (q : a 7 ^ 2 = 2 * (a 6 * a 8))
    (rel : let δ := a 1 ^ 2 - 2*a 2
           δ^3*a 1 + δ^2*a 3 + δ*a 5 + a 7 = 0 ∧
           δ^4 + δ^3*a 2 + δ^2*a 4 + δ*a 6 + a 8 = 0) :
    Ideal.Quotient.mk J (changeNine a) = Ideal.Quotient.mk J
      (-3*(a 3*a 4*a 6*a 7*a 8) + 3*(a 1*a 3*a 4*a 5*a 7*a 8)) := by
  let φ := Ideal.Quotient.mk J
  let b := φ ∘ a
  let S := φ '' I
  have hb (i) (hi : 2 ≤ i) : b i ∈ S := ⟨_,h i hi,rfl⟩
  have hx : (2 : R ⧸ J) ∈ S := ⟨2,hI,map_ofNat φ _⟩
  have six : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      ∀ u i : ℕ, 2 ≤ u → 2 ≤ i → x*y*z*2*(b u*b i) = 0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ u i hu hi
    have k : φ (x*y*z*2*a u*a i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (zero x hx y hy z hz 2 hI _ (h u hu) _ (h i hi))
    simpa only [b,Function.comp_apply,map_mul,map_ofNat,mul_assoc] using k
  have weak (i : ℕ) (i5 : i = 5 ∨ i = 6 ∨ i = 7) :
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x*y*z*b i^2 = 0 := by
    intro x hx y hy z hz
    have e := six x hx y hy z hz

    have t' := congrArg φ t
    have p' := congrArg φ p
    have q' := congrArg φ q
    simp only [map_pow,map_mul,map_add,map_sub,map_ofNat] at t' p' q'
    rcases i5 with rfl|rfl|rfl
    · change x*y*z*φ (a 5)^2 = 0
      rw [t',← mul_assoc,mul_add,mul_sub]
      exact (congrArg₂ (· + ·)
        (congrArg₂ (· - ·) (e 2 8 le_rfl (by decide)) (e 3 7 (by decide) (by decide)))
        (e 4 6 (by decide) (by decide))).trans (by simp)
    · change x*y*z*φ (a 6)^2 = 0
      rw [p',← mul_assoc,mul_sub]
      exact sub_eq_zero.mpr ((e 5 7 (by decide) (by decide)).trans (e 4 8 (by decide) (by decide)).symm)
    · change x*y*z*φ (a 7)^2 = 0
      rw [q',← mul_assoc]
      exact e 6 8 (by decide) (by decide)
  have seven := congrArg φ rel.1
  have eight := congrArg φ rel.2
  have v' := congrArg φ v
  have w' := congrArg φ w
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat,map_zero] at seven eight v' w'
  obtain ⟨x,y,eq⟩ := total (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
    (b 1^2 - 2*b 2) S hx (hb 2 le_rfl) (hb 3 (by decide)) (hb 4 (by decide))
    (hb 5 (by decide)) (hb 6 (by decide)) (hb 7 (by decide))
    (weak 5 (by decide)) (weak 6 (by decide)) (weak 7 (by decide)) v' w' rfl
    seven eight b rfl rfl rfl rfl rfl rfl rfl rfl
    ((congrArg φ (stop 9 le_rfl)).trans (map_zero φ))
    ((congrArg φ (stop 10 (by decide))).trans (map_zero φ))
  have end7 : φ (2*(a 5*a 6*a 7)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr p7
  have end8 : φ (2*(a 5*a 6*a 8)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr p8
  simp only [map_ofNat,map_mul] at end7 end8
  simp only [change_map,map_ofNat,map_neg,map_mul,map_add]
  change changeNine b = -3*(b 3*b 4*b 6*b 7*b 8) + 3*(b 1*b 3*b 4*b 5*b 7*b 8)
  rw [eq,mul_add,← mul_assoc (2: R ⧸ J) _ x,← mul_assoc (2:R ⧸ J) _ y]
  change _ + (2*(φ (a 5)*φ (a 6)*φ (a 7))*x + 2*(φ (a 5)*φ (a 6)*φ (a 8))*y) = _
  rw [end7,end8,zero_mul,zero_mul,add_zero,add_zero]

#print axioms reduce
end H4.Tower.Newton
