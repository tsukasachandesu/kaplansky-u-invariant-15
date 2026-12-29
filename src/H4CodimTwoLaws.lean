import H4CodimTwoDivisor
import H4TowerPrimitive

/-! # 互いに素な二元切断と局所長の加法性による消滅則 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Tower.CodimTwo
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 660000
open scoped Classical
variable {R : Type} [CommRing R]

theorem sup_pair (p a b : R) :
    Ideal.span {p*a,b} ⊔ Ideal.span {p} = Ideal.span {p,b} := by
  rw [Ideal.span_insert (p*a) {b}, Ideal.span_insert p {b}]
  have e : Ideal.span {p*a} ≤ Ideal.span {p} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right p a))
  exact le_antisymm (sup_le (sup_le (e.trans le_sup_left) le_sup_right) le_sup_left)
    (sup_le le_sup_right (le_sup_right.trans le_sup_left))

variable [IsDomain R]

theorem colon_pair {p b a : R} (hp : Prime p) (hb : ¬ p ∣ b) :
    (Ideal.span {p*a,b}).colon {p} = Ideal.span {a,b} := by
  ext r
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_pair, Ideal.mem_span_pair]
  constructor
  · rintro ⟨s,t,h⟩
    have d : p ∣ t * b := by
      refine ⟨r - s*a,?_⟩
      linear_combination h
    obtain ⟨u,rfl⟩ := (hp.dvd_or_dvd d).resolve_right hb
    exact ⟨s,u,mul_left_cancel₀ hp.ne_zero (by linear_combination h)⟩
  · rintro ⟨s,t,rfl⟩
    exact ⟨s,p*t,by ring⟩

variable [IsNoetherianRing R]

/-- 高さ二の素イデアルはどの素元が生成するイデアルにも含まれない。 -/
theorem primitive (x : Spec (.of R)) (hx : Order.coheight x = 2) : Primitive x.asIdeal := by
  rw [← idealHeight_eq_coheight] at hx
  constructor
  · intro h
    rw [h, Ideal.height_bot] at hx
    norm_num at hx
  intro p hp
  by_contra! h
  have le : x.asIdeal ≤ Ideal.span {p} :=
    fun a ha => Ideal.mem_span_singleton.mpr (h a ha)
  let y : Spec (.of R) :=
    (⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩ : PrimeSpectrum R)
  have hy : y.asIdeal = Ideal.span {p} := rfl
  have ht := height_one hp.ne_zero hy
  have hxy : y ≤ x := below.mpr le
  have k := Order.coheight_anti hxy
  rw [← idealHeight_eq_coheight, hx, ht] at k
  norm_num at k

#check primitive
#print axioms primitive

variable [UniqueFactorizationMonoid R]

/-- 重複する素因子も一つずつ除き、主因子の和を得る。 -/
theorem null_pair (a b : R) (hab : IsRelPrime a b) : Null (Ideal.span {a,b}) := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    have hu : IsUnit b := hab (dvd_zero _) (dvd_refl _)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp : b ∈ ({0,b} : Set R))) hu]
    exact null_top
  | h₂ a hu =>
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp : a ∈ ({a,b} : Set R))) hu]
    exact null_top
  | h₃ a p _ hp ih =>
    have hr := hab.of_dvd_left (dvd_mul_right p a)
    have hb : ¬ p ∣ b := fun h => hp.not_isUnit (hr (dvd_refl _) h)
    apply null_add _ p
    · rw [colon_pair hp hb]
      exact ih (hab.of_dvd_left (dvd_mul_left a p))
    · rw [sup_pair]
      exact prime_pair hp hb

theorem laws (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] : NullLaws (Null (R:=R)) :=
  ⟨null_top,null_pair,null_add,null_quotient,null_colon⟩

#check laws
#print axioms laws
end H4.Tower.CodimTwo
end
