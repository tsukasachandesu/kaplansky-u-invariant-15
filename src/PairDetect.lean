import HilbertPairSpan
import RegularSeq

/-! In high degrees a general pair acts injectively on a graded quotient. -/
namespace Kap15.Hilbert
open Filter Module Submodule
open scoped Pointwise
variable {F L M R : Type} [Field F] [CharZero F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M]
    {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L}
    {V : Submodule F L} {U : Submodule F M}

def Reduction (V T : Submodule F L) : Prop := ∃ n : ℕ, V^(n+1) = T * V^n

theorem Reduction.power_two {T : Submodule F L} (h : Reduction V T) :
    ∀ᶠ n in atTop, V^(n+2) = T^2 * V^n := by
  obtain ⟨N,hN⟩ := h
  have e (n : ℕ) (hn : N ≤ n) : V^(n+1) = T*V^n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show N+m+1=N+1+m by omega, pow_add,hN,mul_assoc,←pow_add]
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [show n+2=n+1+1 by omega,e (n+1) (by omega),e n hn,pow_two,mul_assoc]

theorem pair_misses {Z : ℕ → Submodule F M} (hr : 3 ≤ finrank F R)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (h : Reduction V g.range) (hz : ¬∀ᶠ n in atTop, V^n • U ≤ Z n) :
    ∀ᶠ v in general F R, ∀ᶠ w in general F R,
      ∃ n, ∃ z ∈ V^n • U, pairScalar B g v w • z ∉ Z (n+2) := by
  have bad : ∃ n, ¬g.range^2 • (V^n • U) ≤ Z (n+2) := by
    by_contra! he
    apply hz
    obtain ⟨N,hN⟩ := eventually_atTop.mp h.power_two
    refine eventually_atTop.mpr ⟨N+2,fun i hi => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
    rw [hN n (by omega),Graded.mul_action]
    exact he n
  obtain ⟨n,hbad⟩ := bad
  rw [Submodule.smul_le] at hbad
  push Not at hbad
  obtain ⟨a,ha,z,hz',ha'⟩ := hbad
  let f : L →ₗ[F] M := ((LinearMap.lsmul L M).flip z).restrictScalars F
  let N := (Z (n+2)).comap f
  have hu : ∃ v w, pairScalar B g v w ∉ N := by
    by_contra! he
    exact ha' (pair_span hr hs hn he ha)
  obtain ⟨v,w,he⟩ := hu
  exact (pair_open hs he).mono fun _ h => h.mono fun _ h' => ⟨n,z,hz',h'⟩

theorem pair_regular {Z : ℕ → Submodule F M} (hr : 3 ≤ finrank F R)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (h : Reduction V g.range) (hle : g.range ≤ V)
    (hv : V.FG) (hu : U.FG) (hz : Coherent V Z) (hb : ∀ n, Z n ≤ V^n • U) :
    ∀ᶠ v in general F R, ∀ᶠ w in general F R,
      EventuallyRegular (fun n => V^n • U) Z (pairScalar B g v w) := by
  let l := general F R
  let p : R × R → L := fun i => pairScalar B g i.1 i.2
  have hp (i) : p i ∈ V^2 := by
    have h2 : g.range^2 ≤ V^2 := by
      rw [pow_two,pow_two]
      exact Submodule.smul_mono hle hle
    exact h2 (pair_mem _ _ _ _)
  apply (Filter.eventually_curry_iff (l := l) (m := l) (p := fun i =>
    EventuallyRegular (fun n => V^n • U) Z (p i))).mp
  apply generic_regular (l.curry l) p hv hu hp hz hb
  intro Y _ hy
  exact Filter.eventually_curry_iff.mpr (pair_misses hr hs hn h hy)

end Kap15.Hilbert
