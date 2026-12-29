import ResidualReduction
/-! Adapt the Noetherian induction of RegularSeq and PairDetect to
a system that generates only above the current denominator. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F L M R : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M]
    {V J T : Submodule F L} {U : Submodule F M} {Z : ℕ → Submodule F M}
    {D : ℕ} {f : Seq}

variable {B : R →ₗ[F] R →ₗ[F] F} {g : R →ₗ[F] L} {Y : ℕ → Submodule F M}
theorem generic_regular_above {I : Type} (l : Filter I) (p : I → L)
    (hv : V.FG) {U : Submodule F M} (hu : U.FG) (hp : ∀ i, p i ∈ V^2)
    (hy : Coherent V Y) (hb : ∀ n, Y n ≤ V^n • U)
    (detect : ∀ Z : ℕ → Submodule F M, Coherent V Z → Y ≤ Z →
      ¬(∀ᶠ n in atTop, V^n • U ≤ Z n) →
      ∀ᶠ i in l, ∃ n, ∃ z ∈ V^n • U, p i • z ∉ Z (n+2)) :
    ∀ᶠ i in l, EventuallyRegular (fun n => V^n • U) Y (p i) := by
  let X := fun n : ℕ => V^n • U
  have hx : Coherent V X := coherent_powers _ _
  apply seq_induction hv hu (fun T => Y ≤ T → ∀ᶠ i in l, EventuallyRegular X T (p i)) _ hy hb le_rfl
  intro Z hz hZ ih hYZ
  by_cases h : ∀ᶠ n in atTop, X n ≤ Z n
  · exact Eventually.of_forall fun i => h.mono fun _ hn _ hu' _ => hn hu'
  by_cases e : ∃ i, ¬ EventuallyRegular X Z (p i) ∧
      ∃ n, ∃ z ∈ X n, p i • z ∉ Z (n+2)
  · obtain ⟨i,hi,n,z,hz',hne⟩ := e
    have h1 : Z < back X Z (p i) := by
      refine ⟨fun j v h => ⟨hZ _ h,hz.pow _ 2 (Submodule.smul_mem_smul (hp i) h)⟩,?_⟩
      intro le
      exact hi (Eventually.of_forall fun j v hv' he => le j ⟨hv',he⟩)
    have h2 : Z < Z ⊔ shifted X (LinearMap.lsmul L M (p i)) 2 := by
      refine ⟨le_sup_left,fun le => hne ?_⟩
      exact (shifted_le_iff _ _).mp (sup_le_iff.mp le).2 n z hz'
    have hp' := ih _ (coherent_back hx hz (p i)) (fun _ => inf_le_left) h1 (hYZ.trans h1.le)
    have hq' := ih _ (hz.sup (hx.shifted _ _)) (show Z ⊔ shifted X (LinearMap.lsmul L M (p i)) 2 ≤ X from sup_le hZ (hx.scalar (hp i))) h2 (hYZ.trans h2.le)
    exact (hp'.and hq').mono fun j hj => regular_split hx hz (hp j) hj.1 hj.2
  · exact (detect Z hz hYZ h).mono fun i hi => Classical.byContradiction fun hreg => e ⟨i,hreg,hi⟩


variable [CharZero F]

theorem pair_misses_on {Z : ℕ → Submodule F M} (hr : 3 ≤ finrank F R)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (h : ReductionOn V g.range U Z) (hle : g.range ≤ V) (hZ : Coherent V Z)
    (hz : ¬∀ᶠ n in atTop, V^n • U ≤ Z n) :
    ∀ᶠ v in general F R, ∀ᶠ w in general F R,
      ∃ n, ∃ z ∈ V^n • U, pairScalar B g v w • z ∉ Z (n+2) := by
  have bad : ∃ n, ¬g.range^2 • (V^n • U) ≤ Z (n+2) := by
    by_contra! he
    apply hz
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.iter hle hZ 2)
    refine eventually_atTop.mpr ⟨N+2,fun i hi => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
    exact (hN n (by omega)).trans (sup_le (he n) le_rfl)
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

theorem pair_regular_on {Z : ℕ → Submodule F M} (hr : 3 ≤ finrank F R)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (h : ReductionOn V g.range U Z) (hle : g.range ≤ V)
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
  apply generic_regular_above (l.curry l) p hv hu hp hz hb
  intro Y hY h' hy
  exact Filter.eventually_curry_iff.mpr (pair_misses_on hr hs hn (h.mono h') hle hY hy)



end Kap15.Hilbert
end
