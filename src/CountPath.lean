import CountStep

/-!
# How many steps are necessary before a first loss?
-/
namespace Kap15
open Hilbert
variable {F K : Type} [Field F] [Field K] [CharZero F] {m k : ℕ}
    {a : Fin 15 → F} {p : F →+* K}

theorem ChartPath.five_step (path : ChartPath F K p [16]) (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) :
    GrowthParity 5 (fun i => p (a i)) := by
  cases path with
  | @cons _ _ _ _ _ b hb hs _ _ tail =>
    cases tail
    have : Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r) := hs
    exact growth_five (b := b) ha hb hd

theorem ChartPath.one_step (path : ChartPath F K p [16])
    (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (hk : k+1 ≤ 5) (h : GrowthParity (k+1) a) :
    GrowthParity k (fun i => p (a i)) := by
  cases path with
  | @cons _ _ _ _ _ b hb hs _ _ tail =>
    cases tail
    have : Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r) := hs
    exact h.chart_step (b := b) hk ha hi hb

theorem ChartPath.growth (path : ChartPath F K p (List.replicate m 16))
    (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (hk : k+m ≤ 5) (h : GrowthParity (k+m) a) :
    GrowthParity k (fun i => p (a i)) := by
  induction m generalizing F with
  | zero =>
    cases path
    exact h
  | succ m ih =>
    rw [List.replicate_succ] at path
    obtain ⟨E,iE,j,r,hj,tail,rfl⟩ :=
      ChartPath.split (ds := [16]) (es := List.replicate m 16) path
    let : Algebra F E := j.toAlgebra
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    have hi' : IndexBound E 6 (EvenAlg (fun i => j (a i))) := hj.bound (n := 7) a ha hi
    exact ih (a := fun i => j (a i)) tail (fun i => (map_ne_zero j).mpr (ha i)) hi'
      (by omega) (hj.one_step ha hi hk h)

theorem ChartPath.six (path : ChartPath F K p (List.replicate m 16))
    (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a)) (hk : k+m ≤ 6) :
    GrowthParity k (fun i => p (a i)) := by
  cases m with
  | zero =>
    cases path
    exact parity_division ha hd k
  | succ m =>
    rw [List.replicate_succ] at path
    obtain ⟨E,iE,j,r,hj,tail,rfl⟩ :=
      ChartPath.split (ds := [16]) (es := List.replicate m 16) path
    let : Algebra F E := j.toAlgebra
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    have hi : IndexBound F 6 (EvenAlg a) := LargeIndex.bound (Or.inl hd) ha
    have hi' : IndexBound E 6 (EvenAlg (fun i => j (a i))) := hj.bound (n := 7) a ha hi
    exact tail.growth (a := fun i => j (a i)) (fun i => (map_ne_zero j).mpr (ha i))
      hi' (by omega : k+m ≤ 5) ((hj.five_step ha hd).lower (by omega))

theorem ChartPath.aniso_six (path : ChartPath F K p (List.replicate m 16))
    (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a)) (hm : m ≤ 6) :
    Aniso (fun i => p (a i)) :=
  (path.six ha hd (show 0+m ≤ 6 by omega)).aniso

end Kap15
#print axioms Kap15.ChartPath.aniso_six
