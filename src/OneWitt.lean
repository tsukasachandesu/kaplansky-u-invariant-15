import DivisionStep13
import NoPlane

/-! A first isotropic line cannot be extended to a plane at the next quadric. -/

namespace Kap15
open PfTenKNEvenCliffordBaseChange
variable {F E L : Type} [Field F] [Field E] [Field L]
variable {a : Fin 15 → F} {p : F →+* E}

theorem residual_thirteen [NeZero (2 : F)]
    (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a)) (hs : ¬ Aniso a) :
    ∃ c : Fin 13 → F, (∀ i, c i ≠ 0) ∧ NoZeroDivisors (OddEven (n := 6) c) ∧
      SplitsOne (n := 12) a c := by
  letI : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  unfold Aniso at hs
  push Not at hs
  obtain ⟨x,hx,hx0⟩ := hs
  obtain ⟨c,hc,⟨e⟩⟩ := split_diagonal (m := 12) ha ⟨x,hx0,hx⟩
  obtain ⟨hf,hd,_⟩ := Index.cliffordEven_finrank_and_center (n := 6) c hc
  let g := (evenEquivOfIsometry e).trans (diagonalPlane (m := 12) c (hc 0))
  exact ⟨c,hc,(hi.ranks.transport g).corner.domain hd,⟨e⟩⟩

theorem ChartPath.thirteen [CharZero F] {c : Fin 13 → F} (path : ChartPath F E p [14])
    (hc : ∀ i, c i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 6) c)) :
    Aniso (fun i => p (c i)) := by
  cases path with
  | cons b hb rest =>
    cases rest with
    | nil => exact Hilbert.Thirteen.division_step hc hb hd

theorem one_witt_residual [CharZero F] (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (hs : ¬ Aniso a) (path : ChartPath F E p [14]) :
    ∃ c : Fin 13 → E, Aniso c ∧ SplitsOne (n := 12) (fun i => p (a i)) c := by
  obtain ⟨c,hc,hd,h⟩ := residual_thirteen ha hi hs
  exact ⟨_,path.thirteen hc hd,h.map p⟩

theorem one_witt [CharZero F] (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (hs : ¬ Aniso a) (path : ChartPath F E p [14]) :
    NoPlane (fun i => p (a i)) := by
  obtain ⟨c,hc,h⟩ := one_witt_residual ha hi hs path
  exact h.no_plane hc

theorem one_witt_odd [CharZero F] (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (hs : ¬ Aniso a) (path : ChartPath F E p [14]) [Algebra E L] [FiniteDimensional E L]
    (ho : Odd (Module.finrank E L)) :
    NoPlane (fun i => algebraMap E L (p (a i))) := by
  have := path.neTwo
  obtain ⟨c,hc,h⟩ := one_witt_residual ha hi hs path
  exact (h.map (algebraMap E L)).no_plane (Curve.Springer.anisotropic_of_odd_finrank c hc ho)

theorem first_line [CharZero F] {K : Type} [Field K] {r : F →+* K} {s : K →+* E}
    (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a) (step : ChartPath F K r [16])
    (loss : ¬ Aniso (fun i => r (a i))) (path : ChartPath K E s [14]) :
    NoPlane (fun i => s (r (a i))) := by
  have : CharZero K := ⟨fun i j he => Nat.cast_injective (R := F) (r.injective
    ((map_natCast r i).trans (he.trans (map_natCast r j).symm)))⟩
  exact one_witt (fun i => (map_ne_zero r).mpr (ha i))
    (step.bound (n := 7) a ha (hi.bound ha)) loss path

#print axioms first_line
#print axioms one_witt_odd
end Kap15
