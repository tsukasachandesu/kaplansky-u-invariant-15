import TransferGrowth
import ParityStep

/-! The small-family parity assertion through one extension by a sixteen-form. -/
namespace Kap15.Hilbert
variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {a : Fin 15 → F} {b : Fin 16 → F}

theorem all_bounds (d k : ℕ) : AllBounds (d+1) d k F K := by
  intro T _ _ _ _ E _ _ _ _ X Z V W U
  exact transfer_growth (d := d)

theorem growth_three (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) [Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r)] :
    GrowthParity 3 (fun i => algebraMap F (Quad b) (a i)) :=
  parity_step (by decide) ha hb hd (all_bounds 13 4)

#print axioms growth_three
end Kap15.Hilbert
