import LineComparison
import CriticalLoss

/-! Discharge the general-line hypothesis of the finite tower. -/

namespace Kap15.Hilbert

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
set_option synthInstance.maxHeartbeats 110000 in
theorem lineRules : LineRules := by
  intro F _ _ b _ hb E _ _ x y σ φ hxy hx hy hφ
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  intro r A ha hs
  have hh := Line.comparison (A := A) hb hxy hx hy hφ ha hs
  unfold Line.actSize Line.sourceSpace at hh
  exact hh

theorem first_loss_all {k : ℕ} (hk : k ≤ 5) (h : FirstLoss) : CriticalLoss k :=
  critical_loss lineRules hk h

end Kap15.Hilbert
#print axioms Kap15.Hilbert.lineRules
#print axioms Kap15.Hilbert.first_loss_all
