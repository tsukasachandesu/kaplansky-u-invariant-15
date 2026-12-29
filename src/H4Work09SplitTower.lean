import H4Work09SplitColumns
import H4Work10CoordinatesGround

/-!
# 一般ファイバーから通常の係数を通じて塔の初期値へ

同じ通常の基底で読む四つの係数の自然性から初期値を移す。
補正された分裂基底、比較写像の単射性、補正群での積を仮定しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Kaplansky Kap15 Kap15.LowFlag
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Initial H4.LM H4.LM.Corrected H4.LM.Truncated H4.LM.IAS
open H4.Work.T05.OnFiber H4.Work.T10 H4.Work.T10.Family
namespace H4.Work.T09.Seed
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000

local notation "ι₀" => RingHom.id K₀

variable
    (terms : ∀ {F : Type} [Field F] (f : K₀ →+* F), Terms (Family.proj f))
    (split : ∀ {F : Type} [Field F], (K₀ →+* F) → Scheme.{0})
    (basis : ∀ {F : Type} [Field F] (f : K₀ →+* F), Ordinary (split f))
    (res : ∀ {F : Type} [Field F] (f : K₀ →+* F), CH (Family.model f) 8 →+ CH (split f) 8)
    {T : Scheme.{0}} (b : Ordinary T)
    (h : CH (Family.model ι₀) 8 →+ CH Gr.fiber 8)
    (s : CH Gr.fiber 8 →+ CH T 8)
    (r : CH (split ι₀) 8 →+ CH T 8)
    (hr : ∀ i, r (basis ι₀ i) = b i)
    (sq : ∀ y, s (h y) = r (res ι₀ y))
    {u : Op Gr.fiber} (zero : PrincipalDescent)
    (higher : ∀ (k : I) (hk : k.val < 6), 0 < k.val →
      H4.Work.T05.OnFiber.Top (i:=k) (stage k.val hk.le) hk u)
    {t : Terms (genericMap Gr.π)}
    (src : ∀ a : Source (Family.proj ι₀), codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll h ((corrected (terms ι₀)).gen a) ∈ (corrected t).M (codim a))
    {a : Operators t (quotientChern (H4.Work.T05.OnFiber.chern (withSixth zero u)))}
    (h₂ : (corrected t).Formula (resolution (genericMap Gr.π) model_qp) 2)
    (h₅ : (corrected t).Formula (resolution (genericMap Gr.π) model_qp) 5)
    {W : Type*} [CommRing W] (j : W ≃+ CH T 8) (c : W) (E U : ℕ → W)
    (d z : W) (R S : ℕ → W)
    (name : ∀ l, j (ordinaryWord c E l) = b l)
    (w : Whitney c E U)
    (one : restrictAll s ((corrected t).gen (baseSource model_qp)) = unit j)
    (act : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x : Carrier Gr.fiber,
      x ∈ (corrected t).M n → restrictAll s (a.op i x) =
        action (first j c d z) (high j c E R S) i (restrictAll s x))

include hr sq zero higher src h₂ h₅ name w one act

theorem initial (x : Family.M₂ @terms ι₀) :
    Valid (after (basis ι₀) (res ι₀) x.val) ∧
    ∃ m n, same (Family.coord @terms @split @basis @res ι₀ x) (generated m n) := by
  let y := Family.baseChange @terms t h src x
  have mem := from_ordinary b j c E U d z R S name w s one act
    (H4.Work.T05.OnFiber.initial_span (six_laws zero higher)) h₂ h₅ y
  have eq : after b s y.val = after (basis ι₀) (res ι₀) x.val :=
    T09.compare (basis ι₀) b (res ι₀) s h r hr sq x.val
  rw [eq] at mem
  exact seed_valid mem

def inputs (ext : ExtensionLaw (fun {_} [_] f => Family.M₂ @terms f)
    (fun {_} [_] f => Family.coord @terms @split @basis @res f)) :
    AnisoInputs where
  M₂ := fun {_} [_] f => Family.M₂ @terms f
  coord := fun {_} [_] f => Family.coord @terms @split @basis @res f
  seed x := (H4.Work.T09.Seed.initial @terms @split @basis @res b h s r hr sq zero higher src h₂ h₅
    j c E U d z R S name w one act x).2
  extend := ext

#print axioms H4.Work.T09.Seed.initial
#print axioms H4.Work.T09.Seed.inputs
end H4.Work.T09.Seed
end
