import H4CommonField
import H4Work09Direct
import H4Work10CoordinatesFlag

/-!
# 一つの模型で初期値と各段の座標を読む

複素数体上の一つの模型で交点試験を固定する。各段ではそこへの制限を
先に取る。異なる埋め込みでの値の一致は使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15 Kap15.LowFlag
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr H4.Generic.Cycles
open H4.Generic.Cycles.Product H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Initial H4.LM H4.LM.Corrected H4.LM.Truncated H4.LM.IAS
open H4.Work.T10 H4.Work.T10.Family H4.Work.T09.Seed
namespace H4.CommonField
open H4.Work.T09.Direct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
local notation "ι₀" => RingHom.id K₀
variable {F E : Type} [Field F] [Field E] {a : K₀ →+* ℂ}
  {f : K₀ →+* F} {σ : F →+* ℂ}

def toTarget (h : σ.comp f = a) (m : ℤ) : CH (model f) m →+ CH (model a) m :=
  h ▸ baseRes f σ m

theorem toTarget_comp (g : F →+* E) (ρ : E →+* ℂ) (h : ρ.comp (g.comp f) = a)
    (m : ℤ) (z : CH (model f) m) :
    toTarget h m (baseRes f g m z) = toTarget (f:=f) (σ:=ρ.comp g) h m z := by
  subst a
  exact baseRes_comp f g ρ m z

/-- 基底、双対性、次数の保存を使わず三成分を比較する。 -/
theorem natural (g : F →+* E) (ρ : E →+* ℂ) (h : ρ.comp (g.comp f) = a)
    (x : Carrier (model f)) :
    restrictAll (toTarget h 8) (restrictAll (baseRes f g 8) x) =
      restrictAll (toTarget (f:=f) (σ:=ρ.comp g) h 8) x := by
  exact Prod.ext (toTarget_comp g ρ h 8 x.1)
    (Prod.ext (toTarget_comp g ρ h 8 x.2.1) (toTarget_comp g ρ h 8 x.2.2))

variable {τ : Symmetric.F →+* ℂ}
abbrev root (τ : Symmetric.F →+* ℂ) := τ.comp Symmetric.embed
abbrev Target (τ : Symmetric.F →+* ℂ) := model (root τ)
def fromGeneric (τ : Symmetric.F →+* ℂ) (m : ℤ) : CH Gr.fiber m →+ CH (Target τ) m :=
  (baseRes Initial.toGeneric τ m).comp (chowIso Initial.diagonal m).toAddMonoidHom

theorem generic_square (τ : Symmetric.F →+* ℂ) (m : ℤ) (z : CH (model ι₀) m) :
    fromGeneric τ m (Initial.h m z) = baseRes ι₀ (root τ) m z := by
  change baseRes Initial.toGeneric τ m
    (chowIso Initial.diagonal m ((chowIso Initial.diagonal m).symm
      (baseRes ι₀ Symmetric.embed m z))) = _
  rw [AddEquiv.apply_symm_apply]
  exact baseRes_comp ι₀ Symmetric.embed τ m z

variable (terms : ∀ {L : Type} [Field L] (k : K₀ →+* L), Terms (Family.proj k))
  (b : Tests (Target τ))

def raw (h : σ.comp f = root τ) (x : Family.M₂ @terms f) : Triple :=
  after b (toTarget h 8) x.val

def coords (h : σ.comp f = root τ) (x : Family.M₂ @terms f) : Coeff :=
  decode (raw @terms b h x)

theorem raw_map (g : F →+* E) (ρ : E →+* ℂ) (h : ρ.comp (g.comp f) = root τ)
    (x : Family.M₂ @terms f) (y : Family.M₂ @terms (g.comp f))
    (hy : y.val = restrictAll (baseRes f g 8) x.val) :
    raw @terms b h y = raw @terms b (σ:=ρ.comp g) h x := by
  change probe b (restrictAll _ y.val) = _
  rw [hy,natural g ρ h]
  rfl

open H4.Work.T05.OnFiber in
theorem seed
    {t : Terms (genericMap Gr.π)}
    (src : ∀ w : Source (Family.proj ι₀), codim w = 2 ∨ codim w = 5 ∨ codim w = 8 →
      restrictAll (Initial.h 8) ((corrected (terms ι₀)).gen w) ∈ (corrected t).M (codim w))
    {u : Op Gr.fiber} {o : Operators t (quotientChern u)}
    (span : Operators.InitialSpan (quotientChern u))
    (h₂ : (corrected t).Formula (resolution (genericMap Gr.π) model_qp) 2)
    (h₅ : (corrected t).Formula (resolution (genericMap Gr.π) model_qp) 5)
    {W : Type*} [CommRing W] (j : W ≃+ CH (Target τ) 8) (c : W) (E U : ℕ → W)
    (d z : W) (R S : ℕ → W)
    (name : Names b j c E) (w : Whitney c E U)
    (one : restrictAll (fromGeneric τ 8) ((corrected t).gen (baseSource model_qp)) = unit j)
    (act : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x : Carrier Gr.fiber,
      x ∈ (corrected t).M n → restrictAll (fromGeneric τ 8) (o.op i x) =
        action (first j c d z) (high j c E R S) i (restrictAll (fromGeneric τ 8) x))
    (x : Family.M₂ @terms ι₀) :
    Valid (raw @terms b (σ:=root τ) rfl x) ∧
    ∃ m n, same (coords @terms b (σ:=root τ) rfl x) (generated m n) := by
  let y := Family.baseChange @terms t (Initial.h 8) src x
  have mem := from_tests b j c E U d z R S name w (fromGeneric τ 8) one act span h₂ h₅ y
  have eq : after b (fromGeneric τ 8) y.val = raw @terms b (σ:=root τ) rfl x := by
    change probe b (fromGeneric τ 8 (Initial.h 8 x.val.1),
      fromGeneric τ 8 (Initial.h 8 x.val.2.1),fromGeneric τ 8 (Initial.h 8 x.val.2.2)) = _
    rw [generic_square,generic_square,generic_square]
    rfl
  rw [eq] at mem
  exact seed_valid mem

#print axioms raw_map
#print axioms seed
end H4.CommonField
end
