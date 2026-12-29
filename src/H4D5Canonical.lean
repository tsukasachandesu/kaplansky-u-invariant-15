import H4D5Common
import H4A4Models

/-! # D5 の初期段と保存に必要な射影化を A4 で構成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kaplansky Kap15 Kap15.LowFlag
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Product Kap15.H4Coordinates
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.LM.BaseChange
open H4.Work.T06 H4.Work.T10 H4.Work.T10.Family H4.Stacks433.A3
namespace H4.Stacks433.D5
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 650000

attribute [local instance] H4.Work.T10.Family.noethStage H4.Work.T10.Family.stageIntegral

def allModels : ModelFamily := fun {_} [_] f =>
  have : Smooth (proj f) := inferInstanceAs (Smooth (pullback.fst (toBase f) Gr.groundMap))
  Cotangent.models (proj f)

section
local notation "ι₀" => RingHom.id K₀
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth (IAS.genericMap Gr.π)

def genericModels : Models (IAS.genericMap Gr.π) := Cotangent.models _

theorem initial :
    ∀ a : Source (proj ι₀), Corrected.codim a = 2 ∨ Corrected.codim a = 5 ∨ Corrected.codim a = 8 →
    restrictAll (Family.Initial.h 8) ((corrected (terms @allModels ι₀)).gen a) ∈
      (corrected (chernData genericModels).terms).M (Corrected.codim a) :=
  initial_src @allModels genericModels

end

open H4.Initial H4.Work.T09.Direct H4.CommonField
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F} {g : F →+* E}
    {τ : Symmetric.F →+* ℂ} {ρ : E →+* ℂ}
    {Y : Scheme.{0}} [IsIntegral Y] {q : Y ⟶ Spec (.of E)}
    [AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType q] [QuasiCompact q]
    (b : Tests (Target τ))

/-- 合成された体上の模型との同型から到着先の滑らかさが従う。 -/
def pathModels {ds : List ℕ} {r : Two (model f) →+ Two Y}
    (path : Along g ds (proj f) q r) : Models q := by
  let e := (along_transport (f:=f) (σ:=g) path).choose
  have he : e.hom ≫ₛ proj (g.comp f) = q := (along_transport (f:=f) (σ:=g) path).choose_spec.1
  have : Smooth q := by rw [← he]; infer_instance
  exact Cotangent.models q

theorem along [CharZero E] {ds : List ℕ} {r : Two (model f) →+ Two Y}
    (path : Along g ds (proj f) q r)
    (h : ρ.comp (g.comp f) = H4.CommonField.root τ)
    (valid : ∀ x : Family.M₂ (@terms @allModels) f, Valid (raw (@terms @allModels) b (f:=f) (σ:=ρ.comp g) h x))
    {s : Resolution q} (ker : (corrected (chernData (pathModels path)).terms).Formula s 2)
    (par : let e := (along_transport (f:=f) (σ:=g) path).choose
           ∀ a : Source q, Corrected.codim a = 5 →
      (H4.Work.T09.Direct.read b 8 (via (f:=f) (g:=g) (ρ:=ρ) e h ((corrected (chernData (pathModels path)).terms).gen a).2.1)).val % 2 =
      (H4.Work.T09.Direct.read b 2 (via (f:=f) (g:=g) (ρ:=ρ) e h ((corrected (chernData (pathModels path)).terms).gen a).1)).val % 2) :
    ∃ d : Kap15.LowFlag.Reduction (corrected (chernData (pathModels path)).terms)
      (coords (@terms @allModels) b (f:=f) (σ:=ρ.comp g) h)
      (twoMap (reduction (terms @allModels f)) ∘ identify (terms @allModels f))
      (coords (@terms @allModels) b (f:=g.comp f) (σ:=ρ) h) r,
      ∀ x, d.read (d.identify x).val = raw (@terms @allModels) b (f:=g.comp f) (σ:=ρ) h x :=
  along_model (f:=f) (g:=g) (ρ:=ρ) @allModels b (pathModels path) path h valid ker par

#print axioms allModels
#print axioms initial
#print axioms along
end H4.Stacks433.D5
end
