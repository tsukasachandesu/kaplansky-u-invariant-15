import H4Eq10Tower
import H4Eq8Both

/-! # 式 (8) の一つの γ に式 (10) を適用する
両式の共通の項を消去する。初期値の消滅および式 (9) は用いない。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open Kap15 Kap15.Hilbert Kap15.PfTenKNWittSplitting
open H4.Generic H4.Generic.Cycles H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T10 H4.Work.T10.Family H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] noethStage stageIntegral
variable {F K : Type} [Field F] [Field K]
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal H4.Work.T09 H4.CommonField
open H4.Stacks433.Eighth.ComplexModel H4.Stacks433.TowerScalar
variable {E : Type} [Field E] {f : K₀ →+* F} {e : F →+* E} {g : E →+* K}
    {τ : Symmetric.F →+* ℂ} {ρ : K →+* ℂ}

theorem flag_restriction (x : Carrier (model f)) :
    restrictAll (baseRes (e.comp f) g 8) (restrictAll (baseRes f e 8) x) =
      restrictAll (baseRes f (g.comp e) 8) x :=
  Prod.ext (baseRes_comp f e g 8 x.1)
    (Prod.ext (baseRes_comp f e g 8 x.2.1) (baseRes_comp f e g 8 x.2.2))

theorem eliminate_gamma (x z : M₂ f) (y : M₂ (e.comp f)) (U : M₂ ((g.comp e).comp f))
    (γ : (C (e.comp f)).M 5)
    (low : y.val = restrictAll (baseRes f e 8) x.val + (C (e.comp f)).v γ.val)
    (transfer : restrictAll (baseRes f (g.comp e) 8) z.val =
      (2:ℤ) • U.val + timesV _ (restrictAll (baseRes (e.comp f) g 8) γ.val)) :
    restrictAll (baseRes (e.comp f) g 8) y.val + (2:ℤ) • U.val =
      restrictAll (baseRes f (g.comp e) 8) (x.val + z.val) := by
  change y.val = restrictAll (baseRes f e 8) x.val + timesV _ γ.val at low
  rw [low,map_add,flag_restriction (e:=e) (g:=g),Eq10.restrict_v,map_add,transfer,add_assoc]
  exact congrArg (restrictAll (baseRes f (g.comp e) 8) x.val + ·) (add_comm _ _)

theorem tower_substitution (h : ρ.comp ((g.comp e).comp f) = H4.CommonField.root τ)
    (x z : M₂ f) (y : M₂ (e.comp f)) (U : M₂ ((g.comp e).comp f))
    (γ : (C (e.comp f)).M 5)
    (low : y.val = restrictAll (baseRes f e 8) x.val + (C (e.comp f)).v γ.val)
    (transfer : restrictAll (baseRes f (g.comp e) 8) z.val =
      (2:ℤ) • U.val + timesV _ (restrictAll (baseRes (e.comp f) g 8) γ.val)) :
    value (σ:=ρ.comp g) (f:=e.comp f) h y.val + 2 * value h U.val =
      value (σ:=ρ.comp (g.comp e)) (f:=f) h x.val +
        value (σ:=ρ.comp (g.comp e)) (f:=f) h z.val := by
  have step := value_transfer (e:=e) (g:=g) h transfer
  have hb := value_base (f:=f) (ρ:=ρ.comp g) e (τ:=τ) h x.val
  rw [low,map_add,hb,step]
  change _ + value (σ:=ρ.comp g) (f:=e.comp f) h (timesV _ γ.val) + _ = _
  rw [value_v]
  ring

/-- 一段の塔で得られる等式。x と z はいずれも基礎体上の次数 2 の類。 -/
def Substitution (f : K₀ →+* F) (e : F →+* E) (g : E →+* K)
    (h : ρ.comp ((g.comp e).comp f) = H4.CommonField.root τ) : Prop :=
  let p := g.comp e
  ∀ y : M₂ (e.comp f), ∃ (x z : M₂ f) (U : M₂ (p.comp f)) (γ : (C (e.comp f)).M 5),
    y.val = restrictAll (baseRes f e 8) x.val + (C (e.comp f)).v γ.val ∧
    restrictAll (baseRes f p 8) z.val = (2:ℤ) • U.val +
      timesV _ (restrictAll (baseRes (e.comp f) g 8) γ.val) ∧
    restrictAll (baseRes (e.comp f) g 8) y.val + (2:ℤ) • U.val =
      restrictAll (baseRes f p 8) (x.val + z.val) ∧
    value (σ:=ρ.comp g) (f:=e.comp f) h y.val + 2 * value h U.val =
      value (σ:=ρ.comp p) (f:=f) h x.val + value (σ:=ρ.comp p) (f:=f) h z.val

theorem Transfer.substitution (t : Transfer f e g)
    (h : ρ.comp ((g.comp e).comp f) = H4.CommonField.root τ)
    (decompose : ∀ y : M₂ (e.comp f), ∃ (x : M₂ f) (γ : (C (e.comp f)).M 5),
      y.val = restrictAll (baseRes f e 8) x.val + (C (e.comp f)).v γ.val) :
    Substitution f e g h := by
  intro y
  obtain ⟨x,γ,low⟩ := decompose y
  obtain ⟨z,U,_,_,eq⟩ := t γ
  let a : M₂ f := (identify (D5.terms @D5.allModels f)).symm z
  let b : M₂ ((g.comp e).comp f) := (identify (D5.terms @D5.allModels ((g.comp e).comp f))).symm U
  exact ⟨x,a,b,γ,low,eq,eliminate_gamma (f:=f) (e:=e) (g:=g) x a y b γ low eq,
    tower_substitution (f:=f) (e:=e) (g:=g) h x a y b γ low eq⟩

theorem eq10_from_eight (s : Fin 16 → F) (hs : Aniso s)
    [Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t)]
    (D : H4Index.Indices f s) (d : Fin 8 → D.L) (hd : ∀ i, d i ≠ 0)
    (iso : (Diag fun i => D.g (algebraMap F (Quad s) (s i))).IsometryEquiv (four d))
    (ρ : D.L →+* ℂ) (h : ρ.comp ((D.g.comp (algebraMap F (Quad s))).comp f) =
      H4.CommonField.root τ) :
    Substitution f (algebraMap F (Quad s)) D.g h :=
  (fixed_transfer s hs D d hd iso).substitution (ρ:=ρ) (τ:=τ) h
    (TowerDelta.eq8_sixteen_closed (f:=f) s hs)

/-- 旗体・埋め込みを一度だけ選ぶ。式 (8) を使うのは最後の結論のみ。 -/
theorem eq10_closed (hist : Reached F f) (s : Fin 16 → F) (hs : Aniso s) :
    letI := charZero_stage f
    letI : Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t) :=
      chart_field (m:=13) s (anisotropic_coeff_ne_zero s hs)
    ∃ D : H4Index.Indices f s, Nonempty D.LastChart ∧
      let e := algebraMap F (Quad s)
      let p := D.g.comp e
      ChartPath (Quad s) D.L D.g [14,12,10] ∧ ChartPath F D.L p [16,14,12,10] ∧
      IndexBound D.L 3 (EvenAlg (fun i => p (Kap15.coeff f i))) ∧
      H4Brauer.Restriction (coeff_ne f) p ∧ Transfer f e D.g ∧
      ∃ (τ : Symmetric.F →+* ℂ) (ρ : D.L →+* ℂ) (h : ρ.comp (p.comp f) = H4.CommonField.root τ),
        Readout f e D.g h ∧ Substitution f e D.g h := by
  have := charZero_stage f
  have : Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t) :=
    chart_field (m:=13) s (anisotropic_coeff_ne_zero s hs)
  obtain ⟨D,hl,hg,hp,bound,res,d,hd,⟨iso⟩,t⟩ := eq10_indexed hist s hs
  obtain ⟨τ,ρ,h⟩ := common_embedding hist hp
  exact ⟨D,hl,hg,hp,bound,res,t,τ,ρ,h,t.read h,
    eq10_from_eight (f:=f) (τ:=τ) s hs D d hd iso ρ h⟩

#check eq10_closed
#print axioms eq10_from_eight
#print axioms eq10_closed
end H4.Stacks433.Eq10
end
