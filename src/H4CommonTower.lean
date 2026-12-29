import H4CommonIncidence

/-! # 共通の複素模型を使う塔の帰納法

毎段の拡大体から複素数体への埋め込みを任意に取る。直前の体で使う
埋め込みはその制限とする。二本の旗は共通終点 p.T から同時に埋め込む。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Kap15.LowFlag Kaplansky
open H4.Generic.Cycles.Diagonal H4.LM H4.LM.Truncated QuadricCycle.Chart
open H4.Work.T10 H4.Work.T10.Family H4.Work.T09.Direct
namespace H4.CommonField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
local notation "ι₀" => RingHom.id K₀
variable {τ : Symmetric.F →+* ℂ}
    (terms : ∀ {L : Type} [Field L] (g : K₀ →+* L), Terms (proj g))
    (b : Tests (Target τ))

/-- 直前の段の有効性は帰納法が供給する。次の段での読みは構成に使った
    Reduction.read と同じものを指定すればよい。 -/
def Preservation : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (f : K₀ →+* F), Reached F f →
    LargeIndex (coeff f) → Aniso (coeff f) →
    ∀ q : Fin 16 → F, ∀ hq : Aniso q, ∀ [Fact (∀ r : Rat14 F, r^2 ≠ rad q + 0*r)],
    ∀ (p : H4Index.Indices f q), p.LastChart → H4Brauer.Flags f q →
    ∀ [IsIntegral (projective q)] (ρ : Quad q →+* ℂ)
      (h : ρ.comp ((algebraMap F (Quad q)).comp f) = root τ),
    ∀ ω : p.T →+* ℂ, ω.comp (p.j.comp p.g) = ρ →
    (∀ x : Family.M₂ @terms f, Valid (raw @terms b (σ:=ρ.comp (algebraMap F (Quad q))) h x)) →
    ∃ d : Geometry p hq
      (coords @terms b (f:=f) (σ:=ρ.comp (algebraMap F (Quad q))) h)
      (coords @terms b (f:=(algebraMap F (Quad q)).comp f) (σ:=ρ) h),
      ∀ x, d.generic.read (d.generic.identify x).val =
        raw @terms b (f:=(algebraMap F (Quad q)).comp f) (σ:=ρ) h x

variable (start : ∀ x : Family.M₂ @terms ι₀,
    Valid (raw @terms b (σ:=root τ) rfl x) ∧
      ∃ m n, same (coords @terms b (σ:=root τ) rfl x) (generated m n))
  (pres : Preservation @terms b) (test : detects b)
include start pres test

theorem tower {F : Type} [Field F] {f : K₀ →+* F} (hist : Reached F f)
    (σ : F →+* ℂ) (h : σ.comp f = root τ) :
    Aniso (coeff f) ∧ Good (coords @terms b h) ∧ ∀ x, Valid (raw @terms b h x) := by
  induction hist with
  | base =>
    have e : σ = root τ := h
    subst σ
    exact ⟨generic_anisotropic 15,Kaplansky.initial _ (fun x => (start x).2),fun x => (start x).1⟩
  | @extend F inst f prior q hq hn ih =>
    have := charZero_stage f
    have := CorrectedChow.properQuadric q
    have := chart_field (m := 13) q (anisotropic_coeff_ne_zero q hq)
    have := (H4Coordinates.projective_integral_open (m := 13) q
      (anisotropic_coeff_ne_zero q hq)).1
    obtain ⟨ha,hg,hv⟩ := ih (σ.comp (algebraMap F (Quad q))) h
    obtain ⟨p,⟨l⟩⟩ := H4Index.indicesWithLast prior hq
    have : Countable (Quad q) := countableStage (Reached.extend prior q hq)
    have : Countable p.T := countablePath p.sRun.path (countablePath p.qRun.path (countableStage prior))
    obtain ⟨ω,hw⟩ := extend (p.j.comp p.g) σ
    obtain ⟨d,eq⟩ := pres f prior (index_tower prior) ha q hq p l (p.brauerFlags prior) σ h ω hw hv
    let res := Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds.{0}
    have good := (d.step res).good res (CorrectedChow.qp_quadric q) hg
    refine ⟨aniso @terms b h test good,good,fun x => ?_⟩
    rw [← eq,d.generic.coords]
    exact valid_encode _

theorem fifteen : KaplanskyUInvariant.IsUInvariant 15 := by
  apply of_reached
  intro F inst f hist
  have := countableBase
  have := countableStage hist
  obtain ⟨σ,h⟩ := extend f (root τ)
  exact (tower @terms b start pres test hist σ h).1

#print axioms tower
#print axioms fifteen
end H4.CommonField
end
