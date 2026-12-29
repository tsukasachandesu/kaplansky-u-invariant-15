import H4CorrectedTransfer
import H4Integrated
import H4QuadricEmbedding
import H4BlowupImmersion

/-!
# 16 変数二次曲面の塔での補正 Chow 群による保存

Reached の各段の二次曲面を実際の Proj で取る。
seed, extend, point の幾何学的入力を明示し、保存と延長の全射性を導く。
-/
noncomputable section
namespace Kap15.CorrectedChow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QuadricCycle.Chart H4.LM H4.Generic H4.Generic.Cycles _root_.Kaplansky
local infixr:80 " ≫ₛ " => CategoryStruct.comp
universe u

variable {F : Type} [Field F]

/-- 16 変数の対角二次曲面の構造射の固有性。 -/
theorem properQuadric (b : Fin 16 → F) : IsProper (projectBase b) := by
  obtain ⟨f, hf, he⟩ := quadric_embedding b
  have := properProjectiveMap F 15
  rw [← he]
  infer_instance

variable {X : Scheme.{0}} [IsIntegral X] {E L : Type u}

/-- X の関数体と旗の体への二つの還元、分裂後の計算、補正順像。
    一般ファイバー上の M⁵ は射影的生成元から定義した部分加群に固定する。 -/
structure Step (s : X ⟶ Spec (.of F)) (base : E → Coeff) (next : L → Coeff) where
  V : Scheme.{0}
  v : V ⟶ Spec (.of F)
  [ft : LocallyOfFiniteType v]
  [qc : QuasiCompact v]
  [prodInt : IsIntegral (total s v)]
  [fiberInt : IsIntegral (fiber s v)]
  qp : QuasiProjective v
  A : Type u
  B : Type u
  W : Type u
  [addA : AddCommGroup A]
  [modA : Module (ZMod 8) A]
  [addB : AddCommGroup B]
  [modB : Module (ZMod 8) B]
  [addW : AddCommGroup W]
  C : Corrected (pullback.fst s v ≫ₛ s) A
  D : Corrected (pullback.fst (eta X ≫ₛ s) v) B
  ρ : A →ₗ[ZMod 8] B
  compat : Corrected.Compatible C D (incl s v) ρ
  CM : Type u
  CL : Type u
  CK : Type u
  K : Type u
  G : Type u
  generic : Layer E L (D.M 5) CM CL base
  flag : Layer E K G CM CK base
  projection : Corrected.Projection C D ρ base generic.tail flag.coord W
  parity : FlagTest G flag.tail
  target : generic.coord = next

attribute [instance] Step.ft Step.qc Step.prodInt Step.fiberInt Step.addA Step.modA
  Step.addB Step.modB Step.addW

theorem Step.good [CharZero F] {s : X ⟶ Spec (.of F)}
    [LocallyOfFiniteType s] [QuasiCompact s] {base : E → Coeff} {next : L → Coeff}
    (d : Step s base next)
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
    (hs : QuasiProjective s) (h : Good base) : Good next := by
  rw [← d.target]
  have ambient := projectiveAmbient_of_qp _ (quasiProjective_product s d.v hs d.qp)
  exact Corrected.preserve res (blowupPreservesQP F) s d.v ambient d.C d.D d.ρ d.compat
    d.generic d.flag d.projection d.parity h

/-- 各体の M² と係数を共有し、幾何学的な比較データは各段で選ぶ。 -/
structure Inputs where
  M₂ : ∀ {F : Type} [Field F], (K₀ →+* F) → Type u
  coord : ∀ {F : Type} [Field F] (f : K₀ →+* F), M₂ f → Coeff
  seed : ∀ x, ∃ r t, same (coord (RingHom.id K₀) x) (generated r t)
  extend : ∀ {F : Type} [Field F] (f : K₀ →+* F), Reached F f → LargeIndex (coeff f) →
    ∀ b : Fin 16 → F, Aniso b → ∀ [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)],
    ∀ (p : H4Index.Indices f b), p.LastChart → H4Brauer.Flags f b →
    ∀ [IsIntegral (projective b)], Nonempty (Step (projectBase b)
      (coord f) (coord ((algebraMap F (Quad b)).comp f)))
  point : ∀ {F : Type} [Field F] (f : K₀ →+* F), Reached F f → MatrixCase (coeff f) →
    ¬ Aniso (coeff f) → ∃ x, same (coord f x) ⟨0, 0, 1⟩

variable (d : Inputs.{u}) (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
include res

theorem Inputs.good {f : K₀ →+* F} (r : Reached F f) : Good (d.coord f) := by
  induction r with
  | base => exact initial _ d.seed
  | @extend F inst f prior b hb hn ih =>
    have := charZero_stage f
    have := properQuadric b
    have := chart_field (m := 13) b (anisotropic_coeff_ne_zero b hb)
    have := (H4Coordinates.projective_integral_open (m := 13) b
      (anisotropic_coeff_ne_zero b hb)).1
    obtain ⟨p, ⟨l⟩⟩ := H4Index.indicesWithLast prior hb
    obtain ⟨data⟩ := d.extend f prior (index_tower prior) b hb p l (p.brauerFlags prior)
    exact data.good res (qp_quadric b) ih

include d in
theorem Inputs.aniso {f : K₀ →+* F} (r : Reached F f) : Aniso (coeff f) := by
  rcases index_tower r with h | h
  · exact aniso_at_division f h
  by_contra hx
  exact no_point (d.good res r) (d.point f r h hx)

include d in
theorem of_corrected : KaplanskyUInvariant.IsUInvariant 15 :=
  of_reached (fun _ _ _ r => d.aniso res r)

#print axioms properQuadric
#print axioms Step.good
#print axioms of_corrected
end Kap15.CorrectedChow
end
