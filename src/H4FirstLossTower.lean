import H4Endpoint
import H4FirstLoss
import H4Truncated

/-!
# 最初の等方化だけに終端の交点計算を使う

異方性と (H) を同時に帰納する。拡大前に等方的な場合の保存データは不要。
直前の体の必要条件を満たす場合に、通常の余次元 8 の入射類を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Kap15.LowFlag
open H4.LM QuadricCycle.Chart _root_.Kaplansky

/-- 初期値に依存しない、異方的な一段で必要なデータ。 -/
abbrev ExtensionLaw (M₂ : ∀ {F : Type} [Field F], (K₀ →+* F) → Type)
    (coord : ∀ {F : Type} [Field F] (f : K₀ →+* F), M₂ f → Coeff) : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (f : K₀ →+* F), Reached F f →
    LargeIndex (coeff f) → Aniso (coeff f) →
    ∀ b : Fin 16 → F, ∀ hb : Aniso b, ∀ [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)],
    ∀ (p : H4Index.Indices f b), p.LastChart → H4Brauer.Flags f b →
    ∀ [IsIntegral (projective b)],
    Nonempty (Σ' g : Geometry p hb (coord f) (coord ((algebraMap F (Quad b)).comp f)),
      BeforeLoss f → MatrixCase (coeff ((algebraMap F (Quad b)).comp f)) →
      Pencil (coeff f) b → ∀ z : Fin 15 → Quad b, z ≠ 0 →
      (∑ i, algebraMap F (Quad b) (coeff f i) * z i ^ 2) = 0 →
      Nonempty g.generic.Endpoint)

structure AnisoInputs where
  M₂ : ∀ {F : Type} [Field F], (K₀ →+* F) → Type
  coord : ∀ {F : Type} [Field F] (f : K₀ →+* F), M₂ f → Coeff
  seed : ∀ x, ∃ r t, same (coord (RingHom.id K₀) x) (generated r t)
  extend : ExtensionLaw @M₂ @coord

variable (d : AnisoInputs) (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
include res

theorem AnisoInputs.tower {F : Type} [Field F] {f : K₀ →+* F} (hist : Reached F f) :
    Aniso (coeff f) ∧ Good (d.coord f) := by
  induction hist with
  | base => exact ⟨generic_anisotropic 15,initial _ d.seed⟩
  | @extend F inst f prior b hb hn ih =>
    have := charZero_stage f
    have := CorrectedChow.properQuadric b
    have := chart_field (m := 13) b (anisotropic_coeff_ne_zero b hb)
    have := (H4Coordinates.projective_integral_open (m := 13) b
      (anisotropic_coeff_ne_zero b hb)).1
    obtain ⟨p,⟨l⟩⟩ := H4Index.indicesWithLast prior hb
    obtain ⟨⟨g,finish⟩⟩ := d.extend f prior (index_tower prior) ih.1 b hb p l (p.brauerFlags prior)
    have good := (g.step res).good res (CorrectedChow.qp_quadric b) ih.2
    refine ⟨?_,good⟩
    intro z hz
    by_contra hnz
    have pen : Pencil (coeff f) b :=
      (pencil_iff ih.1 hb).mpr (fun h => hnz (h z hz))
    obtain ⟨before,after⟩ := beforeLoss prior ih.1 hb pen
    obtain ⟨e⟩ := finish before after pen z hnz hz
    exact no_point good (g.generic.point e)

include d in
theorem AnisoInputs.noLate : NoLatePencil := by
  intro F inst cz f hist ha before b hb hn after h
  exact h.not_aniso hb (d.tower res (Reached.extend hist b hb)).1

include d in
theorem AnisoInputs.fifteen : KaplanskyUInvariant.IsUInvariant 15 :=
  of_reached fun _ _ _ h => (d.tower res h).1

#print axioms AnisoInputs.tower
#print axioms AnisoInputs.noLate
#print axioms AnisoInputs.fifteen
end Kap15.LowFlag
end
