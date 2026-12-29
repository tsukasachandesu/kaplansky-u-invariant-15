import H4Work05SpanCuts
import H4SeedGrChow

/-! # §8.1 の六段の局所化と具体的な一般ファイバーの生成 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Product Low H4.LM.Corrected H4.LM.Truncated H4.LM.IAS

/-- X₆ の正余次元での消滅には Chern 公式を使わない。 -/
theorem terminal_zero (m : ℤ) (d : ℕ) (hd : 0 < d) :
    degree (level 6 le_rfl).X m d = ⊥ := by
  obtain ⟨e,_,_⟩ := terminal
  exact ((positiveZero_affine ℚ 90).restrict (e.hom ≫ embed90)).degree_eq m hd

/-- 既選の列が張る部分束の余次元。零切断や Euler 公式から独立。 -/
theorem codimension (i : I) (hi : i.val < 6) (a : Level i.val)
    (r : Choice a.s i (project a.s)) (z : Small i a.X) :
    Order.coheight (r.b z) = Order.coheight z + ((6 - i.val : ℕ) : ℕ∞) := by
  let x := a.s.π ≫ structureMap
  have := flat_small (Fin i.val) x
  have : AlgebraicGeometry.IsNoetherian (Small i a.X) := noeth (𝔸(Fin i.val; a.X) ↘ a.X)
  have he := ambient_rank a.s i hi
  have hb := VectorSpaceStep.small_rank i a.X
  have := he.integral
  have := hb.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (project a.s)
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (𝔸(Fin i.val; a.X) ↘ a.X)
  simpa only [Diagonal.codim,if_pos hi] using he.shift x hb r.b z

/-- 一般ファイバーへの自然性は G の素サイクルと部分束の六作用に限ってよい。 -/
theorem initial_span {c : Op scheme} {u : Op fiber} (h : Formulas c)
    (nat : ∀ i, 0 < i → i ≤ 6 → ∀ z : scheme,
      restrictCH (c i (prime 0 z)) = u i (restrictCH (prime 0 z))) :
    Operators.InitialSpan (quotientChern u) := by
  have natural (i : ℕ) (hi : 0 < i) (hs : i ≤ 6) :
      restrictCH.comp (c i) = (u i).comp restrictCH := ext_prime (nat i hi hs)
  have compat := quotient_compatible (E:=c) (U:=u) restrictCH
    (fun i hi hs x => DFunLike.congr_fun (natural i hi hs) x)
  exact generic_span atlas structureMap compat (fun d _ => generated h d)

/-- 六つの部分束の作用でも生成できる。商束への変換はファイバー側だけでよい。 -/
theorem subbundle_span {c : Op scheme} (h : Formulas c) (d : ℕ) :
    degree scheme 0 d ≤ words (rankSix c) d := by
  have t := tower h 6 le_rfl
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d; exact zero_degree _
    intro x hx
    refine t.kernel _ ?_ hx ?_
    · rintro i hi n rfl y hy
      have a := Frame.mul_mem _ i hi (ih n (by omega) hy)
      exact ⟨a,a⟩
    · have a := t.graded hx
      rw [terminal_zero 0 d (by omega)] at a
      exact a

/-- 基本類から始まる重み 8 以下の積についての法 8 での比較だけで足りる。 -/
def CompareWords (c : Op scheme) (u : Op fiber) : Prop :=
  ∀ n x, Word (rankSix c) n x → ∀ i, 0 < i → i ≤ 6 → n+i ≤ 8 →
    reduce 8 (restrictCH (c i x)) = reduce 8 (u i (restrictCH x))

theorem initial_span_mod8 {c : Op scheme} {u : Op fiber} (h : Formulas c)
    (cmp : CompareWords c u) : Operators.InitialSpan (quotientChern u) := by
  have send {n : ℕ} {x : CH scheme 0} (w : Word (rankSix c) n x) (hn : n ≤ 8) :
      reduce 8 (restrictCH x) ∈ (words (quotientChern u) n).map (reduce 8) := by
    induction w with
    | unit =>
      rw [restrict_unit]
      exact ⟨_,AddSubgroup.subset_closure Word.unit,rfl⟩
    | @mul d x i hi w ih =>
      by_cases h6 : i ≤ 6
      · obtain ⟨y,hy,ey⟩ := ih (by omega)
        refine ⟨_,subbundle_mem hy i,?_⟩
        simp only [rankSix,if_neg (Nat.ne_of_gt hi),if_pos h6]
        exact (congr_mod8 (u i) ey).trans (cmp d x w i hi h6 hn).symm
      · simp [rankSix,Nat.ne_of_gt hi,h6]
  have span (d : ℕ) (hd : d ≤ 8) :
      chow fiber d ≤ (words (quotientChern u) d).map (reduce 8) := by
    have inc : words (rankSix c) d ≤
        ((words (quotientChern u) d).map (reduce 8)).comap ((reduce 8).comp restrictCH) :=
      (AddSubgroup.closure_le _).mpr fun _ w => send w hd
    intro z hz
    obtain ⟨x,hx,rfl⟩ := chow_onto d hz
    exact inc (subbundle_span h d hx)
  exact ⟨span 2 (by decide),span 5 (by decide),span 8 le_rfl⟩

#print axioms initial_span_mod8
#print axioms terminal_zero
#print axioms codimension
#check @initial_span
#print axioms initial_span
end H4.Work.T05

namespace H4.LM.IAS
open Kap15 Kaplansky Kap15.LowFlag Corrected Truncated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {c : Op scheme} {u : Op Gr.fiber}
  (laws : H4.Work.T05.Formulas c) (words : H4.Work.T05.CompareWords c u)
  [Smooth (genericMap Gr.π)] {t : Terms (genericMap Gr.π)}
  {a : Operators t (quotientChern u)}
  {qp : QuasiProjective (genericMap Gr.π)} {inc : Initial.Incidence}
  (h₂ : (corrected t).Formula (resolution (genericMap Gr.π) qp) 2)
  (h₅ : (corrected t).Formula (resolution (genericMap Gr.π) qp) 5)
  {M₂ : ∀ {E : Type} [Field E], (K₀ →+* E) → Type}
  {coord : ∀ {E : Type} [Field E] (g : K₀ →+* E), M₂ g → Coeff}
  (baseChange : M₂ (RingHom.id K₀) → (corrected t).M 2)
  (b : inc.ModuleFrame) (amb : a.AmbientSpecialization qp inc)
  (compare : ∀ x (y : b.M), y.val = amb.res 2 (baseChange x) →
    same (coord (RingHom.id K₀) x) (splitCoeff (b.single y)))

/-- 実際の一般ファイバーを使い、法 8 の Chern 積の比較を初期値に渡す。 -/
def six_inputs (ext : ExtensionLaw @M₂ @coord) : AnisoInputs where
  M₂ := @M₂
  coord := @coord
  seed x := by
    obtain ⟨y,hy,m,n,h⟩ := amb.seed b (H4.Work.T05.initial_span_mod8 laws words) h₂ h₅ (baseChange x)
    exact ⟨m,n,encode_eq.mp ((encode_eq.mpr (compare x y hy)).trans (encode_eq.mpr h))⟩
  extend := ext

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2 in
include laws words h₂ h₅ compare in
theorem h4_of_six (ext : ExtensionLaw @M₂ @coord) : H4 :=
  h4_iff_no_late_pencil.mpr
    ((six_inputs laws words h₂ h₅ baseChange b amb compare ext).noLate
      Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds)

#print axioms h4_of_six
end H4.LM.IAS
end
