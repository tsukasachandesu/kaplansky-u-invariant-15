import H4SeedGeneration
import H4OrdinarySeed

/-!
# 補正 Chow 群の初期値

整数係数での斉次生成を法 8 に移す。分裂後の各単項式の重みの計算は
KaplanskyH4D/Kaplansky/Initial.lean の Split.weight2, weight5, weight8 を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky
namespace H4.LM.Corrected
open Generic.Cycles Generic.Cycles.Product Generic.Cycles.Frame Generic.Cycles.Low

variable {k : Type} [Field k] {P X : Scheme.{0}} [IsIntegral P]
  {p : P ⟶ Spec (.of k)} {A : Type*} [AddCommGroup A] [Module (ZMod 8) A]
  {C : Corrected p A} {R : Reduction C} {s : Split} {U Q : Op P}

/-- 基本類および正次数の商束作用素の持ち上げに必要な両立性。
    要求するのは次数 8 までで、補正群上の環構造は使わない。 -/
structure ChernLift (R : Reduction C) (s : Split) (Q : Op P) where
  /-- 分裂後の値。補正部分群の外の値には条件を課さない。 -/
  res : A → s.A
  res_v : ∀ (n : ℤ) (x : A), x ∈ C.M n → res (C.v x) = s.A.v * res x
  weightMap : A →+ ZMod 8
  weight_res : ∀ x ∈ C.M 2, weightMap x = s.lambda8 (res x)
  unit : ∃ x ∈ C.M 0, R.red x = prime 8 (genericPoint P) ∧ res x = 1
  act : ∀ (i n : ℕ), 0 < i → n+i ≤ 8 → ∀ x ∈ C.M n, ∀ z : CH P 0,
    R.red x = reduce 8 z → ∃ y ∈ C.M (↑(n+i) : ℤ),
      R.red y = reduce 8 (Q i z) ∧ res y = (if i = 1 then s.C₁ else s.C i) * res x

namespace ChernLift
variable (a : ChernLift R s Q)

theorem weight_v {x : A} (h : x ∈ C.M 5) :
    a.weightMap (C.v x) = s.lambda8 (s.A.v * a.res x) := by
  rw [a.weight_res _ (C.v_mem 2 h),a.res_v 5 _ h]

theorem weight_vv {x : A} (h : x ∈ C.M 8) :
    a.weightMap (C.v (C.v x)) = s.lambda8 (s.A.v ^ 2 * a.res x) := by
  rw [a.weight_v (C.v_mem 5 h),a.res_v 8 _ h,← mul_assoc,← pow_two]

def classes (n : ℕ) : Set A := {x | x ∈ C.M n ∧ s.Word n (a.res x)}

theorem lift {n : ℕ} {z : CH P 0} (hz : Word Q n z) (hn : n ≤ 8) :
    ∃ x ∈ a.classes n, R.red x = reduce 8 z := by
  induction hz with
  | unit =>
    obtain ⟨x,hx,hr,hs⟩ := a.unit
    exact ⟨x,⟨hx,hs.symm ▸ Split.Word.unit⟩,hr⟩
  | @mul n z i hi h ih =>
    obtain ⟨x,⟨hx,hw⟩,hr⟩ := ih (by omega)
    obtain ⟨y,hy,he,hs⟩ := a.act i n hi hn x hx z hr
    refine ⟨y,⟨hy,?_⟩,he⟩
    rw [hs]
    by_cases e : i = 1
    · subst i; rw [if_pos rfl]; exact .first hw
    · rw [if_neg e]; exact .higher i (by omega) hw

theorem span {n : ℕ} (hn : n ≤ 8)
    (h : chow P n ≤ (words Q n).map (reduce 8)) :
    chow P n ≤ (AddSubgroup.closure (a.classes n)).map R.red := by
  refine h.trans (AddSubgroup.map_le_iff_le_comap.mpr ((AddSubgroup.closure_le _).mpr ?_))
  intro z hz
  obtain ⟨x,hx,he⟩ := a.lift hz hn
  exact ⟨x,AddSubgroup.subset_closure hx,he⟩

/-- 余次元 8 での (K) を使わない初期生成条件。 -/
theorem seed [LocallyOfFiniteType p] {ρ : CH P 0 →+ CH X 0}
    (t : Generic.Cycles.Frame.Tower U Q ρ) (wh : Whitney U Q) (terminal : PositiveZero X)
    {r : Resolution p} (h₂ : C.Formula r 2) (h₅ : C.Formula r 5)
    (basis : s.BasisFacts) (φ : CH P 8 →+ ZMod 8)
    (read : ∀ x ∈ C.M 8, a.weightMap (C.v (C.v x)) = φ (R.red x))
    (coord : C.M 2 → Coeff)
    (hw : ∀ x : C.M 2, a.weightMap x = (weight (coord x) : ZMod 8))
    (x : C.M 2) : ∃ b c, same (coord x) (generated b c) := by
  have span := t.chow_span p wh terminal
  let g₂ : Generators R 2 a.weightMap :=
    ⟨a.classes 2,fun _ h => h.1,a.span (n:=2) (by decide) (span 2),
      fun _ h => (a.weight_res _ h.1).trans (s.weight2 h.2)⟩
  let g₅ : Generators R 5 (a.weightMap.comp C.v.toAddMonoidHom) :=
    ⟨a.classes 5,fun _ h => h.1,a.span (n:=5) (by decide) (span 5),fun _ h =>
      (a.weight_v h.1).trans (s.weight5 basis h.2)⟩
  refine Generators.seed_of_ordinary h₂ h₅ g₂ g₅ φ ?_
    (R.red '' a.classes 8) ?_ ?_ coord hw x
  · intro b hb
    rw [← R.on_gen]
    exact read _ (Submodule.subset_span ⟨b,0,by decide,by simp [hb],by simp⟩)
  · refine (a.span (n:=8) (by decide) (span 8)).trans ?_
    apply AddSubgroup.map_le_iff_le_comap.mpr
    exact (AddSubgroup.closure_le _).mpr fun y hy =>
      AddSubgroup.subset_closure ⟨y,hy,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [← read y hy.1]
    rw [a.weight_vv hy.1]
    exact s.weight8 basis hy.2

#print axioms seed
end ChernLift
end H4.LM.Corrected
end
