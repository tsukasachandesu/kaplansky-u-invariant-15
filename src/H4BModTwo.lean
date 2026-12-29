import H4BDrop
import H4BOrdinary

/-! # B1　一次項の 2 倍性を次元差 3 以下の法 2 等式だけで判定する -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}

/-- 像の次元差が 3 以下の始域に限る。次数 0 のときは右辺が消える。 -/
def ModTwo (u : Terms p) (r : Resolution p) (d : ℤ) : Prop :=
  ∀ W : Source p, codim W = d → gap W ≤ 3 →
    residue 2 (by decide) (u W).1 =
      W.degree • residue 2 (by decide) (u (r.model W.image)).1

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (M : Models p) (r : Resolution p) (d : ℤ)

theorem diff_degrees (W : Source p) (hw : codim W = d) :
    let u := (chernData M).terms
    (u W).1 - W.degree • (u (r.model W.image)).1 ∈ chow P (d+3) ∧
    (u W).2 - W.degree • (u (r.model W.image)).2 ∈ chow P (d+6) := by
  have h := term_degrees M W
  rw [hw] at h
  by_cases hz : W.degree = 0
  · dsimp only
    rw [hz,zero_zsmul,zero_zsmul,sub_zero,sub_zero]
    exact h
  have a := term_degrees M (r.model W.image)
  rw [codim_model,pointCodim_image W hz,hw] at a
  exact ⟨(chow P _).sub_mem h.1 ((chow P _).zsmul_mem a.1 _),
    (chow P _).sub_mem h.2 ((chow P _).zsmul_mem a.2 _)⟩

theorem first_iff_mod_two :
    FirstTest (chernData M).terms r d ↔ ModTwo (chernData M).terms r d := by
  constructor
  · intro h W hw _
    apply sub_eq_zero.mp
    rw [← map_zsmul,← map_sub]
    exact (residue_two p (d+3) _ (diff_degrees M r d W hw).1).mpr (h W hw)
  · intro h W hw
    apply (residue_two p (d+3) _ (diff_degrees M r d W hw).1).mp
    rw [map_sub,map_zsmul]
    by_cases hg : gap W ≤ 3
    · exact sub_eq_zero.mpr (h W hw hg)
    rw [first_zero M W (by omega),degree_zero W (by omega),map_zero,zero_zsmul,sub_zero]

/-- 法 8 の補正項を構成せず、法 2 の仮想接束の作用だけで判定できる。 -/
theorem first_iff_ordinary :
    FirstTest (chernData M).terms r d ↔
      ∀ W : Source p, codim W = d → gap W ≤ 3 →
        (ordinary M 2 W).1 = W.degree • (ordinary M 2 (r.model W.image)).1 := by
  have e (W : Source p) :
      residue 2 (by decide) ((chernData M).terms W).1 = (ordinary M 2 W).1 :=
    congrArg Prod.fst (residue_terms M 2 (by decide) W)
  simp only [first_iff_mod_two,ModTwo,e]

/-- 法 2 の順像に一つの加法的作用を施す表示があれば、像の解消には依存しない。 -/
theorem first_of_operation (L : AddMonoid.End (CH P 2))
    (op : ∀ W : Source p, codim W = d → gap W ≤ 3 →
      residue 2 (by decide) ((chernData M).terms W).1 = L (W.degree • prime 2 W.image)) :
    FirstTest (chernData M).terms r d := by
  apply (first_iff_mod_two M r d).mpr
  intro W hw hg
  rw [op W hw hg,map_zsmul]
  by_cases hz : W.degree = 0
  · rw [hz,zero_zsmul,zero_zsmul]
  have hc := (codim_model r W.image).trans ((pointCodim_image W hz).trans hw)
  have low : gap (r.model W.image) ≤ 3 := by
    rw [gap,Source.dim,r.dim]
    omega
  rw [op _ hc low,(r.model W.image).degree_eq_of_birational (r.dim _) (r.birational _),
    one_zsmul,r.image]

#print axioms first_iff_mod_two
#print axioms first_of_operation
end H4.Stacks433.B
end
