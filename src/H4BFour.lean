import H4BWitness

/-! # B1　一次と二次の差を両方とも法 4 で比較する

一次項を −2 倍で表示する補助類は、法 2 で指定すれば十分。
法 8 での等式は、同じ補助類に偶数倍を加えて復元する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
    (u : Terms p) (r : Resolution p) (d : ℤ)

include r in
/-- ここでは余次元 d+3 の ModTwo は不要。 -/
theorem four_mem_short (z : CH P 8 × CH P 8) (hz : z.1 ∈ chow P (d+3)) :
    modFour ((4 : ℤ) • z) ∈ shortPairs u d := by
  have four (x : CH P 8) (hx : x ∈ chow P (d+3)) :
      ((4 : ℤ) • x, (0 : CH P 4)) ∈ shortPairs u d := by
    let S := shortPairs u d
    unfold chow at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      have h : ((-2 : ℤ) • prime 8 a,(-2 : ℤ) • residue 4 (by decide) (u (r.model a)).1) ∈ S := by
        have hg : gap (r.model a) ≤ 3 := by rw [gap,Source.dim,r.dim]; omega
        refine AddSubgroup.subset_closure ⟨r.model a,(codim_model r a).trans ha,hg,?_⟩
        rw [(r.model a).degree_eq_of_birational (r.dim _) (r.birational _),one_zsmul,r.image]
      have e := S.zsmul_mem h (-2 : ℤ)
      rw [Prod.smul_mk,smul_smul,smul_smul,show (-2 : ℤ) * -2 = 4 by decide,
        multiple_zero] at e
      exact e
    | zero => rw [smul_zero]; exact S.zero_mem
    | add a b _ _ ha hb =>
      rw [show (4 : ℤ) • (a+b) = (4 : ℤ) • a + (4 : ℤ) • b by abel]
      simpa only [Prod.mk_add_mk,add_zero] using S.add_mem ha hb
    | neg a _ ha =>
      rw [show (4 : ℤ) • (-a) = -((4 : ℤ) • a) by abel]
      simpa only [Prod.neg_mk,neg_zero] using S.neg_mem ha
  obtain ⟨x,y⟩ := z
  rw [Prod.smul_mk,modFour_apply,residue_zero]
  exact four x hz

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P]

omit [CharZero k] in
include p in
theorem witness_iff_four (L : AddMonoid.End (CH P 2))
    (z : CH P 8 × CH P 8) (hz : z.1 ∈ chow P (d+3)) :
    Witness d L z ↔ ∃ x ∈ (chow P (d+3)).map (residue 2 (by decide)),
      residue 4 (by decide) z.1 = double x ∧ residue 4 (by decide) z.2 = double (L x) := by
  constructor
  · rintro ⟨y,hy,h₁,h₂⟩
    exact ⟨_,⟨y,hy,rfl⟩,by rw [h₁,map_zsmul,double_residue],h₂⟩
  rintro ⟨_,⟨y,hy,rfl⟩,h₁,h₂⟩
  have he : residue 4 (by decide) (z.1 - (-2 : ℤ) • y) = 0 := by
    rw [map_sub,map_zsmul,h₁,double_residue,sub_self]
  obtain ⟨a,ha,ea⟩ := (residue_exact p 4 (by decide) (d+3) _
    ((chow P _).sub_mem hz ((chow P _).zsmul_mem hy (-2 : ℤ)))).mp he
  refine ⟨y + (-2 : ℤ) • a,(chow P _).add_mem hy ((chow P _).zsmul_mem ha _),?_,?_⟩
  · rw [show (-2 : ℤ) • (y + (-2 : ℤ) • a) = (-2 : ℤ) • y + (4 : ℤ) • a by abel,
      ← ea,add_comm,sub_add_cancel]
  · rw [map_add,neg_zsmul,map_neg,residue_zero,neg_zero,add_zero,h₂]

/-- 核判定を法 4 の二つの等式と、法 2 の一つの補助類で表す。 -/
theorem short_iff_four (f : ModTwo (canonical p) r (d+3)) :
    let u := canonical p
    ShortTest u r d ↔ ∀ W : Source p, codim W = d → gap W ≤ 6 →
      let z := u W - W.degree • u (r.model W.image)
      ∃ x ∈ (chow P (d+3)).map (residue 2 (by decide)),
        residue 4 (by decide) z.1 = double x ∧
        residue 4 (by decide) z.2 = double (operation (d+3) r f x) := by
  dsimp only [ShortTest]
  refine forall_congr' fun W => forall_congr' fun hw => forall_congr' fun _ => ?_
  exact (witness_iff r d f _).symm.trans
    (witness_iff_four (p:=p) d _ _ (diff_degrees (Cotangent.models p) r d W hw).1)

#check short_iff_four
#print axioms four_mem_short
#print axioms short_iff_four
end H4.Stacks433.B
end
