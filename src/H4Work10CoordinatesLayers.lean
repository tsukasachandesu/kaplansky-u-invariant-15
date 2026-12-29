import H4Work10Coordinates

/-!
# 補正群の次数 2 の全要素を三つの通常基底で展開する

通常の基底の斉次な持ち上げを一度選ぶ。次数 2 と 5 で還元の核を使えば
最後は次数 8 の定数項だけでよい。次数 8 の核も補正群の積も使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected
open H4.LM.Truncated H4.Initial
namespace H4.Work.T10
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {P : Scheme.{0}} [IsIntegral P] {k : Type} [Field k]
    {p : P ⟶ Spec (.of k)} [LocallyOfFiniteType p] {t : Terms p}
    (b : Basis Label Z8 (CH P 8)) (e : Label → Carrier P)

omit [IsIntegral P] in
private theorem projected (g : UniformCovers P) (n d : ℕ) {a : CH P 8}
    (h : a ∈ degree P 8 n) : projectCH g 8 d a = if n = d then a else 0 := by
  by_cases hn : n = d
  · subst d; rw [if_pos rfl,projectCH_fix g h]
  rw [if_neg hn]
  obtain ⟨z,hz,rfl⟩ := h
  have zero : part d z = 0 := by
    ext x
    rw [part_apply,Finsupp.zero_apply]
    split
    · rename_i hx
      exact Classical.byContradiction fun ne =>
        hn (Nat.cast_injective (R:=ℕ∞) ((hz x ne).symm.trans hx))
    · rfl
  change cl 8 (part d z) = 0
  rw [zero,map_zero]

/-- 基底係数を同じ整数で持ち上げる。 -/
def liftAt (n : ℕ) (z : CH P 8) : Carrier P :=
  ∑ i : Label, if i.degree = n then (b.equivFun z i).val • e i else 0

variable (mem : ∀ i, e i ∈ (corrected t).M (i.degree : ℤ)) (red : ∀ i, (e i).1 = b i)

include mem in
theorem lift_mem (n : ℕ) (z : CH P 8) :
    liftAt b e n z ∈ (corrected t).M n := by
  apply Submodule.sum_mem
  intro i _
  split
  · rename_i h
    exact ((corrected t).M n).toAddSubgroup.nsmul_mem (h ▸ mem i) _
  · exact zero_mem _

include mem red in
theorem lift_red (n : ℕ) (x : (corrected t).M n) :
    (liftAt b e n x.val.1).1 = x.val.1 := by
  let g := uniform_of_dimension_formula (Low.graded_of_finiteType p)
  have gr (d : ℕ) (v : Carrier P) (hv : v ∈ (corrected t).M d) : v.1 ∈ degree P 8 d :=
    (Low.chow_eq p d).le ((reduction t).red_mem _ hv)
  have hz := projectCH_fix g (gr n x x.property)
  have hc (i : Label) : b i ∈ degree P 8 i.degree := red i ▸ gr _ _ (mem i)
  let a := b.equivFun x.val.1
  have eq : x.val.1 = ∑ i, (a i).val • b i := by
    have h := b.equivFun.symm_apply_apply x.val.1
    rw [b.equivFun_symm_apply] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Nat.cast_smul_eq_nsmul Z8 (a i).val,ZMod.natCast_zmod_val]
  have he : (liftAt b e n x.val.1).1 = projectCH g 8 n x.val.1 := by
    conv => rhs; rw [eq,map_sum]
    change (AddMonoidHom.fst _ _) (liftAt b e n x.val.1) = _
    rw [liftAt,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul,projected g _ _ (hc i)]
    split
    · rw [map_nsmul]; exact congrArg (fun z => (a i).val • z) (red i)
    · rw [map_zero,smul_zero]
  exact he.trans hz

variable {r : Resolution p}

include mem red in
theorem layer_eq (n : ℕ) (h : (corrected t).Formula r n) (x : (corrected t).M n) :
    ∃ y : (corrected t).M ((n : ℤ) + 3),
      x.val = liftAt b e n x.val.1 + timesV P y.val :=
  h.difference (reduction t) x.property (lift_mem b e mem _ _) (lift_red b e mem red n x).symm

include mem red in
theorem two_layers (h₂ : (corrected t).Formula r 2) (h₅ : (corrected t).Formula r 5)
    (x : (corrected t).M 2) :
    ∃ (y : (corrected t).M 5) (z : (corrected t).M 8),
      x.val = liftAt b e 2 x.val.1 + timesV P (liftAt b e 5 y.val.1) +
        timesV P (timesV P (liftAt b e 8 z.val.1)) := by
  obtain ⟨y,hy⟩ := layer_eq b e mem red 2 h₂ x
  obtain ⟨z,hz⟩ := layer_eq b e mem red 5 h₅ y
  refine ⟨y,z,hy.trans ?_⟩
  conv => lhs; rw [hz,map_add]
  rw [add_assoc,square,square,lift_red b e mem red 8 z]

#print axioms lift_red
#print axioms two_layers
end H4.Work.T10
end
