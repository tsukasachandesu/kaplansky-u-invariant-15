import H4Eq10Action

/-! # 十一回の補正切断と法束補正を同じ三成分で比較する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Truncated H4.LM.Corrected H4.Work TowerDelta

private theorem twist_commute (a : AddMonoid.End (CH X 8)) :
    Commute (theta a) (T06.lift a : AddMonoid.End (Carrier X)) := by
  have pow (n : ℕ) (x : CH X 8) : (a^n) (a x) = a ((a^n) x) :=
    DFunLike.congr_fun ((Commute.refl a).pow_left n).eq x
  apply AddMonoidHom.ext
  intro z
  change theta a (T06.lift a z) = T06.lift a (theta a z)
  change (a z.1,a z.2.1 + (a^3) (a z.1),a z.2.2 + (a^3) (a z.2.1) +
      4 • (a^6) (a z.1)) =
    (a z.1,a (z.2.1 + (a^3) z.1),a (z.2.2 + (a^3) z.2.1 + 4 • (a^6) z.1))
  simp only [map_add,map_nsmul,pow]

theorem twist_power (a : AddMonoid.End (CH X 8)) (n : ℕ) (z : Carrier X) :
    (T06.H a ^ n) z = (theta a ^ n) (T06.lift (a^n) z) := by
  let b : AddMonoid.End (Carrier X) := T06.lift a
  have e : T06.H a = theta a * b := rfl
  have comm : Commute (theta a) b := twist_commute a
  have p (m : ℕ) : (b ^ m) z =
      T06.lift (a^m) z := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ']
      exact congrArg (T06.lift a) ih
  rw [e,comm.mul_pow]
  exact congrArg (theta a ^ n) (p n)

variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]
    (W : Source p) (L : Line W.Y)

/-- 平面を選ぶ前に基礎体上で固定する代表元。 -/
def cut : Carrier P :=
  T06.send (data p) W ((T06.H (c₁ W 8 L) ^ 11) (fundamental (data p) W))

theorem cut_mem [QuasiCompact p] [CompactSpace P] :
    cut W L ∈ (group p).M (codim W + 11) := by
  have a := A5.smooth_closed W (List.replicate 11 L)
  rw [T06.act,List.map_replicate,List.prod_replicate,List.length_replicate] at a
  exact a

theorem cut_formula (Z : CH W.Y 8)
    (double : (c₁ W 8 L ^ 11) (prime 8 (genericPoint W.Y)) = (2:ℤ) • Z)
    (nil : (c₁ W 8 L ^ 4) Z = 0) :
    cut W L = (2:ℤ) • pushPhi W Z + (22:ℤ) • S P (pushPhi W ((c₁ W 8 L ^ 3) Z)) := by
  have nil' : (c₁ W 8 L ^ 6) (Φ W Z).1 = 0 := by
    change (c₁ W 8 L ^ (2+4)) Z = _
    rw [pow_add]
    change (c₁ W 8 L ^ 2) ((c₁ W 8 L ^ 4) Z) = _
    rw [nil,map_zero]
  rw [cut,← phi_top,twist_power,phi_power,double,map_zsmul,map_zsmul,
    theta_pow _ _ nil',phi_power]
  change T06.send _ _ ((2:ℤ) • (Φ W Z + 11 • S W.Y (Φ W ((c₁ W 8 L ^ 3) Z)))) = _
  rw [map_zsmul,map_add,map_nsmul]
  unfold T06.send pushPhi
  rw [lift_shift,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  unfold T06.send
  abel

#print axioms cut_mem
#print axioms cut_formula
end H4.Stacks433.Eq10
end
