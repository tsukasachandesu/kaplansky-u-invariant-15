import H4EulerIntegral

/-! # 一次 Euler 式の順像を整数 Chow 群で求める -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]

theorem etale_pull_first {W Z : Source p} (g : Z.Y ⟶ W.Y)
    [Etale g] [GeometricallyIntegral g] [IsProper g] (e : g ≫ₘ W.f = Z.f)
    (m : ℤ) (x : CH W.Y m) :
    letI := source_noetherian p W
    letI := source_noetherian p Z
    Todd.t (tangentAt Z m) (flatPull g m x) = flatPull g m (Todd.t (tangentAt W m) x) := by
  have := source_noetherian p W
  have := source_noetherian p Z
  let M := Cotangent.models p
  have h : g ≫ₘ (W.f ≫ₘ p) = Z.f ≫ₘ p := by rw [← Category.assoc,e]
  have base : g ≫ₘ (W.f ≫ₘ p) = (Z.f ≫ₘ p) ≫ₘ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    change _ = _ ≫ₘ Spec.map (𝟙 (CommRingCat.of k))
    rw [Spec.map_id,Category.comp_id,h]
  obtain ⟨c⟩ := compare_models (j:=g) (M W).1 (M Z).1 base (by simp) (A7.etale_cover g h)
  have source (i : ℕ) (z : CH W.Y m) : flatPull g m (segAt m (M W).1 i z) =
      segAt m (M Z).1 i (flatPull g m z) := by
    unfold segAt seriesAt
    rw [A7.etale_height g h]
    exact comparison_pull m c h _ _
  rw [tangent_relative m M,tangent_relative m M,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,
    map_sub,pull_tangent m (M W).2 (M Z).2 g h e.symm,(Todd.commute _ _ _ source x).1]

variable (W : Source p) (V : Source (W.f ≫ₘ p)) (l : Line V.Y)
    {r : ℕ} (chart : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)

/-- 相対次元 1 の整数項は 6a₁² − 8a₂。次元 0 のときは底の作用に戻る。 -/
theorem first_push_all (m : ℤ) (x : CH W.Y m) :
    letI := source_noetherian p W
    letI := chart.smooth
    letI := chart.integral
    let a := A3.act (W.f ≫ₘ p) m (A4.segreSeries V l r)
    properPush V.f (Work.T03.descend _ V) m
      (Todd.t (tangentAt (composite W V) m) (pullB V m x)) =
        if r = 0 then Todd.t (tangentAt W m) x
        else if r = 1 then (6 : ℤ) • a 1 (a 1 x) - (8 : ℤ) • a 2 x
        else if r = 3 then (-4 : ℤ) • x else 0 := by
  have := source_noetherian p W
  have := source_noetherian _ V
  have := chart.smooth
  have := chart.integral
  dsimp only
  by_cases hz : r = 0
  · subst r
    have := chart.point
    rw [if_pos rfl]
    have t := etale_pull_first (W:=W) (Z:=composite W V) V.f rfl m x
    exact (congrArg (properPush V.f (Work.T03.descend _ V) m) t).trans
      ((chart.projection V.qp m 0 le_rfl (Todd.t (tangentAt W m) x)).trans (if_pos rfl))
  rw [if_neg hz]
  have hr : 0 < r := Nat.pos_of_ne_zero hz
  let a := seriesAt m V l r
  let u := pullB V m
  let f := properPush V.f (Work.T03.descend _ V) m
  let F (j : ℕ) (y : CH W.Y m) := (c₁ V m l ^ j) (u y)
  have low (i : ℕ) (hi : i < r) (y : CH W.Y m) : f (F i y) = 0 :=
    (chart.projection V.qp m i hi.le y).trans (if_neg hi.ne)
  have top (y : CH W.Y m) : f (F r y) = y :=
    (chart.projection V.qp m r le_rfl y).trans (if_pos rfl)
  have drop (y : CH W.Y m) : f (u y) = 0 := low 0 hr y
  have up (j : ℕ) (y : CH W.Y m) : f (F (r+j) y) = a j y := rfl
  rw [euler_all m W V l chart,segre_action m V l chart]
  change f (u _ + (-u _ - (r+1) • F 3 x + 3 • F 2 (a 1 x) +
    3 • F 1 (a 1 (a 1 x)) - 6 • F 1 (a 2 x))) = _
  rw [map_add,drop,zero_add,map_sub,map_add,map_add,map_sub,map_neg,drop,neg_zero,
    map_nsmul,map_nsmul,map_nsmul,map_nsmul]
  by_cases h₁ : r = 1
  · subst r
    rw [if_pos rfl,up 2,up 1,top,top]
    abel
  rw [if_neg h₁,low 1 (by omega),low 1 (by omega)]
  by_cases h₂ : r = 2
  · subst r
    rw [if_neg (by decide : (2 : ℕ) ≠ 3),up 1,top]
    abel
  rw [low 2 (by omega)]
  by_cases h₃ : r = 3
  · subst r
    rw [if_pos rfl,top]
    abel
  rw [if_neg h₃,low 3 (by omega)]
  simp

#print axioms etale_pull_first
#check first_push_all
#print axioms first_push_all

/-- 8 の任意の約数を法として一次項の順像を計算する。 -/
theorem first_push_mod (hr : 0 < r) (m : ℤ) (hm : m ∣ 8) (x : CH W.Y m) :
    letI := source_noetherian p W
    letI := chart.smooth
    letI := chart.integral
    let a := A3.act (W.f ≫ₘ p) m (A4.segreSeries V l r) 1
    properPush V.f (Work.T03.descend _ V) m
      (Todd.t (tangentAt (composite W V) m) (pullB V m x)) =
        if r = 1 then (-2 : ℤ) • a (a x) else if r = 3 then (-4 : ℤ) • x else 0 := by
  have := source_noetherian p W
  have := chart.smooth
  have := chart.integral
  have hz (y : CH W.Y m) : (8 : ℤ) • y = 0 := by
    obtain ⟨n,hn⟩ := hm
    rw [hn,mul_comm,mul_smul,multiple_zero,smul_zero]
  dsimp only
  rw [first_push_all W V l chart m x,if_neg hr.ne']
  split
  · have eq (y : CH W.Y m) : (6 : ℤ) • y = (-2 : ℤ) • y := by
      calc
        _ = (-2 : ℤ) • y + (8 : ℤ) • y := by abel
        _ = _ := by rw [hz,add_zero]
    rw [hz,sub_zero,eq]
  rfl

#print axioms first_push_mod

end H4.Stacks433.EulerGeometry
end
