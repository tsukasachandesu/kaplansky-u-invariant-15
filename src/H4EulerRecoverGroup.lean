import H4EulerRecoverBundle
import H4EulerDecorated

/-! # 滑らかな射影束における補正群の生成 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Recovery
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [AlgebraicGeometry.IsNoetherian P] [QuasiCompact p]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

omit [Smooth B.f] [GeometricallyIntegral B.f] [QuasiCompact p]
    [AlgebraicGeometry.IsNoetherian P] in
private theorem tau_power (j : ℕ) (z : Carrier B.Y) :
    tau ((data p).cap B) ((H (c₁ B 8 l) ^ j) z) =
      (H (c₁ B 8 l) ^ j) (tau ((data p).cap B) z) := by
  have h := tau_lines B (models p) (List.replicate j l) z
  simpa only [Work.T06.act,List.map_replicate,List.prod_replicate] using h

include c in
/-- 補正群 M そのものの射影束公式の生成方向。次数ごとに、超平面作用の
高々 r 乗と底から引いた M の元だけを使う。 -/
theorem projective_generated {d : ℤ} (N : AddSubgroup (Carrier B.Y))
    (gen : ∀ j : ℕ, j ≤ r → ∀ x ∈ (corrected (H4.Stacks433.B.canonical p)).M (d-j),
      (H (c₁ B 8 l) ^ j) (Work.T06.lift (pullB B 8) x) ∈ N)
    {z : Carrier B.Y}
    (hz : z ∈ (corrected (H4.Stacks433.B.canonical (B.f ≫ₘ p))).M d) : z ∈ N := by
  have loc := tau_local B (models p) (models _) hz
  let op := tau ((data p).cap B)
  have injective : Function.Injective op := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y,w⟩ e
    let a := (data p).cap B
    change (x, y + Todd.t a x, w + Todd.t a y + Todd.t2 a x) = ((0,0,0) : Carrier B.Y) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,h,k⟩ := e
    rw [map_zero,add_zero] at h
    subst y
    rw [map_zero,map_zero,add_zero,add_zero] at k
    subst w
    rfl
  obtain ⟨a,ha,e⟩ := local_generated B l c (N.map op) (d:=d) (by
    intro j hj x hx
    have deg : d - r + j = d - (↑(r-j : ℕ) : ℤ) := by omega
    rw [deg] at hx
    refine ⟨_,gen (r-j) (by omega) x hx,?_⟩
    exact tau_power B l (r-j) _ ) loc
  exact injective e ▸ ha

#print axioms projective_generated

include c in
/-- 超平面束が自明となる部分で、三成分を底の一つの補正類から同時に得る。
    x の選択に元の群での核公式は必要ない。 -/
theorem affine_value {T : Scheme.{0}} (a : CH B.Y 8 →+ CH T 8)
    (ha : ∀ x, a (c₁ B 8 l x) = 0)
    {d : ℤ} {z : Carrier B.Y}
    (hz : z ∈ (corrected (H4.Stacks433.B.canonical (B.f ≫ₘ p))).M d) :
    ∃ x ∈ (corrected (H4.Stacks433.B.canonical p)).M d,
      Work.T06.lift a z = Work.T06.lift (a.comp (pullB B 8)) x := by
  let C := (corrected (H4.Stacks433.B.canonical p)).M d
  let L := Work.T06.lift (a.comp (pullB B 8))
  let N := (C.toAddSubgroup.map L).comap (Work.T06.lift a)
  have e : z ∈ N := by
    apply projective_generated B l c N _ hz
    intro j _ x hx
    cases j with
    | zero =>
      rw [Nat.cast_zero,sub_zero] at hx
      exact ⟨x,hx,rfl⟩
    | succ j =>
      rw [pow_succ']
      let y := (H (c₁ B 8 l) ^ j) (Work.T06.lift (pullB B 8) x)
      refine ⟨0,C.zero_mem,?_⟩
      change L 0 = Work.T06.lift a (H (c₁ B 8 l) y)
      have h (n : ℕ) (u : CH B.Y 8) : a ((c₁ B 8 l ^ (n+1)) u) = 0 := by
        rw [pow_succ']
        exact ha _
      rw [map_zero]
      change (0,0,0) = (a (c₁ B 8 l y.1),a (c₁ B 8 l y.2.1 + (c₁ B 8 l ^ 4) y.1),
        a (c₁ B 8 l y.2.2 + (c₁ B 8 l ^ 4) y.2.1 + (4:ℕ) • (c₁ B 8 l ^ 7) y.1))
      simp only [map_add,map_nsmul,ha,h 3,h 6,smul_zero,add_zero]
  obtain ⟨x,hx,eq⟩ := e
  exact ⟨x,hx,eq.symm⟩

#print axioms affine_value

end Recovery
end H4.Stacks433.EulerGeometry
end
