import H4TowerPlaneRatio
import H4TowerPlaneSolve

/-! # 任意の試験スキームで自由座標から平面パラメータを一意に復元する
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Bertini
namespace Axes
open Shift
variable {L : Line X} (A : Axes L)

def Hits (a : Param → Γ(X,⊤)) : Prop := ∀ t, A.sw a t = 0 ∧ ∀ j, A.sv a j t = 0

private theorem global_iff (b : Γ(X,⊤)) : b = 0 ↔ ∀ t : X, globalValue b t = 0 := by
  constructor
  · rintro rfl t; exact map_zero _
  intro h
  apply TopCat.Presheaf.section_ext X.sheaf
  intro t _
  rw [map_zero]
  exact h t

theorem normalized {i : Ix} (c : Values X) (hc : ∀ t, IsUnit (c t))
    (hp : A.x i = c)
    (w : Γ(X,⊤)) (x v : Ix → Γ(X,⊤))
    (hw : ∀ t, A.w t = c t * globalValue w t)
    (hx : ∀ j t, A.x j t = c t * globalValue (x j) t)
    (hv : ∀ j t, A.v j t = c t * globalValue (v j) t)
    (b : Free i → Γ(X,⊤)) :
    ∃! a : Param → Γ(X,⊤), forget i a = b ∧ A.Hits a := by
  have hi : x i = 1 := by
    apply TopCat.Presheaf.section_ext X.sheaf
    intro t _
    apply (hc t).mul_left_cancel
    rw [map_one,mul_one]
    exact (hx i t).symm.trans (congrFun hp _)
  have hq : (∑ j, x j * v j) + w^2 = 0 := by
    rw [global_iff]
    intro t
    let f : Γ(X,⊤) →+* LocalRing t := (X.presheaf.germ ⊤ t trivial).hom
    have z := A.quad t
    simp only [hx,hv,hw,globalValue] at z
    apply ((hc t).pow 2).mul_right_eq_zero.mp
    change _ * f _ = _
    rw [map_add,map_sum,map_pow,mul_add,Finset.mul_sum]
    refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_) z
    · intro j _
      rw [map_mul]
      change c t ^ 2 * (f (x j) * f (v j)) = (c t * f (x j)) * (c t * f (v j))
      ring
    · exact (mul_pow _ _ _).symm
  have equiv (a : Param → Γ(X,⊤)) :
      A.Hits a ↔ short a w x = 0 ∧ ∀ j, long a w x v j = 0 := by
    have hs (t) : A.sw a t = c t * globalValue (short a w x) t := by
      rw [sw,hw,funext (fun j => hx j t),scale_short]
      exact congrArg (c t * ·) (map_short a w x (X.presheaf.germ ⊤ t trivial).hom).symm
    have hl (t) (j) : A.sv a j t = c t * globalValue (long a w x v j) t := by
      rw [sv,hw,funext (fun j => hx j t),funext (fun j => hv j t),scale_long]
      exact congrArg (c t * ·) (map_long a w x v (X.presheaf.germ ⊤ t trivial).hom j).symm
    have cancel (t) (y : LocalRing t) : c t * y = 0 ↔ y = 0 := (hc t).mul_right_eq_zero
    simp only [Hits,global_iff,hs,hl,cancel,forall_and]
    exact and_congr_right fun _ => forall_comm
  simp_rw [equiv]
  exact solve i w x v hq hi b

theorem chart {y : X} (i : Ix) (hy : IsUnit (A.x i y)) :
    ∃ U : X.Opens, y ∈ U ∧ ∀ ⦃T : Scheme.{0}⦄ (r : T ⟶ X), (∀ t, r t ∈ U) →
      ∀ b : Free i → Γ(T,⊤), ∃! a : Param → Γ(T,⊤), forget i a = b ∧ (A.pull r).Hits a := by
  obtain ⟨U,hU,h⟩ := normalize_over (A.hx i) hy
  refine ⟨U,hU,?_⟩
  intro T r hr b
  obtain ⟨hc,sec⟩ := h r hr
  obtain ⟨w,hw⟩ := sec _ A.hw
  choose x hx using fun j => sec _ (A.hx j)
  choose v hv using fun j => sec _ (A.hv j)
  exact (A.pull r).normalized (EulerGeometry.read r (A.x i)) hc rfl w x v hw hx hv b
end Axes

#print axioms Axes.normalized
#print axioms Axes.chart
end H4.Stacks433.Plane
end
