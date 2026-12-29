import H4Eq10Graph

/-! # 三角変換の零ベクトルと反対軸。剰余体への制限は不要 -/
noncomputable section
open Kap15 H4.Stacks433.TowerDelta
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
variable {k R S : Type} [Field k] [CommRing R] [CommRing S]

theorem fixed_axes (d : Fin 8 → R) (a : Axis → R) (t : Param → R)
    (hx : ∀ j, a (ax j) = 0) (hz : ∀ l, a (az l) = 0) : move d a t = a := by
  have hw (l) : wAt a t l = 0 := by simp [wAt,Graph.z,hx,hz]
  funext j
  rcases j with j|j|l
  · rfl
  · change vAt d a t j = a (ay j)
    simp [vAt,corr,Graph.z,Graph.y,hw,hx]
  · exact (hw l).trans (hz l).symm

theorem avoid_axes (d : Fin 8 → R) (a : Axis → R) (t : Param → R)
    (h : ∀ j, move d a t (ax j) = 0) (w : ∀ j, move d a t (az j) = 0) :
    move d a t = a := by
  have hx : ∀ j, a (ax j) = 0 := h
  apply fixed_axes d a t hx
  intro l
  have e : wAt a t l = 0 := w l
  simpa [wAt,Graph.z,hx] using e

theorem pole_iff (d : Fin 8 → R) (a : Axis → R) (t : Param → R) :
    (∀ i, i ≠ ay 0 → move d a t i = 0) ↔ ∀ i, i ≠ ay 0 → a i = 0 := by
  constructor
  · intro h
    rw [avoid_axes d a t (fun j => h (ax j) (by simp [ax,ay])) (fun l => h (az l)
      (by simp [az,ay]))] at h
    exact h
  · intro h
    rw [fixed_axes d a t (fun j => h (ax j) (by simp [ax,ay])) (fun l => h (az l)
      (by simp [az,ay]))]
    exact h

theorem move_spans [IsLocalRing R] (d : Fin 8 → R) (a : Axis → R) (t : Param → R)
    (h : ∃ i, IsUnit (a i)) : ∃ i, IsUnit (move d a t i) := by
  by_contra! bad
  let u := IsLocalRing.residue R
  have e (i) : move (u ∘ d) (u ∘ a) (u ∘ t) i = 0 := by
    rw [← move_map]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (bad i))
  have eq := avoid_axes (u ∘ d) (u ∘ a) (u ∘ t) (fun j => e (ax j)) (fun j => e (az j))
  obtain ⟨j,hj⟩ := h
  exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hj) ((congrFun eq j).symm.trans (e j))

#print axioms move_spans
#print axioms pole_iff
end H4.Stacks433.Eq10
end
