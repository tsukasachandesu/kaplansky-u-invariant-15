import H4IncidenceDescent
import DiagonalStep

/-! Moving the first axis to a specified isotropic vector.
Adapt the reflection in tmp/kap15/seven.lean (witt_cancel_one) to
nonzero isotropic vectors, including orthogonal pairs. -/
noncomputable section
open QuadraticMap
namespace H4.Orthogonal.BigCell
variable {k : Type} [Field k] {m n : ℕ} {q : Form k n}
set_option maxHeartbeats 520000

private theorem reflect_pair {x y : Vec k n} (hx : q x = 0) (hy : q y = 0)
    (h : polar q x y ≠ 0) :
    ∃ T : Vec k n ≃ₗ[k] Vec k n, (∀ z, q (T z) = q z) ∧ T x = y := by
  let u := x - y
  have hu : q u = -polar q x y := by
    rw [show u = x + -y from sub_eq_add_neg _ _,QuadraticMap.map_add q,q.map_neg,polar_neg_right,hx,hy]
    simp
  have hone : q u ≠ 0 := hu ▸ neg_ne_zero.mpr h
  let T : Vec k n →ₗ[k] Vec k n :=
    LinearMap.id - ((q u)⁻¹ • q.polarBilin u).smulRight u
  have applyT (z) : T z = z - (polar q u z / q u) • u := by
    simp [T,div_eq_inv_mul]
  have inv (z) : T (T z) = z := by
    rw [applyT,applyT,polar_sub_right,polar_smul_right,smul_eq_mul,polar_self,two_smul]
    have c : (polar q u z - polar q u z / q u * (q u + q u)) / q u =
        -(polar q u z / q u) := by field_simp; ring
    rw [c,neg_smul,sub_neg_eq_add,sub_add_cancel]
  refine ⟨LinearEquiv.ofLinearMap T T (LinearMap.ext inv) (LinearMap.ext inv),?_,?_⟩
  · intro z
    change q (T z) = q z
    rw [applyT,sub_eq_add_neg,QuadraticMap.map_add q,q.map_neg,q.map_smul,smul_eq_mul,
      polar_neg_right,polar_smul_right,smul_eq_mul,polar_comm q z u]
    field_simp
    ring
  · change T x = y
    have e : polar q u x = q u := by
      rw [hu,polar_comm q u x,show u = x-y from rfl,polar_sub_right,polar_self,hx,
        smul_zero,zero_sub]
    rw [applyT,e,div_self hone,one_smul,show u = x-y from rfl,sub_sub_cancel]

private theorem through {x y : Vec k n} (hx : q x = 0) (hxy : polar q x y = 0)
    (px : ∃ u, polar q x u ≠ 0) (py : ∃ u, polar q y u ≠ 0) :
    ∃ z, q z = 0 ∧ polar q x z ≠ 0 ∧ polar q z y ≠ 0 := by
  have both : ∃ w, polar q x w ≠ 0 ∧ polar q y w ≠ 0 := by
    obtain ⟨u,hu⟩ := px
    obtain ⟨v,hv⟩ := py
    by_cases hyu : polar q y u = 0
    · by_cases hxv : polar q x v = 0
      · exact ⟨u+v,by rwa [polar_add_right,hxv,add_zero],by rwa [polar_add_right,hyu,zero_add]⟩
      exact ⟨v,hxv,hv⟩
    exact ⟨u,hu,hyu⟩
  obtain ⟨w,hw,hw'⟩ := both
  refine ⟨w + (-q w / polar q x w) • x,?_,?_,?_⟩
  · rw [QuadraticMap.map_add q,q.map_smul,hx,smul_zero,add_zero,polar_smul_right,smul_eq_mul,
      polar_comm q w x,div_mul_cancel₀ _ hw,add_neg_cancel]
  · rwa [polar_add_right,polar_smul_right,polar_self,hx,smul_zero,smul_zero,add_zero]
  · rwa [polar_add_left,polar_smul_left,hxy,smul_zero,add_zero,polar_comm]

theorem Frame.aim [Invertible (2 : k)] (e : Frame q m) (hq : q.Nondegenerate)
    (y : Vec k n) (hy : y ≠ 0) (hyq : q y = 0) :
    ∃ f : Frame q m, direction f = y := by
  have pair (v : Vec k n) (hv : v ≠ 0) : ∃ w, polar q v w ≠ 0 := by
    by_contra! hw
    exact hv ((nondegenerate_polar_iff.mpr hq).1 v hw)
  have step (a : Frame q m) (b : Vec k n) (hb : q b = 0)
      (h : polar q (direction a) b ≠ 0) : ∃ f : Frame q m, direction f = b := by
    obtain ⟨T,iso,moves⟩ := reflect_pair
      (show q (direction a) = 0 from by simp [direction,a.split,form,dot]) hb h
    exact ⟨⟨a.e.trans T,fun z => (iso _).trans (a.split z)⟩,moves⟩
  by_cases h : polar q (direction e) y = 0
  · have hn : direction e ≠ 0 := by
      rw [direction,map_ne_zero_iff _ e.e.injective]
      intro he
      have := congrArg (fun z : Ambient m k => z.1 0) he
      simp at this
    obtain ⟨c,hc,h₁,h₂⟩ := through
      (show q (direction e) = 0 from by simp [direction,e.split,form,dot]) h
      (pair _ hn) (pair _ hy)
    obtain ⟨a,ha⟩ := step e c hc h₁
    exact step a y hyq (by rwa [ha])
  exact step e y hyq h

#print axioms Frame.aim
end H4.Orthogonal.BigCell
end
