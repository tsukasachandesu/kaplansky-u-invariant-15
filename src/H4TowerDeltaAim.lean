import H4TowerDeltaCycle

/-! # 二重平面の第一軸を実際の二次関数体の点に指定する

H4PointFrame の reflect_pair と through を任意の二次空間へ移す。
ここでは十六変数の形式全体が分裂するとは限らない。
-/
noncomputable section
open Kap15 QuadraticMap Kap15.PfTenKNWittSplitting
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {F K : Type} [Field F] [Field K]


section
variable {V : Type} [AddCommGroup V] [Module K V] {q : QuadraticForm K V}
private theorem reflect_pair {x y : V} (hx : q x = 0) (hy : q y = 0)
    (h : polar q x y ≠ 0) :
    ∃ T : V ≃ₗ[K] V, (∀ z, q (T z) = q z) ∧ T x = y := by
  let u := x - y
  have hu : q u = -polar q x y := by
    rw [show u = x + -y from sub_eq_add_neg _ _,QuadraticMap.map_add q,q.map_neg,polar_neg_right,hx,hy]
    simp
  have hone : q u ≠ 0 := hu ▸ neg_ne_zero.mpr h
  let T : V →ₗ[K] V :=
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

private theorem through {x y : V} (hx : q x = 0) (hxy : polar q x y = 0)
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


theorem aim_isotropic [Invertible (2 : K)] (hq : q.Nondegenerate)
    {x y : V} (hxn : x ≠ 0) (hyn : y ≠ 0) (hx : q x = 0) (hy : q y = 0) :
    ∃ T : V ≃ₗ[K] V, (∀ z, q (T z) = q z) ∧ T x = y := by
  have pair (v : V) (hv : v ≠ 0) : ∃ w, polar q v w ≠ 0 := by
    by_contra! hw
    exact hv ((nondegenerate_polar_iff.mpr hq).1 v hw)
  by_cases h : polar q x y = 0
  · obtain ⟨z,hz,h₁,h₂⟩ := through hx h (pair _ hxn) (pair _ hyn)
    obtain ⟨A,ha,ea⟩ := reflect_pair hx hz h₁
    obtain ⟨B,hb,eb⟩ := reflect_pair hz hy h₂
    exact ⟨A.trans B,fun v => (hb _).trans (ha _),by rw [LinearEquiv.trans_apply,ea,eb]⟩
  exact reflect_pair hx hy h
end

/-- 射影三平面の第一座標点。 -/
def axis (K : Type) [Field K] : K × (Fin 4 → K) := (0,Pi.single 0 1)

theorem plane_at [CharZero K] {a : Fin 16 → K} (ha : ∀ i, a i ≠ 0) (h : Plane a)
    {v : Fin 16 → K} (hv : v ≠ 0) (he : Diag a v = 0) :
    ∃ (j : Inclusion K) (c : K), Function.Injective j ∧ c ≠ 0 ∧
      (∀ t u, Diag a (j (t,u)) = c * t^2) ∧ j (axis K) = v := by
  letI : Invertible (2:K) := invertibleOfNonzero (by norm_num)
  obtain ⟨j,c,hj,hc,ej⟩ := h
  have hj0 : j (axis K) ≠ 0 := by
    rw [map_ne_zero_iff j hj]
    intro hz
    have u := congrArg (fun x : K × (Fin 4 → K) => x.2 0) hz
    simp [axis] at u
  have hq : Diag a (j (axis K)) = 0 := by rw [axis,ej]; simp
  obtain ⟨T,ht,et⟩ := aim_isotropic (diagonal_nondegenerate a ha) hj0 hv hq he
  exact ⟨T.toLinearMap.comp j,c,T.injective.comp hj,hc,fun t u => (ht _).trans (ej t u),et⟩

#print axioms aim_isotropic
#print axioms plane_at
end H4.Stacks433.TowerDelta
end
