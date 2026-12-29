import H4TowerKernel

/-! # 座標の共通因子を除く

一つの非零値で生成される主イデアルが極大となるまで割る。
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
variable {G : Type} [AddCommGroup G] [Module R G]

theorem divide_map (p : G →ₗ[R] R) {d : R} (hd : d ≠ 0) (h : ∀ x, d ∣ p x) :
    ∃ q : G →ₗ[R] R, ∀ x, p x = d * q x := by
  choose q e using h
  refine ⟨⟨⟨q,?_⟩,?_⟩,e⟩
  · intro x y
    apply mul_left_cancel₀ hd
    rw [mul_add,← e,← e,← e,map_add]
  · intro a x
    change q (a • x) = a * q x
    apply mul_left_cancel₀ hd
    rw [mul_left_comm,← e,← e,map_smul,smul_eq_mul]

theorem primitive_part [IsNoetherianRing R] (p : G →ₗ[R] R) {z : G} (hz : p z ≠ 0) :
    ∃ q : G →ₗ[R] R, Primitive q.range ∧ q.ker ≤ p.ker := by
  let S : Set (Ideal R) :=
    {I | ∃ (q : G →ₗ[R] R) (a : R), I = Ideal.span {q z} ∧ ∀ x, p x = a * q x}
  have hs : S.Nonempty := ⟨_,p,1,rfl,fun x => (one_mul _).symm⟩
  obtain ⟨I,⟨q,a,rfl,hq⟩,maximal⟩ := (IsNoetherian.wf (R:=R) (M:=R) inferInstance).has_min S hs
  have nq : q z ≠ 0 := right_ne_zero_of_mul (show a * q z ≠ 0 by rwa [← hq])
  refine ⟨q,⟨q.range.ne_bot_iff.mpr ⟨_,⟨z,rfl⟩,nq⟩,?_⟩,?_⟩
  · intro d hd
    by_contra! h
    obtain ⟨r,hr⟩ := divide_map q hd.ne_zero (fun x => h _ ⟨x,rfl⟩)
    apply maximal (Ideal.span {r z})
      ⟨r,a*d,rfl,fun x => by rw [hq,hr,mul_assoc]⟩
    apply Ideal.span_singleton_lt_span_singleton.mpr
    exact ⟨right_ne_zero_of_mul (show d * r z ≠ 0 by rwa [← hr]),
      d,hd.not_isUnit,(hr z).trans (mul_comm _ _)⟩
  · intro x hx
    rw [LinearMap.mem_ker,hq,LinearMap.mem_ker.mp hx,mul_zero]

#print axioms primitive_part
end H4.Tower
end
