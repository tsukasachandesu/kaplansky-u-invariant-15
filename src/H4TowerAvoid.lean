import H4TowerMixed

/-! # 二つの互いに素な値と、消えない交代積を同時に選ぶ

OpenAI の RegularLinearCombination の回避部分を Lean 4.33.1 に移植。
Frame.avoid_many と同様に、生成系の像に対する条件に変更した。
元の随伴素イデアルの族を、核と有限個の主イデアルの逆像で置き換える。
Apache-2.0, OpenAI, openai/math
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FormalGeometry/Completion/RegularLinearCombination.lean
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/CoherentSheaves/Frame.lean
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
variable {G : Type} [AddCommGroup G] [Module R G]
variable [Algebra ℚ R] {V : Type} [AddCommGroup V] [Module ℚ V]
variable (g : V →ₛₗ[algebraMap ℚ R] G) (span : Submodule.span R (Set.range g) = ⊤)
include span

theorem avoid_many {ι : Type} [Finite ι] (P : ι → Submodule R G)
    (h : ∀ i, P i ≠ ⊤) : ∃ v, ∀ i, g v ∉ P i := by
  let B : ι → Submodule ℚ V := fun t => (P t).comap g
  have hB (t : ι) : B t ≠ ⊤ := by
    intro he
    apply h t
    apply top_unique
    rw [← span,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact (show x ∈ B t by rw [he]; trivial)
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top B hB
  exact ⟨v,hv⟩

variable [UniqueFactorizationMonoid R] {p : G →ₗ[R] R}

theorem directions (hp : Primitive p.range) (r : p.ker →ₗ[R] R) (hr : r.range ≠ ⊥) :
    ∃ v w, p (g v) ≠ 0 ∧ mixed p r (g v) (g w) ≠ 0 ∧
      IsRelPrime (p (g v)) (mixed p r (g v) (g w)) ∧ IsRelPrime (p (g v)) (p (g w)) := by
  classical
  have hk : p.ker ≠ ⊤ := by
    intro h
    exact hp.1 (LinearMap.range_eq_bot.mpr (LinearMap.ker_eq_top.mp h))
  obtain ⟨u,hu⟩ := avoid_many g span (fun _ : Unit => p.ker) (fun _ => hk)
  have nu : p (g u) ≠ 0 := hu ()
  obtain ⟨s,hps,good⟩ := primes_of _ nu
  let P : Option ↥s → Submodule R G
    | none => (mixed p r (g u)).ker
    | some d => Submodule.comap p (Ideal.span {d.val})
  have hP (i) : P i ≠ ⊤ := by
    intro e
    have hx (x : G) : x ∈ P i := by rw [e]; trivial
    cases i with
    | none =>
      obtain ⟨_,⟨z,rfl⟩,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
      exact mul_ne_zero nu nz ((mixed_ker r (g u) z).symm.trans (LinearMap.mem_ker.mp (hx z)))
    | some d =>
      obtain ⟨_,⟨x,rfl⟩,n⟩ := hp.2 d.val (hps d.val d.property)
      exact n (Ideal.mem_span_singleton.mp (hx x))
  obtain ⟨w,hw⟩ := avoid_many g span P hP
  have nb : mixed p r (g u) (g w) ≠ 0 := hw none
  have ac := good (p (g w)) fun d hd he =>
    hw (some ⟨d,hd⟩) (Ideal.mem_span_singleton.mpr he)
  obtain ⟨s',hps',good'⟩ := primes_of _ nb
  have h (d) (hd : d ∈ s') : ¬ d ∣ p (g u) ∨ ¬ d ∣ p (g w) :=
    or_iff_not_imp_left.mpr fun hn he => (hps' d hd).not_isUnit (ac (not_not.mp hn) he)
  obtain ⟨t,nt,ht⟩ := choose_scalar (e:=p (g w)) nu h
  refine ⟨u + t • w,w,?_⟩
  rw [map_add,map_smulₛₗ,mixed_line,map_add,map_smul,smul_eq_mul]
  refine ⟨nt,nb,(good' _ ht).symm,?_⟩
  intro d ha hc
  apply ac _ hc
  simpa using dvd_sub ha (dvd_mul_of_dvd_right hc (algebraMap ℚ R t))

#print axioms directions
end H4.Tower
end
