import AlgebraMultiple
import PlaneLine
import PlaneSpecialize

/-! The index of a totally isotropic two-plane cannot fall when all
finite systems of coefficients admit a specialization. A nonzero
minor is retained by including its inverse. -/

namespace Kap15
open Module
variable {F K E L : Type} [Field F] [Field K] [Field E] [Field L]
    {a : Fin 15 → F} {d : ℕ}

def PlaneDiv (d : ℕ) (a : Fin 15 → F) : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L]
    (x y : Fin 15 → L), LinearIndependent L ![x,y] →
    (∑ i, algebraMap F L (a i) * x i ^ 2) = 0 →
    (∑ i, algebraMap F L (a i) * y i ^ 2) = 0 →
    (∑ i, algebraMap F L (a i) * x i * y i) = 0 → d ∣ finrank F L

theorem PlaneDiv.four [NeZero (2 : F)] (ha : Aniso a) (hn : ¬ HasTwoPlane a) : PlaneDiv 4 a := by
  intro L _ _ _ x y li hx hy hxy
  by_contra h
  by_cases he : finrank F L % 4 = 2
  · exact hn ⟨L,inferInstance,inferInstance,inferInstance,he,x,y,li,hx,hy,hxy⟩
  have ho : Odd (finrank F L) := by rw [Nat.odd_iff]; omega
  exact li.ne_zero 0 (Curve.Springer.anisotropic_of_odd_finrank a ha ho x hx)

theorem PlaneDiv.excludes (h : PlaneDiv 4 a) : ¬ HasTwoPlane a := by
  rintro ⟨L,_,_,_,he,x,y,li,hx,hy,hxy⟩
  have := h L x y li hx hy hxy
  omega

theorem plane_independent {x y : Fin 15 → L} {i j : Fin 15}
    (h : x i*y j-x j*y i ≠ 0) : LinearIndependent L ![x,y] := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro he
    change y = 0 at he
    simp [he] at h
  · intro c he
    change c • y = x at he
    rw [← he] at h
    exact h (by simp only [Pi.smul_apply,smul_eq_mul]; ring)

set_option maxHeartbeats 900000 in
theorem PlaneDiv.specializes [Algebra F K] [Algebra F E]
    (hs : Specializes F K E) (h : PlaneDiv d (fun i => algebraMap F E (a i))) :
    PlaneDiv d (fun i => algebraMap F K (a i)) := by
  intro L _ _ _ x y li hx hy hxy
  obtain ⟨i,j,hij⟩ := Hilbert.plane_minor li
  let z := (x i*y j-x j*y i)⁻¹
  let t := insert z (Set.range x ∪ Set.range y)
  have ht : t.Finite := ((Set.finite_range x).union (Set.finite_range y)).insert z
  apply hs.finite_test t ht
  intro B M _ _ _ _ r f g hf hit hfr hgr
  choose u hu using (fun k => hit (show x k ∈ t from
    Set.mem_insert_of_mem _ (Or.inl ⟨k,rfl⟩)))
  choose v hv using (fun k => hit (show y k ∈ t from
    Set.mem_insert_of_mem _ (Or.inr ⟨k,rfl⟩)))
  obtain ⟨w,hw⟩ := hit (Set.mem_insert z _)
  have he : (u i*v j-u j*v i)*w = 1 := by
    apply hf
    rw [map_mul,map_sub,map_mul,map_mul,hu,hv,hu,hv,hw,map_one]
    exact mul_inv_cancel₀ hij
  have hx' : (∑ k, r (a k) * u k ^ 2) = 0 := by
    apply hf
    simpa only [map_sum,map_mul,map_pow,hfr,hu,map_zero] using hx
  have hy' : (∑ k, r (a k) * v k ^ 2) = 0 := by
    apply hf
    simpa only [map_sum,map_mul,map_pow,hfr,hv,map_zero] using hy
  have hxy' : (∑ k, r (a k) * u k * v k) = 0 := by
    apply hf
    simpa only [map_sum,map_mul,hfr,hu,hv,map_zero] using hxy
  apply h M (fun k => g (u k)) (fun k => g (v k))
  · apply plane_independent (i := i) (j := j)
    have hh := congrArg g he
    rw [map_mul,map_sub,map_mul,map_mul,map_one] at hh
    exact left_ne_zero_of_mul (hh ▸ one_ne_zero)
  · simpa only [map_sum,map_mul,map_pow,hgr,map_zero] using congrArg g hx'
  · simpa only [map_sum,map_mul,map_pow,hgr,map_zero] using congrArg g hy'
  · simpa only [map_sum,map_mul,hgr,map_zero] using congrArg g hxy'

end Kap15
