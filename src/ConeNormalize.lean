import ConeDomain

/-! Clearing one common coordinate in the chart of a homogeneous cone. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial Submodule
open scoped Pointwise
variable {F A K L σ : Type} [Field F] [CommRing A] [Algebra F A]
    [Field K] [Algebra F K] [Field L] [Algebra F L]
    {x : σ → A} {t : A} {f : A →ₐ[F] K} {j : A →ₐ[F] L}

theorem clear_eval (hf : f t = 1) {z : σ → L} (hz : ∀ i, z i * j t = j (x i))
    (p : MvPolynomial σ F) : ∃ a : A, ∃ n : ℕ,
      f a = aeval (f ∘ x) p ∧ j a = aeval z p * (j t)^n := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨algebraMap F A r,0,?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨a,n,ha,hp⟩ := hp
    obtain ⟨b,m,hb,hq⟩ := hq
    refine ⟨a*t^m + b*t^n,n+m,?_,?_⟩
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,hf,ha,hb]
      simp
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,hp,hq,map_add,pow_add]
      ring
  | mul_X p i hp =>
    obtain ⟨a,n,ha,hp⟩ := hp
    refine ⟨a*x i,n+1,?_,?_⟩
    · rw [map_mul,map_mul,ha,aeval_X];rfl
    · rw [map_mul,map_mul,hp,aeval_X,← hz,pow_succ]
      ring

theorem normalized_inj (hf : f t = 1) (hj : Function.Injective j)
    {z : σ → L} (hz : ∀ i, z i * j t = j (x i))
    (hi : Function.Injective (aeval (R := F) (f ∘ x))) :
    Function.Injective (aeval (R := F) z) := by
  intro p q he
  obtain ⟨a,n,ha,h⟩ := clear_eval hf hz (p-q)
  rw [map_sub,he,sub_self,zero_mul] at h
  have h0 := hj (h.trans (map_zero j).symm)
  apply hi
  rw [h0,map_zero,map_sub] at ha
  exact sub_eq_zero.mp ha.symm

theorem linear_pair (f j : A →ₐ[F] L) (r : L) (h : ∀ i, f (x i) * r = j (x i))
    {v : A} (hv : v ∈ span F (Set.range x)) : f v * r = j v := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact h i
  | zero => simp
  | add _ _ _ _ hy hz => rw [map_add,map_add,add_mul,hy,hz]
  | smul c y _ hy => rw [Algebra.smul_def,map_mul,map_mul,f.commutes,j.commutes,mul_assoc,hy]

theorem homogeneous_pair (f j : A →ₐ[F] L) (r : L) (h : ∀ i, f (x i) * r = j (x i))
    {n : ℕ} {v : A} (hv : v ∈ Dilation.layer F x n) : f v * r ^ n = j v := by
  refine Submodule.pow_induction_on_left' _ (C := fun m b _ => f b * r^m = j b) ?_ ?_ ?_ hv
  · intro c; simp
  · intro p q m _ _ hp hq
    rw [map_add,map_add,add_mul,hp,hq]
  · intro a ha m b _ hb
    rw [map_mul,map_mul,← linear_pair f j r h ha,← hb,pow_succ]
    ring

#print axioms normalized_inj
#print axioms homogeneous_pair
end Kap15.Moving.Cone
end

