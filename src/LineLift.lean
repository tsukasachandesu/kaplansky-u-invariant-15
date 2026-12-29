import LineIndep
import LineBounds

/-!
# Lifting a direction from the orthogonal complement
-/

namespace Kap15.Line
open Subform Cardinal
variable {F K L : Type} [Field F] [Field K] [Field L]

theorem sum_B (a x : Fin 15 → L) (u : Fin 14 → Fin 15 → L) (v : Fin 14 → L) :
    B a x (fun i => ∑ j, v j * u j i) = ∑ j, v j * B a x (u j) := by
  simp only [B,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem lift_exact [Algebra K L] {b x : Fin 15 → K} {c : Fin 14 → K}
    {e : Fin 14 → Fin 15 → K} (hc : ∀ j, c j ≠ 0)
    (he : ∀ j, B b x (e j) = 0)
    (hg : ∀ j k, B b (e j) (e k) = if j = k then c j else 0)
    {v : Fin 14 → L} (hv : v (Fin.last 13) ≠ 0)
    (hq : Q (fun i => algebraMap K L (c i)) v = 0) (hr : 13 ≤ rk K (Set.range v)) :
    let d : Fin 15 → L := fun i => ∑ j, v j * algebraMap K L (e j i)
    B (fun i => algebraMap K L (b i)) (fun i => algebraMap K L (x i)) d = 0 ∧
      Q (fun i => algebraMap K L (b i)) d = 0 ∧ d ≠ 0 ∧ 13 ≤ rk K (Set.range d) := by
  let f := algebraMap K L
  let a := fun i => f (b i)
  let u := fun j i => f (e j i)
  let d := fun i => ∑ j, v j * u j i
  have hu (j k) : B a (u j) (u k) = if j = k then f (c j) else 0 := by
    unfold a u
    rw [←Bmap,hg,apply_ite f,map_zero]
  have hd (j) : B a (u j) d = v j * f (c j) := by
    simp only [d,sum_B,hu,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hh (j) : f (c j) ≠ 0 := (map_ne_zero f).mpr (hc j)
  refine ⟨?_,?_,?_,hr.trans (rk_mono K ?_)⟩
  · change B a (fun i => f (x i)) d = 0
    unfold d
    rw [sum_B]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold u f
    rw [←Bmap,he,map_zero,mul_zero]
  · change Q a d = 0
    rw [←Bself,show B a d d = ∑ j, v j * B a d (u j) from sum_B _ _ _ _]
    refine Eq.trans (b := Q (fun i => f (c i)) v) ?_ hq
    exact Finset.sum_congr rfl fun j _ => by rw [Bsym,hd];ring
  · intro h
    have hz := hd (Fin.last 13)
    change d = 0 at h
    rw [h] at hz
    exact mul_ne_zero hv (hh _) (by simpa [B] using hz.symm)
  · rintro _ ⟨j,rfl⟩
    let s := Set.range d
    have hm : v j * f (c j) ∈ pool K s := by
      rw [← hd]
      exact sum_mem fun i _ => mul_mem
        (mul_mem (pool_const K s (b i)) (pool_const K s (e j i))) (in_pool K s ⟨i,rfl⟩)
    have hm' : f (c j) ∈ pool K s := pool_const K s _
    simpa only [mul_div_cancel_right₀ _ (hh j)] using! div_mem hm hm'

theorem lift_ray [Algebra K L] {b x : Fin 15 → K} {c : Fin 14 → K}
    {e : Fin 14 → Fin 15 → K} (hc : ∀ j, c j ≠ 0)
    (he : ∀ j, B b x (e j) = 0)
    (hg : ∀ j k, B b (e j) (e k) = if j = k then c j else 0)
    {v : Fin 14 → L} (hv : v (Fin.last 13) ≠ 0)
    (hq : Q (fun i => algebraMap K L (c i)) v = 0) (hr : 13 ≤ rk K (Set.range v)) :
    ∃ d : Fin 15 → L, B (fun i => algebraMap K L (b i)) (fun i => algebraMap K L (x i)) d = 0 ∧
      Q (fun i => algebraMap K L (b i)) d = 0 ∧ d ≠ 0 ∧ 13 ≤ rk K (Set.range d) := by
  exact ⟨_,lift_exact hc he hg hv hq hr⟩

theorem joined [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    {x : Fin 15 → K} {d : Fin 15 → L} (hx : AlgebraicIndependent F (front x))
    (hd : 13 ≤ rk K (Set.range d)) :
    27 ≤ rk F (Set.range (algebraMap K L ∘ x) ∪ Set.range d) := by
  obtain ⟨f,_,hf⟩ := select (m := 13) (by simpa using hd :
    (↑(13 : ℕ) : Cardinal) ≤ rk K (Set.range d))
  have h := hx.sumElim_comp hf
  have hr : 27 ≤ rk F (Set.range (Sum.elim (d ∘ f) (algebraMap K L ∘ front x))) := by
    rw [rk_indep F h,mk_sum,mk_fin,mk_fin]
    norm_num
  refine hr.trans ((AlgebraicIndependent.matroid F L).cRk_mono ?_)
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact Or.inr ⟨f i,rfl⟩
  | inr i => exact Or.inl ⟨i.castSucc,rfl⟩

theorem scaled_rank [Algebra K L] {v : Fin 14 → L}
    (hv : v (Fin.last 13) = 1)
    (hi : AlgebraicIndependent K (fun i : Fin 12 => v i.castSucc.castSucc)) :
    13 ≤ rk K (Set.range (fun i => RatFunc.X * algebraMap L (RatFunc L) (v i))) := by
  let z : RatFunc L := RatFunc.X
  let f := algebraMap L (RatFunc L)
  let s := Set.range (fun i => z * f (v i))
  have hz : AlgebraicIndependent L (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X
  have h := hi.sumElim_comp hz
  have hr : 13 ≤ rk K (Set.range (Sum.elim (fun _ : Unit => z)
      (f ∘ fun i : Fin 12 => v i.castSucc.castSucc))) := by
    rw [rk_indep K h,mk_sum,mk_fin,mk_unit]
    norm_num
  have hm : z ∈ pool K s := in_pool K s ⟨Fin.last 13,by simp only [hv,map_one,mul_one]⟩
  refine hr.trans (rk_mono K ?_)
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact hm
  | inr i =>
    have he : z * f (v i.castSucc.castSucc) ∈ pool K s :=
      in_pool K s ⟨i.castSucc.castSucc,rfl⟩
    simpa only [mul_div_cancel_left₀ _ (show z ≠ 0 from RatFunc.X_ne_zero)] using! div_mem he hm

end Kap15.Line
