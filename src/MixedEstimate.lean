import CutReduce
import SpanPowerBound
import FiniteGrowth

/-!
# Bounding mixed powers after clearing a single relation

A reduction over K permits each multiplication by W, after a fixed
shift, to be replaced by one generator and at most m factors from
the filtration of K. The same denominator serves in every step.
-/

namespace Kap15.Hilbert
open Filter Module Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F K T : Type} [Field F] [Field K] [Field T]
    [Algebra F K] [Algebra K T] [Algebra F T] [IsScalarTower F K T]
    {X : Submodule F K} {V W U : Submodule F T} {j k N : ℕ}

theorem extend_product (V W : Submodule F T) :
    extend K (V*W) = extend K V * extend K W := by
  unfold extend
  rw [Submodule.mul_def,span_span_of_tower,span_mul_span]

theorem reduce_over_base (h1 : 1 ≤ X) (hg : Generates X)
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = V) (hw : W.FG)
    {u : Fin j → T} (he : (extend K W)^(N+1) = span K (Set.range u) * (extend K W)^N) :
    ∃ (m : ℕ) (d : T), d ≠ 0 ∧
      ((F ∙ d) * W) * W^N ≤ (V^m * span F (Set.range u)) * W^N := by
  let H := span F (Set.range u) * W^N
  have ht : extend K (W^(N+1)) = extend K H := by
    unfold H
    rw [extend_pow,he,extend_product,extend_pow]
    rw [show extend K (span F (Set.range u)) = span K (Set.range u) from span_span_of_tower _ _ _]
  have hs : ((W^(N+1) : Submodule F T) : Set T) ⊆ span K (H : Set T) := by
    change _ ⊆ (extend K H : Set T)
    rw [←ht]
    exact subset_span
  obtain ⟨m,d,_,hd,h⟩ := clear_many (S := H) h1 hg _ (hw.pow _) hs
  refine ⟨m,algebraMap K T d,(map_ne_zero _).mpr hd,?_⟩
  rw [mul_assoc,mul_assoc,←pow_succ',←hV,←Submodule.map_pow,map_mul_eq_action]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_span_singleton_mul.mp hz
  rw [← Algebra.smul_def]
  exact h _ hx

set_option maxHeartbeats 900000 in
theorem mixed_power_bound [Infinite K]
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X)
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = V)
    (hw : W.FG) (hw1 : 1 ≤ W) (hu : U.FG) (h₀ : extend K U ≠ ⊥)
    (hd : TailDeg (k+1) (sectionDim (extend K W) (extend K U))) :
    ∃ (N m : ℕ), 0 < m ∧ ∀ n : ℕ, dim (W^n * (V^n * U)) ≤
      ((n:ℤ)+1)^k * sectionDim V (W^N*U) (m*n) := by
  obtain ⟨j,N,u,hj,he⟩ := few_over hw (growth_of_sections hw.span hu.span h₀ hd)
  obtain ⟨m,d,hd,hstep⟩ := reduce_over_base h1 hg hV hw he
  let Z := (F ∙ d) * W
  let J := span F (Set.range u)
  have hJ : J.FG := fg_span (Set.finite_range _)
  have hv : V.FG := by rw [←hV];exact hX.map _
  have hS : 1 ≤ W^N := by simpa only [pow_zero] using power_grows hw1 (Nat.zero_le N)
  refine ⟨N,m+1,Nat.succ_pos _,fun n => ?_⟩
  let A := V^((m+1)*n) * (W^N*U)
  have ha : A.FG := (hv.pow _).mul ((hw.pow N).mul hu)
  have he₁ : Z^n * W^N ≤ (V^m * J)^n * W^N := by
    have hh : Z * W^N ≤ (V^m * J)^1 * W^N := by rw [pow_one];exact hstep
    simpa only [one_mul] using grow_action hh n
  have he₂ : Z^n ≤ Z^n * W^N := by
    simpa only [mul_one] using (show Z^n * 1 ≤ Z^n * W^N from mul_le_mul' le_rfl hS)
  have he₃ : Z^n * (V^n*U) ≤ J^n * A := by
    refine (mul_le_mul' (he₂.trans he₁) (le_refl (V^n*U))).trans_eq ?_
    unfold A
    rw [mul_pow,←_root_.pow_mul,Nat.succ_mul,_root_.pow_add]
    rw [mul_comm (V^(m*n)) (J^n)]
    simp only [mul_assoc]
    rw [mul_left_comm (W^N) (V^n)]
  have hl := dim_le he₃ ((hJ.pow _).mul ha)
  unfold Z at hl
  rw [mul_pow,Submodule.span_pow,Set.singleton_pow,mul_assoc,
    dim_mul (pow_ne_zero n hd)] at hl
  exact hl.trans (dim_span_pow (u := u) hj ha n)

end Kap15.Hilbert

/-
# Comparing the degrees in two filtrations
-/

namespace Kap15.Hilbert
open Filter

variable {f r g : Seq} {d k : ℕ} {a : ℤ}

theorem TailDeg.times_shift_pow (h : TailDeg d f) (k : ℕ) :
    TailDeg (d+k) (fun n => ((n:ℤ)+1)^k * f n) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have ht := tail_iff.mp ih
    have hs := ht.times_arg.add (tail_iff.mp ht.next)
    rw [mul_zero,zero_add] at hs
    apply tail_iff.mpr
    apply hs.congr
    intro i
    rw [Pi.add_apply,pow_succ]
    ring

theorem Lead.times_pow_positive (h : Lead d f a) (ha : 0 < a) (k : ℕ) :
    ∃ b : ℤ, 0 < b ∧ Lead (d+k) (fun i => (i:ℤ)^k * f i) b := by
  induction k with
  | zero => exact ⟨a,ha,by simpa using h⟩
  | succ k ih =>
    obtain ⟨b,hb,he⟩ := ih
    refine ⟨((↑(d+k) : ℤ)+1)*b,by positivity,?_⟩
    apply he.times_arg.congr
    intro i
    rw [pow_succ]
    ring

theorem power_lower (h : ∀ᶠ i in atTop, 0 < delta k r i) :
    ∀ᶠ i : ℕ in atTop, (i:ℤ)^k ≤ ((k.factorial : ℤ)+1) * r i := by
  let c := (k.factorial : ℤ)+1
  have ht : ∀ᶠ i in atTop, 0 < delta k (c • r - (fun n => (n:ℤ)^k : Seq)) i := by
    filter_upwards [h,CutN.pow_lead k] with i hi he
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he]
    have h₀ : 0 ≤ c := by unfold c; positivity
    have hz := mul_le_mul_of_nonneg_left (show 1 ≤ delta k r i by omega) h₀
    unfold c at hz ⊢
    omega
  exact (CutN.eventually_pos ht).mono fun i hi => (sub_pos.mp hi).le

theorem fiber_degree (hf : Lead d f 2) (hg : TailDeg (d+k) g)
    (hr : PolyTail r) (hf₀ : ∀ i, 0 ≤ f i) (hr₀ : ∀ i, 0 ≤ r i)
    (hl : ∀ᶠ i in atTop, r i * f i ≤ g i) : TailDeg k r := by
  have hpoly (j : ℕ) : PolyTail (delta j r) := by
    induction j with
    | zero => exact hr
    | succ j ih =>
      rw [←diff_delta]
      exact ih.difference
  rcases (hpoly k).sign with p|z|n
  · obtain ⟨b,hb,hx⟩ := hf.times_pow_positive (by decide) k
    let c := (k.factorial : ℤ)+1
    have hy := (tail_iff.mp hg).scale c
    have he : ∀ᶠ i : ℕ in atTop, (i:ℤ)^k * f i ≤ c * g i := by
      filter_upwards [power_lower p,hl] with i hi hh
      exact (mul_le_mul_of_nonneg_right hi (hf₀ i)).trans
        (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hh (by positivity))
    have hu := hx.positive_compare hy he
    rw [mul_zero] at hu
    exact (not_lt.mpr hu hb).elim
  · exact tail_iff.mpr z
  · obtain ⟨i,hi,hj⟩ := (n.and (hr.nonneg (Eventually.of_forall hr₀) k)).exists
    exact (not_lt.mpr hj hi).elim

end Kap15.Hilbert
