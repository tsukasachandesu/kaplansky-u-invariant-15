import PlanePowers
import TableBound

/-!
# Growth after a finite extension

A common denominator for the multiplication table of a finite subspace
acting on a field basis suffices for all its powers.
-/

namespace Kap15.Hilbert
open Filter Module Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F K L : Type} [Field F] [Field K] [Field L]
variable [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

omit [Algebra F K] [Algebra K L] [IsScalarTower F K L] in
theorem grow_action {Z S R : Submodule F L} {k : ℕ} (h : Z * S ≤ R^k * S) (n : ℕ) :
    Z^n * S ≤ R^(k*n) * S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [mul_left_comm,Nat.mul_succ,_root_.pow_add,mul_assoc]
    exact mul_le_mul' le_rfl h

omit [Algebra F K] [Algebra K L] [IsScalarTower F K L] in
theorem scale_dim_pow {d : L} (hd : d ≠ 0) (V : Submodule F L) (n : ℕ) :
    dim (((F ∙ d) * V)^n : Submodule F L) = growth V n := by
  have he : (F ∙ d)^n = F ∙ d^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Submodule.one_eq_span]
    | succ n ih => rw [pow_succ,ih,span_mul_span,Set.singleton_mul_singleton,pow_succ]
  rw [mul_pow,he,dim_mul (pow_ne_zero _ hd)]
  rfl

variable [FiniteDimensional K L] {X : Submodule F K} {V : Submodule F L}

theorem finite_bound (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hv : V.FG) :
    ∃ k : ℕ, 0 < k ∧ ∀ n, growth V n ≤ (finrank K L : ℤ) * growth X (k*n) := by
  let b := Module.finBasis K L
  let S := span F (Set.range b)
  let j := IsScalarTower.toAlgHom F K L
  let R := X.map j.toLinearMap
  have hs : S.FG := fg_span (Set.finite_range _)
  have he : span K (S : Set L) = ⊤ := by
    rw [show S = span F (Set.range b) from rfl,span_span_of_tower]
    exact b.span_eq
  have his : (V*S : Submodule F L) ≤ (span K (S : Set L)).restrictScalars F := by
    rw [he];exact fun _ _ => mem_top
  obtain ⟨k,d,_,hd,h⟩ := clear_many (S := S) h1 hg (V*S) (hv.mul hs) his
  let Z := (F ∙ j d) * V
  have hR : 1 ≤ R := Submodule.one_le.mpr ⟨1,Submodule.one_le.mp h1,map_one j⟩
  have hstep : Z*S ≤ R^(k+1)*S := by
    refine le_trans ?_ (mul_le_mul' (show R^k ≤ R^(k+1) from power_grows hR (Nat.le_succ k)) le_rfl)
    unfold Z R
    rw [mul_assoc,←Submodule.map_pow,map_mul_eq_action]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_span_singleton_mul.mp hz
    change algebraMap K L d * x ∈ _
    rw [←Algebra.smul_def]
    exact h x hx
  refine ⟨k+1,Nat.succ_pos _,fun n => ?_⟩
  let i : Fin (finrank K L) := ⟨0,Module.finrank_pos⟩
  have hb : F ∙ b i ≤ S := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact subset_span (Set.mem_range_self _)
  have hz : j d ≠ 0 := (map_ne_zero j.toRingHom).mpr hd
  have hle : (F ∙ b i) * Z^n ≤ R^((k+1)*n)*S := by
    rw [mul_comm]
    exact (mul_le_mul' le_rfl hb).trans (grow_action hstep n)
  have hh := dim_le hle (((hX.map j.toLinearMap).pow _).mul hs)
  rw [dim_mul (b.linearIndependent.ne_zero i)] at hh
  unfold Z R j at hh
  rw [scale_dim_pow hz,← Submodule.map_pow,map_mul_eq_action] at hh
  refine hh.trans_eq ?_
  unfold dim growth S
  rw [rank_expansion _ _ b.linearIndependent (hX.pow _),Nat.cast_mul]
  rfl

theorem finite_growth (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X)
    (hx : Lead 14 (growth X) 2) (hv : V.FG) : TailDeg 15 (growth V) := by
  obtain ⟨k,hk,hb⟩ := finite_bound hX h1 hg hv
  apply tail_iff.mpr
  apply Lead.of_zero_bound (polynomial_growth hv) _ (tail_iff.mp ((hx.stride hk).scale
    (finrank K L : ℤ)).next) (fun i => Int.natCast_nonneg _)
  exact Eventually.of_forall hb

end Kap15.Hilbert
