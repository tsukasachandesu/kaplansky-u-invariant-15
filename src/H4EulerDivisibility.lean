import H4EulerParity

/-! # 補正多項式を共通複素模型上で整数倍として計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField H4.CommonField.Eighth H4.Generic.Cycles.Frame
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T17 H4.FlagTests
open H4.Stacks433.Two.Euler (targetWord targetPolynomial targetPair targetSquare firstTerms)
open H4.Stacks433.Two (secondTerms secondTerms_ok)
open H4.LM.Truncated
variable (τ : Symmetric.F →+* ℂ)

/-- 積に現れる第 2 次以上の因子ごとに整数 Chow 群で 2 を一つ取り出す。 -/
theorem product_scale (l : List ℕ) (x : CH (T τ) 0) :
    ∃ y, applyList (Q τ) l x = Direct.scale l • y := by
  induction l generalizing x with
  | nil => exact ⟨x,(one_zsmul x).symm⟩
  | cons i l ih =>
    change ∃ y, applyList (Q τ) l (Q τ (i+1) x) = Direct.scale (i::l) • y
    by_cases h : i = 0
    · rw [Direct.scale,if_pos h,one_mul]
      exact ih _
    obtain ⟨z,e⟩ := (reduce_exact 2 _).mp (quotient_even τ (i+1) (by omega) x)
    obtain ⟨v,hv⟩ := ih z
    exact ⟨v,by rw [Direct.scale,if_neg h,e,map_zsmul,hv,mul_smul]⟩

theorem word_scale (l : List ℕ) :
    ∃ y : CH (Target τ) 0, targetWord τ l = Direct.scale l • y :=
  product_scale τ l _

theorem term_zero (m a : ℤ) (l : List ℕ) (h : m ∣ a * Direct.scale l) :
    reduce m (a • targetWord τ l) = 0 := by
  obtain ⟨z,e⟩ := word_scale τ l
  obtain ⟨k,hk⟩ := h
  rw [e,← mul_smul,hk,mul_smul,map_zsmul,multiple_zero]

theorem polynomial_zero (m : ℤ) (ts : List (ℤ × List ℕ))
    (h : ∀ t ∈ ts, m ∣ t.1 * Direct.scale t.2) :
    reduce m (targetPolynomial τ ts) = 0 := by
  induction ts with
  | nil => exact map_zero _
  | cons t ts ih =>
    change reduce m (t.1 • targetWord τ t.2 + targetPolynomial τ ts) = 0
    rw [map_add,term_zero τ _ _ _ (h _ List.mem_cons_self),
      ih (fun u hu => h _ (List.mem_cons_of_mem _ hu)),zero_add]

/-- Q₂ の二次項は第 8 次の単項も含め、共通模型上で法 8 で消える。 -/
theorem pair_quadratic : (targetPair τ).2.2 = 0 := by
  apply polynomial_zero
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact (secondTerms_ok _ h).2.2
  rw [List.mem_singleton.mp h]
  decide

theorem pair_constant : (4 : ℤ) • (targetPair τ).1 = 0 := by
  change (4 : ℤ) • reduce 8 (targetWord τ [1]) = 0
  rw [← map_zsmul]
  exact term_zero τ _ _ _ (by decide)

theorem pair_linear : (4 : ℤ) • (targetPair τ).2.1 = 0 := by
  have h : reduce 2 (targetPolynomial τ firstTerms) = 0 :=
    polynomial_zero τ _ _ (by decide)
  obtain ⟨z,hz⟩ := (reduce_exact 2 _).mp h
  change (4 : ℤ) • reduce 8 (targetPolynomial τ firstTerms) = 0
  rw [hz,map_zsmul,← mul_smul,show (4 : ℤ)*2 = 8 by decide,multiple_zero]

theorem square_quadratic : (4 : ℤ) • (targetSquare τ).2.2 = 0 := by
  obtain ⟨z,hz⟩ := (reduce_exact 2 _).mp (power_zero τ 8 (by decide))
  change (4 : ℤ) • reduce 8 (targetWord τ (List.replicate 8 0)) = 0
  rw [hz,map_zsmul,← mul_smul,show (4 : ℤ)*2 = 8 by decide,multiple_zero]

#print axioms product_scale
#print axioms pair_quadratic
#print axioms pair_constant
#print axioms pair_linear
#print axioms square_quadratic

end H4.Stacks433.Eighth.ComplexModel
end
