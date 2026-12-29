import H4LinesSymmetric

/-! # 完全対称式の積の係数を非負整数行列の行ごとに計算する

列ごとに h_{i+1} を置く。先頭の変数を一つ取るたびにその列を一つ短くし、
空になった列を消す。同じ語に至る異なる選択を重複を保って数える。
-/
noncomputable section
namespace H4.Stacks433.EulerGeometry.Lines.Vieta
open MvPolynomial
set_option maxHeartbeats 800000

def lower : ℕ → List ℕ → List ℕ
  | 0,w => w
  | i+1,w => i::w

def nextRow (prev : List ℕ → List (List ℕ)) : List ℕ → List (List ℕ)
  | [] => []
  | i::w => prev (lower i w) ++ (nextRow prev w).map (i :: ·)

def removeRow : ℕ → List ℕ → List (List ℕ)
  | 0 => fun w => [w]
  | r+1 => nextRow (removeRow r)

def count : ℕ → List ℕ → List ℕ → ℕ
  | 0,_,w => if w.isEmpty then 1 else 0
  | n+1,a,w => ((removeRow (a.headD 0) w).map (count n a.tail)).sum

theorem cons_word (n i : ℕ) (w : List ℕ) :
    words n (i::w) = h n (i+1) * words n w := by
  simp only [words,List.map_cons,List.prod_cons]

private theorem cons_first (n i : ℕ) (w : List ℕ) :
    MvPolynomial.finSuccEquiv ℤ n (words (n+1) (i::w)) =
      Polynomial.X * MvPolynomial.finSuccEquiv ℤ n (words (n+1) (lower i w)) +
      Polynomial.C (h n (i+1)) * MvPolynomial.finSuccEquiv ℤ n (words (n+1) w) := by
  have e : words (n+1) (lower i w) = h (n+1) i * words (n+1) w := by
    cases i with
    | zero => simp [lower,h]
    | succ i => exact cons_word _ _ _
  have a (p : MvPolynomial (Fin n) ℤ) :
      MvPolynomial.finSuccEquiv ℤ n (rename Fin.succ p) = Polynomial.C p := by
    induction p using MvPolynomial.induction_on with
    | C b => rw [rename_C,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p j hp => rw [map_mul,map_mul,hp,rename_X,finSuccEquiv_X_succ,map_mul]
  rw [cons_word,h_step,add_mul,mul_assoc,e,map_add,map_mul,map_mul,
    finSuccEquiv_X_zero,map_mul,a]

theorem strip_first (n r : ℕ) (w : List ℕ) :
    (MvPolynomial.finSuccEquiv ℤ n (words (n+1) w)).coeff r =
      ((removeRow r w).map (words n)).sum := by
  induction r generalizing w with
  | zero =>
    induction w with
    | nil => simp [words,removeRow]
    | cons i w ih =>
      rw [cons_first,Polynomial.coeff_add,Polynomial.coeff_X_mul_zero,zero_add,
        Polynomial.coeff_C_mul,ih]
      simp [removeRow,cons_word]
  | succ r prev =>
    induction w with
    | nil => simp [words,removeRow,nextRow,Polynomial.coeff_one]
    | cons i w ih =>
      rw [cons_first,Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_C_mul,prev,ih]
      simp only [removeRow,nextRow,List.map_append,List.map_map,List.sum_append,
        Function.comp_def,cons_word]
      congr 1
      generalize nextRow (removeRow r) w = v
      induction v with
      | nil => simp
      | cons j l hl => simp only [List.map_cons,List.sum_cons,mul_add,hl]

theorem count_spec (n : ℕ) (a w : List ℕ) :
    coeff (exponents n a) (words n w) = (count n a w : ℤ) := by
  induction n generalizing a w with
  | zero =>
    cases w with
    | nil => simp [exponents,words,count]
    | cons i w => simp [cons_word,h_empty,count]
  | succ n ih =>
    rw [exponents,← finSuccEquiv_coeff_coeff,strip_first,count]
    generalize removeRow (a.headD 0) w = l
    induction l with
    | nil => simp
    | cons i l hl => simp only [List.map_cons,List.sum_cons,coeff_add,ih,hl,Nat.cast_add]

theorem count_word (a w : List ℕ) :
    coeff (exponents 6 a) (wordPoly w) = (count 6 a w : ℤ) := by
  rw [word_h,count_spec]

#check count_word
#print axioms count_word
end H4.Stacks433.EulerGeometry.Lines.Vieta
end
