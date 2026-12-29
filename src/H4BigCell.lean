import H4Incidence
import H4Transverse

/-! 分裂形式 x・y + z・z の直交グラスマン多様体のグラフ座標。
行列 [1 | D | W] の最初の列ブロックをピボットとする。 -/
noncomputable section
namespace H4.Orthogonal.BigCell
open Finset
variable {m : ℕ} {R : Type} [CommRing R]
abbrev Row (m : ℕ) := Fin (m+1)
abbrev Cross (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
abbrev Normal (m : ℕ) := Fin 3 ⊕ Fin m
abbrev Along (m : ℕ) := (Fin m × Fin 3) ⊕ Cross m

/-- W の第 0 行と残りの行。 -/
def w (a : Normal m → R) (b : Along m → R) : Fin (m+1) → Fin 3 → R :=
  Fin.cases (fun l => a (.inl l)) fun i l => b (.inl (i,l))

/-- D の真上三角部分。 -/
def upper (a : Normal m → R) (b : Along m → R) (i j : Fin (m+1)) : R :=
  if h : i < j then
    if hi : i = 0 then a (.inr ⟨j.val-1,by omega⟩)
    else b (.inr ⟨(⟨i.val-1,by omega⟩,⟨j.val-1,by omega⟩),by
      have e : i.val ≠ 0 := fun h => hi (Fin.ext h)
      change i.val-1 < j.val-1; omega⟩)
  else 0

def dot (x y : Fin 3 → R) := ∑ l, x l * y l

def dual (a : Normal m → R) (b : Along m → R) (i j : Fin (m+1)) : R :=
  if i < j then upper a b i j
  else if i = j then -dot (w a b i) (w a b i)
  else -upper a b j i - 2 * dot (w a b i) (w a b j)

/-- 各行で二次形式、相異なる行の間で極形式が消える。 -/
def Isotropic (D : Fin (m+1) → Fin (m+1) → R) (W : Fin (m+1) → Fin 3 → R) : Prop :=
  (∀ i, D i i + dot (W i) (W i) = 0) ∧
  ∀ i j, i < j → D i j + D j i + 2 * dot (W i) (W j) = 0

theorem isotropic (a : Normal m → R) (b : Along m → R) :
    Isotropic (dual a b) (w a b) := by
  refine ⟨fun i => by simp [dual], ?_⟩
  intro i j h
  have he : dot (w a b j) (w a b i) = dot (w a b i) (w a b j) := by
    unfold dot; simp only [mul_comm]
  rw [dual,if_pos h,dual,if_neg (not_lt.mpr h.le),if_neg h.ne',he]
  ring

def readA (D : Fin (m+1) → Fin (m+1) → R) (W : Fin (m+1) → Fin 3 → R) : Normal m → R :=
  Sum.elim (W 0) fun j => D 0 j.succ

def readB (D : Fin (m+1) → Fin (m+1) → R) (W : Fin (m+1) → Fin 3 → R) : Along m → R :=
  Sum.elim (fun p => W p.1.succ p.2) fun p => D p.val.1.succ p.val.2.succ

@[simp] theorem upper_zero (a : Normal m → R) (b : Along m → R) (j : Fin m) :
    dual a b 0 j.succ = a (.inr j) := by
  simp [dual, upper]

@[simp] theorem upper_succ (a : Normal m → R) (b : Along m → R) (i j : Fin m) (h : i < j) :
    dual a b i.succ j.succ = b (.inr ⟨(i,j),h⟩) := by
  simp [dual, upper,h]

theorem recover (D : Fin (m+1) → Fin (m+1) → R) (W : Fin (m+1) → Fin 3 → R) (h : Isotropic D W) :
    dual (readA D W) (readB D W) = D ∧ w (readA D W) (readB D W) = W := by
  have hw : w (readA D W) (readB D W) = W := by
    funext i l
    cases i using Fin.cases <;> simp [w,readA,readB]
  have hu (i j : Fin (m+1)) (hij : i < j) : upper (readA D W) (readB D W) i j = D i j := by
    cases j using Fin.cases
    · exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
    · cases i using Fin.cases <;> simp [upper,hij,readA,readB]
  refine ⟨?_,hw⟩
  funext i j
  rw [dual,hw]
  split_ifs with lt eq
  · exact hu _ _ lt
  · subst j; exact (eq_neg_of_add_eq_zero_left (h.1 i)).symm
  · have hji : j < i := by omega
    have hd : dot (W i) (W j) = dot (W j) (W i) := by unfold dot; simp only [mul_comm]
    rw [hu _ _ hji,hd]
    linear_combination -h.2 j i hji

/-- 可換環上の全グラフ。二つの座標ブロックは独立に動く。 -/
def chart (m : ℕ) (R : Type) [CommRing R] :
    ((Normal m → R) × (Along m → R)) ≃
      {g : (Fin (m+1) → Fin (m+1) → R) × (Fin (m+1) → Fin 3 → R) // Isotropic g.1 g.2} where
  toFun z := ⟨(dual z.1 z.2,w z.1 z.2),isotropic _ _⟩
  invFun g := (readA g.val.1 g.val.2,readB g.val.1 g.val.2)
  left_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext
    · funext t; cases t <;> simp [readA,w]
    · funext t
      rcases t with ⟨i,j⟩|⟨⟨i,j⟩,h⟩
      · simp [readB,w]
      · exact upper_succ a b i j h
  right_inv g := by
    apply Subtype.ext
    exact Prod.ext (recover _ _ g.property).1 (recover _ _ g.property).2

/-- e₀ がグラフの張る加群に属する。 -/
def Contains (D : Fin (m+1) → Fin (m+1) → R) (W : Fin (m+1) → Fin 3 → R) : Prop :=
  ∃ x : Fin (m+1) → R, x = Pi.single 0 1 ∧ (∀ j, ∑ i, x i * D i j = 0) ∧
    ∀ l, ∑ i, x i * W i l = 0

/-- B = ⟨f₀,e₁,…,eₘ⟩ で割った行列の第 0 列を含む 2 次小行列式。
この列は (1,0,…,0) なのでこれだけで階数 ≤ 1 を判定できる。 -/
def Opposite (D : Fin (m+1) → Fin (m+1) → R) (W : Fin (m+1) → Fin 3 → R) : Prop :=
  (∀ i j : Fin m, D i.succ j.succ = 0) ∧ ∀ (i : Fin m) l, W i.succ l = 0

theorem contains_iff (a : Normal m → R) (b : Along m → R) :
    Contains (dual a b) (w a b) ↔ a = 0 := by
  simp only [Contains,exists_eq_left,Pi.single_apply,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true]
  constructor
  · rintro ⟨hd,hw⟩
    funext u
    rcases u with l|j
    · simpa [w] using hw l
    · simpa using hd j.succ
  · intro ha; subst a
    refine ⟨fun j => ?_,by simp [w]⟩
    cases j using Fin.cases
    · simp [dual,dot,w]
    · simp

theorem opposite_iff (a : Normal m → R) (b : Along m → R) :
    Opposite (dual a b) (w a b) ↔ b = 0 := by
  constructor
  · rintro ⟨hd,hw⟩
    funext t
    rcases t with ⟨i,l⟩|⟨⟨i,j⟩,h⟩
    · simpa [w] using hw i l
    · exact (upper_succ a b i j h).symm.trans (hd i j)
  · intro hb; subst b
    simp [Opposite,dual,upper,w,dot]


section Equations
open MvPolynomial Transverse
variable (m : ℕ) (k : Type) [Field k]
abbrev Ring := Coord (Normal m) (Along m) k
abbrev pointIdeal := first (Normal m) (Along m) k
abbrev oppositeIdeal := second (Normal m) (Along m) k

/-- 係数環を含めて任意の環への特殊化で成り立つ入射の定義方程式。 -/
theorem point_equations (f : Ring m k →+* R) :
    let a := fun i : Normal m => f (C (X i))
    let b := fun i : Along m => f (X i)
    Contains (dual a b) (w a b) ↔ pointIdeal m k ≤ RingHom.ker f := by
  dsimp only
  rw [contains_iff, pointIdeal, first, Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le,
    Set.range_subset_iff,funext_iff]
  exact forall_congr' fun _ => RingHom.mem_ker.symm

/-- 補完 Schubert 条件の定義方程式。 -/
theorem opposite_equations (f : Ring m k →+* R) :
    let a := fun i : Normal m => f (C (X i))
    let b := fun i : Along m => f (X i)
    Opposite (dual a b) (w a b) ↔ oppositeIdeal m k ≤ RingHom.ker f := by
  dsimp only
  rw [opposite_iff, oppositeIdeal, second,idealOfVars,Ideal.span_le,
    Set.range_subset_iff,funext_iff]
  exact forall_congr' fun _ => RingHom.mem_ker.symm

open H4.Generic.Cycles.Product.Moving
/-- 交点は被約な有理点であり、高次 Tor はすべて消える。-/
theorem intersection :
    Nonempty ((Ring m k ⧸ (pointIdeal m k ⊔ oppositeIdeal m k)) ≃+* k) ∧
    (∀ i, higher (pointIdeal m k) (oppositeIdeal m k) i = 0) ∧
    ∀ n, euler (pointIdeal m k) (oppositeIdeal m k) n = 1 :=
  ⟨⟨pointEquiv _ _ _⟩, transverse _ _ _,Transverse.intersection _ _ _⟩

theorem dimensions15 : Fintype.card (Normal 5) = 8 ∧ Fintype.card (Along 5) = 25 := by
  decide

theorem dimensions9 : Fintype.card (Normal 2) = 5 ∧ Fintype.card (Along 2) = 7 := by
  decide

end Equations

end H4.Orthogonal.BigCell
#print axioms H4.Orthogonal.BigCell.chart
#print axioms H4.Orthogonal.BigCell.point_equations
#print axioms H4.Orthogonal.BigCell.opposite_equations
#print axioms H4.Orthogonal.BigCell.intersection
end
