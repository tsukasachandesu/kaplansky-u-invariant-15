import H4VirtualTangent

/-!
# 階数 6 の射影コンパクト化で使う七つの係数

openai/math の Divisors/LineBundles/Projective/AffineCompactificationChow と
ProjectiveChow/MomentInjective の方針に沿い、超平面を j 回作用させて順像を
取った値を j = 0,...,6 の範囲で使う。加法群上の作用素の可換性も除法も不要。
ここでは射影束で証明すべき幾何学的な等式のうち係数計算だけを行う。
-/
noncomputable section
namespace H4.LM.Moments
open PowerSeries
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- S j は射影束で 6+j 回超平面を作用させた後の順像。定数項を恒等作用にする。 -/
def segre (S : ℕ → AddMonoid.End A) (j : ℕ) := coeff j (Todd.totalSix S)

/-- 逆級数による Chern 作用の候補。 -/
def chern (S : ℕ → AddMonoid.End A) : ℕ → AddMonoid.End A :=
  Todd.virtual (fun _ => 0) S

def read (S : ℕ → AddMonoid.End A) : (ℕ → A) →+ A where
  toFun m := ∑ j ∈ Finset.range 7, chern S j (m (6-j))
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem read_apply (S : ℕ → AddMonoid.End A) (m : ℕ → A) :
    read S m = ∑ j ∈ Finset.range 7, chern S j (m (6-j)) := rfl

/-- 超平面 t 乗と引き戻しの積から期待される七つの値。 -/
def column (S : ℕ → AddMonoid.End A) (t : ℕ) (x : A) (j : ℕ) :=
  if 6 ≤ j+t then segre S (j+t-6) x else 0

theorem inverse (S : ℕ → AddMonoid.End A) (n : ℕ) (x : A) :
    (∑ j ∈ Finset.range (n+1), chern S j (segre S (n-j) x)) =
      if n = 0 then x else 0 := by
  have h := congrArg (coeff n) (Todd.whitney (fun _ => 0) S)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  let v : AddMonoid.End A →+ A := ⟨⟨fun u => u x,rfl⟩,fun _ _ => rfl⟩
  have eq := congrArg v h
  rw [map_sum] at eq
  change (∑ j ∈ Finset.range (n+1), chern S j (segre S (n-j) x)) =
    v (coeff n (Todd.totalSix (fun _ => (0 : AddMonoid.End A)))) at eq
  rw [eq,Todd.totalSix,coeff_mk]
  split <;> simp [v]

/-- t = 0 時に元の類を復元し、無限遠の超平面から来る t = 1,...,6 を消す。 -/
theorem read_column (S : ℕ → AddMonoid.End A) (t : ℕ) (ht : t ≤ 6) (x : A) :
    read S (column S t x) = if t = 0 then x else 0 := by
  rw [read_apply,← inverse S t x]
  have le : Finset.range (t+1) ⊆ Finset.range 7 := Finset.range_mono (by omega)
  rw [← Finset.sum_subset le (f:=fun j => chern S j (column S t x (6-j))) (by
    intro j hj hn
    rw [Finset.mem_range] at hj hn
    rw [column,if_neg (by omega),map_zero])]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [column,if_pos (by omega),show 6-j+t-6 = t-j by omega]

/-- 無限遠の六種類の項を加えても読み取る値は変わらない。 -/
theorem read_mod_infinity (S : ℕ → AddMonoid.End A) (m : ℕ → A) (b : Fin 6 → A) :
    read S (m + ∑ t : Fin 6, column S (t.val+1) (b t)) = read S m := by
  rw [map_add,map_sum,Finset.sum_eq_zero (fun t _ => by
    rw [read_column S _ (by omega),if_neg (Nat.succ_ne_zero _)]),add_zero]

/-- 自明な i 次元部分束のコンパクト化で i 番目だけが残るときの値。 -/
theorem read_subspace (S : ℕ → AddMonoid.End A) (i : ℕ) (hi : i ≤ 6) (x : A) :
    read S (fun j => if j = i then x else 0) = chern S (6-i) x := by
  rw [read_apply,Finset.sum_eq_single_of_mem (6-i) (Finset.mem_range.mpr (by omega))]
  · rw [if_pos (by omega)]
  · intro j hj ne
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega),map_zero]

/-- 引き戻しで S の各項が両立すれば、同じ逆級数を各段に使える。 -/
theorem chern_natural (r : A →+ B) (S : ℕ → AddMonoid.End A) (T : ℕ → AddMonoid.End B)
    (h : ∀ j x, r (S j x) = T j (r x)) (n : ℕ) (x : A) :
    r (chern S n x) = chern T n (r x) :=
  Todd.virtual_natural r _ _ _ _ (by intros; simp) h n x

#print axioms read_column
#print axioms read_mod_infinity
#print axioms read_subspace
#print axioms chern_natural
end H4.LM.Moments
end
