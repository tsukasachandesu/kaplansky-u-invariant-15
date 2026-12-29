import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Pi.Basic

/-! # 二次曲面内の等方平面を動かす共通座標

H4TowerDeltaGraph および H4TowerDeltaThick の証明を次元について一般化。
式 (9) は (7,1)、式 (10) は (4,8) に対応する。
分裂式は Σ xᵢ yᵢ + Σ dₖ zₖ²。非被約な環でも使えるよう環上で計算する。
行列 B は自由に取って B - Bᵀ を使い、2 で割らない。
-/
namespace H4.Tower.Plane
open Finset
variable {R : Type} [CommRing R]
variable {n₁ n₂ : ℕ}
local notation "I" => Fin n₁
local notation "J" => Fin n₂

def z (m : I → J → R) (x : I → R) (k : J) := ∑ j, x j * m j k

def y (d : J → R) (m : I → J → R) (b : I → I → R) (x : I → R) (j : I) :=
  (∑ l, x l * (b j l - b l j)) - ∑ k, d k * m j k * z m x k

theorem isotropic (d : J → R) (m : I → J → R) (b : I → I → R) (x : I → R) :
    (∑ j, x j * y d m b x j) + ∑ k, d k * (z m x k)^2 = 0 := by
  simp only [y,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  have e : (∑ j, ∑ l, x j * (x l * b j l)) = ∑ j, ∑ l, x j * (x l * b l j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intros
    ring
  rw [e,sub_self,zero_sub,neg_add_eq_zero,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_two,← mul_assoc]
  conv_rhs => lhs; rhs; unfold z
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

/-- xᵢ=1 上で z と i 以外の y を自由に指定する。m の i 行と b の i 列の
対角以外だけを変更する。 -/
def row (m : I → J → R) (x : I → R) (i : I) (w : J → R) (j : I) (k : J) :=
  m j k + if j = i then w k - z m x k else 0

def col (d : J → R) (m : I → J → R) (b : I → I → R) (x : I → R)
    (i : I) (w : J → R) (v : I → R) (j l : I) :=
  b j l + if l = i ∧ j ≠ i then v j - y d (row m x i w) b x j else 0

theorem row_z (m : I → J → R) (x : I → R) (i : I) (hi : x i = 1) (w : J → R) :
    z (row m x i w) x = w := by
  funext k
  simp [z,row,mul_add,Finset.sum_add_distrib,mul_ite,hi]

theorem col_y (d : J → R) (m : I → J → R) (b : I → I → R) (x : I → R)
    (i : I) (hi : x i = 1) (w : J → R) (v : I → R) (j : I) (hj : j ≠ i) :
    y d (row m x i w) (col d m b x i w v) x j = v j := by
  let m' := row m x i w
  have e (l : I) :
      x l * (col d m b x i w v j l - col d m b x i w v l j) =
      x l * (b j l - b l j) + if l = i then v j - y d m' b x j else 0 := by
    by_cases h : l = i
    · subst l
      simp [col,hj,hi,m']
      ring
    simp [col,h,hj]
  unfold y
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ i)]
  unfold m' y
  ring

/-- 同じ 37 個の自由な座標と同じ点を与えるパラメータは一意。 -/
theorem unique (d : J → R) (x : I → R) (i : I) (hi : x i = 1)
    {m n : I → J → R} {b c : I → I → R}
    (hm : ∀ j, j ≠ i → m j = n j)
    (hb : ∀ j l, ¬ (l = i ∧ j ≠ i) → b j l = c j l)
    (hz : z m x = z n x)
    (hy : ∀ j, j ≠ i → y d m b x j = y d n c x j) : m = n ∧ b = c := by
  have e : m = n := by
    funext j k
    by_cases h : j = i
    · subst j
      have r := congrFun hz k
      unfold z at r
      rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun l => x l * n l k) (mem_univ i),
        hi,one_mul,one_mul] at r
      have s : (∑ l ∈ univ.erase i, x l * m l k) = ∑ l ∈ univ.erase i, x l * n l k :=
        sum_congr rfl fun l hl => by rw [hm l (mem_erase.mp hl).1]
      rw [s] at r
      exact add_right_cancel r
    exact congrFun (hm j h) k
  subst n
  refine ⟨rfl,?_⟩
  funext j l
  by_cases h : l = i ∧ j ≠ i
  · obtain ⟨rfl,hj⟩ := h
    have r := hy j hj
    unfold y at r
    replace r := sub_left_inj.mp r
    have s : (∑ k ∈ univ.erase l, x k * (b j k - b k j)) =
        ∑ k ∈ univ.erase l, x k * (c j k - c k j) := by
      apply sum_congr rfl
      intro k hk
      rw [hb j k (fun h => (mem_erase.mp hk).1 h.1),hb k j (fun h => hj h.1)]
    rw [← add_sum_erase _ _ (mem_univ l),
      ← add_sum_erase _ (fun k => x k * (c j k - c k j)) (mem_univ l),
      hi,one_mul,one_mul,s,hb l j (fun h => hj h.1)] at r
    exact sub_left_inj.mp (add_right_cancel r)
  exact hb j l h

/-- 評価写像の座標を、他の 37 個を固定して一意に指定できる。
逆写像は row と col の二つの多項式で与えられる。 -/
theorem chart (d : J → R) (x : I → R) (i : I) (hi : x i = 1)
    (m : I → J → R) (b : I → I → R) (w : J → R) (v : I → R) :
    ∃! p : (I → J → R) × (I → I → R),
      (∀ j, j ≠ i → p.1 j = m j) ∧
      (∀ j l, ¬ (l = i ∧ j ≠ i) → p.2 j l = b j l) ∧
      z p.1 x = w ∧ ∀ j, j ≠ i → y d p.1 p.2 x j = v j := by
  have a (j) (h : j ≠ i) : row m x i w j = m j := by
    funext k
    simp [row,h]
  have c (j l) (h : ¬ (l = i ∧ j ≠ i)) : col d m b x i w v j l = b j l := by
    simp only [col,if_neg h,add_zero]
  refine ⟨(row m x i w,col d m b x i w v),⟨a,c,row_z m x i hi w,col_y d m b x i hi w v⟩,?_⟩
  rintro ⟨n,g⟩ ⟨hn,hg,hz,hy⟩
  obtain ⟨e,f⟩ := unique d x i hi (m:=n) (b:=g)
    (fun j h => (hn j h).trans (a j h).symm)
    (fun j l h => (hg j l h).trans (c j l h).symm)
    (hz.trans (row_z m x i hi w).symm)
    (fun j h => (hy j h).trans (col_y d m b x i hi w v j h).symm)
  exact Prod.ext e f

/-- 二次曲面上の点なら、残った i 番目の y も自動的に一致する。 -/
theorem chart_point (d : J → R) (x : I → R) (i : I) (hi : x i = 1)
    (m : I → J → R) (b : I → I → R) (w : J → R) (v : I → R)
    (hv : (∑ j, x j * v j) + ∑ k, d k * (w k)^2 = 0) :
    ∃! p : (I → J → R) × (I → I → R),
      (∀ j, j ≠ i → p.1 j = m j) ∧
      (∀ j l, ¬ (l = i ∧ j ≠ i) → p.2 j l = b j l) ∧
      z p.1 x = w ∧ y d p.1 p.2 x = v := by
  obtain ⟨p,⟨hm,hb,hz,hy⟩,h⟩ := chart d x i hi m b w v
  refine ⟨p,⟨hm,hb,hz,?_⟩,?_⟩
  · funext j
    by_cases hj : j = i
    · subst j
      have e := isotropic d p.1 p.2 x
      rw [hz] at e
      have a := add_right_cancel (e.trans hv.symm)
      have eq : (∑ j ∈ univ.erase i, x j * y d p.1 p.2 x j) = ∑ j ∈ univ.erase i, x j * v j :=
        sum_congr rfl fun j hj => by rw [hy j (mem_erase.mp hj).1]
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun l => x l * v l) (mem_univ i),
        eq,hi,one_mul,one_mul] at a
      exact add_right_cancel a
    exact hy j hj
  rintro u ⟨hu,ha,he,hy'⟩
  exact h u ⟨hu,ha,he,fun j _ => congrFun hy' j⟩

section
variable (d : Fin (n₂+1) → R) (m : Fin n₁ → Fin (n₂+1) → R) (b : Fin n₁ → Fin n₁ → R)

/-- 補助変数 t を一つ加える。平面の位置を変えても二次式は同じ。 -/
theorem double_equation (t : R) (x : Fin n₁ → R) :
    (∑ j, x j * (y d m b x j - 2 * d 0 * m j 0 * t)) +
      ∑ k, d k * (z m x k + (Pi.single 0 t : Fin (n₂+1) → R) k)^2 = d 0 * t^2 := by
  have e : (∑ k, d k * (z m x k + (Pi.single 0 t : Fin (n₂+1) → R) k)^2) =
      (∑ k, d k * (z m x k)^2) + (2*d 0*z m x 0*t + d 0*t^2) := by
    have term (k : Fin (n₂+1)) :
        d k * (z m x k + (Pi.single 0 t : Fin (n₂+1) → R) k)^2 =
        d k * (z m x k)^2 + if k = 0 then 2*d 0*z m x 0*t + d 0*t^2 else 0 := by
      by_cases h : k = 0
      · subst k
        simp only [Pi.single_eq_same,if_true]
        ring
      simp [h]
    simp_rw [term]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  have a : (∑ j, x j * (2 * d 0 * m j 0 * t)) = 2*d 0*z m x 0*t := by
    rw [z,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  simp only [mul_sub,Finset.sum_sub_distrib,a]
  linear_combination isotropic d m b x
end

#print axioms chart_point
#print axioms double_equation
end H4.Tower.Plane
