import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! # 四つの双曲平面がある二次曲面を動く三次元射影平面

分裂式は Σ xᵢ yᵢ + Σ dₖ zₖ²。非被約な環でも使えるよう環上で計算する。
行列 B は自由に取って B - Bᵀ を使い、2 で割らない。
-/
namespace H4.Stacks433.TowerDelta
namespace Graph
open Finset
variable {R : Type} [CommRing R]
local notation "I" => Fin 4
local notation "J" => Fin 8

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

#check chart_point
#print axioms chart_point
#check chart
#print axioms chart
#print axioms isotropic
#print axioms row_z
#print axioms col_y
#print axioms unique
end Graph
end H4.Stacks433.TowerDelta
