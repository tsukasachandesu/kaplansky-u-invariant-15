import H4EighthRows
import H4CommonTower

/-! # 共通の複素模型で入射を一列として使う
第 8 列を Chern 作用から独立に作る。同じ計算で全ての等方直線を読める。
-/
noncomputable section
open AlgebraicGeometry Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Orthogonal H4.Orthogonal.BigCell
open H4.LM.Truncated H4.Work.T05.Weight
open H4.FlagTests
open H4.Work.T10 H4.Work.T17 H4.Work.T09.Direct
namespace H4.CommonField.Eighth
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
attribute [local instance] integral_model model_noetherian
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}

abbrev Axis (τ : Symmetric.F →+* ℂ) :=
  {v : V → ℂ // v ≠ 0 ∧ Diag (coeff (root τ)) v = 0}

def axis (τ : Symmetric.F →+* ℂ) : Axis τ := by
  let a := coeff (root τ)
  have rootExists := IsAlgClosed.exists_eq_mul_self (-(a 0)/a 1)
  let t := rootExists.choose
  have ht : -(a 0)/a 1 = t*t := rootExists.choose_spec
  let z : Fin 15 → ℂ := Fin.cons 1 (Fin.cons t 0)
  refine ⟨z,fun h => one_ne_zero (congrFun h 0),?_⟩
  have e := (div_eq_iff (show a 1 ≠ 0 from coeff_ne _ _)).mp ht
  change Diag a z = 0
  simp only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,Fin.sum_univ_succ,
    z,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,mul_one]
  rw [show (0 : Fin 14).succ = 1 from rfl]
  linear_combination -e

theorem below (j : Fin 20) (hj : j ≠ 8) : ∀ u ∈ factors j, u < 7 := by
  fin_cases j <;> simp_all [factors]

/-- 余次元 8 の行だけで入射の逆像を必要とする。 -/
structure Sweeps (τ : Symmetric.F →+* ℂ) (E : ℕ → AddMonoid.End (CH (Target τ) 0)) where
  row : ∀ a b, Shape a b → Trial (grading τ) E a b 7
  miss : ∀ a b (h : Shape a b), 2 ≤ a+b → a+b < 7 →
    ∃ m : Motion (row a b h), ∀ z : Axis τ, m.p ⁻¹' locus (root τ) z.val = ∅
  main : ∃ m : Motion (row 7 0 (Or.inl ⟨rfl,le_rfl⟩)), ∀ z : Axis τ, Slice z.val m

namespace Sweeps
variable (S : Sweeps τ E)
def R (m L : ℕ) (r : Fin 3) : CH (Target τ) 0 →+ ℤ :=
  if h : Used m L r then (S.row _ _ (shape_used m L r h)).measure m L else 0

theorem measure_axis (i : Fin 20) (r : Fin 3) (hr : r ≤ (index i).2.2) (z : Axis τ) :
    S.R (index i).1 (index i).2.1 r (incidence (root τ) z.val) = if i = 8 then 1 else 0 := by
  have use : Used (index i).1 (index i).2.1 r := ⟨i,rfl,rfl,hr⟩
  rw [R,dif_pos use]
  by_cases e : i = 8
  · subst i
    have : r = 0 := le_antisymm hr (Fin.zero_le _)
    subst r
    obtain ⟨m,h⟩ := S.main
    exact hit _ m (h z)
  rw [if_neg e]
  by_cases h : (index i).1 = 8
  · have sz := (show ∀ i : Fin 20, ∀ r : Fin 3, r ≤ (index i).2.2 → i ≠ 8 →
        (index i).1 = 8 → (2 ≤ (index i).1 - (index i).2.1 - r.val + r.val ∧
        (index i).1 - (index i).2.1 - r.val + r.val < 7) by decide) i r hr e h
    obtain ⟨m,hempty⟩ := S.miss _ _ (shape_used _ _ _ use) sz.1 sz.2
    exact (congrArg (fun n => (S.row _ _ (shape_used _ _ _ use)).measure n
      (index i).2.1 (incidence (root τ) z.val)) h).trans (missed m z.val (hempty z) _)
  · unfold Trial.measure
    simp only [AddMonoidHom.comp_apply,project_on_degree _ _ _ (homogeneous z.val),
      if_neg (Ne.symm h),map_zero]

def moments : Moments (Target τ) := by
  refine ⟨S.R,fun j => if j = 8 then incidence (root τ) (axis τ).val
    else column (grading τ) E j,?_,?_⟩
  · intro i j hs r hr
    by_cases e : j = 8
    · subst j
      have ne : i ≠ 8 := by rintro rfl; simp at hs
      rw [if_pos rfl,S.measure_axis i r hr,if_neg ne]
    rw [if_neg e,R,dif_pos (show Used (index i).1 (index i).2.1 r from ⟨i,rfl,rfl,hr⟩)]
    apply Trial.shortBelow _ i j (below j e) _ hs
    have h := sizes i
    omega
  · intro i j hm hl r hr
    by_cases e : j = 8
    · subst j
      have : i = 8 := (show ∀ i : Fin 20, (index 8).1 = (index i).1 →
        (index 8).2.1 = (index i).2.1 → i = 8 by decide) i hm hl
      subst i
      have : r = 0 := le_antisymm hr (Fin.zero_le _)
      subst r
      rw [if_pos rfl,S.measure_axis 8 0 hr,if_pos rfl]
      rfl
    rw [if_neg e,R,dif_pos (show Used (index i).1 (index i).2.1 r from ⟨i,rfl,rfl,hr⟩)]
    apply Trial.topBelow _ i j (below j e) r _ rfl hr hm hl
    have h := sizes i
    omega

theorem rows_equal (x y : CH (Target τ) 0) (i : Fin 20)
    (h : ∀ k ≤ (index i).2.2, S.R (index i).1 (index i).2.1 k x =
      S.R (index i).1 (index i).2.1 k y) : S.moments.tests.D i x = S.moments.tests.D i y := by
  let A := S.R (index i).1 (index i).2.1
  change ∀ k ≤ (index i).2.2, A k x = A k y at h
  let f := ![A 0,A 1 - (2:ℤ) • A 0,A 2 - (2:ℤ) • A 1 + (2:ℤ) • A 0]
  change f (index i).2.2 x = f (index i).2.2 y
  generalize (index i).2.2 = k at h ⊢
  fin_cases k
  · exact h 0 le_rfl
  · change A 1 x - (2:ℤ) • A 0 x = A 1 y - (2:ℤ) • A 0 y
    rw [h 1 (by decide),h 0 (by decide)]
  · change A 2 x - (2:ℤ) • A 1 x + (2:ℤ) • A 0 x = A 2 y - (2:ℤ) • A 1 y + (2:ℤ) • A 0 y
    rw [h 2 (by decide),h 1 (by decide),h 0 (by decide)]

theorem read_equal (x y : CH (Target τ) 0)
    (h : ∀ i, ∀ k ≤ (index i).2.2, S.R (index i).1 (index i).2.1 k x =
      S.R (index i).1 (index i).2.1 k y) (j : Fin 20) :
    H4.Work.T09.Direct.read S.moments.tests j (reduce 8 x) =
      H4.Work.T09.Direct.read S.moments.tests j (reduce 8 y) := by
  rw [H4.Work.T09.Direct.read,modEight_reduce,modEight_reduce,extract_apply,extract_apply]
  exact congrArg (fun n : ℤ => (n : ZMod 8)) (Finset.sum_congr rfl fun i _ =>
    congrArg (_ * ·) (S.rows_equal x y i (h i)))

theorem read_incidence (z : Axis τ) (i : Fin 20) :
    H4.Work.T09.Direct.read S.moments.tests i (reduce 8 (incidence (root τ) z.val)) =
      if i = 8 then 1 else 0 := by
  refine Eq.trans (S.read_equal _ (incidence (root τ) (axis τ).val) ?_ i) (read_col _ i 8)
  exact fun j k hk => (S.measure_axis j k hk z).trans (S.measure_axis j k hk (axis τ)).symm

theorem detects : CommonField.detects S.moments.tests := by
  intro v hv he
  rw [S.read_incidence ⟨v,hv,he⟩ 8,if_pos rfl,mul_one]

variable {W : Type*} [CommRing W] (j : W ≃+ CH (Target τ) 8) (e : ℕ → W)

def special (n : ℕ) : W :=
  if n = 8 then j.symm (reduce 8 (incidence (root τ) (axis τ).val)) else e n

theorem p8 : j (special j e 8) = col S.moments.tests 8 := by
  rw [special,if_pos rfl,AddEquiv.apply_symm_apply]
  rfl

theorem fifteen (terms : ∀ {L : Type} [Field L] (g : K₀ →+* L), Terms (Family.proj g))
    (start : ∀ x : Family.M₂ @terms (RingHom.id K₀),
      Valid (raw @terms S.moments.tests (σ:=root τ) rfl x) ∧
        ∃ m n, same (coords @terms S.moments.tests (σ:=root τ) rfl x) (generated m n))
    (pres : Preservation @terms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  CommonField.fifteen @terms S.moments.tests start pres S.detects

#print axioms measure_axis
#print axioms moments
#print axioms p8
#print axioms read_incidence
#print axioms detects
#print axioms fifteen
end Sweeps
end H4.CommonField.Eighth
end
