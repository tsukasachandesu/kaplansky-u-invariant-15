import H4EulerRelative
import H4EulerIntegration

/-!
# ファイバー積の補正作用を二因子に分ける

s は相対接束の Segre 級数、a は中間の底、t は標的に由来する級数。
a s から得た全空間の仮想類を、t s と a から得る二つの仮想類の積に分ける。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {R : Type} [Ring R]

open PowerSeries in
theorem mk_whitney (a b : ℕ → R) :
    mk (whitneySum a b) = mk a * mk b := by
  ext n
  rw [coeff_mk,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [whitneySum,coeff_mk]

theorem whitney_reorder (a s t : ℕ → R) (hs : ∀ i j, Commute (s i) (t j)) :
    whitneySum (whitneySum a s) t = whitneySum a (whitneySum t s) := by
  have eq : Commute (PowerSeries.mk s) (PowerSeries.mk t) := by
    unfold Commute SemiconjBy
    ext n
    rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,← Finset.Nat.sum_antidiagonal_swap]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    simp only [PowerSeries.coeff_mk]
    exact (hs _ _).eq
  have h : PowerSeries.mk (whitneySum (whitneySum a s) t) =
      PowerSeries.mk (whitneySum a (whitneySum t s)) := by
    simp only [mk_whitney,mul_assoc,eq.eq]
  funext n
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) h

def vertical (t s : ℕ → R) := A7.relativeSeries (whitneySum t s) t

variable (U : Subring R)

theorem relative_mem (a t : ℕ → R) (ha : ∀ i, a i ∈ U) (ht : ∀ i, t i ∈ U) (n : ℕ) :
    A7.relativeSeries a t n ∈ U := by
  let b : ℕ → U := fun i => ⟨a i,ha i⟩
  let c : ℕ → U := fun i => ⟨t i,ht i⟩
  have h := congrFun (A7.map_relative U.subtype b c) n
  exact h ▸ (A7.relativeSeries b c n).property

theorem whitney_mem (t s : ℕ → R) (ht : ∀ i, t i ∈ U) (hs : ∀ i, s i ∈ U) (n : ℕ) :
    whitneySum t s n ∈ U :=
  U.sum_mem fun _ _ => U.mul_mem (ht _) (hs _)

variable [IsMulCommutative U]
open scoped IsMulCommutative in
theorem compose_relative (a s t : ℕ → R) (ha : a 0 = 1) (hs : s 0 = 1) (ht : t 0 = 1)
    (ma : ∀ i, a i ∈ U) (ms : ∀ i, s i ∈ U) (mt : ∀ i, t i ∈ U) :
    let u := vertical t s
    let v := A7.relativeSeries a t
    (∀ i j, Commute (u i) (u j)) ∧ (∀ i j, Commute (u i) (v j)) ∧
    (∀ i j, Commute (v i) (v j)) ∧
    ∀ i, 1 ≤ i → i ≤ 6 → A7.relativeSeries (whitneySum a s) t i = whitneySum u v i := by
  have comm {x y : R} (hx : x ∈ U) (hy : y ∈ U) : Commute x y :=
    congrArg (fun z : U => (z : R)) (mul_comm (⟨x,hx⟩ : U) ⟨y,hy⟩)
  have mu := whitney_mem U t s mt ms
  have up := relative_mem U _ t mu mt
  have lo := relative_mem U a t ma mt
  refine ⟨fun i j => comm (up i) (up j),fun i j => comm (up i) (lo j),
    fun i j => comm (lo i) (lo j),?_⟩
  apply (A7.relative_iff _ _ (whitneySum t s) a (by simp [whitneySum,ha,hs]) ht
    (by simp [whitneySum,ht,hs]) ha (fun i j => comm (mu i) (mt j))).mpr
  intro i _ _
  rw [whitney_reorder a s t (fun j k => comm (ms j) (mt k))]

end

section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    {a b : ℕ → AddMonoid.End G} {c d : ℕ → AddMonoid.End H}

theorem whitney_natural (ha : ∀ i y, f (a i y) = c i (f y))
    (hb : ∀ i y, f (b i y) = d i (f y)) (n : ℕ) (x : G) :
    f (whitneySum a b n x) = whitneySum c d n (f x) := by
  rw [whitneySum,whitneySum,apply_sum,apply_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (ha i _).trans (congrArg (c i) (hb _ x))

theorem relative_natural (ha : ∀ i y, f (a i y) = c i (f y))
    (hb : ∀ i y, f (b i y) = d i (f y)) (n : ℕ) (x : G) :
    f (A7.relativeSeries a b n x) = A7.relativeSeries c d n (f x) :=
  Todd.virtual_natural f _ _ _ _
    (Todd.virtual_natural f (fun _ => 0) _ (fun _ => 0) _ (fun _ _ => map_zero _) ha)
    (Todd.virtual_natural f (fun _ => 0) _ (fun _ => 0) _ (fun _ _ => map_zero _) hb) n x
end

end H4.Stacks433.EulerGeometry
