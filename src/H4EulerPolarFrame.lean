import H4EulerHyperplane
import H4EulerCenter

/-!
# 動く超平面の局所座標

法線 x の先頭成分が可逆なら、残りの座標 y に対し
(−∑ xᵢyᵢ, x₀y) を使う。法線の成分は直線束の切断でよい。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Work.T06
open H4.Stacks433.Homogeneous
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry.Polar
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {n : ℕ} {X Y Z T : Scheme.{0}}

theorem product {L M : Line X} {a b : Values X}
    (ha : L.IsSection a) (hb : M.IsSection b) :
    (L.tensor M).IsSection (a * b) := by
  intro x
  have h := (ha x).mul (hb x)
  refine Eq.mp (congrArg (GermAt x) ?_) h
  funext z
  simp only [Line.tensor,Pi.mul_apply,mul_inv,Units.val_mul]
  ring

theorem negative {L : Line X} {a : Values X} (h : L.IsSection a) : L.IsSection (-a) := by
  intro x
  obtain ⟨U,hx,u,hu⟩ := h x
  refine ⟨U,hx,-u,fun z hz => ?_⟩
  rw [map_neg,hu _ hz]
  exact (neg_mul (a z) _).symm

theorem sum_sections {ι : Type} [Fintype ι] {L : Line X} {a : ι → Values X}
    (h : ∀ i, L.IsSection (a i)) : L.IsSection (fun t => ∑ i, a i t) := by
  intro t
  choose W ht v hv using fun i => h i t
  let D := ⨅ i, W i
  have mem : t ∈ D := by
    change t ∈ ((⨅ i, W i : X.Opens) : Set X)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr ht
  have le (j : ι) : D ≤ W j := iInf_le _ j
  refine ⟨D,mem,∑ j, X.presheaf.map (homOfLE (le j)).op (v j),fun z hz => ?_⟩
  simp only [map_sum,X.presheaf.germ_res_apply,hv,Finset.sum_mul]

def form (x y : Family X n) : Values X := fun t => ∑ i, x i t * y i t

theorem regular {L M : Line X} {x y : Family X n}
    (hx : ∀ i, L.IsSection (x i)) (hy : ∀ i, M.IsSection (y i)) :
    (M.tensor L).IsSection (form x y) := by
  have h : form x y = form y x := by funext t; simp only [form,mul_comm]
  rw [h]
  exact sum_sections (a := fun i => y i * x i) fun i => product (hy i) (hx i)

theorem form_base (f : T ⟶ X) (x y : Family X n) :
    EulerGeometry.read f (form x y) = form (Homogeneous.read f x) (Homogeneous.read f y) := by
  funext t
  simp only [EulerGeometry.read,form,Homogeneous.read,map_sum,map_mul]

theorem form_zero (x : Family X n) {y z : Family X n}
    (h : Homogeneous.Same y z) (e : form x z = 0) : form x y = 0 := by
  funext t
  obtain ⟨a,ha⟩ := h t
  change ∑ i, x i t * y i t = 0
  calc
    _ = a.val * form x z t := by
      simp only [form,ha,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    _ = 0 := by rw [e,Pi.zero_apply,mul_zero]

theorem zero_base {x y : Family X n} (e : form x y = 0) (f : T ⟶ X) :
    form (Homogeneous.read f x) (Homogeneous.read f y) = 0 := by
  rw [← form_base,e]
  funext t
  exact map_zero (f.stalkMap t).hom

def fill (x : Family X (n+1)) (y : Family X n) : Family X (n+1) :=
  Fin.cons (-form (Head.rest x) y) (fun i => x 0 * y i)

theorem fill_regular {L M : Line X} {x : Family X (n+1)} {y : Family X n}
    (hx : ∀ i, L.IsSection (x i)) (hy : ∀ i, M.IsSection (y i)) (i) :
    (L.tensor M).IsSection (fill x y i) := by
  cases i using Fin.cases with
  | zero =>
    apply negative
    exact sum_sections (a := fun i => x i.succ * y i) (fun i => product (hx _) (hy _))
  | succ i =>
    rw [fill,Fin.cons_succ]
    exact product (hx _) (hy _)

theorem fill_zero (x : Family X (n+1)) (y : Family X n) : form x (fill x y) = 0 := by
  funext t
  rw [form,Fin.sum_univ_succ]
  simp only [fill,Fin.cons_zero,Fin.cons_succ,Pi.neg_apply,Pi.mul_apply,form,Head.rest,mul_neg,
    Finset.mul_sum,Pi.zero_apply]
  refine (congrArg (-_ + ·) ?_).trans (neg_add_cancel _)
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem fill_spans {x : Family X (n+1)} {y : Family X n}
    (hx : ∀ t, IsUnit (x 0 t)) (hy : Spans y) : Spans (fill x y) := by
  intro t
  obtain ⟨i,hi⟩ := hy t
  exact ⟨i.succ,by rw [fill,Fin.cons_succ]; exact (hx t).mul hi⟩

theorem rest_fill {x : Family X (n+1)} (hx : ∀ t, IsUnit (x 0 t)) (y : Family X n) :
    Homogeneous.Same (Head.rest (fill x y)) y := by
  intro t
  refine ⟨(hx t).unit,fun i => ?_⟩
  rw [Head.rest,fill,Fin.cons_succ]
  rfl

theorem fill_same (x : Family X (n+1)) {y z : Family X n} (e : Homogeneous.Same y z) :
    Homogeneous.Same (fill x y) (fill x z) := by
  intro t
  obtain ⟨u,h⟩ := e t
  refine ⟨u,fun i => ?_⟩
  cases i using Fin.cases with
  | zero =>
    simp only [fill,Fin.cons_zero,Pi.neg_apply,form,h,Finset.mul_sum,mul_neg]
    exact congrArg Neg.neg (Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _))
  | succ i =>
    simp only [fill,Fin.cons_succ,Pi.mul_apply,h]
    exact mul_left_comm _ _ _

theorem recover {x y : Family X (n+1)} (hx : ∀ t, IsUnit (x 0 t)) (e : form x y = 0) :
    Homogeneous.Same (fill x (Head.rest y)) y := by
  intro t
  refine ⟨(hx t).unit,fun i => ?_⟩
  cases i using Fin.cases with
  | zero =>
    have h := congrFun e t
    rw [form,Fin.sum_univ_succ,Pi.zero_apply] at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  | succ i =>
    rw [fill,Fin.cons_succ]
    rfl

theorem rest_spans {x y : Family X (n+1)} (hx : ∀ t, IsUnit (x 0 t))
    (hy : Spans y) (e : form x y = 0) : Spans (Head.rest y) := by
  intro t
  obtain ⟨i,hi⟩ := hy t
  cases i using Fin.cases with
  | succ i => exact ⟨i,hi⟩
  | zero =>
    have h := ((recover hx e).unit 0 t).mpr hi
    change IsUnit (-∑ i : Fin (n+1), x i.succ t * y i.succ t) at h
    have hh := h.neg
    rw [neg_neg] at hh
    obtain ⟨i,_,u⟩ := IsLocalRing.exists_of_isUnit_sum hh
    exact ⟨i,isUnit_of_mul_isUnit_right u⟩

#print axioms fill_regular
#print axioms rest_spans

end H4.Stacks433.EulerGeometry.Polar
end
