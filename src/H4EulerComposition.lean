import H4EulerModels
import H4EulerDouble
import H4EulerDecorated
import H4BGapPencil

/-! # 中間の底に関する補正作用の合成

三つの仮想接束について、中間の接束を級数の積で消去する。
二つの射に滑らかさの仮定を置く必要はない。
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


open PowerSeries in
theorem relative_trans {R : Type} [Ring R] (a b c : ℕ → R) :
    whitneySum (A7.relativeSeries a b) (A7.relativeSeries b c) = A7.relativeSeries a c := by
  let inv := fun x : ℕ → R => Todd.virtual (fun _ => 0) x
  have e : Todd.virtualSeries (inv a) (inv b) * Todd.virtualSeries (inv b) (inv c) =
      Todd.virtualSeries (inv a) (inv c) := by
    change Todd.virtualSeries (inv a) (inv b) *
      (Todd.totalSix (inv b) * (Todd.totalSix (inv c)).invOfUnit 1) = _
    rw [← mul_assoc,Todd.whitney]
    rfl
  funext i
  have h := congrArg (coeff i) e
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h

section
variable {X : Scheme.{0}} (U : Subring (AddMonoid.End (CH X 8))) [IsMulCommutative U]
  (a b c : ℕ → AddMonoid.End (CH X 8))

open scoped IsMulCommutative in
theorem tau_relative_trans (ma : ∀ i, a i ∈ U) (mb : ∀ i, b i ∈ U) (mc : ∀ i, c i ∈ U)
    (z : Carrier X) :
    tau (A7.relativeSeries b c) (tau (A7.relativeSeries a b) z) =
      tau (A7.relativeSeries a c) z := by
  let u := A7.relativeSeries b c
  let v := A7.relativeSeries a b
  have hu : ∀ i, u i ∈ U := relative_mem U b c mb mc
  have hv : ∀ i, v i ∈ U := relative_mem U a b ma mb
  have comm {x y : AddMonoid.End (CH X 8)} (hx : x ∈ U) (hy : y ∈ U) : Commute x y :=
    congrArg (fun w : U => (w : AddMonoid.End (CH X 8))) (mul_comm (⟨x,hx⟩ : U) ⟨y,hy⟩)
  have eq : whitneySum u v = whitneySum v u := by
    have e : Commute (PowerSeries.mk u) (PowerSeries.mk v) := by
      unfold Commute SemiconjBy
      ext n : 1
      rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => ?_
      simp only [PowerSeries.coeff_mk]
      exact (comm (hu _) (hv _)).eq
    funext n
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n)
      ((mk_whitney u v).trans (e.eq.trans (mk_whitney v u).symm))
  rw [tau_mul u v (Todd.virtual_zero _ _) (Todd.virtual_zero _ _)
    (fun i j => comm (hu i) (hu j)) (fun i j => comm (hu i) (hv j))
    (fun i j => comm (hv i) (hv j)),eq,relative_trans]

end

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]

omit [IsIntegral P] in
private theorem model_over (Y : Source p) {X : Scheme.{0}} [IsIntegral X]
    {q q' : X ⟶ Spec (.of k)} [Smooth q] [Smooth q'] {i : Y.Y ⟶ X}
    {s : Y.Y ⟶ Spec (.of k)} [Smooth s] [QuasiCompact s]
    (A : Projectivization q (Y.f ≫ₘ p) i) (B : Projectivization q' s i)
    (e : q = q') (h : (Y.f ≫ₘ p) = s) :
    letI := source_noetherian p Y
    seg A = seg B := by
  subst q'
  subst s
  exact model_seg Y A B

variable (W : Source p) (V : Source (W.f ≫ₘ p)) (M : Models p) (N : Models (W.f ≫ₘ p))

/-- 補正の合成。任意の源 V → W → P と任意の二つの模型について成立する。 -/
theorem composite_tau (z : Carrier V.Y) :
    tau (pulledCap (W:=W) (Y:=composite W V) V.f rfl projections M)
      (tau (cap N projections V) z) = tau (cap M projections (composite W V)) z := by
  let Y := composite W V
  let q := Y.f ≫ₘ p
  have := source_noetherian p Y
  have := source_noetherian p W
  have := source_noetherian _ V
  let A := (M Y).1
  let C := (M Y).2
  let D := projectivize (W.f ≫ₘ p) q V.f Y.qp
  have e : q = V.f ≫ₘ W.f ≫ₘ p := Category.assoc ..
  have ha : seg A = seg (N V).1 := model_over Y A (N V).1 e e
  have hb : seg D = seg (N V).2 := model_over Y D (N V).2 rfl e
  have back : pulledCap (W:=W) (Y:=Y) V.f rfl projections M =
      A7.relativeSeries (seg D) (seg C) := by
    rw [A7.pulled_relative,seg_moved M (W:=W) (Y:=Y) V.f rfl D]
    rfl
  rw [back]
  change tau _ (tau (A7.relativeSeries (seg (N V).1) (seg (N V).2)) z) =
    tau (A7.relativeSeries (seg A) (seg C)) z
  rw [← ha,← hb]
  have := operators_commute q
  exact tau_relative_trans (operators q) _ _ _
    (series_mem q _ _ _) (series_mem q _ _ _) (series_mem q _ _ _) z

#print axioms relative_trans
#print axioms composite_tau

theorem composite_class (z : Carrier V.Y) :
    tau (cap M projections W) (Work.T06.lift (send V) (tau (cap N projections V) z)) =
      Work.T06.lift (send V) (tau (cap M projections (composite W V)) z) := by
  let r := pulledCap (W:=W) (Y:=composite W V) V.f rfl projections M
  have e (i : ℕ) (y : CH V.Y 8) : send V (r i y) = cap M projections W i (send V y) :=
    cap_push (W:=W) (Y:=composite W V) V.f rfl projections M (Work.T03.descend _ V) i y
  exact (tau_move (send V) r (cap M projections W) e (tau (cap N projections V) z)).symm.trans
    (congrArg (Work.T06.lift (send V)) (composite_tau W V M N z))

/-- 中間の底で切ってから合成しても、切断を含む代表元は変わらない。 -/
theorem composite_lines (ls : List (Line V.Y)) :
    tau (cap M projections W) (Work.T06.send (chernData N) V
      (Work.T06.act V ls (fundamental (chernData N) V))) =
      Work.T06.lift (send V) (Work.T06.act (composite W V) ls
        (fundamental (chernData M) (composite W V))) := by
  have h : Work.T06.act (composite W V) ls = Work.T06.act V ls := by
    simp only [Work.T06.act,hyper_same W V]
    rfl
  rw [← tau_one (chernData N) V,← tau_one (chernData M) (composite W V),
    ← tau_lines V N,← tau_lines (composite W V) M,h]
  exact composite_class W V M N _

theorem composite_generator :
    tau (cap M projections W) ((corrected (chernData N).terms).gen V) =
      Work.T06.lift (send V) (fundamental (chernData M) (composite W V)) := by
  rw [← basic]
  exact composite_lines W V M N []

#print axioms composite_class
#print axioms composite_lines

theorem composite_send :
    Work.T06.send (chernData M) W (tau (cap M projections W)
      ((corrected (chernData N).terms).gen V)) =
        (corrected (chernData M).terms).gen (composite W V) := by
  rw [composite_generator,← basic]
  exact (B.send_pulled_lines (W:=W) (Y:=composite W V) V.f rfl (chernData M)
    (Work.T03.descend _ V) [] (fundamental (chernData M) (composite W V))).symm

#check composite_generator
#print axioms composite_generator
#print axioms composite_send

end H4.Stacks433.EulerGeometry
end
