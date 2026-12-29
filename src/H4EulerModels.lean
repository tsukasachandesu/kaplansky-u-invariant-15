import H4EulerFormula
import H4BOperation

/-! # Euler 式と補正項は余接束の射影化の選び方に依存しない

恒等射に沿って二つの射影化を比較する。全ての超平面の順像が等しいため、
始域と標的で別々に射影化を取り替えても仮想接束の作用は変わらない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]

omit [CharZero k] in
theorem comparison_over {S T X : Scheme.{0}} {q : X ⟶ Spec (.of k)} [Smooth q]
    {s : S ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)} {i : S ⟶ X} {j : T ⟶ X}
    (A : Projectivization q s i) (B : Projectivization q t j)
    (g : T ⟶ S) (eq : j = g ≫ₘ i) :
    Nonempty (Comparison A B (𝟙 X) g) := by
  have pb : IsPullback (𝟙 X) q q (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by
    change IsPullback (𝟙 X) q q (Spec.map (𝟙 (CommRingCat.of k)))
    rw [Spec.map_id]
    exact .of_horiz_isIso ⟨by simp⟩
  exact compare_models A B pb.w (by simp [eq]) (matched pb)

omit [IsIntegral P] in
theorem model_seg_at (m : ℤ) (W : Source p) {X : Scheme.{0}} [IsIntegral X]
    {q : X ⟶ Spec (.of k)} [Smooth q] {i : W.Y ⟶ X}
    (A B : Projectivization q (W.f ≫ₘ p) i) :
    letI := source_noetherian p W
    segAt m A = segAt m B := by
  have := source_noetherian p W
  obtain ⟨c⟩ := comparison_over A B (𝟙 W.Y) (Category.id_comp _).symm
  funext j
  exact (comparison_same m c _).symm

omit [IsIntegral P] in
theorem model_seg (W : Source p) {X : Scheme.{0}} [IsIntegral X]
    {q : X ⟶ Spec (.of k)} [Smooth q] {i : W.Y ⟶ X}
    (A B : Projectivization q (W.f ≫ₘ p) i) :
    letI := source_noetherian p W
    seg A = seg B :=
  model_seg_at 8 W A B

theorem model_cap (M N : Models p) :
    cap M projections = cap N projections := by
  funext W
  have := source_noetherian p W
  change A7.relativeSeries (seg (M W).1) (seg (M W).2) =
    A7.relativeSeries (seg (N W).1) (seg (N W).2)
  rw [model_seg W (M W).1 (N W).1,model_seg W (M W).2 (N W).2]

theorem model_data (M N : Models p) : chernData M = chernData N := by
  unfold chernData Work.T06.data
  rw [model_cap M N]

theorem model_terms (M : Models p) : (chernData M).terms = B.canonical p := by
  rw [model_data M (models p)]

#print axioms model_seg
#print axioms model_cap
#check model_data
#print axioms model_data
#print axioms model_terms

end H4.Stacks433.EulerGeometry
end
