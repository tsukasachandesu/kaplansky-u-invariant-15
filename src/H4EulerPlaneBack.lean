import H4EulerPlaneChart
import H4EulerBundle

/-! # 無限遠で消える係数の抽出と通常の Chow 群の左逆 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T04.Hyperplane H4.Work.T05 H4.Work.T05.Infinity
open H4.Work.T05.OnFiber H4.Work.T06
open H4.Stacks433.Two.Six.Local
namespace H4.Stacks433.EulerGeometry.Grass
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.LM.Corrected
attribute [local instance] Plane.noeth Plane.reduced
variable {K : Type} [Field K] (z : Plane K)
    [CharZero K] [AlgebraicGeometry.IsNoetherian z.Y] [Smooth z.field] [IsIntegral z.Y]
    (q : QuasiProjective (z.projective ≫ₘ z.field))

abbrev up := pullB (z.source q) 0
abbrev H := c₁ (z.source q) 0 z.hyper
abbrev down := sendAt 0 (z.source q)
abbrev read := evaluate (up z q) (H z q) (down z q)

theorem norm_plane : Infinity.Normalized (up z q) (H z q) (down z q) := by
  have : AlgebraicGeometry.IsNoetherian z.closure := source_noetherian _ (z.source q)
  exact z.charts.projection q 0

theorem edge_power (m : ℕ) (x : CH z.Y 0) :
    closedPush z.edge 0 ((c₁ (z.raySource q) 0 z.rayLine ^ m)
      (pullB (z.raySource q) 0 x)) = (H z q ^ (m+1)) (up z q x) := by
  have : AlgebraicGeometry.IsNoetherian z.closure := source_noetherian _ (z.source q)
  have : AlgebraicGeometry.IsNoetherian z.atInfinity := source_noetherian _ (z.raySource q)
  induction m with
  | zero =>
    rw [zero_add,pow_one,pow_zero]
    exact (z.edge_class q 0 x).symm
  | succ m ih =>
    rw [pow_succ',pow_succ' (H z q) (m+1)]
    change closedPush z.edge 0 (c₁ (z.raySource q) 0 z.rayLine _) =
      H z q ((H z q ^ (m+1)) (up z q x))
    rw [← ih]
    exact first_closed z.hyper q 0 z.edge (by rw [← Category.assoc]; exact (z.raySource q).qp) _

theorem edge_zero (x : CH z.atInfinity 0) : read z q (closedPush z.edge 0 x) = 0 := by
  refine Projective.generated (z.raySource q) z.rayLine z.ray_charts 0
    ((read z q).ker.comap (closedPush z.edge 0)) ?_ x
  intro j hj t
  change read z q (closedPush z.edge 0 _) = 0
  rw [edge_power,read,evaluate_power _ _ _ (norm_plane z q) _ (by omega),if_neg (by omega)]

#print axioms edge_zero


/-- 無限遠に台を持つ任意の類を消し、各ベクトル束上の関係式を保つ。 -/
theorem descends :
    letI := open_plane z
    ∃ r : CH z.X 0 →+ CH z.Y 0, ∀ x, r (openChow z.affine 0 x) = read z q x := by
  have := open_plane z
  have : AlgebraicGeometry.IsNoetherian z.closure := source_noetherian _ (z.source q)
  have ker (x : CH z.closure 0) (hx : openChow z.affine 0 x = 0) : read z q x = 0 := by
    apply Infinity.boundary z.affine (read z q).ker _ x hx
    intro y hy
    obtain ⟨v,rfl⟩ := outside z y hy
    change read z q (prime 0 (z.edge v)) = 0
    rw [← show closedPush z.edge 0 (prime 0 v) = prime 0 (z.edge v) from closedPush_single _ _ _ _]
    exact edge_zero _ _ _
  have lift (y : CH z.X 0) : ∃ x, openChow z.affine 0 x = y := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨cl 0 (closedCycle z.affine a),?_⟩
    rw [openChow_cl]
    change cl 0 _ = cl 0 a
    apply congrArg (cl 0)
    ext t
    exact Finsupp.mapDomain_apply z.affine.isEmbedding.injective a t
  choose f hf using lift
  have eq (x : CH z.closure 0) : read z q (f (openChow z.affine 0 x)) = read z q x :=
    sub_eq_zero.mp (by rw [← map_sub]; exact ker _ (by rw [map_sub,hf,sub_self]))
  refine ⟨⟨⟨fun y => read z q (f y),?_⟩,?_⟩,eq⟩
  · exact ker _ (hf 0)
  · intro y w
    have h := eq (f y + f w)
    rw [map_add,hf,hf,map_add] at h
    exact h

#print axioms descends

end H4.Stacks433.EulerGeometry.Grass
end
