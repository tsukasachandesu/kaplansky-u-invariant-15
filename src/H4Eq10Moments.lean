import H4Eq10Polar
import H4TowerPlanePush

/-! # 閉部分に台をもつ偏極式を底へ押す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}

private theorem convolution {V : Type} [AddCommGroup V]
    (A : ℕ → AddMonoid.End V) (h : AddMonoid.End V) (e : V)
    {r n : ℕ} (hn : 3 ≤ n) (norm : Normalized A (r+n)) (j : ℕ) :
    (∑ i ∈ Finset.range 4, A (r+j+(n-i)) (normal h i e)) =
      whitneySum (fun i ↦ A (r+n+i)) (normal h) j e := by
  rw [whitneySum,AddMonoidHom.finsetSum_apply]
  conv_rhs => rw [← Finset.sum_range_reflect]
  let S := Finset.range 4 ∩ Finset.range (j+1)
  rw [← Finset.sum_subset (show S ⊆ Finset.range 4 from Finset.inter_subset_left),
    ← Finset.sum_subset (show S ⊆ Finset.range (j+1) from Finset.inter_subset_right)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [S,Finset.mem_inter,Finset.mem_range] at hi
    rw [show r+j+(n-i) = r+n+(j+1-1-i) by omega,show j-(j+1-1-i) = i by omega]
    rfl
  · intro i hi ne
    simp only [S,Finset.mem_inter,Finset.mem_range] at hi ne
    rw [normal_high h (i:=j-(j+1-1-i)) (by omega),mul_zero]
    rfl
  intro i hi ne
  simp only [S,Finset.mem_inter,Finset.mem_range] at hi ne
  exact norm.1 _ (by omega) _

variable {p : X ⟶ Spec (.of k)} [Smooth p] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]
    (A B : Source p) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth B.f] [GeometricallyIntegral B.f]
    (H : Line A.Y) (G : Line B.Y) (j : B.Y ⟶ A.Y) [IsClosedImmersion j]
    (eq : j ≫ₘ A.f = B.f)
    (hc : Nonempty (Cycles.Frames.FrameChange (frames G) (frames (H.pull j))))
    {r n : ℕ} (ca : Fiber.Charts p A.f (frames H) (r+n))
    (cb : Fiber.Charts p B.f (frames G) r)
    (q : QuasiProjective p) (L : Line X)

omit [AlgebraicGeometry.IsNoetherian X] in
include ca cb in
theorem generic_height : Order.coheight (j (genericPoint B.Y)) = (n : ℕ∞) := by
  have hk := Fiber.relative_dim A H ca
  have hl := Fiber.relative_dim B G cb
  apply (Low.codim_iff (A.f ≫ₘ p) _ n).mp
  unfold Corrected.pointCodim
  rw [ResidueHeight.height_image (A.f ≫ₘ p) j _ (by
    have e : residueDegree j (genericPoint B.Y) = 1 := residueDegree_closed j _
    rw [e]; decide)]
  unfold A4.RelativeDim at hk hl
  omega

omit [IsIntegral X] in
private theorem normal_pull (i : ℕ) (x : CH X 8) :
    normal (c₁ A 8 (L.pull A.f)) i (pullB A 8 x) =
    pullB A 8 (normal (first L q 8) i x) := by
  change weight i • (c₁ A 8 (L.pull A.f) ^ i) (pullB A 8 x) =
    pullB A 8 (weight i • (first L q 8 ^ i) x)
  rw [map_nsmul,pull_power]

include ca cb eq hc in
/-- 支持係数は最低次数の式を各モーメントに適用して消去する。 -/
theorem moments (hn : 3 ≤ n)
    (supp : ∃ m : ℤ, (∑ i ∈ Finset.range 4,
      (c₁ A 8 H ^ (n-i)) (normal (c₁ A 8 (L.pull A.f)) i (prime 8 (genericPoint A.Y)))) =
        m • prime 8 (j (genericPoint B.Y))) (i : ℕ) :
    seriesAt 8 B G r i (prime 8 (genericPoint X)) =
      whitneySum (seriesAt 8 A H (r+n)) (normal (first L q 8)) i (prime 8 (genericPoint X)) := by
  have := source_noetherian p A
  have := source_noetherian p B
  obtain ⟨m,hm⟩ := supp
  have hp : closedPush j 8 (prime 8 (genericPoint B.Y)) =
      prime 8 (j (genericPoint B.Y)) := closedPush_single j 8 _ 1
  rw [← hp] at hm
  let x := prime 8 (genericPoint X)
  have power (s : ℕ) :
      whitneySum (seriesAt 8 A H (r+n)) (normal (first L q 8)) s x =
        m • seriesAt 8 B G r s x := by
    rw [← convolution (momAt 8 A H) _ _ hn (normalized_at 8 A H ca.fibers)]
    change (∑ l ∈ Finset.range 4,
      sendAt 8 A ((c₁ A 8 H ^ (r+s+(n-l))) (pullB A 8 (normal (first L q 8) l x)))) =
        m • sendAt 8 B ((c₁ B 8 G ^ (r+s)) (flatPull B.f 8 (prime 8 (genericPoint X))))
    rw [flatPull_top,← Plane.send_closed A B H G j eq hc,← map_zsmul,← map_zsmul,← hm,
      map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [← normal_pull,pow_add]
    have h : pullB A 8 x = prime 8 (genericPoint A.Y) := flatPull_top A.f 8
    rw [h]
    rfl
  have base := power 0
  simp only [whitneySum,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.sub_zero,normal_zero,mul_one,
    seriesAt,Nat.add_zero,(normalized_at 8 A H ca.fibers).2,(normalized_at 8 B G cb.fibers).2] at base
  rw [power,← map_zsmul,← base]

#print axioms moments
end H4.Stacks433.Eq10
end
