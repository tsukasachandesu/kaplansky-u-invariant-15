import H4LinesRootPull
import H4LinesRootFrame
import H4EulerComparison
import H4SeedPull

/-! # 独立六直線の開集合での六根と係数の余次元 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.Rays
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Stacks433.Two H4.Work.T04.Hyperplane
attribute [local instance] smooth_root gi_root

abbrev C (k : ℕ) := rankSix Universal.sub k

theorem span_degree (A : Tuple 6) {d : ℕ} {x : CH Gr.scheme 0}
    (hx : x ∈ degree Gr.scheme 0 d) : spanPull A 0 x ∈ degree (D A) 0 d := by
  rw [spanPull,AddMonoidHom.comp_apply,pull_flat]
  have p : flatPull (root 6) 0 x ∈ degree (tower 6).Y 0 d :=
    by
      obtain ⟨z,hz,rfl⟩ := hx
      apply Low.of_primes ((degree (tower 6).Y 0 d).comap (flatPull (root 6) 0)) z
      intro y hy
      change flatPull (root 6) 0 (prime 0 y) ∈ degree (tower 6).Y 0 d
      rw [flatPull_prime]
      exact ⟨_,Low.single_hom (Low.lift_dim (root 6) (Flag.conditions_of_geometricallyReduced _)
        (Low.graded_of_finiteType (ground 6)) (hz y hy)),rfl⟩
  obtain ⟨z,hz,ez⟩ := p
  rw [← ez]
  refine ⟨Low.onOpen (inclusion A) z,?_,rfl⟩
  intro t ht
  rw [← flat_preimmersion_height (inclusion A) t]
  exact hz _ ht

theorem C_degree (k : ℕ) {d : ℕ} {x : CH Gr.scheme 0} (hx : x ∈ degree Gr.scheme 0 d) :
    C k x ∈ degree Gr.scheme 0 (d+k) := by
  by_cases h : k = 0
  · subst k
    exact hx
  rw [C,rankSix,if_neg h]
  split
  · exact Universal.act_degree Gr.structureMap Universal.tautological 0 k hx
  · exact AddSubgroup.zero_mem _

theorem step (A : Tuple 6) (i : Fin 6) (k : ℕ) (x : CH Gr.scheme 0) :
    openChow (inclusion A) 0 (flatPull (ray 6 i) 0 ((c₁ B 0 line ^ k) (pullB B 0 x))) =
    (coordOp (qpD A) (j A ≫ₘ A.proj i) 0 ^ k) (spanPull A 0 x) := by
  have h : inclusion A ≫ₘ ray 6 i ≫ₘ dir = j A ≫ₘ A.proj i := by
    rw [← forget_proj A,← Category.assoc,direction_eq]
  rw [line_eq,coord_flat B.qp (tower 6).qp,ray_pull,
    coord_open (tower 6).qp (qpD A),h]
  rfl

/-- 同じ整数 Chow 類 x に対し、六本の射影のどれを選んでも Euler 式が成立。 -/
theorem six_roots (A : Tuple 6) (i : Fin 6) (x : CH Gr.scheme 0) :
    ∑ k ∈ Finset.range 7,
      (coordOp (qpD A) (j A ≫ₘ A.proj i) 0 ^ (6-k)) (spanPull A 0 (C k x)) = 0 := by
  have e := congrArg ((openChow (inclusion A) 0).comp (flatPull (ray 6 i) 0))
    (Universal.euler_six x)
  rw [map_sum,map_zero] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro k _
  exact (step A i (6-k) (C k x)).symm

#check six_roots
#print axioms span_degree
#print axioms C_degree
#print axioms six_roots
end H4.Stacks433.EulerGeometry.Lines.Rays
end
