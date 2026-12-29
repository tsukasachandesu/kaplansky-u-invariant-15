import H4LinesWeight
import H4Work05Homogeneous

/-! # 積の整数 Chow 群を同じ余次元の超平面の語で生成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Work.T05 H4.Generic.Cycles.Frame

def groundClass (A : Tuple n) := prime 0 (genericPoint A.Y)

def axes (A : Tuple n) (l : List (Fin n)) := (l.map (axis A)).prod

variable {n : ℕ} (A : Tuple n)

theorem axes_cons (i : Fin n) (l : List (Fin n)) (x : CH A.Y 0) :
    axes A (i::l) x = axis A i (axes A l x) := by
  rw [axes,List.map_cons,List.prod_cons]
  rfl

theorem axes_tail (l : List (Fin n)) :
    axes (more A) (l.map Fin.succ) (groundClass (more A)) =
      pullB (ambient A) 0 (axes A l (groundClass A)) := by
  induction l with
  | nil =>
    have := source_noetherian _ (ambient A)
    exact (flatPull_top (ambient A).f 0).symm
  | cons i l ih =>
    rw [List.map_cons,axes_cons,ih,axis_tail,axes_cons]
    unfold axis
    rw [← Work.T04.first_asLine]
    exact (Euler.pull_first A.qp (ambient A) _ 0 _).symm

theorem axes_head (r : ℕ) (l : List (Fin n)) :
    axes (more A) (List.replicate r 0 ++ l.map Fin.succ) (groundClass (more A)) =
      (hOp A 0 ^ r) (pullB (ambient A) 0 (axes A l (groundClass A))) := by
  induction r with
  | zero => exact axes_tail A l
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,axes_cons,axis_head,ih,pow_succ']; rfl

theorem generated_axes (n : ℕ) (N : AddSubgroup (CH (spaces n).Y 0))
    (gen : ∀ l, axes (spaces n) l (groundClass (spaces n)) ∈ N)
    (x : CH (spaces n).Y 0) : x ∈ N := by
  induction n with
  | zero =>
    change CH pt 0 at x
    obtain ⟨z,rfl⟩ := cl_surj 0 x
    apply Low.of_primes N z
    intro a _
    have h : a = genericPoint pt := Subsingleton.elim (α:=↥pt) _ _
    rw [h]
    exact gen []
  | succ n ih =>
    let A := spaces n
    have := source_noetherian _ (ambient A)
    apply Projective.generated_zero (ambient A) (hyper A) (atlas A) N _ x
    intro r _ t
    apply ih (N.comap ((hOp A 0 ^ r).comp (pullB (ambient A) 0))) _ (prime 0 t)
    intro l
    change (hOp A 0 ^ r) (pullB (ambient A) 0 (axes A l (groundClass A))) ∈ N
    rw [← axes_head]
    exact gen _

theorem axes_degree (l : List (Fin n)) :
    axes A l (groundClass A) ∈ degree A.Y 0 l.length := by
  induction l with
  | nil =>
    have h : Order.coheight (genericPoint A.Y) = (0 : ℕ) := by
      rw [Nat.cast_zero]; exact Order.coheight_eq_zero.mpr fun x _ => genericPoint_specializes x
    exact ⟨_,Low.single_hom h,rfl⟩
  | cons i l ih =>
    rw [axes_cons,List.length_cons]
    exact (Work.T04.Hyperplane.bundle (A.proj i)).cap_mem 0 (Work.T04.kills A.qp _ _)
      (Low.graded_of_finiteType A.p) ih

theorem homogeneous_axes (n d : ℕ) (N : AddSubgroup (CH (spaces n).Y 0))
    (gen : ∀ l : List (Fin n), l.length = d → axes (spaces n) l (groundClass (spaces n)) ∈ N)
    {x : CH (spaces n).Y 0} (hx : x ∈ degree (spaces n).Y 0 d) : x ∈ N := by
  let g := uniform_of_dimension_formula (Low.graded_of_finiteType (spaces n).p)
  have h : projectCH g 0 d x ∈ N := by
    apply generated_axes n (N.comap (projectCH g 0 d)) _ x
    intro l
    change projectCH g 0 d (axes (spaces n) l (groundClass (spaces n))) ∈ N
    rw [Weight.project_on_degree _ _ _ (axes_degree _ _)]
    split
    · exact gen l ‹_›
    · exact N.zero_mem
  rwa [projectCH_fix g hx] at h

#print axioms homogeneous_axes
end H4.Stacks433.EulerGeometry.Lines
end
