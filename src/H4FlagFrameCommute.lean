import H4Work06ToddIntersection

/-! # 点付き自明化の第一 Chern 作用は可換
各点 z の自明化を基準にして、通常の遷移関数を LM の局所枠に変換する。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Work.T04
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X : Scheme.{0}} (L : Frames X)

def localUnit (i : X) : H4.LM.Frames X := fun z =>
  if h : z ∈ L.U i then
    Units.map (X.presheaf.germ (L.U z ⊓ L.U i) z ⟨L.mem z,h⟩).hom (L.transition z i)
  else 1

theorem fraction (i j z : X) (hi : z ∈ L.U i) (hj : z ∈ L.U j) :
    (localUnit L i z / localUnit L j z).val =
      X.presheaf.germ (L.U j ⊓ L.U i) z ⟨hj,hi⟩ (L.transition j i).val := by
  let u : (X.presheaf.stalk z)ˣ := Units.map (X.presheaf.germ (L.U j ⊓ L.U i) z ⟨hj,hi⟩).hom (L.transition j i)
  suffices localUnit L i z / localUnit L j z = u from congrArg Units.val this
  rw [div_eq_iff_eq_mul,mul_comm]
  apply Units.ext
  simp only [localUnit,dif_pos hi,dif_pos hj,Units.val_mul]
  exact (L.cocycle z j i z (L.mem z) hj hi).symm

def asLine : H4.LM.Line X where
  chart := L.U
  mem := L.mem
  frame := localUnit L
  regular i j z hi hj := by
    constructor
    · refine ⟨L.U j ⊓ L.U i,⟨hj,hi⟩,(L.transition j i).val,fun w h => ?_⟩
      exact (fraction L i j w h.2 h.1).symm
    · refine ⟨L.U i ⊓ L.U j,⟨hi,hj⟩,(L.transition i j).val,fun w h => ?_⟩
      simp only [Pi.div_apply,inv_div]
      exact (fraction L j i w h.2 h.1).symm

variable {k : Type} [Field k] [Infinite k] [AlgebraicGeometry.IsNoetherian X]
  {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (qp : H4.LM.QuasiProjective p) (m : ℤ)

theorem first_asLine : T06.first (asLine L) qp m = first L m qp := by
  unfold T06.first
  apply ext_prime
  intro x
  rw [first_prime,first_prime]
  refine Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ _ _
  intro y z h
  rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,T06.ratio]
  exact (fraction L y z y (L.mem y) (h.mem_open (L.U z).isOpen (L.mem z))).symm

theorem frames_commute (M : Frames X) : Commute (first L m qp) (first M m qp) := by
  rw [← first_asLine,← first_asLine M]
  exact T06.first_commute qp m _ _

#print axioms frames_commute
end H4.Work.T04
end
