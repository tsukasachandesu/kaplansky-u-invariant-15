import H4SchubertTest

/-!
# From geometric intersections to the coefficient of E₈

Use the ordinary Schubert basis in degree eight. No intersection numbers
or comparisons with the coefficients of the corrected theory are supplied.
The raw product is evaluated only on the chosen Schubert representatives.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Orthogonal.BigCell.Schubert
set_option maxHeartbeats 600000
open scoped Classical

variable {K : Type} [Field K] {W : Scheme.{0}} {j : affine 5 K ⟶ W}
    (d : Realization j 15)

structure SplitBasis where
  pt : Shape → W
  supports : ∀ p, Represents d p (pt p)
  expand : ↥(degree W 8 8) ≃+ (Shape →₀ ZMod 8)
  basic : ∀ p, (expand.symm (Finsupp.single p 1)).val = prime 8 (pt p)

namespace SplitBasis
variable {d} (b : SplitBasis d) (g : UniformCovers W)

def graded (x : CH W 8) : ↥(degree W 8 8) :=
  ⟨projectCH g 8 8 x,projectCH_mem g 8 8 x⟩

def coefficient : CH W 8 →+ ZMod 8 where
  toFun x := b.expand (graded g x) row
  map_zero' := by rw [show graded g 0 = 0 from Subtype.ext (map_zero _),map_zero]; rfl
  map_add' x y := by
    rw [show graded g (x+y) = graded g x + graded g y from Subtype.ext (map_add _ _ _),
      map_add,Finsupp.add_apply]

theorem on_basis (p : Shape) :
    b.coefficient g (prime 8 (b.pt p)) = if p = row then 1 else 0 := by
  let z := b.expand.symm (Finsupp.single p 1)
  have h : graded g (prime 8 (b.pt p)) = z := by
    rw [← b.basic p]
    exact Subtype.ext (projectCH_fix g z.property)
  change b.expand (graded g (prime 8 (b.pt p))) row = _
  rw [h]
  simp [z,Finsupp.single_apply]

theorem incidence :
    b.coefficient g (prime 8 (j (incidencePt 5 K))) = 1 := by
  rw [← rep_row d (b.supports row),on_basis,if_pos rfl]

variable [AlgebraicGeometry.IsNoetherian W] [IsOpenImmersion j]
    (π : W ⟶ Spec (.of K)) (e : j ≫ π = chartBase K)
include e

theorem on_representative (p : Shape) :
    b.coefficient g (prime 8 (b.pt p)) = testCycle j π (Finsupp.single (b.pt p) 1) :=
  (b.on_basis g p).trans (delta d π e (b.supports p)).symm

theorem comparison (a : Shape →₀ ℤ) :
    b.coefficient g (cl 8 (Finsupp.mapDomain b.pt a)) =
      testCycle j π (Finsupp.mapDomain b.pt a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add,map_add,map_add,map_add,hx,hy]
  | single p t =>
    rw [Finsupp.mapDomain_single,cl_single,map_zsmul,on_representative b g π e,← map_zsmul]
    simp [Finsupp.smul_single]

theorem intersection :
    b.coefficient g (prime 8 (j (incidencePt 5 K))) =
    testCycle j π (Finsupp.single (j (incidencePt 5 K)) 1) := by
  rw [← rep_row d (b.supports row)]
  exact b.on_representative g π e row

end SplitBasis
#print axioms SplitBasis.intersection
#print axioms SplitBasis.comparison
end H4.Orthogonal.BigCell.Schubert
end
