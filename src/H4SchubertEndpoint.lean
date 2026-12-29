import H4SchubertCoordinate
import H4IncidenceDescent
import H4Endpoint
import H4Truncated

/-!
# Construction of the terminal witness from ordinary Schubert coordinates

The geometric inputs describe the split chart and ordinary Schubert basis.
The coefficient of v² on birational generators is a consequence of the
truncation map and of the comparison on ordinary cycles.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.BaseChange
open H4.Orthogonal.BigCell H4.Orthogonal.BigCell.Schubert
open _root_.Kaplansky
namespace Kap15.LowFlag.Reduction
set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] {Y V : Scheme.{0}} {q : Y ⟶ Spec (.of F)}

/-- Universal quotient, ordinary Schubert representatives and descent of
principal relations under the splitting map. -/
structure SplitGeometry (q : Y ⟶ Spec (.of F)) (z : Fin 15 → F) where
  K : Type
  [field : Field K]
  W : Scheme.{0}
  [noeth : AlgebraicGeometry.IsNoetherian W]
  [integral : IsIntegral W]
  π : W ⟶ Spec (.of K)
  [ft : LocallyOfFiniteType π]
  j : affine 5 K ⟶ W
  [chart : IsOpenImmersion j]
  baseChart : CategoryStruct.comp j π = chartBase K
  geometry : Realization j 15
  s : W ⟶ Y
  [flat : Flat s]
  [finiteFiber : LocallyQuasiFinite s]
  rational : RationalChart geometry s q z
  schubert : SplitBasis geometry
  pull_principal : ∀ t, Principal t → pullCycle s t ∈ relations W 8

attribute [instance] SplitGeometry.field SplitGeometry.noeth SplitGeometry.integral
  SplitGeometry.ft SplitGeometry.chart SplitGeometry.flat SplitGeometry.finiteFiber

namespace SplitGeometry
variable {z : Fin 15 → F} (G : SplitGeometry q z)

def pull : CH Y 8 →+ CH G.W 8 :=
  QuotientAddGroup.map _ _ (pullCycle G.s) (by
    apply (AddSubgroup.closure_le _).mpr
    intro t ht
    change pullCycle G.s t ∈ relations G.W 8
    rcases ht with h | ⟨v,rfl⟩
    · exact G.pull_principal t h
    · exact AddSubgroup.subset_closure (Or.inr ⟨pullCycle G.s v,map_zsmul _ _ _⟩))

def onSplit : CH G.W 8 →+ ZMod 8 :=
  G.schubert.coefficient (uniform_of_dimension_formula (Low.graded_of_finiteType G.π))

def c8 : CH Y 8 →+ ZMod 8 := G.onSplit.comp G.pull

theorem c8_prime (x : Y) : G.c8 (prime 8 x) =
    G.onSplit (cl 8 (pullCycle G.s (Finsupp.single x 1))) := rfl

theorem incidence_value :
    G.c8 (prime 8 (G.s (G.j (incidencePt 5 G.K)))) = 1 := by
  rw [c8_prime,(G.geometry.split_point G.s G.rational.flags).2]
  exact G.schubert.incidence _

end SplitGeometry

open scoped H4.LM.Truncated

variable [IsIntegral Y] [LocallyOfFiniteType q] {A E L : Type} [AddCommGroup A]
  [Module (ZMod 8) A] {M : Corrected q A} {base : E → Coeff} {red₀ : E → Two V}
  {coord : L → Coeff} {r : Two V →+ Two Y} (d : Reduction M base red₀ coord r)
  {z : Fin 15 → F} (G : SplitGeometry q z)

/-- Compatibility of the given reduction with the concrete truncated theory.
For the concrete carrier the comparison map is the identity. -/
structure InTruncation where
  terms : Truncated.Terms q
  forget : A →+ Truncated.Carrier Y
  gen : ∀ t, forget (M.gen t) = (Truncated.corrected terms).gen t
  shift : ∀ x, forget (M.v x) = (Truncated.corrected terms).v (forget x)
  a : CH Y 8 →+ ZMod 8
  b : CH Y 8 →+ ZMod 8
  read : d.read = (Truncated.read a b G.c8).comp forget

def endpointOfSchubert (h : d.InTruncation G) : d.Endpoint where
  K := G.K
  W := G.W
  j := G.j
  geometry := G.geometry
  π := G.π
  baseChart := G.baseChart
  s := G.s
  flags := G.rational.flags
  pair := G.onSplit
  intersect := G.schubert.intersection _ G.π G.baseChart
  top := by
    intro t ht hd
    rw [h.read,AddMonoidHom.comp_apply,h.shift,h.shift,h.gen]
    exact Truncated.top h.terms h.a h.b G.c8 G.s G.onSplit
      (fun x _ => G.c8_prime x) t ht hd

theorem point_of_schubert (h : d.InTruncation G) : ∃ x, same (coord x) ⟨0,0,1⟩ :=
  d.point (d.endpointOfSchubert G h)

def concrete {u : Truncated.Terms q}
    (D : Reduction (Truncated.corrected u) base red₀ coord r)
    (a b : CH Y 8 →+ ZMod 8) (he : D.read = Truncated.read a b G.c8) :
    D.InTruncation G where
  terms := u
  forget := AddMonoidHom.id _
  gen _ := rfl
  shift _ := rfl
  a := a
  b := b
  read := he

#print axioms SplitGeometry.incidence_value
#print axioms endpointOfSchubert
#print axioms point_of_schubert
end Kap15.LowFlag.Reduction
end
