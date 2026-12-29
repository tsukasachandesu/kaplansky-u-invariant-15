import H4Work05Sixth
import H4SeedGrFaceCuts

/-! # 無限遠の旗と既選列の座標旗から六段の入力をまとめる -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

open H4.Work.T05.Infinity
open Compactification (closure projective center affine infinity)
open H4.LM

section
variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)
  [Flat (projective z)] [LocallyOfFinitePresentation (projective z)]
  [GeometricallyIntegral (projective z)]

/-- 無限遠の旗の最後の点が次数 1 なら、全空間の六回切断の規格化を兼ねる。 -/
def from_flags (norm : NormAt z) (H : AddMonoid.End (CH (closure z) 0)) (div : Divisors H)
    (supp : ∀ y : closure z, y ∈ Set.range (affine z) →
      ∃ c : H4.Generic.Cycles.Cycle (infinity z), (∀ v, c v ≠ 0 → edge z v ≤ y) ∧
        H (prime 0 y) = closedPush (edge z) 0 (cl 0 c))
    (faces : ∀ (x : z.Y) d, d < i.val →
      H (prime 0 (Compactification.Faces.point z x (d+1))) =
        prime 0 (Compactification.Faces.point z x d))
    (flag : ∀ {D : Scheme.{0}} [IsIntegral D] (r : D ⟶ z.Y) [IsClosedImmersion r],
      ∃ s : Slices (edge z) (p z) (liftWhole z hi (whole_kills z hi)) H r,
        residueDegree (projective z) (atGeneric z r (s.y 5)) = 1) : Geometry z hi where
  norm := norm
  H := H
  lift := whole_kills z hi
  flags := flags_of_slices (fun r => (flag r).elim fun s _ => ⟨s⟩)
  wholeCuts x := by
    have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (projective z)
    obtain ⟨D,r,hD,hr,rfl⟩ := H4.LM.existsIntegralClosure x
    obtain ⟨s,hs⟩ := flag r
    exact sixth_from_flag z r hi (whole_kills z hi) H div s hs
  planeCuts x := Compactification.Faces.plane_cuts z H x (faces x)
    (Compactification.Faces.cap_center z H supp x)
end

/-- 現行の fiber_inputs の第一引数。 -/
theorem principal (D : Family) : PrincipalDescent := fun i hi => (D i hi).kills

/-- 現行の fiber_inputs の第二引数。 -/
theorem higher (D : Family) (h : Comparison D) (i : I) (hi : i.val < 6) (_ : 0 < i.val) :
    Top (i:=i) (stage i.val hi.le) hi (Moments.chern (base D)) :=
  (laws D h i hi).2

#print axioms from_flags
#print axioms principal
#print axioms higher
end H4.Work.T05.OnFiber.Projective
end
