import H4SurfaceHyperplane
import H4Work05ChernDivisors
import H4SeedGrFaceCuts

/-! # O(1) の切断 X₀ と無限遠のサイクル -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {i : I} {a : Level i.val} (z : StageOver a)

open H4.Work.T04.Hyperplane

abbrev homogeneous : closure z ⟶ H4.LM.projectiveSpace Symmetric.F 15 :=
  (embed z).imageι ≫ pullback.snd (field i z) (H4.LM.projectiveMap Symmetric.F 15)

abbrev O1 := bundle (homogeneous z)
abbrev X0 : (O1 z).Section := sectionAt (homogeneous z) 0

theorem in_chart (y : totalSpace i z) : affine z y ∈ H4.Work.T04.Hyperplane.patch (homogeneous z) 0 := by
  let v := intoAffine (q i z) (t i z ≫ pullback.snd a.s.π Taut.bundle)
  have eq : (affine z ≫ homogeneous z) = v ≫ Box.point (field i z) ≫ Box.ι Symmetric.F := by
    rw [affine,homogeneous,← Category.assoc,Scheme.Hom.toImage_imageι,embed,Box.affine,
      Category.assoc,Category.assoc,Box.patch,pullback.lift_snd,
      Box.right,Box.tab,pullback.lift_snd_assoc]
  exact ⟨Box.point (field i z) (v y),congrArg (fun f : totalSpace i z ⟶ H4.LM.projectiveSpace Symmetric.F 15 => f y) eq.symm⟩

theorem unit_affine (y : closure z) (hy : y ∈ Set.range (affine z)) : IsUnit ((X0 z).eqn y) := by
  obtain ⟨u,rfl⟩ := hy
  exact (nonvanishing _ _ _).mpr (in_chart z u)

theorem at_infinity (y : closure z) (hy : y ∈ Set.range (affine z)) :
    ∃ c : H4.Generic.Cycles.Cycle (infinity z), (∀ v, c v ≠ 0 → boundary z v ⋖ y) ∧
      (O1 z).firstPrime 0 y = closedPush (boundary z) 0 (cl 0 c) := by
  let h := unit_affine z y hy
  let D := (X0 z).data y h
  let c := Finsupp.comapDomain.addMonoidHom (boundary z).isEmbedding.injective D.cycle
  have rep : closedCycle (boundary z) c = D.cycle := by
    ext w
    by_cases hw : w ∈ Set.range (boundary z)
    · obtain ⟨u,rfl⟩ := hw
      rw [closedCycle_apply]; rfl
    have u := unit_affine z w (not_not.mp (mt (outside_iff z w).mp hw))
    rw [closedCycle_outside _ _ _ hw]
    by_cases e : w ⋖ y
    · rw [D.atPoint e]
      have one : Ideal.span {D.eqn w} = ⊤ := Ideal.span_singleton_eq_top.mpr u
      simp [colength,one]
    · rw [D.away e]
  refine ⟨c,fun v hv => Classical.byContradiction fun he => hv (D.away he),?_⟩
  rw [← (O1 z).firstPrime_eq 0 (X0 z) h]
  change cl 0 D.cycle = closedPush (boundary z) 0 (cl 0 c)
  exact (congrArg (cl 0) rep).symm.trans (closedPush_mk (boundary z) 0 c).symm

abbrev baseMapToField := projective z ≫ field i z
variable (h : H4.LM.QuasiProjective (baseMapToField z))

def hyperplane (q : H4.LM.QuasiProjective (baseMapToField z)) : AddMonoid.End (CH (closure z) 0) :=
  H4.Work.T04.first (O1 z) 0 q

theorem support (y : closure z) (hy : y ∈ Set.range (affine z)) :
    ∃ c : H4.Generic.Cycles.Cycle (infinity z), (∀ v, c v ≠ 0 → boundary z v ≤ y) ∧
      hyperplane z h (prime 0 y) = closedPush (boundary z) 0 (cl 0 c) := by
  obtain ⟨c,hc,e⟩ := at_infinity z y hy
  exact ⟨c,fun v hv => (hc v hv).1.le,(H4.Work.T04.first_prime _ _ _ _).trans e⟩

theorem hyperplane_center (x : z.Y) : hyperplane z h (prime 0 (center z x)) = 0 :=
  Faces.cap_center z _ (support z h) x

#print axioms at_infinity
#print axioms hyperplane_center
end H4.Work.T05.OnFiber.Compactification
end
