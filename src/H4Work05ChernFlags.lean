import H4SeedGrHyperplane
import H4SeedGrProjectiveQP
import H4Work05FromFlags

/-! # 六段の射影閉包における実際の O(1) の作用 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.Work.T05.Infinity
open Compactification (closure projective affine whole O1 hyperplane qp_six)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

section
variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)
    (qp : H4.LM.QuasiProjective (Compactification.baseMapToField z))
    {D : Scheme.{0}} [IsIntegral D] (r : D ⟶ z.Y) [IsClosedImmersion r]

/-- 最初の切断を無限遠の D 上に移せる。D 上での一般次数はここでは仮定しない。 -/
theorem first_over (kill : Kills (vertical z hi)) :
    ∃ α : CH (total r (p z)) 0, intoClosure (edge z) (p z) r α =
      hyperplane z qp (liftWhole z hi kill (prime 0 (r (genericPoint D)))) := by
  have := (rankTotal z hi).integral
  let x := r (genericPoint D)
  have inside : whole z hi x ∈ Set.range (affine z) := ⟨liftPoint (q i z) x,rfl⟩
  obtain ⟨c,hc,e⟩ := Compactification.support z qp _ inside
  let j := pullback.snd r (p z)
  let d := Finsupp.comapDomain.addMonoidHom j.isEmbedding.injective c
  have eq : closedCycle j d = c := by
    ext v
    by_cases h : v ∈ Set.range j
    · obtain ⟨w,rfl⟩ := h
      exact closedCycle_apply j d w
    rw [closedCycle_outside j d v h]
    symm
    by_contra ne
    apply h
    rw [show j = pullback.snd r (p z) from rfl,Scheme.Pullback.range_snd]
    have le : projective z (edge z v) ≤ projective z (whole z hi x) :=
      Specializes.map (hc v ne) (projective z).continuous
    rw [Compactification.whole_over] at le
    exact closed_specializations r (x:=genericPoint D) le
  refine ⟨cl 0 d,?_⟩
  rw [liftWhole,descend_prime,vertical,e,intoClosure,AddMonoidHom.comp_apply]
  have w : closedPush j 0 (cl 0 d) = cl 0 c := (closedPush_mk j 0 d).trans (congrArg (cl 0) eq)
  exact congrArg (closedPush (edge z) 0) w

omit [IsIntegral D] in
/-- 無限遠上の制限束の作用は閉順像と可換である。 -/
theorem cap_over :
    ∃ cap : AddMonoid.End (CH (total r (p z)) 0), ∀ v,
      intoClosure (edge z) (p z) r (cap v) =
        hyperplane z qp (intoClosure (edge z) (p z) r v) := by
  let j := pullback.snd r (p z) ≫ edge z
  have := Hironaka.isNoetherian_of_locallyOfFiniteType j
  have q' : H4.LM.QuasiProjective (j ≫ Compactification.baseMapToField z) := by
    obtain ⟨n,u,hu,e⟩ := qp
    exact ⟨n,j ≫ u,inferInstance,by rw [Category.assoc,e]⟩
  refine ⟨H4.Work.T04.first ((O1 z).pull j) 0 q',fun v => ?_⟩
  simp only [intoClosure,AddMonoidHom.comp_apply,← closedPush_comp]
  exact H4.Work.T04.first_closedPush qp (O1 z) 0 j q' v
end

section
variable (i : I) (hi : i.val < 6)
abbrev sixHyperplane := hyperplane (stage i.val hi.le) (qp_six i hi)

variable [Flat (projective (stage i.val hi.le))] [LocallyOfFinitePresentation (projective (stage i.val hi.le))]
  [GeometricallyIntegral (projective (stage i.val hi.le))]

/-- 超平面作用、台、次元の入力を除いた from_flags。 -/
def from_hyperplane (norm : NormAt (stage i.val hi.le))
    (faces : ∀ (x : (stage i.val hi.le).Y) d, d < i.val →
      (sixHyperplane i hi) (prime 0 (Compactification.Faces.point (stage i.val hi.le) x (d+1))) =
        prime 0 (Compactification.Faces.point (stage i.val hi.le) x d))
    (flag : ∀ {D : Scheme.{0}} [IsIntegral D] (r : D ⟶ (stage i.val hi.le).Y) [IsClosedImmersion r],
      ∃ s : Slices (edge (stage i.val hi.le)) (p (stage i.val hi.le)) (liftWhole (stage i.val hi.le) hi (whole_kills (stage i.val hi.le) hi)) (sixHyperplane i hi) r,
        residueDegree (projective (stage i.val hi.le)) (atGeneric (stage i.val hi.le) r (s.y 5)) = 1) : Geometry (stage i.val hi.le) hi := by
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (projective (stage i.val hi.le))
  exact from_flags (stage i.val hi.le) hi norm (sixHyperplane i hi) (first_divisors (qp_six i hi) (O1 (stage i.val hi.le)))
    (Compactification.support (stage i.val hi.le) (qp_six i hi)) faces flag
end

#print axioms first_over
#print axioms cap_over
#print axioms from_hyperplane
end H4.Work.T05.OnFiber.Projective
end
