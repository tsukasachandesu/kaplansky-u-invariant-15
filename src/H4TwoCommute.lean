import H4TwoAction
import H4TwoModWords
import H4EighthComplex
import H4EighthIntegral
import H4FlagFrameCommute

/-! # 一般ファイバーの商束作用を同じ射影閉包のモーメントで表す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T05.OnFiber.Projective
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Stacks433.B H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Gr in
private theorem smooth_taut : Smooth Taut.bundle := by
  apply IsZariskiLocalAtTarget.of_openCover cover
  intro i
  change Smooth (pullback.snd Taut.bundle (cover.f i))
  have b := (Taut.locally i).flip
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=@Smooth) b.isoPullback.hom,
    b.isoPullback_hom_snd]
  apply MorphismProperty.of_isPullback (P:=@Smooth)
    (AffineSpace.isPullback_map (n:=U) (cover.X i).toSpecΓ)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=@Smooth)
    (AffineSpace.SpecIso U Γ(cover.X i, ⊤)).inv,AffineSpace.SpecIso_inv_over]
  apply (HasRingHomProperty.Spec_iff (P:=@Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr
    (show Algebra.Smooth Γ(cover.X i, ⊤) (MvPolynomial U Γ(cover.X i, ⊤)) from
      ⟨inferInstance,inferInstance⟩)

/-- アフィン部分も無限遠も、同じベクトル束の開集合で覆える。 -/
theorem smooth_closure {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6) :
    Smooth (Compactification.projective z) := by
  have := smooth_taut
  have : Smooth (OnFiber.q i z) := by infer_instance
  choose T p v k hp hv hx e _ using Compactification.Chart.atlas z hi
  let U : Compactification.closure z → (Compactification.closure z).Opens :=
    fun x => (p x).opensRange
  have cover : ⨆ x, U x = ⊤ := by
    apply top_le_iff.mp
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩
  have : IsZariskiLocalAtSource (@Smooth.{0}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth.{0}) RingHom.Smooth inferInstance
  apply IsZariskiLocalAtSource.of_iSup_eq_top U cover
  intro x
  let m := IsOpenImmersion.lift (p x) (U x).ι (by rw [Scheme.Opens.range_ι]; exact le_rfl)
  have h : (m ≫ p x) = (U x).ι := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion m := by unfold m; infer_instance
  rw [← h,Category.assoc,← e]
  infer_instance

section
open Eighth.ComplexModel (π₀ qp₀)
open Work.T06 (moment moment_commute c₁ pullB flatPull flatPull_prime)
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
local instance : Smooth π₀ :=
  smooth_closure (i:=0) (a:=H4.Work.T05.start) firstStage (by decide)
local instance : GeometricallyIntegral π₀ :=
  Compactification.Chart.integral (i:=0) (a:=H4.Work.T05.start) firstStage (by decide)

namespace Six

def space : Source Gr.scalar where
  Y := Compactification.closure (i:=0) firstStage
  f := π₀
  integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian π₀
  qp := qp₀

instance : Smooth space.f := inferInstanceAs (Smooth π₀)
instance : GeometricallyIntegral space.f := inferInstanceAs (GeometricallyIntegral π₀)
local instance : AlgebraicGeometry.IsNoetherian space.Y := source_noetherian _ space
abbrev line : Line space.Y := Work.T04.asLine (Compactification.O1 (i:=0) firstStage)

theorem dimension : A4.RelativeDim space 6 := by
  have e : Compactification.whole (i:=0) firstStage (by decide) (genericPoint Gr.fiber) =
      genericPoint space.Y := by
    rw [whole_lift]
    have h : genericPoint space.Y ≤ Flag.liftPoint π₀ (genericPoint Gr.fiber) :=
      (Flag.le_lift π₀ _ _).mpr (genericPoint_specializes _)
    exact (Specializes.antisymm h (genericPoint_specializes _)).eq
  have d := Compactification.whole_dim (i:=0) firstStage (by decide) (genericPoint Gr.fiber)
  rw [e] at d
  exact d

private theorem hyper_eq : firstGeometry.data.H = A3.hyper space line 0 := by
  have e : firstGeometry.data.H = Compactification.hyperplane (i:=0) firstStage
      (Compactification.qp_six 0 (by decide)) := rfl
  rw [e,Compactification.hyperplane,A3.hyper_eq,c₁,line,Work.T04.first_asLine]

private theorem pull_eq : firstGeometry.data.L = pullB space 0 := by
  apply ext_prime
  intro x
  change liftWhole (i:=0) firstStage (by decide) firstGeometry.lift (prime 0 x) =
    flatPull space.f 0 (prime 0 x)
  rw [liftWhole,descend_prime,flatPull_prime]
  exact congrArg (prime 0) (whole_lift (i:=0) firstStage (by decide) x)

theorem quotient_cut (j : ℕ) (z : CH Gr.fiber 0) :
    Q j z = properPush space.f (Work.T03.descend Gr.scalar space) 0
      ((c₁ space 0 line ^ (6+j)) (pullB space 0 z)) := by
  unfold Q
  rw [quotient_eq_segre]
  change firstGeometry.data.push
    ((firstGeometry.data.H ^ (6+j)) (firstGeometry.data.L z)) = _
  rw [hyper_eq,pull_eq,A3.hyper_eq]; rfl
end Six

open Six
local instance : AlgebraicGeometry.IsNoetherian space.Y := source_noetherian _ space
local notation "ν" => Work.T03.principal_norm Gr.scalar space.f
local notation "μ" => moment space ν line

theorem quotient_moment (j : ℕ) (z : CH Gr.fiber 0) :
    reduce 8 (Q j z) = μ (6+j) (reduce 8 z) := by
  suffices (reduce 8).comp (Q j) = (μ (6+j)).comp (reduce 8) from
    DFunLike.congr_fun this z
  apply ext_prime
  intro x
  rw [AddMonoidHom.comp_apply,quotient_cut,← A3.hyper_eq]
  change reduce 8 (properPush space.f (Work.T03.descend Gr.scalar space) 0
    ((A3.hyper space line 0 ^ (6+j)) (flatPull space.f 0 (prime 0 x)))) =
    properPush space.f (Work.T03.descend Gr.scalar space) 8
      ((c₁ space 8 line ^ (6+j)) (flatPull space.f 8 (prime 8 x)))
  rw [flatPull_prime,flatPull_prime,← A3.hyper_eq,A3.power_reduce space line 8,properPush_reduce]

theorem quotient_commute_eight (i j : ℕ) (z : CH Gr.fiber 0) :
    reduce 8 (Q i (Q j z)) = reduce 8 (Q j (Q i z)) := by
  simp only [quotient_moment]
  exact DFunLike.congr_fun (moment_commute space space ν ν line line (6+i) (6+j)
    (A3.projections space) (A3.projections space)).eq (reduce 8 z)
end

theorem commutes_two : CommutesTwo := by
  intro i j _ _ _ x
  rw [← B.residue_reduce 2 (by decide),← B.residue_reduce 2 (by decide),
    quotient_commute_eight i j]

theorem realization :
    ∃ (A : Type) (_ : CommRing A) (q : ℕ → A) (v : A →+ CH Gr.fiber 2), Realizes q v := by
  obtain ⟨A,inst,q,v,b⟩ := commutes_two.action
  let : CommRing A := inst
  exact ⟨A,inst,q,v,fun l h p => b.value l p (by omega)⟩

theorem five_representative (x : CH Gr.fiber 0) (hx : Word Q 5 x) :
    ∃ l ∈ fiveLists, reduce 2 x = reduce 2 (fiberWord l) := by
  obtain ⟨A,inst,q,v,h⟩ := realization
  let : CommRing A := inst
  exact five_mod_words q v h x hx

#check quotient_commute_eight
#print axioms smooth_closure
#print axioms Six.dimension
#print axioms Six.quotient_cut
#print axioms quotient_commute_eight
#print axioms commutes_two
#print axioms realization
#print axioms five_representative
end H4.Stacks433.Two
end
