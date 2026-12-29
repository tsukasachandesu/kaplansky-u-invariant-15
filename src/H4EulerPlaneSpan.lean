import H4EulerPlaneTransport
import H4EighthOpen

/-! # 通常の Gr で既選の i 列を相対 ℙⁱ にコンパクト化する

H4EighthOpen の標準開集合を通常の Gr の段に使う。斉次座標とその
左逆は Homogeneous.linear_map と linear_cancel をそのまま使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.LM H4.Work.T04.Hyperplane H4.Work.T05 H4.Work.T06
open H4.Stacks433.Two.Six.Local
namespace H4.Stacks433.EulerGeometry.Grass
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace Slice
open H4.LM.Segre H4.Stacks433.Homogeneous
open H4.Work.T05.OnFiber.Compactification
attribute [local instance] MvPolynomial.gradedAlgebra
variable {i : I} (a : Level i.val)

abbrev coeffSpace := Small i a.X
abbrev proj : coeffSpace a ⟶ a.X := 𝔸(Fin i.val; a.X) ↘ a.X
abbrev affine := standardChoice (i:=i) a.good
abbrev projSpace := pullback (projectiveMap ℚ i.val) (ground a)
abbrev fst : projSpace a ⟶ projectiveSpace ℚ i.val := pullback.fst _ _
abbrev snd : projSpace a ⟶ a.X := pullback.snd _ _
abbrev sq : IsPullback (fst a) (snd a) (projectiveMap ℚ i.val) (ground a) :=
  IsPullback.of_hasPullback _ _
def vectorRow : Fin (i.val+1) → Γ(coeffSpace a,⊤) := Fin.cons 1 (AffineSpace.coord a.X)
abbrev chartSpace (d : ℕ) := Spec (.of (Segre.RingAt (m:=d) ℚ 0))

def tab : coeffSpace a ⟶ chartSpace i.val :=
  make (m:=i.val) (i:=0) (proj a ≫ₘ ground a) (vectorRow a) (Fin.cons_zero ..)

theorem tab_base : tab a ≫ₘ chart ℚ (0 : Fin (i.val+1)) ≫ₘ projectiveMap ℚ i.val =
    proj a ≫ₘ ground a := make_base ..

theorem tab_square :
    IsPullback (proj a) (tab a) (ground a)
      (chart ℚ (0 : Fin (i.val+1)) ≫ₘ projectiveMap ℚ i.val) := by
  refine IsPullback.mk' (tab_base a).symm ?_ ?_
  · intro T u v h e
    apply AffineSpace.hom_ext h
    intro j
    have c := congrArg (fun w : T ⟶ chartSpace i.val =>
      Segre.coord (k:=ℚ) (m:=i.val) (i:=0) w j.succ) e
    rw [coord_comp,coord_comp,tab,coord_make,vectorRow,Fin.cons_succ] at c
    exact c
  · intro T u v h
    let g := AffineSpace.homOfVector u fun j : Fin i.val => Segre.coord v j.succ
    have hg : g ≫ₘ proj a = u := AffineSpace.homOfVector_over ..
    refine ⟨g,hg,chart_ext (k:=ℚ) (m:=i.val) (i:=0) ?_ ?_⟩
    · rw [Category.assoc,tab_base,← Category.assoc,hg,h]
    · intro l
      cases l using Fin.cases with
      | zero => rw [coord_self,coord_self]
      | succ j =>
        rw [coord_comp,tab,coord_make,vectorRow,Fin.cons_succ]
        exact AffineSpace.homOfVector_appTop_coord ..

def patchMap : coeffSpace a ⟶ projSpace a :=
  (sq a).lift (tab a ≫ₘ chart ℚ 0) (proj a) (by rw [Category.assoc,tab_base])

theorem patch_base : patchMap a ≫ₘ snd a = proj a := (sq a).lift_snd ..
theorem patch_coord : patchMap a ≫ₘ fst a = tab a ≫ₘ chart ℚ 0 := (sq a).lift_fst ..

instance patch_open : IsOpenImmersion (patchMap a) := by
  have outer : IsPullback (patchMap a ≫ₘ snd a) (tab a) (ground a)
      (chart ℚ (0 : Fin (i.val+1)) ≫ₘ projectiveMap ℚ i.val) := by
    rw [patch_base]
    exact tab_square a
  have s := outer.of_right (patch_coord a) (sq a).flip
  exact MorphismProperty.of_isPullback s.flip (inferInstanceAs
    (IsOpenImmersion (chart ℚ (0 : Fin (i.val+1)))))

theorem row_agrees :
    linear a.s i (proj a) (Homogeneous.row (vectorRow a)) =
      Homogeneous.row (Segre.coord (m:=15) (i:=0) (k:=ℚ)
        ((affine a).b ≫ₘ (family a).pointAt)) := by
  have hr : Taut.read ((affine a).b ≫ₘ (family a).vector) =
      combination a.s i (proj a) (AffineSpace.coord a.X) := by
    rw [Taut.read_comp,show Taut.read (family a).vector = (affine a).v from
      (standardChoice_read (i:=i) a.good).symm]
    exact (affine a).coeff
  funext l x
  cases l using Fin.cases with
  | zero =>
    simp only [Homogeneous.linear,Fin.cons_zero,Homogeneous.row,vectorRow,Segre.coord_self]
  | succ l =>
    have e := (family a).point_read (affine a).b l
    rw [hr] at e
    unfold Plane.here at e
    simp only [Homogeneous.linear,Fin.cons_succ,Homogeneous.row,e,combination_apply,map_sum,map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    unfold padAt
    rw [dif_pos j.isLt]
    simp only [vectorRow]
    rfl

open H4.Work.T05.OnFiber in
theorem patch_agrees {g : projSpace a ⟶ projectiveSpace ℚ 15}
    (hg : g ≫ₘ projectiveMap ℚ 15 = fst a ≫ₘ projectiveMap ℚ i.val)
    (e : Same (linear a.s i (snd a) (std (fst a))) (std g)) :
    patchMap a ≫ₘ g = (affine a).b ≫ₘ (family a).pointAt ≫ₘ Plane.incl ℚ 0 := by
  apply Homogeneous.hom_ext
  · change patchMap a ≫ₘ g ≫ₘ projectiveMap ℚ 15 =
      ((affine a).b ≫ₘ (family a).pointAt ≫ₘ Box.ι ℚ) ≫ₘ projectiveMap ℚ 15
    rw [hg,(sq a).w,← Category.assoc,patch_base,Category.assoc,
      Category.assoc,Plane.point_base,← Category.assoc (affine a).b]
    exact congrArg (· ≫ₘ ground a) (affine a).project.symm
  have m := e.base (patchMap a)
  rw [linear_read,std_read,std_read,patch_coord,patch_base] at m
  have tabrow := chart_row (k:=ℚ) (n:=i.val) (j:=0) (tab a)
  have t : Segre.coord (k:=ℚ) (m:=i.val) (i:=0) (tab a) = vectorRow a :=
    funext fun j => Segre.coord_make ..
  rw [t] at tabrow
  have step := linear_same a.s (proj a) i tabrow
  rw [row_agrees] at step
  rw [← Category.assoc (affine a).b]
  exact m.symm.trans (step.trans (chart_row (k:=ℚ) (n:=15) (j:=0) _).symm)

instance flat_proj : Flat (proj a) := flat_small (Fin i.val) (ground a)
instance integral_proj : GeometricallyIntegral (proj a) :=
  (VectorSpaceStep.small_rank i a.X).integral
instance flat_snd : Flat (snd a) := by
  have := Cotangent.smooth_projective ℚ i.val
  unfold snd
  infer_instance
instance integral_snd : GeometricallyIntegral (snd a) := by
  unfold snd
  infer_instance

theorem patch_lift (x : a.X) :
    patchMap a (Flag.liftPoint (proj a) x) = Flag.liftPoint (snd a) x := by
  have h : patchMap a (Flag.liftPoint (proj a) x) ≤ Flag.liftPoint (snd a) x := by
    apply (Flag.le_lift _ _ _).mpr
    rw [← Scheme.Hom.comp_apply,patch_base,Flag.projection]
  refine (Specializes.antisymm h ?_).eq.symm
  obtain ⟨t,ht⟩ := Specializes.mem_open h (patchMap a).isOpenMap.isOpen_range
    (show patchMap a (Flag.liftPoint (proj a) x) ∈ Set.range (patchMap a) from ⟨_,rfl⟩)
  have le : t ≤ Flag.liftPoint (proj a) x := by
    apply (Flag.le_lift _ _ _).mpr
    rw [← patch_base a,Scheme.Hom.comp_apply,ht,Flag.projection]
  rw [← ht]
  exact Specializes.map le (patchMap a).continuous

/-- 既選列を加える閉埋め込みを相対 ℙⁱ に延長する。
    零次元でも同じ構成で、係数空間の一般点を持ち上げる。 -/
theorem closed_span :
    ∃ e : projSpace a ⟶ (family a).closure, IsClosedImmersion e ∧
      e ≫ₘ (family a).projective = snd a ∧
      Nonempty (((family a).O1.pull e).FrameChange (bundle (fst a))) ∧
      ∀ x : a.X, e (Flag.liftPoint (snd a) x) =
        (family a).affine ((affine a).b (Flag.liftPoint (proj a) x)) := by
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (snd a)
  have : Nonempty (coeffSpace a) := ⟨Flag.liftPoint (proj a) (genericPoint a.X)⟩
  have : IsDominant (patchMap a) :=
    ⟨(patchMap a).isOpenMap.denseRange_of_isPreirreducibleSpace _⟩
  have : IsSchemeTheoreticallyDominant (patchMap a) :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have fresh : FreshThrough a.s i.val := a.good.fresh
  obtain ⟨g,hg,lin,tr⟩ := linear_map a.s (snd a) fresh le_rfl (fst a)
  obtain ⟨e,ep,eg⟩ := (family a).dense_lift (snd a) g (hg.trans (sq a).w)
    (patchMap a) (affine a).b ((affine a).project.trans (patch_base a).symm)
    (patch_agrees a hg lin).symm
  have eu : patchMap a ≫ₘ e = (affine a).b ≫ₘ (family a).affine := by
    apply (family a).proj_ext
    · rw [Category.assoc,ep,patch_base,Category.assoc (affine a).b,affine_base]
      exact (affine a).project.symm
    rw [Category.assoc,eg,Category.assoc (affine a).b,affine_coords]
    exact patch_agrees a hg lin
  refine ⟨e,?_,ep,?_,fun x => ?_⟩
  · have : Mono e := by
      constructor
      intro T r s h
      have base : r ≫ₘ snd a = s ≫ₘ snd a := by rw [← ep,← Category.assoc,h,Category.assoc]
      refine (sq a).hom_ext ?_ base
      exact linear_cancel a.s (snd a) fresh le_rfl hg lin base
        (by rw [← eg,← Category.assoc,h,Category.assoc])
    have := properProjectiveMap ℚ i.val
    have : IsProper (e ≫ₘ (family a).projective) := by rw [ep]; unfold snd; infer_instance
    exact (IsClosedImmersion.iff_isProper_and_mono e).mpr
      ⟨IsProper.of_comp e (family a).projective,‹Mono e›⟩
  · rw [Plane.O1,bundle_pull,eg]
    exact tr
  · rw [← patch_lift a]
    exact congrArg (fun f : coeffSpace a ⟶ (family a).closure => f (Flag.liftPoint (proj a) x)) eu

#check closed_span
#print axioms closed_span

end Slice
end H4.Stacks433.EulerGeometry.Grass
end
