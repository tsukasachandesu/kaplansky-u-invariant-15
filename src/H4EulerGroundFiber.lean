import H4EulerGroundChange
import H4EulerRotate
import H4EulerFiveFirst

/-!
# 初期体上の Euler 式と一般対称形式のファイバー

対角化の前後で六平面の射影閉包と超平面束を同定する。
これを初期体からの体拡大と合わせて、整数係数の順像を既存の作用に移す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.Work.T05 H4.Work.T06 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
open H4.Work.T10 H4.Work.T05.OnFiber
open Six.Local

/-- 対角化同型に沿った初期体の模型への射。 -/
abbrev diagonalProjection : Gr.fiber ⟶ Gr.ground :=
  Gr.diagonal_iso.choose.hom ≫ₘ pullback.snd Gr.embed Gr.groundMap

theorem ground_square : IsPullback diagonalProjection Gr.scalar Gr.groundMap Gr.embed := by
  let e := Gr.diagonal_iso.choose
  refine (IsPullback.of_hasPullback Gr.embed Gr.groundMap).flip.of_iso e.symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [diagonalProjection,e]
  · have he : e.hom ≫ₘ Gr.projection = Gr.scalar := Gr.diagonal_iso.choose_spec.1
    rw [← he]
    simp [Gr.projection]

theorem diagonal : diagonalProjection ≫ₘ Gr.groundPlane = Gr.diagonalPlane := by
  rw [diagonalProjection,Category.assoc]
  exact Gr.diagonal_iso.choose_spec.2

abbrev transformed := planeOn Gr.scalar Gr.diagonalPlane

theorem rotate :
    ∃ e : Six.space.Y ≅ transformed.closure, e.hom ≫ₘ transformed.projective = Six.space.f ∧
      Nonempty (Frames.FrameChange (transformed.O1.pull e.hom) Six.model.O1) := by
  have m : Gr.Moves (Gr.change Gr.scalar) Gr.originalPlane Gr.diagonalPlane :=
    (Gr.moves_exists (Gr.change Gr.scalar) (Gr.change_unit Gr.scalar) Gr.originalPlane).choose_spec.1
  have v : Gr.Moves (Gr.change Gr.scalar) Six.model.ground ((𝟙 Gr.fiber) ≫ₘ transformed.ground) := by
    rw [Category.id_comp]
    exact @m
  obtain ⟨e,h,c⟩ := Rotate.equivalence Six.model transformed (Gr.change Gr.scalar)
    (Iso.refl Gr.fiber) v (Gr.change_unit Gr.scalar)
  exact ⟨e,h.trans (Category.comp_id Six.space.f),c⟩

theorem fiber_square :
    ∃ u : Six.space.Y ⟶ plane.closure, IsPullback u Six.space.f closure.f diagonalProjection ∧
      Nonempty (Frames.FrameChange (plane.O1.pull u) Six.model.O1) := by
  have : Flat diagonalProjection :=
    MorphismProperty.of_isPullback ground_square.flip (Gr.fpqc_field Symmetric.embed).1.2
  obtain ⟨v,sq,⟨c⟩⟩ := Universal.Change.square plane transformed diagonalProjection diagonal
  obtain ⟨e,h,⟨b⟩⟩ := rotate
  have a : IsPullback e.hom Six.space.f transformed.projective (𝟙 Gr.fiber) :=
    IsPullback.of_horiz_isIso ⟨h.trans (Category.comp_id _).symm⟩
  have w := a.paste_horiz sq
  rw [Category.id_comp] at w
  obtain ⟨c'⟩ := Work.T09.Direct.pull_change e.hom c
  exact ⟨_,w,OnFiber.Projective.compose_change c' b⟩

#print axioms ground_square
#print axioms rotate
#print axioms fiber_square

/-- 枠の変換を引き戻した直線束の比と比較する。 -/
theorem ratio_pull {X T : Scheme.{0}} (F : H4.Generic.Cycles.Frames X) (f : T ⟶ X) {x y : T} (h : x ⤳ y) :
    (frames ((Work.T04.asLine F).pull f)).ratioGerm h = (F.pull f).ratioGerm h := by
  rw [Work.T06.ratio,Frames.pull_ratio]
  let g := (f.stalkMap x).hom
  have a := Work.T04.fraction F (f x) (f y) (f x) (F.mem _)
    ((h.map f.continuous).mem_open (F.U (f y)).isOpen (F.mem _))
  exact (congrArg Units.val (map_div (Units.map g.toMonoidHom)
    (Work.T04.localUnit F (f x) (f x)) (Work.T04.localUnit F (f y) (f x)))).symm.trans
    (congrArg g a)

theorem fiber_hyperplane (m : ℤ) (u : Six.space.Y ⟶ plane.closure)
    (h : Frames.FrameChange (plane.O1.pull u) Six.model.O1) :
    c₁ Six.space m (hyper.pull u) = c₁ Six.space m Six.line := by
  have := source_noetherian _ Six.space
  rw [c₁,c₁,Six.line,Work.T04.first_asLine,Work.T06.first]
  apply ext_prime
  intro x
  rw [Work.T04.first_prime,Work.T04.first_prime]
  refine (Frames.firstPrime_invariant _ ⟨h.scale,?_⟩ m x).symm
  intro y z t
  change (frames ((Work.T04.asLine plane.O1).pull u)).ratioGerm t * _ = _
  rw [ratio_pull]
  exact h.law t

abbrev toFiber (m : ℤ) : CH Gr.ground m →+ CH Gr.fiber m :=
  onChow diagonalProjection m (principal_of_field ground_square m)

theorem toFiber_unit (m : ℤ) :
    toFiber m (prime m (genericPoint Gr.ground)) = prime m (genericPoint Gr.fiber) :=
  field_unit ground_square m

theorem toFiber_moments (m : ℤ) (i : ℕ) (x : CH Gr.ground m) :
    toFiber m (momAt m closure hyper i x) = momAt m Six.space Six.line i (toFiber m x) := by
  obtain ⟨u,sq,⟨c⟩⟩ := fiber_square
  have h := Stacks433.Moments.field_moments ground_square closure Six.space sq hyper m i x
  rw [A4.moments,A4.moments,A3.hyper_eq,A3.hyper_eq,fiber_hyperplane m u c] at h
  exact h

#print axioms fiber_hyperplane
#print axioms toFiber_unit
#print axioms toFiber_moments

local instance : AlgebraicGeometry.IsNoetherian plane.Y := Diagonal.noeth Gr.groundMap
local instance : IsIntegral plane.Y := integral_ground
local instance : Smooth plane.field := Gr.smooth_ground
local instance : QuasiCompact plane.field := Gr.compact_ground

theorem toFiber_quotient (i : ℕ) (x : CH Gr.ground 0) :
    toFiber 0 (quotient i x) = B.TwoGeneration.Q i (toFiber 0 x) := by
  rw [quotient,segre _ _ charts,← Six.moments_Q]
  change toFiber 0 (momAt 0 (plane.raySource qp) plane.rayLine (5+i) x) =
    momAt 0 Six.space Six.line (6+i) (toFiber 0 x)
  rw [plane.ray_moment qp,show 5+i+1 = 6+i by omega]
  exact toFiber_moments 0 _ x

/-- 各余次元の商束の積を、同じ余次元の整数係数の積から持ち上げる。 -/
theorem toFiber_words (n : ℕ) :
    degree Gr.fiber 0 n ≤ (words quotient n).map (toFiber 0) := by
  refine (Work.T05.OnFiber.Projective.six_generated n).trans ((AddSubgroup.closure_le _).mpr ?_)
  intro x hx
  change Word B.TwoGeneration.Q n x at hx
  suffices ∃ y, Word quotient n y ∧ toFiber 0 y = x by
    obtain ⟨y,w,rfl⟩ := this
    exact ⟨y,AddSubgroup.subset_closure w,rfl⟩
  induction hx with
  | unit => exact ⟨_,Word.unit,toFiber_unit 0⟩
  | @mul d z i hi _ ih =>
    obtain ⟨y,w,rfl⟩ := ih
    exact ⟨_,Word.mul i hi w,toFiber_quotient i y⟩

theorem toFiber_onto (m : ℤ) : Function.Surjective (toFiber m) := by
  have h : Function.Surjective (toFiber 0) := by
    intro x
    obtain ⟨z,rfl⟩ := cl_surj 0 x
    apply AddMonoidHom.mem_range.mp
    apply Low.of_primes
    intro t _
    obtain ⟨n,e⟩ := ENat.ne_top_iff_exists.mp (Frame.finite_height Gr.fiber t)
    obtain ⟨y,_,hy⟩ := toFiber_words n (show prime 0 t ∈ degree Gr.fiber 0 n from
      ⟨_,Low.single_hom e.symm,rfl⟩)
    exact ⟨y,hy⟩
  intro x
  obtain ⟨z,rfl⟩ := cl_surj m x
  obtain ⟨a,ha⟩ := h (cl 0 z)
  obtain ⟨w,rfl⟩ := cl_surj 0 a
  exact ⟨cl m w,congrArg (reduce m) ha⟩

#print axioms toFiber_quotient
#print axioms toFiber_words
#print axioms toFiber_onto

end H4.Stacks433.Two.Ground
end
