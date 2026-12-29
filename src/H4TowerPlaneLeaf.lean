import H4TowerPlanePair
import H4Work10SourceMoment
import H4D5Smooth

/-! # 体拡大の開閉成分へのモーメント制限。Work.T10.leaf_moment を全係数に拡張
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.Generic.IncidenceChart H4.LM.BaseChange H4.Work.T10 H4.Work.T10.Family
open Kap15.H4Coordinates.Cuts.Pencil
local infixr:80 " ≫ₗₚ " => CategoryStruct.comp
set_option maxHeartbeats 1400000
variable {W V : Scheme.{0}} {K L : Type} [Field K] [Field L] [CharZero K] [Infinite L]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian V]
    {q : X ⟶ Spec (.of K)} {π : W ⟶ Spec (.of L)} {d : W ⟶ X} {u : K →+* L}
    [LocallyOfFiniteType q] [QuasiCompact q] [LocallyOfFiniteType π]
    (pb : IsPullback d π q (Spec.map (CommRingCat.ofHom u)))
    (i : V ⟶ W) [IsOpenImmersion i] [IsClosedImmersion i]

variable {v : V ⟶ Spec (.of L)} [LocallyOfFiniteType v]
    (A : Source q) (B : Source v) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth B.f] [GeometricallyIntegral B.f]
    {b : B.Y ⟶ A.Y} (cart : IsPullback b B.f A.f (i ≫ₗₚ d))
    (l : Line A.Y)

include pb cart in
theorem leaf_momAt (m : ℤ) (t : ℕ) (z : CH X m) :
    onChow _ m (leaf_principal pb i m) (momAt m A l t z) =
      momAt m B (l.pull b) t (onChow _ m (leaf_principal pb i m) z) := by
  have := source_noetherian q A
  have := source_noetherian v B
  let a := pullback.fst A.f d
  let g := pullback.snd A.f d
  have right : IsPullback a g A.f d := .of_hasPullback _ _
  obtain ⟨j,ja,left⟩ : ∃ j, j ≫ₗₚ a = b ∧ IsPullback j B.f g i :=
    ⟨_,right.lift_fst _ _ _,cart.of_right' right⟩
  have : IsOpenImmersion j := MorphismProperty.of_isPullback left.flip inferInstance
  have : IsClosedImmersion j := MorphismProperty.of_isPullback left.flip inferInstance
  have : AlgebraicGeometry.IsNoetherian (pullback A.f d) :=
    Hironaka.isNoetherian_of_locallyOfFiniteType g
  have outer := right.paste_vert pb
  have : Flat a := MorphismProperty.of_isPullback outer.flip (Gr.fpqc_field u).1.2
  have : Flat d := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field u).1.2
  have : Flat b := MorphismProperty.of_isPullback cart.flip inferInstance
  have pr : OnPrincipal b m := ja ▸ leaf_principal outer j m
  let S := onChow b m pr
  let R := onChow _ m (leaf_principal pb i m)
  have push (x : CH A.Y m) :
      R (properPush A.f (Work.T03.descend _ A) m x) =
        properPush B.f (Work.T03.descend _ B) m (S x) := by
    obtain ⟨y,rfl⟩ := cl_surj m x
    refine congrArg (cl m) (show pullCycle (i ≫ₗₚ d) (pushCycle A.f y) =
      pushCycle B.f (pullCycle b y) from ?_)
    rw [← pull_comp,Family.field_push pb right,← ja,← pull_comp,← open_pull i,← open_pull j]
    exact Change.cartesian left _
  have line (x : CH A.Y m) : S (c₁ A m l x) = c₁ B m (l.pull b) (S x) := by
    have e : c₁ B m (l.pull b) = Work.T04.first ((frames l).pull b) m B.qp := by
      apply ext_prime
      intro y
      unfold c₁ Work.T06.first
      rw [Work.T04.first_prime,Work.T04.first_prime]
      refine Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ _ _
      intro x y hx
      rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,Frames.pull_ratio,ratio,ratio]
      exact congrArg Units.val (map_div (Units.map (b.stalkMap x).hom.toMonoidHom)
        (l.frame (b x) (b x)) (l.frame (b y) (b x)))
    rw [e]
    exact cut_natural b A.qp B.qp (ja ▸ leaf_cut outer j) (frames l) m pr x
  have pow (t : ℕ) : S ((c₁ A m l ^ t) (pullB A m z)) =
      (c₁ B m (l.pull b) ^ t) (pullB B m (R z)) := by
    induction t with
    | zero =>
      obtain ⟨y,rfl⟩ := cl_surj m z
      change S (pullB A m (cl m y)) = pullB B m (R (cl m y))
      unfold pullB
      have he : R (cl m y) = cl m (pullCycle (i ≫ₗₚ d) y) := rfl
      rw [Fiber.flatPull_cl,he,Fiber.flatPull_cl]
      exact congrArg (cl m) (pull_square _ _ _ _ cart.w y)
    | succ t ih =>
      rw [pow_succ',pow_succ']
      exact (line _).trans (congrArg (c₁ B m (l.pull b)) ih)
  exact (push _).trans (congrArg (properPush B.f (Work.T03.descend _ B) m) (pow t))

#print axioms leaf_momAt
end H4.Stacks433.Plane
end
