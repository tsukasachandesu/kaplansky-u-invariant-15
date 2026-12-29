import H4Work10SourceSum
import H4Work06ToddCap

/-! # 体拡大の開閉成分への制限と射影束のモーメント -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
open Kap15.H4Coordinates.Cuts.Pencil
open scoped Classical TensorProduct
namespace H4.Work.T10
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Generic.IncidenceChart H4.Work.T06

variable {W X V : Scheme.{0}} {K L : Type} [Field K] [Field L] [CharZero K] [Infinite L]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian V]
    {q : X ⟶ Spec (.of K)} {π : W ⟶ Spec (.of L)} {d : W ⟶ X} {u : K →+* L}
    [LocallyOfFiniteType q] [QuasiCompact q] [LocallyOfFiniteType π]
    (pb : IsPullback d π q (Spec.map (CommRingCat.ofHom u)))
    (i : V ⟶ W) [IsOpenImmersion i] [IsClosedImmersion i]

theorem open_reduced {Y Z : Scheme.{0}} (j : Z ⟶ Y) [IsOpenImmersion j] :
    GeometricallyReduced j := by
  rw [geometricallyReduced_iff,geometrically_iff_of_isClosedUnderIsomorphisms]
  intro F _ x
  exact isReduced_of_isOpenImmersion (pullback.snd j x)

include pb

omit [Infinite L] in
theorem leaf_principal (m : ℤ) : OnPrincipal (i ≫ₛ d) m := by
  have : Flat d := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field u).1.2
  intro z hz
  rw [← pull_comp,← open_pull]
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change Low.openChow i m (cl m (pullCycle d z)) = 0
  rw [show cl m (pullCycle d z) = 0 from
    (QuotientAddGroup.eq_zero_iff _).mpr (Family.principal_of_field pb m z hz),map_zero]

omit [Infinite L] in
theorem leaf_eq (m : ℤ) (hd : OnPrincipal d m) (z : CH X m) :
    Low.openChow i m (onChow d m hd z) = onChow _ m (leaf_principal pb i m) z := by
  have : Flat d := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field u).1.2
  obtain ⟨a,rfl⟩ := cl_surj m z
  exact congrArg (cl m) ((open_pull i _).trans (pull_comp i d a))

omit [Infinite L] in
theorem leaf_cut : PreservesCut (i ≫ₛ d) := by
  have : Flat d := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field u).1.2
  have := open_reduced i
  intro M z
  rw [← pull_comp,← pull_comp,Family.field_cuts pb M,algebraic_cuts i (i ≫ₛ π)]
  rfl

variable {v : V ⟶ Spec (.of L)} [LocallyOfFiniteType v]
    (A : Source q) (B : Source v) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth B.f] [GeometricallyIntegral B.f]
    {b : B.Y ⟶ A.Y} (cart : IsPullback b B.f A.f (i ≫ₛ d))
    (m : PrincipalNorm A.f) (n : PrincipalNorm B.f) (l : Line A.Y)

include cart in
theorem leaf_moment (t : ℕ) (z : CH X 8) :
    onChow _ 8 (leaf_principal pb i 8) (moment A m l t z) =
      moment B n (l.pull b) t (onChow _ 8 (leaf_principal pb i 8) z) := by
  have := source_noetherian q A
  have := source_noetherian v B
  let a := pullback.fst A.f d
  let g := pullback.snd A.f d
  have right : IsPullback a g A.f d := .of_hasPullback _ _
  obtain ⟨j,ja,left⟩ : ∃ j, j ≫ₛ a = b ∧ IsPullback j B.f g i :=
    ⟨_,right.lift_fst _ _ _,cart.of_right' right⟩
  have : IsOpenImmersion j := MorphismProperty.of_isPullback left.flip inferInstance
  have : IsClosedImmersion j := MorphismProperty.of_isPullback left.flip inferInstance
  have : AlgebraicGeometry.IsNoetherian (pullback A.f d) :=
    Hironaka.isNoetherian_of_locallyOfFiniteType g
  have outer := right.paste_vert pb
  have : Flat a := MorphismProperty.of_isPullback outer.flip (Gr.fpqc_field u).1.2
  have : Flat d := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field u).1.2
  have : Flat b := MorphismProperty.of_isPullback cart.flip inferInstance
  have pr : OnPrincipal b 8 := ja ▸ leaf_principal outer j 8
  let S := onChow b 8 pr
  let R := onChow _ 8 (leaf_principal pb i 8)
  have push (x : CH A.Y 8) :
      R (properPush A.f (proper_criterion A m.norm m.curve) 8 x) =
        properPush B.f (proper_criterion B n.norm n.curve) 8 (S x) := by
    obtain ⟨y,rfl⟩ := cl_surj 8 x
    refine congrArg (cl 8) (show pullCycle (i ≫ₛ d) (pushCycle A.f y) =
      pushCycle B.f (pullCycle b y) from ?_)
    rw [← pull_comp,Family.field_push pb right,← ja,← pull_comp,← open_pull i,← open_pull j]
    exact Change.cartesian left _
  have line (x : CH A.Y 8) : S (c₁ A 8 l x) = c₁ B 8 (l.pull b) (S x) := by
    have e : c₁ B 8 (l.pull b) = T04.first ((frames l).pull b) 8 B.qp := by
      apply ext_prime
      intro y
      unfold c₁ first
      rw [T04.first_prime,T04.first_prime]
      refine Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ _ _
      intro x y hx
      rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,Frames.pull_ratio,ratio,ratio]
      exact congrArg Units.val (map_div (Units.map (b.stalkMap x).hom.toMonoidHom)
        (l.frame (b x) (b x)) (l.frame (b y) (b x)))
    rw [e]
    exact cut_natural b A.qp B.qp (ja ▸ leaf_cut outer j) (frames l) 8 pr x
  have pow (t : ℕ) : S ((c₁ A 8 l ^ t) (pullB A 8 z)) =
      (c₁ B 8 (l.pull b) ^ t) (pullB B 8 (R z)) := by
    induction t with
    | zero =>
      obtain ⟨y,rfl⟩ := cl_surj 8 z
      exact congrArg (cl 8) (pull_square _ _ _ _ cart.w y)
    | succ t ih =>
      rw [pow_succ',pow_succ']
      exact (line _).trans (congrArg (c₁ B 8 (l.pull b)) ih)
  exact (push _).trans (congrArg (properPush B.f (proper_criterion B n.norm n.curve) 8) (pow t))

/-- 接束の射影化どうしの引き戻し。Chow 作用は入力に含めない。 -/
def OverLeaf {P Q : Scheme.{0}} [IsIntegral P] [IsIntegral Q]
    {s : P ⟶ Spec (.of K)} {t : Q ⟶ Spec (.of L)} {f : X ⟶ P} {e : V ⟶ Q}
    (a : Projectivization s q f) (b : Projectivization t v e) (j : V ⟶ X) : Prop :=
  ∃ k : b.space.Y ⟶ a.space.Y, IsPullback k b.space.f a.space.f j ∧
    a.hyperplane.pull k = b.hyperplane

theorem leaf_chern {P Q : Scheme.{0}} [IsIntegral P] [IsIntegral Q]
    {s : P ⟶ Spec (.of K)} {t : Q ⟶ Spec (.of L)} {f : X ⟶ P} {e : V ⟶ Q}
    (a : Projectivization s q f) (b : Projectivization t v e)
    (ma : PrincipalNorm a.space.f) (mb : PrincipalNorm b.space.f)
    (dim : Order.height (genericPoint Q) = Order.height (genericPoint P))
    (h : OverLeaf a b (i ≫ₛ d)) (n : ℕ) (x : CH X 8) :
    onChow _ 8 (leaf_principal pb i 8) (chernT a ma n x) =
      chernT b mb n (onChow _ 8 (leaf_principal pb i 8) x) := by
  apply Todd.virtual_natural
  · intro j z
    exact map_zero _
  · intro j z
    obtain ⟨k,sq,hk⟩ := h
    unfold segreT
    rw [dim,← hk]
    exact leaf_moment pb i _ _ sq ma mb _ _ _

#print axioms leaf_chern
#print axioms leaf_moment
end H4.Work.T10
end
