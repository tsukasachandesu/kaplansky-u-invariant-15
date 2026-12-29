import H4Work06ToddTangent

/-!
# 二つの射影化を同時に引き戻す

固有順像の合成と平坦基底変換で、二つの積を同じファイバー積上の
超平面作用へ移す。交叉の可換性はここで第一 Chern 作用にだけ使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

open H4.LM H4.LM.Truncated H4.LM.Corrected
open _root_.Kaplansky.Twist

open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

section
variable {X Y Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian P]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian Z] (r : Z ⟶ X) (g : Z ⟶ Y) (q : X ⟶ P) (d : Y ⟶ P)
    [Smooth r] [Smooth g] [Smooth q] [Smooth d]
    [GeometricallyIntegral r] [GeometricallyIntegral g]
    [GeometricallyIntegral q] [GeometricallyIntegral d]

theorem pull_twice (eq : (r ≫ q) = (g ≫ d)) (x : CH P 8) :
    flatPull r 8 (flatPull q 8 x) = flatPull g 8 (flatPull d 8 x) := by
  suffices (flatPull r 8).comp (flatPull q 8) = (flatPull g 8).comp (flatPull d 8) from
    DFunLike.congr_fun this x
  apply ext_prime
  intro y
  simp only [AddMonoidHom.comp_apply,flatPull_prime]
  apply congrArg (prime 8)
  have e (z : Z) : z ≤ Flag.liftPoint r (Flag.liftPoint q y) ↔
      z ≤ Flag.liftPoint g (Flag.liftPoint d y) := by
    rw [Flag.le_lift,Flag.le_lift,Flag.le_lift,Flag.le_lift,
      ← Scheme.Hom.comp_apply,eq,Scheme.Hom.comp_apply]
  exact (Specializes.antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)).eq
end

variable [Infinite k] [AlgebraicGeometry.IsNoetherian P] [LocallyOfFiniteType p]
  (A B : Source p) [Smooth A.f] [GeometricallyIntegral A.f]
  [Smooth B.f] [GeometricallyIntegral B.f]
  (a : PrincipalNorm A.f) (b : PrincipalNorm B.f)
  (L : Line A.Y) (H : Line B.Y) (i j : ℕ)

section
variable {Z : Scheme.{0}} [IsIntegral Z] [AlgebraicGeometry.IsNoetherian Z]
  {t : Z ⟶ Spec (.of k)} [LocallyOfFiniteType t] (qt : QuasiProjective t)

omit [IsIntegral Z] in
private theorem over_eq {q : Z ⟶ Spec (.of k)} [LocallyOfFiniteType q] (u : QuasiProjective q)
    (l : Line Z) : first l u 8 = first l qt 8 := by
  apply ext_prime
  intro z
  unfold first
  rw [T04.first_prime,T04.first_prime]

private theorem factor (r : Z ⟶ A.Y) (g : Z ⟶ B.Y)
    [Smooth r] [Smooth g] [GeometricallyIntegral r] [GeometricallyIntegral g]
    [IsProper r] [IsProper g] (sq : IsPullback r g A.f B.f)
    (e : (g ≫ B.f ≫ p) = t) (ng : PrincipalNorm g) (desc : DivisorCriterion (g ≫ B.f))
    [AlgebraicGeometry.IsNoetherian A.Y] [AlgebraicGeometry.IsNoetherian B.Y] (x : CH P 8) :
    moment B b H j (moment A a L i x) = properPush (g ≫ B.f) desc 8
      ((first (H.pull g) qt 8 ^ j)
        ((first (L.pull r) qt 8 ^ i) (flatPull r 8 (flatPull A.f 8 x)))) := by
  let G : Source (B.f ≫ p) := ⟨Z,g,by rw [e]; exact qt⟩
  let R : Source (A.f ≫ p) := ⟨Z,r,by rw [← Category.assoc,sq.w,Category.assoc,e]; exact qt⟩
  let da := proper_criterion A a.norm a.curve
  let db := proper_criterion B b.norm b.curve
  let dg : DivisorCriterion g := proper_criterion G ng.norm ng.curve
  let s := properPush g dg 8
  let v := flatPull r 8
  have ep (n : ℕ) (z : CH Z 8) :
      (c₁ B 8 H ^ n) (s z) = s ((first (H.pull g) qt 8 ^ n) z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change c₁ B 8 H ((c₁ B 8 H ^ n) (s z)) =
        s (first (H.pull g) qt 8 ((first (H.pull g) qt 8 ^ n) z))
      rw [ih]
      refine (projection B.qp G ng dg 8 H _).symm.trans ?_
      exact congrArg s (DFunLike.congr_fun (over_eq qt G.qp _) _)
  have ef (n : ℕ) (z : CH A.Y 8) :
      v ((c₁ A 8 L ^ n) z) = (first (L.pull r) qt 8 ^ n) (v z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      refine (pull_line R A.qp L _).trans ?_
      change first (L.pull r) R.qp 8 (v ((c₁ A 8 L ^ n) z)) = _
      rw [ih,over_eq qt R.qp]
      rfl
  change properPush B.f db 8 ((c₁ B 8 H ^ j)
    (flatPull B.f 8 (properPush A.f da 8 ((c₁ A 8 L ^ i) (flatPull A.f 8 x))))) = _
  rw [base_change sq da dg,ep,ef]
  exact DFunLike.congr_fun (properPush_comp g B.f dg db 8).symm _
end

theorem moment_commute (na : ProjectionNorm (A.f ≫ p)) (nb : ProjectionNorm (B.f ≫ p)) :
    Commute (moment A a L i) (moment B b H j) := by
  have := source_noetherian p A
  have := source_noetherian p B
  let r := pullback.fst A.f B.f
  let g := pullback.snd A.f B.f
  let Z := pullback A.f B.f
  have : AlgebraicGeometry.IsNoetherian Z := source_noetherian p (totalSpace B A)
  have sq : IsPullback r g A.f B.f := .of_hasPullback _ _
  have t := square_qp B A
  have e : (r ≫ A.f ≫ p) = (g ≫ B.f ≫ p) := by rw [← Category.assoc,sq.w,Category.assoc]
  let R : Source (A.f ≫ p) := ⟨Z,r,by rw [e]; exact t⟩
  let G := square B A
  have nr : PrincipalNorm r := na.source R
  have ng : PrincipalNorm g := nb.source G
  let dr := proper_criterion R nr.norm nr.curve
  let dg := proper_criterion G ng.norm ng.curve
  let d₁ : DivisorCriterion (r ≫ A.f) := dr.comp _ _ (proper_criterion A a.norm a.curve)
  let d₂ : DivisorCriterion (g ≫ B.f) := dg.comp _ _ (proper_criterion B b.norm b.curve)
  have same : properPush (r ≫ A.f) d₁ 8 = properPush (g ≫ B.f) d₂ 8 := by
    simp only [sq.w]
  apply AddMonoidHom.ext
  intro x
  refine (factor B A b a H L j i t g r sq.flip e nr d₁ x).trans ?_
  refine Eq.trans ?_ (factor A B a b L H i j t r g sq rfl ng d₂ x).symm
  rw [same,pull_twice g r B.f A.f sq.w.symm]
  exact congrArg _ (DFunLike.congr_fun
    (((first_commute t 8 (L.pull r) (H.pull g)).pow_left i).pow_right j).eq _)

#print axioms moment_commute
end H4.Work.T06
end
