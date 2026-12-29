import H4BGapPencil
import H4EulerIntegralPush

/-!
# B6　正の相対次元の射影束で一次の Euler 式を積分する

法 2 で必要な非定数項は (r+1)h³, h²c₁, hc₁² の三つ。
c₁ には超平面の r+1 乗の順像を使う。二つの射影のグラフを比較した
`EulerGeometry.euler_all` を法 2 で使い、相対次元 0 も含めてこの式を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3 H4.Work.T06

namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] [CharZero k]

section
variable {X : Scheme.{0}} [IsIntegral X] {q : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType q] [QuasiCompact q] [AlgebraicGeometry.IsNoetherian X]
    (V : Source q) [Smooth V.f] [GeometricallyIntegral V.f] (l : Line V.Y) (r : ℕ)

/-- Euler 列の一次式を基本類だけで比較する。定数項は任意の引き戻しでよい。 -/
def EulerFirst (z : CH V.Y 2) : Prop :=
  let F (j : ℕ) (x : CH X 2) := (c₁ V 2 l ^ j) (pullB V 2 x)
  let c (x : CH X 2) := properPush V.f (Work.T03.descend q V) 2 (F (r+1) x)
  let x := prime 2 (genericPoint X)
  ∃ a : CH X 2, z = (r+1) • F 3 x + F 2 (c x) + F 1 (c (c x)) + F 0 a

theorem euler_first_zero (chart : Fiber.Charts q V.f (frames l) r) (hr : 0 < r)
    (z : CH V.Y 2) (e : EulerFirst V l r z) :
    properPush V.f (Work.T03.descend q V) 2 z = 0 := by
  have := source_noetherian q V
  let f := properPush V.f (Work.T03.descend q V) 2
  let F (j : ℕ) (x : CH X 2) := (c₁ V 2 l ^ j) (pullB V 2 x)
  let x := prime 2 (genericPoint X)
  let c (y : CH X 2) := f (F (r+1) y)
  obtain ⟨a,ha⟩ := e
  change z = (r+1) • F 3 x + F 2 (c x) + F 1 (c (c x)) + F 0 a at ha
  have low (i : ℕ) (hi : i < r) (y : CH X 2) : f (F i y) = 0 :=
    (chart.projection V.qp 2 i hi.le y).trans (if_neg hi.ne)
  have top (y : CH X 2) : f (F r y) = y :=
    (chart.projection V.qp 2 r le_rfl y).trans (if_pos rfl)
  have twice (y : CH X 2) : y + y = 0 := by
    rw [← two_zsmul,multiple_zero]
  change f z = 0
  rw [ha,map_add,map_add,map_add,map_nsmul,low 0 hr,add_zero]
  unfold c
  by_cases h₁ : r = 1
  · subst r
    rw [top,show (1+1 : ℕ) = 2 from rfl,two_nsmul,twice,zero_add,twice]
  by_cases h₂ : r = 2
  · subst r
    rw [top,low 1 (by decide),add_zero,succ_nsmul,two_nsmul,twice,zero_add,twice]
  rw [low 1 (by omega),low 2 (by omega),add_zero,add_zero]
  by_cases h₃ : r = 3
  · subst r
    rw [show (3+1 : ℕ) = 2+2 from rfl,add_smul,twice]
  rw [low 3 (by omega),smul_zero]

end
variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]
    (W : Source p)
    (V : Source (W.f ≫ₘ p)) (l : Line V.Y)
    {r : ℕ} (chart : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)

/-- 射影束の相対接束を二つの射影のグラフで計算した、基本類上の Euler 式。
任意の相対次元と共通模型に対して成り立つ。 -/
theorem euler_first (M : Models p) :
    letI := source_noetherian p W
    letI := chart.integral
    letI := chart.smooth
    EulerFirst V l r (residue 2 (by decide)
      (fundamental (chernData M) (composite W V)).2.1) := by
  have := source_noetherian p W
  have := source_noetherian _ V
  have := chart.integral
  have := chart.smooth
  let x := prime 2 (genericPoint W.Y)
  let a := EulerGeometry.seriesAt 2 V l r
  refine ⟨Todd.t (EulerGeometry.tangentAt W 2) x - Todd.t a x,
    (EulerGeometry.fundamental_two M (composite W V)).trans ?_⟩
  have e := EulerGeometry.first_mod_two W V l chart x
  dsimp only at e
  rw [EulerGeometry.segre_action 2 V l chart] at e
  exact (congrArg (fun y : CH V.Y 2 => Todd.t (EulerGeometry.tangentAt (composite W V) 2) y)
    (flatPull_top V.f 2).symm).trans e

include chart

/-- 一次補正の順像を法 8 で計算する。相対次元 1 では c₁² の −2 倍、
3 では恒等作用の −4 倍となり、それ以外の正の相対次元で消える。 -/
theorem projective_first_exact (M : Models p) (hr : 0 < r) (x : CH W.Y 8) :
    letI := source_noetherian p W
    letI := chart.smooth
    letI := chart.integral
    let c := EulerGeometry.baseSeries W V l r 1
    properPush V.f (Work.T03.descend _ V) 8
      (Todd.t (cap M projections (composite W V)) (pullB V 8 x)) =
        if r = 1 then (-2 : ℤ) • c (c x) else if r = 3 then (-4 : ℤ) • x else 0 := by
  have := source_noetherian p W
  have := source_noetherian _ V
  have := chart.smooth
  have := chart.integral
  have h := EulerGeometry.first_push_mod W V l chart hr 8 (dvd_refl _) x
  dsimp only at h
  have a := EulerGeometry.model_action 8 M (composite W V)
  rw [A4.cap_act M (Cotangent.smooth_dimensions p M)] at a
  rw [← a,EulerGeometry.segre_action 8 V l chart] at h
  exact h

/-- 任意の模型で、基本類の一次補正を射影束に沿って押すと法 2 で消える。 -/
theorem projective_first_push (M : Models p) (hr : 0 < r) :
    residue 2 (by decide) (properPush V.f (Work.T03.descend _ V) 8
      (fundamental (chernData M) (composite W V)).2.1) = 0 := by
  have := source_noetherian p W
  have := chart.smooth
  have := chart.integral
  rw [residue_push]
  exact euler_first_zero V l r chart hr _ (euler_first W V l chart M)

/-- 底からの任意本数の挿入に対し、Euler 式は挿入前の基本類で一度だけ使う。 -/
theorem parity_projective_raw (M : Models p) (hr : 0 < r)
    (ls : List (Line W.Y)) (d : ℤ) :
    residue 2 (by decide)
      ((raw (chernData M) (composite W V)).act d (ls.map (Line.pull V.f))).2.1 = 0 := by
  have := chart.smooth
  have := source_noetherian p W
  have := source_noetherian _ V
  have := chart.integral
  let desc := Work.T03.descend (W.f ≫ₘ p) V
  have top : properPush V.f desc 8 (prime 8 (genericPoint V.Y)) = 0 := by
    have low : properPush V.f desc 8
        ((c₁ V 8 l ^ 0) (pullB V 8 (prime 8 (genericPoint W.Y)))) = 0 :=
      (chart.projection V.qp 8 0 hr.le (prime 8 (genericPoint W.Y))).trans (if_neg hr.ne)
    rw [pow_zero] at low
    rw [← flatPull_top V.f]
    exact low
  exact parity_act_of_push (W:=W) (Y:=composite W V) V.f rfl (chernData M) desc ls d top
    (projective_first_push W V l chart M hr)

omit [CharZero k] [IsIntegral P] in
/-- 射影束を通る源は像の解消の選択にかかわらず次数が零。 -/
theorem projective_degree (hr : 0 < r) : (composite W V).degree = 0 := by
  have := chart.smooth
  have := flatDominant V.f
  have im : (composite W V).image = W.image := by
    change W.f (V.f (genericPoint V.Y)) = _
    rw [generic_image]
    rfl
  have dim : (composite W V).dim = W.dim + r := EulerGeometry.total_dimension chart
  have le : (Order.height W.image).toNat ≤ W.dim := ENat.toNat_le_toNat W.height_image_le
    (EulerGeometry.finite_height (W.f ≫ₘ p) _).ne
  apply degree_zero
  rw [gap,dim,im]
  omega

/-- 射影束そのものには次数比較のための変形列は不要。 -/
theorem projective_mod_two (M : Models p) (s : Resolution p) (hr : 0 < r) :
    let Y := composite W V
    let u := (chernData M).terms
    residue 2 (by decide) (u Y).1 = Y.degree • residue 2 (by decide) (u (s.model Y.image)).1 := by
  dsimp only
  rw [projective_degree W V l chart hr,zero_zsmul]
  have h := parity_projective_raw W V l chart M hr [] (Corrected.codim (composite W V))
  rw [act_eq,List.map_nil,List.length_nil,Int.natCast_zero,add_zero,if_pos rfl] at h
  exact h

variable [QuasiCompact p] [CompactSpace P]

theorem parity_projective (hr : 0 < r) (ls : List (Line W.Y)) (d : ℤ) :
    residue 2 (by decide) (integral (A6.charts (p:=p)) d
      ⟨composite W V,ls.map (Line.pull V.f)⟩).2.1 = 0 :=
  parity_projective_raw W V l chart (Cotangent.models p) hr ls d

omit chart

namespace ParityPencil

/-- 正の相対次元の射影束と、底から引き戻した任意本数の直線束。 -/
inductive Projective : Decorated p → Prop
  | bundle (A : Source p) (B : Source (A.f ≫ₘ p)) (h : Line B.Y)
      {n : ℕ} (c : Fiber.Charts (A.f ≫ₘ p) B.f (frames h) n) (hn : 0 < n)
      (ls : List (Line A.Y)) :
      Projective ⟨composite A B,ls.map (Line.pull B.f)⟩

omit [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] in
/-- 既に与えられた源 Z と中間の底 A の間の射から、例外項を直接登録する。 -/
theorem Projective.of_over {A Z : Source p} (g : Z.Y ⟶ A.Y) (e : (g ≫ₘ A.f) = Z.f)
    (h : Line Z.Y) {n : ℕ} (c : Fiber.Charts (A.f ≫ₘ p) g (frames h) n)
    (hn : 0 < n) (ls : List (Line A.Y)) :
    Projective ⟨Z,ls.map (Line.pull g)⟩ := by
  have : IsProper g := c.property _ inferInstance
  cases Z with
  | mk X f =>
    dsimp only at g h e c this ⊢
    subst f
    exact .bundle A (overSource (W:=A) (Y:=⟨X,g ≫ₘ A.f,by assumption⟩) g rfl) h c hn ls

omit [QuasiCompact p] [CompactSpace P] in
theorem Projective.compare (M : Models p) (s : Resolution p) {w : Decorated p}
    (hw : Projective w) :
    let u := (chernData M).terms
    residue 2 (by decide) (u w.1).1 = w.1.degree • residue 2 (by decide) (u (s.model w.1.image)).1 := by
  cases hw with
  | @bundle A B h n c hn _ => exact projective_mod_two A B h c M s hn

omit [QuasiCompact p] [CompactSpace P] in
/-- 次数公式の判定から正の相対次元の射影束をすべて外す。 -/
theorem mod_two_iff_remaining (M : Models p) (s : Resolution p) (d : ℤ) :
    let u := (chernData M).terms
    ModTwo u s d ↔ ∀ Z : Source p, Corrected.codim Z = d → gap Z ≤ 3 →
      (¬ 2 ∣ Z.degree ∨ Contributes Z 3 2) → ¬ Projective ⟨Z,[]⟩ →
      residue 2 (by decide) (u Z).1 = Z.degree • residue 2 (by decide) (u (s.model Z.image)).1 := by
  refine ⟨fun h Z hz hg _ _ => h Z hz hg,?_⟩
  intro h
  apply (modTwo_iff_points M s d).mpr
  intro Z hz hg hc
  by_cases hp : Projective ⟨Z,[]⟩
  · exact hp.compare M s
  exact h Z hz hg hc hp

/-- 射影束以外で残る始域だけに変形表示を使う。変形列中の射影束も自動的に消える。 -/
theorem mod_two_of_projective (s : Resolution p) (d : ℤ)
    (small : ∀ Z : Source p, Corrected.codim Z = d → gap Z ≤ 3 →
      (¬ 2 ∣ Z.degree ∨ Contributes Z 3 2) → ¬ Projective ⟨Z,[]⟩ →
      Presented s ({w | Projective w} ∪ {w | Pulled w}) Z) :
    ModTwo (canonical p) s d := by
  apply (mod_two_iff_remaining (Cotangent.models p) s d).mpr
  intro Z hz hg hc hp
  refine mod_two_at_presentation s d ?_ hz (small Z hz hg hc hp)
  intro w hw
  change Projective w at hw
  cases hw with
  | @bundle A B h n c hn ls => exact parity_projective A B h c hn ls d

end ParityPencil

#print axioms euler_first
#print axioms euler_first_zero
#print axioms projective_first_exact
#print axioms projective_first_push
#print axioms parity_projective_raw
#print axioms parity_projective
#print axioms projective_mod_two
#print axioms ParityPencil.Projective.of_over
#print axioms ParityPencil.mod_two_iff_remaining
#print axioms ParityPencil.mod_two_of_projective

end H4.Stacks433.B
end
