import H4EulerWhitney
import H4EulerNewton
import H4A7Moments
import H4A7Etale
import H4FlagPlaneCut
import H4BOrdinary
import H4EulerBase

/-! # 共通模型の補正項と射影束の Euler 式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
/-- 零次元射影空間の局所的な同型を射影束の同型に移す。 -/
theorem H4.Stacks433.Fiber.Charts.point {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} {f : Y ⟶ X} {L : Cycles.Frames Y}
    (c : H4.Stacks433.Fiber.Charts p f L 0) : IsIso f := by
  obtain ⟨g,hg,eg⟩ := H4.Work.FlagProbe.Plane.zero_iso k
  exact c.property (MorphismProperty.isomorphisms Scheme.{0})
    (show IsIso (projectiveMap k 0) from ⟨g,eg,hg⟩)

/-- 局所自明化が与えられていれば、射影束の滑らかさも従う。 -/
theorem H4.Stacks433.Fiber.Charts.smooth {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} {f : Y ⟶ X} {L : Cycles.Frames Y} {r : ℕ}
    (chart : H4.Stacks433.Fiber.Charts p f L r) : Smooth f := by
  have : IsZariskiLocalAtTarget (@Smooth.{0}) :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget (@Smooth.{0}) RingHom.Smooth inferInstance
  exact chart.property _ (H4.Stacks433.Cotangent.smooth_projective k r)

namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/- ## 整数係数を含む Segre 作用の積公式
-/
section
open Cotangent
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {p : X ⟶ Spec (.of k)} [Smooth p] {q : Y ⟶ Spec (.of k)} [Smooth q]
    [AlgebraicGeometry.IsNoetherian Y]

variable (m : ℤ)

abbrev seriesAt (A : Source q) [Smooth A.f] [GeometricallyIntegral A.f] (L : Line A.Y)
    (r i : ℕ) := momAt m A L (r+i)

abbrev segAt {f : Y ⟶ X} (A : Projectivization p q f) :=
  seriesAt m A.space A.hyperplane (Order.height (genericPoint X)).toNat

omit [IsIntegral Y] in
theorem series_commute_at (A B : Source q) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth B.f] [GeometricallyIntegral B.f] (l : Line A.Y) (h : Line B.Y) (r n i j : ℕ) :
    Commute (seriesAt m A l r i) (seriesAt m B h n j) :=
  moments_commute m A B l h (r+i) (n+j)

omit [IsIntegral Y] in
theorem seg_zero_at {f : Y ⟶ X} (A : Projectivization p q f) : segAt m A 0 = 1 :=
  DFunLike.ext _ _ (normalized_at m _ _ ((covered p).charts A).fibers).2

omit [IsIntegral Y] in
theorem seg_relative_at [IsIntegral Z] {t : Z ⟶ Spec (.of k)} [Smooth t]
    {f : Y ⟶ X} {g : Y ⟶ Z} (A : Projectivization p q f) (T : Projectivization t q g) :
    Todd.t (A7.relativeSeries (segAt m A) (segAt m T)) = Todd.t (segAt m T) - Todd.t (segAt m A) :=
  t_relative _ _ (seg_zero_at m A) (seg_zero_at m T)
    (series_commute_at m _ _ _ _ _ _) (series_commute_at m _ _ _ _ _ _) (series_commute_at m _ _ _ _ _ _)

section
omit [AlgebraicGeometry.IsNoetherian Y]
variable {v : Z ⟶ Spec (.of k)} [Smooth v] (W : Source v)
    [AlgebraicGeometry.IsNoetherian W.Y] {ι : W.Y ⟶ Y} {f : Y ⟶ X} [Smooth (f ≫ₘ p)]

/-- エタールな射の微分の同型を任意の底に引き戻す。 -/
theorem etale_seg_at [Etale f] (D : Projectivization (f ≫ₘ p) (W.f ≫ₘ v) ι)
    (A : Projectivization p (W.f ≫ₘ v) (ι ≫ₘ f)) : segAt m D = segAt m A := by
  have base : f ≫ₘ p = (f ≫ₘ p) ≫ₘ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    change _ = _ ≫ₘ Spec.map (𝟙 (CommRingCat.of k))
    rw [Spec.map_id,Category.comp_id]
  obtain ⟨d⟩ := compare_models (j:=𝟙 W.Y) A D base (by simp) (A7.etale_cover f rfl)
  funext i
  unfold segAt seriesAt
  rw [A7.etale_height f (p:=p) rfl]
  exact comparison_same m d _

variable {l : Line Y} {R : Source (W.f ≫ₘ v)} {u : R.Y ⟶ Y}
    [Smooth R.f] [GeometricallyIntegral R.f]

/-- 相対次元 0 では二点が一致し、超平面束の差の正次数の作用が消える。 -/
theorem point_product_at (c : Fiber.Charts p f (frames l) 0)
    (D : Projectivization (f ≫ₘ p) (W.f ≫ₘ v) ι)
    (A : Projectivization p (W.f ≫ₘ v) (ι ≫ₘ f))
    (sq : IsPullback u R.f f (ι ≫ₘ f)) :
    segAt m D = whitneySum (segAt m A) (seriesAt m R (difference (l.pull u) (l.pull (R.f ≫ₘ ι))) 0) := by
  have := c.point
  let H := difference (l.pull u) (l.pull (R.f ≫ₘ ι))
  have eq : u = R.f ≫ₘ ι := (cancel_mono f).mp (by rw [Category.assoc,sq.w])
  have hh : c₁ R m H = 0 := by
    have := source_noetherian _ R
    unfold H c₁
    rw [eq,difference_first,sub_self]
  have top : seriesAt m R H 0 0 = 1 := by
    unfold H
    rw [Line.pull_comp]
    exact DFunLike.ext _ _ (twist_normalized_at m R W.qp (l.pull u) (l.pull ι)
      (c.base_change_line (W.f ≫ₘ v) sq)).2
  have zero (i : ℕ) (hi : i ≠ 0) : seriesAt m R H 0 i = 0 := by
    apply AddMonoidHom.ext
    intro x
    change sendAt m R ((c₁ R m H ^ (0+i)) (pullB R m x)) = 0
    cases i with
    | zero => contradiction
    | succ j =>
      rw [Nat.zero_add,pow_succ',hh]
      exact map_zero (sendAt m R)
  rw [etale_seg_at m W D A]
  funext n
  change segAt m A n = whitneySum (segAt m A) (seriesAt m R H 0) n
  rw [whitneySum,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · rw [Nat.sub_self,top,mul_one]
  intro i hi h
  rw [Finset.mem_range] at hi
  rw [zero _ (by omega),mul_zero]

/-- 引き戻し先の W は任意。W → Y に平坦性や滑らかさを課さない。 -/
theorem seg_product_at {h : W.Y ⟶ X} (e : (ι ≫ₘ f) = h)
    {r : ℕ} (c : Fiber.Charts p f (frames l) r)
    (D : Projectivization (f ≫ₘ p) (W.f ≫ₘ v) ι) (A : Projectivization p (W.f ≫ₘ v) h)
    (sq : IsPullback u R.f f h) :
    segAt m D = whitneySum (segAt m A) (seriesAt m R (difference (l.pull u) (l.pull (R.f ≫ₘ ι))) r) := by
  subst h
  by_cases hr : 0 < r
  · funext i
    unfold segAt seriesAt
    rw [total_dimension c]
    exact tangent_product_at m W.qp hr c D A sq i
  have : r = 0 := by omega
  subst r
  exact point_product_at m W c D A sq

end
#print axioms etale_seg_at
#print axioms point_product_at
#print axioms seg_product_at
end

section
variable {k : Type} [Field k] [CharZero k] (m : ℤ)
open Cotangent
variable {S T : Scheme.{0}}
    {s : S ⟶ Spec (.of k)} [IsIntegral S] [Smooth s]
    {t : T ⟶ Spec (.of k)} [Smooth t] [AlgebraicGeometry.IsNoetherian T]

variable {f : T ⟶ S} {l : Line T} {r : ℕ} {R : Source t} {u : R.Y ⟶ T}
    [Smooth R.f] [GeometricallyIntegral R.f] [IsIntegral T]

theorem seg_identity_at (qp : QuasiProjective t) (e : (f ≫ₘ s) = t)
    (c : Fiber.Charts s f (frames l) r)
    (D : Projectivization t t (𝟙 T)) (A : Projectivization s t f)
    (sq : IsPullback u R.f f f) :
    segAt m D = whitneySum (segAt m A)
      (seriesAt m R (difference (l.pull u) (l.pull R.f)) r) := by
  subst t
  have : IsProper f := c.property _ inferInstance
  let W : Source s := { Y := T, f := f, qp := qp }
  have a := seg_product_at m (ι:=𝟙 T) (R:=R) W (Category.id_comp f) c D A sq
  rw [Category.comp_id] at a
  exact a

end

/- ## 補正群で使う法 8 への特殊化
-/
section
open Cotangent
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {p : X ⟶ Spec (.of k)} [Smooth p] {q : Y ⟶ Spec (.of k)} [Smooth q] [QuasiCompact q]
    [AlgebraicGeometry.IsNoetherian Y]

abbrev series (A : Source q) [Smooth A.f] [GeometricallyIntegral A.f] (L : Line A.Y)
    (m i : ℕ) := mom A L (m+i)

abbrev seg {f : Y ⟶ X} (A : Projectivization p q f) :=
  series A.space A.hyperplane (Order.height (genericPoint X)).toNat

omit [IsIntegral Y] in
theorem series_commute (A B : Source q) [Smooth A.f] [GeometricallyIntegral A.f]
    [Smooth B.f] [GeometricallyIntegral B.f] (l : Line A.Y) (h : Line B.Y) (m n i j : ℕ) :
    Commute (series A l m i) (series B h n j) :=
  series_commute_at 8 A B l h m n i j

omit [IsIntegral Y] in
theorem seg_zero {f : Y ⟶ X} (A : Projectivization p q f) : seg A 0 = 1 :=
  seg_zero_at 8 A

omit [IsIntegral Y] in
theorem seg_relative [IsIntegral Z] {t : Z ⟶ Spec (.of k)} [Smooth t]
    {f : Y ⟶ X} {g : Y ⟶ Z} (A : Projectivization p q f) (T : Projectivization t q g) :
    Todd.t (A7.relativeSeries (seg A) (seg T)) = Todd.t (seg T) - Todd.t (seg A) :=
  seg_relative_at 8 A T

section
omit [AlgebraicGeometry.IsNoetherian Y]
variable {v : Z ⟶ Spec (.of k)} [Smooth v] (W : Source v)
    [AlgebraicGeometry.IsNoetherian W.Y] {ι : W.Y ⟶ Y} {f : Y ⟶ X} [Smooth (f ≫ₘ p)]

/-- エタールな射の微分の同型を任意の底に引き戻す。 -/
theorem etale_seg [Etale f] (D : Projectivization (f ≫ₘ p) (W.f ≫ₘ v) ι)
    (A : Projectivization p (W.f ≫ₘ v) (ι ≫ₘ f)) : seg D = seg A :=
  etale_seg_at 8 W D A

variable {l : Line Y} {R : Source (W.f ≫ₘ v)} {u : R.Y ⟶ Y}
    [Smooth R.f] [GeometricallyIntegral R.f]

/-- 相対次元 0 では二点が一致し、超平面束の差の正次数の作用が消える。 -/
theorem point_product (c : Fiber.Charts p f (frames l) 0)
    (D : Projectivization (f ≫ₘ p) (W.f ≫ₘ v) ι)
    (A : Projectivization p (W.f ≫ₘ v) (ι ≫ₘ f))
    (sq : IsPullback u R.f f (ι ≫ₘ f)) :
    seg D = whitneySum (seg A) (series R (difference (l.pull u) (l.pull (R.f ≫ₘ ι))) 0) :=
  point_product_at 8 W c D A sq

/-- 引き戻し先の W は任意。W → Y に平坦性や滑らかさを課さない。 -/
theorem seg_product_over {h : W.Y ⟶ X} (e : (ι ≫ₘ f) = h)
    {r : ℕ} (c : Fiber.Charts p f (frames l) r)
    (D : Projectivization (f ≫ₘ p) (W.f ≫ₘ v) ι) (A : Projectivization p (W.f ≫ₘ v) h)
    (sq : IsPullback u R.f f h) :
    seg D = whitneySum (seg A) (series R (difference (l.pull u) (l.pull (R.f ≫ₘ ι))) r) :=
  seg_product_at 8 W e c D A sq

end

variable {f : Y ⟶ X} {l : Line Y} {r : ℕ} {R : Source q} {u : R.Y ⟶ Y}
    [Smooth R.f] [GeometricallyIntegral R.f]
    (qp : QuasiProjective q) (e : (f ≫ₘ p) = q)
    (c : Fiber.Charts p f (frames l) r)
    (D : Projectivization q q (𝟙 Y)) (A : Projectivization p q f)
    (sq : IsPullback u R.f f f)

include e c sq qp in
theorem seg_product :
    seg D = whitneySum (seg A) (series R (difference (l.pull u) (l.pull R.f)) r) :=
  seg_identity_at 8 qp e c D A sq

include e c sq qp in
theorem relative_cubic [IsIntegral Z] {t : Z ⟶ Spec (.of k)} [Smooth t]
    {g : Y ⟶ Z} (T : Projectivization t q g) :
    Todd.t (A7.relativeSeries (seg D) (seg T)) =
      Todd.t (A7.relativeSeries (seg A) (seg T)) +
        -Todd.t (twisted r (first l qp 8) (series R (l.pull u) r)) := by
  let L := l.pull u
  let H := difference L (l.pull R.f)
  have fR := c.base_change_line q sq
  have z : series R H r 0 = 1 := DFunLike.ext _ _ (twist_normalized R qp L l fR).2
  have prod := (multiplicative (seg A) (series R H r) (seg_zero A) z
    (series_commute _ _ _ _ _ _) (series_commute _ _ _ _ _ _) (series_commute _ _ _ _ _ _)).1
  have sh : series R H r = twisted r (first l qp 8) (series R L r) :=
    funext (twist R qp L l fR)
  have s : seg D = whitneySum (seg A) (series R H r) := seg_product qp e c D A sq
  rw [seg_relative,seg_relative,s,prod,sh,← sub_eq_add_neg]
  exact sub_add_eq_sub_sub (Todd.t (seg T)) (Todd.t (seg A)) _

end

/- ## 共通模型の仮想接束と相対接束の比較

底の接束の射影化を取り替える計算には A7 の比較定理を使う。
-/
section
open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

omit [IsIntegral P] in
theorem seg_moved {W Y : Source p} (g : Y.Y ⟶ W.Y) [IsProper g] (e : (g ≫ₘ W.f) = Y.f)
    (A : Projectivization (W.f ≫ₘ p) (Y.f ≫ₘ p) g) :
    letI := source_noetherian p Y
    A7.movedSource M g e = seg A := by
  have := source_noetherian p Y
  have pb : IsPullback (𝟙 W.Y) (W.f ≫ₘ p) (W.f ≫ₘ p)
      (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by
    change IsPullback (𝟙 W.Y) _ _ (Spec.map (𝟙 (CommRingCat.of k)))
    rw [Spec.map_id]
    exact .of_horiz_isIso ⟨by simp⟩
  obtain ⟨c⟩ := compare_models (j:=g) (M W).1 A pb.w rfl (matched pb)
  funext i
  exact A7.compare_moved g e _ _ c (W.dim+i)

variable (W : Source p) (V : Source (W.f ≫ₘ p)) [Smooth V.f] [GeometricallyIntegral V.f]
    (l : Line V.Y) (r : ℕ)

abbrev fiberSeries (i : ℕ) :=
  moved (W:=W) (Y:=composite W V) V.f rfl V projections l (r+i)

theorem cap_twist (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) :
    Todd.t (cap M projections (composite W V)) =
      (Todd.t (pulledCap (W:=W) (Y:=composite W V) V.f rfl projections M) : AddMonoid.End (CH V.Y 8)) +
        -Todd.t (twisted r (c₁ V 8 l) (fiberSeries W V l r)) := by
  let Y := composite W V
  let A := projectivize (W.f ≫ₘ p) (Y.f ≫ₘ p) V.f Y.qp
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  let u := pullback.snd V.f V.f
  have sq : IsPullback u R.f V.f V.f := (IsPullback.of_hasPullback V.f V.f).flip
  have eq : (V.f ≫ₘ W.f ≫ₘ p) = Y.f ≫ₘ p := (Category.assoc ..).symm
  have := source_noetherian p Y
  have := source_noetherian _ V
  have h := relative_cubic (R:=R) (u:=u) Y.qp eq c (M Y).1 A sq (M Y).2
  have e : first l Y.qp 8 = c₁ V 8 l := same_first Y.qp V.qp l
  rw [e] at h
  rw [A7.pulled_relative,seg_moved M (W:=W) (Y:=Y) V.f rfl A]
  exact h

end

/- ## 共通模型上の三次補正項

法 8 のまま、任意の Chow 類を射影束へ引き戻した上で計算する。
-/
section
open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
variable (W : Source p) (V : Source (W.f ≫ₘ p)) [Smooth V.f] [GeometricallyIntegral V.f]
    (l : Line V.Y) (r : ℕ)

abbrev baseSeries (i : ℕ) := baseMoment (W:=W) V projections l (r+i)

omit [IsIntegral P] in
theorem fiber_series_zero (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) :
    fiberSeries W V l r 0 = 1 := by
  let Y := composite W V
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  have := source_noetherian p Y
  have fR := c.base_change_line (Y.f ≫ₘ p) (IsPullback.of_hasPullback V.f V.f).flip
  exact DFunLike.ext _ _ (normalized R _ fR).2

omit [IsIntegral P] in
theorem fiber_series_commute (i j : ℕ) :
    Commute (fiberSeries W V l r i) (fiberSeries W V l r j) := by
  let Y := composite W V
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  have := source_noetherian p Y
  let L := l.pull (pullback.snd V.f V.f)
  exact series_commute R R L L r r i j

omit [IsIntegral P] in
theorem fiber_line_commute (i : ℕ) :
    Commute (c₁ V 8 l) (fiberSeries W V l r i) := by
  let Y := composite W V
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  have := source_noetherian p Y
  have := source_noetherian _ V
  have e : c₁ V 8 l = first l Y.qp 8 := same_first V.qp Y.qp l
  rw [e]
  exact moment_line R ((projections Y).source _) (l.pull (pullback.snd V.f V.f)) Y.qp (r+i) l

section
variable {G : Type} [AddCommGroup G]

theorem cubic_apply (h : AddMonoid.End G) (a : ℕ → AddMonoid.End G)
    (ha : a 0 = 1) (ah : ∀ i, Commute h (a i)) (aa : ∀ i j, Commute (a i) (a j)) (z : G) :
    (-Todd.t (twisted r h a)) z =
      -Todd.t a z - (r+1) • (h^3) z + 3 • (h^2) (a 1 z) +
        3 • h (a 1 (a 1 z)) - 6 • h (a 2 z) := by
  rw [twisted_cubic r h a ha ah aa,mul_assoc (3 : AddMonoid.End G),
    mul_assoc (3 : AddMonoid.End G) h,mul_assoc (6 : AddMonoid.End G),pow_two (a 1)]
  rfl

end

/-- 基本類に限らず、底から引き戻した任意の類に対する一次 Euler 公式。 -/
theorem euler_eight (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)
    (x : CH W.Y 8) :
    letI := source_noetherian p W
    let F (j : ℕ) (y : CH W.Y 8) := (c₁ V 8 l ^ j) (pullB V 8 y)
    let a := baseSeries W V l r
    Todd.t (cap M projections (composite W V)) (pullB V 8 x) =
      pullB V 8 (Todd.t (cap M projections W) x) +
        (-pullB V 8 (Todd.t a x) - (r+1) • F 3 x +
          3 • F 2 (a 1 x) + 3 • F 1 (a 1 (a 1 x)) - 6 • F 1 (a 2 x)) := by
  have := source_noetherian p W
  let Y := composite W V
  let a := baseSeries W V l r
  let b : ℕ → AddMonoid.End (CH V.Y 8) := fiberSeries W V l r
  let u := pullB V 8
  let h := c₁ V 8 l
  let t : ℕ → AddMonoid.End (CH V.Y 8) := pulledCap (W:=W) (Y:=Y) V.f rfl projections M
  have move (i : ℕ) (y : CH W.Y 8) : u (a i y) = b i (u y) :=
    moved_pull (W:=W) (Y:=Y) V.f rfl V projections l (r+i) y
  have cap_eq (i : ℕ) (y : CH W.Y 8) : u (cap M projections W i y) = t i (u y) :=
    cap_pull (W:=W) (Y:=Y) V.f rfl projections M i y
  have pa := (Todd.commute u a b move x).1
  have pt := (Todd.commute u _ t cap_eq x).1
  have e := cubic_apply r h b (fiber_series_zero W V l r c)
    (fiber_line_commute W V l r) (fiber_series_commute W V l r) (u x)
  rw [← pa,← move 1 x,← move 1 (a 1 x),← move 2 x] at e
  dsimp only
  rw [cap_twist M W V l r c]
  change Todd.t t (u x) + (-Todd.t (twisted r h b)) (u x) = _
  rw [← pt,e]
  rfl

end

/- ## 超平面切断と射影束の順像の係数変換
-/
section
open B
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} {q : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType q] [AlgebraicGeometry.IsNoetherian X]
    (V : Source q) [Smooth V.f] [GeometricallyIntegral V.f] (l : Line V.Y)
    (m : ℤ) (hm : m ∣ 8)

omit [CharZero k] [LocallyOfFiniteType q] in
theorem reduce_pull (x : CH X 8) :
    residue m hm (pullB V 8 x) = pullB V m (residue m hm x) := by
  have := source_noetherian q V
  suffices (residue m hm).comp (flatPull V.f 8) = (flatPull V.f m).comp (residue m hm) from
    DFunLike.congr_fun this x
  apply ext_prime
  intro y
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,flatPull_prime,
    residue_prime,residue_prime,flatPull_prime]

omit [Smooth V.f] [AlgebraicGeometry.IsNoetherian X] [GeometricallyIntegral V.f] in
theorem reduce_line (z : CH V.Y 8) :
    residue m hm (c₁ V 8 l z) = c₁ V m l (residue m hm z) := by
  have := source_noetherian q V
  have e := residue_act m hm (V.f ≫ₘ q) (line V.qp (frames l)) 1 z
  rw [line_first,line_first] at e
  exact e

omit [Smooth V.f] [AlgebraicGeometry.IsNoetherian X] [GeometricallyIntegral V.f] in
theorem reduce_power (j : ℕ) (x : CH V.Y 8) :
    residue m hm ((c₁ V 8 l ^ j) x) = (c₁ V m l ^ j) (residue m hm x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ']
    change residue m hm (c₁ V 8 l ((c₁ V 8 l ^ j) _)) = c₁ V m l ((c₁ V m l ^ j) _)
    rw [reduce_line V l m hm,ih]

theorem reduce_hyper (j : ℕ) (x : CH X 8) :
    residue m hm ((c₁ V 8 l ^ j) (pullB V 8 x)) = (c₁ V m l ^ j) (pullB V m (residue m hm x)) := by
  rw [reduce_power V l,reduce_pull]

theorem reduce_moment (j : ℕ) (x : CH X 8) :
    let d := Work.T03.descend q V
    residue m hm (properPush V.f d 8 ((c₁ V 8 l ^ j) (pullB V 8 x))) =
      properPush V.f d m ((c₁ V m l ^ j) (pullB V m (residue m hm x))) := by
  dsimp only
  rw [residue_push,reduce_hyper]

omit [AlgebraicGeometry.IsNoetherian X] in
theorem parity_terms (r : ℕ) (b d u v w z : CH X 2) :
    b + (-d - (r+1) • u + 3 • v + 3 • w - 6 • z) =
      (r+1) • u + v + w + (b-d) := by
  have twice (y : CH X 2) : y + y = 0 := by rw [← two_zsmul,multiple_zero]
  have minus (y : CH X 2) : -y = y := neg_eq_of_add_eq_zero_left (twice y)
  have three (y : CH X 2) : 3 • y = y := by rw [succ_nsmul,two_nsmul,twice,zero_add]
  have six (y : CH X 2) : 6 • y = 0 := by
    rw [show (6 : ℕ) = 3+3 by decide,add_smul,three,twice]
  simp only [three,six,sub_eq_add_neg,minus]
  ac_rfl

omit [AlgebraicGeometry.IsNoetherian X] in
/-- 法 2 では三次の交叉項のうち二つだけが残る。 -/
theorem parity_cubic (r : ℕ) (b d u v w z : CH X 8) :
    residue 2 (by decide) (b + (-d - (r+1) • u + 3 • v + 3 • w - 6 • z)) =
      (r+1) • residue 2 (by decide) u + residue 2 (by decide) v +
        residue 2 (by decide) w + residue 2 (by decide) (b-d) := by
  simp only [map_add,map_sub,map_neg,map_nsmul]
  exact parity_terms r _ _ _ _ _ _

section
variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
    (W : Source p) (V : Source (W.f ≫ₘ p)) [Smooth V.f] [GeometricallyIntegral V.f]
    (l : Line V.Y) (r : ℕ)

theorem euler_two (chart : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)
    (x : CH W.Y 8) :
    letI := source_noetherian p W
    let F (j : ℕ) (y : CH W.Y 2) := (c₁ V 2 l ^ j) (pullB V 2 y)
    let c (y : CH W.Y 2) := properPush V.f (Work.T03.descend _ V) 2 (F (r+1) y)
    let z := residue 2 (by decide) x
    let a := residue 2 (by decide)
      (Todd.t (cap M projections W) x - Todd.t (baseSeries W V l r) x)
    residue 2 (by decide) (Todd.t (cap M projections (composite W V)) (pullB V 8 x)) =
      (r+1) • F 3 z + F 2 (c z) + F 1 (c (c z)) + F 0 a := by
  have := source_noetherian p W
  let c (y : CH W.Y 2) := properPush V.f (Work.T03.descend _ V) 2
    ((c₁ V 2 l ^ (r+1)) (pullB V 2 y))
  have move (y : CH W.Y 8) : residue 2 (by decide) (baseSeries W V l r 1 y) =
      c (residue 2 (by decide) y) := reduce_moment V l 2 (by decide) (r+1) y
  have e := euler_eight M W V l r chart x
  dsimp only at e
  have a := congrArg (residue (P:=V.Y) 2 (by decide)) e
  rw [parity_cubic,reduce_hyper,reduce_hyper,reduce_hyper,move,move,move,← map_sub,reduce_pull] at a
  exact a

end

end

#print axioms etale_seg
#print axioms point_product
#check seg_product_over
#print axioms seg_product_over
#print axioms seg_product
#check euler_eight
#print axioms euler_eight
#print axioms euler_two

end H4.Stacks433.EulerGeometry
