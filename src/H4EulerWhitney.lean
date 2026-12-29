import H4EulerTangent

/-! # 第二のグラフと接束の Segre 作用の積公式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/- ## 対角の局所方程式と接方向の座標の比較
-/
section
open H4.LM.Bertini
section
variable {K : Type} [Field K] {T : Scheme.{0}} {x y : T}

def selfValue (L : Line T) : Values T := fun t => (L.frame t t).val

def localValues (L : Line T) (a : Values T) : Values T := fun t => localEq L a t

theorem value_times_frame (L : Line T) (a : Values T) :
    selfValue L * localValues L a = a := by
  funext t
  change (L.frame t t).val * (a t * ((L.frame t t)⁻¹).val) = a t
  rw [mul_left_comm,Units.mul_inv,mul_one]

theorem descend_scale (u : S K ⟶ T) [SurjectiveOnStalks u] (c : K) (hc : c ≠ 0) :
    ∃ s : kappa (u (pt K)), s ≠ 0 ∧ ∀ a b : Values T,
      atPoint u a = c * atPoint u b →
      atField (u (pt K)) (a (u (pt K))) = s * atField (u (pt K)) (b (u (pt K))) := by
  obtain ⟨d,hd⟩ := u.stalkMap_surjective (pt K) (fieldIso K c)
  have h : IsUnit d := IsUnit.of_map (u.stalkMap _).hom _ (hd.symm ▸ (isUnit_iff_ne_zero.2 hc).map _)
  refine ⟨atField _ d,(h.map _).ne_zero,fun a b e => ?_⟩
  rw [← map_mul]
  apply Work.T03.reflected
  rw [map_mul,hd]
  have q := congrArg (fieldIso K) e
  rw [point_value,map_mul,point_value] at q
  exact q

theorem tensor_transition (L M : Line T) (h : x ⤳ y) :
    (frames (L.tensor M)).ratioGerm h = (frames L).ratioGerm h * (frames M).ratioGerm h := by
  rw [ratio,ratio,ratio]
  exact congrArg Units.val (mul_div_mul_comm (L.frame x x) (M.frame x x)
    (L.frame y x) (M.frame y x))

theorem difference_transition (L M : Line T) (h : x ⤳ y) :
    (frames (difference L M)).ratioGerm h * (frames M).ratioGerm h = (frames L).ratioGerm h := by
  rw [difference,tensor_transition,mul_assoc,ratio M.dual,ratio M]
  have e : M.dual.frame x x / M.dual.frame y x = (M.frame x x / M.frame y x)⁻¹ :=
    by
      change (M.frame x x)⁻¹ / (M.frame y x)⁻¹ = _
      simp [div_eq_mul_inv,mul_comm]
  rw [e,Units.inv_mul,mul_one]

theorem regular_difference {L M N : Line T} {s : kappa x} {h : x ⤳ y}
    (e : RegularRatio (frames L) (frames (M.tensor N)) s h) :
    RegularRatio (frames (difference L M)) (frames N) s h := by
  obtain ⟨v,hv⟩ := e
  refine ⟨v,?_⟩
  apply mul_left_cancel₀ (ratio_ne (frames M) h)
  rw [← mul_assoc,mul_comm (atField x ((frames M).ratioGerm h)),← map_mul,
    difference_transition,hv,tensor_transition,map_mul,mul_assoc]

theorem product_matches {L M N : Line T} {s : kappa x} (h : x ⤳ y)
    (a b d : Values T)
    (ha : germ h (a y) = (frames L).ratioGerm h * a x)
    (hb : germ h (b y) = (frames M).ratioGerm h * b x)
    (hd : germ h (d y) = (frames N).ratioGerm h * d x)
    (e : atField x (a x) = s * atField x ((b*d) x)) :
    Matches (frames L) (frames (M.tensor N)) s h (a y) (b y*d y) := by
  have t : germ h (b y*d y) = (frames (M.tensor N)).ratioGerm h * ((b*d) x) := by
    rw [map_mul,hb,hd,tensor_transition,Pi.mul_apply,mul_mul_mul_comm]
  unfold Matches atGen
  rw [RingHom.comp_apply,RingHom.comp_apply,ha,t,map_mul,map_mul,e]
  ring
end

end

/- ## 二点が定める射影方向のグラフ上での消滅
-/
section
open H4.LM.Bertini Cotangent
variable {K k : Type} [Field K] [Field k] {T X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {l : Line Y} {r : ℕ}
    {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ Y}
    {D : Projectivization (f ≫ₘ p) q₀ ι}
    {a b : T ⟶ Y} {v : T ⟶ D.space.Y}

namespace Trivialization
variable (C : Trivialization p f l r) (i : Fin (r+1))

def equation (a b : T ⟶ Y) (j : Fin r) : Values T :=
  read b (C.row (i.succAbove j)) - read a (C.relative i j) * read b (C.row i)

def velocity (D : Projectivization (f ≫ₘ p) q₀ ι)
    (v : T ⟶ D.space.Y) (j : Fin r) : Values T :=
  read v ((C.frame i).entries D.quotient (Fin.natAdd C.dim j).succ)

theorem equation_value (t : S K ⟶ T) (j : Fin r) :
    atPoint t (C.equation i a b j) = C.delta i (t ≫ₘ a) (t ≫ₘ b) j := by
  rw [equation,map_sub,map_mul,point_comp,point_comp,point_comp,delta]

theorem equation_unit (e : (a ≫ₘ f) = b ≫ₘ f) (y : T) (h : a y ∈ C.W i)
    (ne : (T.fromSpecResidueField y ≫ₘ a) ≠ (T.fromSpecResidueField y ≫ₘ b)) :
    ∃ j, IsUnit (C.equation i a b j y) := by
  let t := T.fromSpecResidueField y
  have m : (t ≫ₘ a) (pt (T.residueField y)) ∈ C.W i := by
    rw [Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply]
    exact h
  obtain ⟨j,hj⟩ := C.delta_ne i (by rw [Category.assoc,Category.assoc,e]) m ne
  rw [← C.equation_value,point_unit] at hj
  have w : t (pt (T.residueField y)) = y := Scheme.fromSpecResidueField_apply _ _
  exact ⟨j,(congrArg (fun z => IsUnit (C.equation i a b j z)) w).mp hj⟩

theorem equation_germ (e : (a ≫ₘ f) = b ≫ₘ f) {x y : T} (h : x ⤳ y) (hy : a y ∈ C.W i)
    (j : Fin r) :
    germ h (C.equation i a b j y) =
      (frames (l.pull b)).ratioGerm h * C.equation i a b j x := by
  have m : f (b y) ∈ C.U := by
    rw [← Scheme.Hom.comp_apply,← e]
    exact C.inside i hy
  have u (t : Fin (r+1)) := read_law b h _ (C.row_germ t _ m)
  have q : germ h (read a (C.relative i j) y) = read a (C.relative i j) x := by
    rw [read_germ,C.relative_germ i j _ hy]
    rfl
  simp only [equation,Pi.sub_apply,Pi.mul_apply,map_sub,map_mul,u,q,pulled_ratio,mul_sub]
  rw [mul_left_comm]

theorem velocity_regular (e : (v ≫ₘ D.space.f ≫ₘ ι) = a) (y : T) (h : a y ∈ C.W i) (j : Fin r) :
    CoherentAt (D.hyperplane.pull v) (C.velocity i D v j) y := by
  have hv : (D.space.f ≫ₘ ι) (v y) ∈ C.W i := by rw [← Scheme.Hom.comp_apply,e]; exact h
  exact coherent_read v _ _ _ (test_regular D.quotient
    (some ⟨(C.frame i).V,(C.frame i).a (Fin.natAdd C.dim j)⟩) _ hv)

theorem velocity_unit (e : (v ≫ₘ D.space.f ≫ₘ ι) = a) (y : T) (h : a y ∈ C.W i)
    (vert : Vertical f D (v y)) : ∃ j, IsUnit (C.velocity i D v j y) := by
  have hv : (D.space.f ≫ₘ ι) (v y) ∈ C.W i := by rw [← Scheme.Hom.comp_apply,e]; exact h
  obtain ⟨j,hj⟩ := C.slope_unit i (v y) hv vert
  exact ⟨j,(read_unit _ _ _).2 hj⟩

end Trivialization

/-- 対角を外れた特殊化で、二つの超平面束の商は単元で表される。 -/
theorem direction_regular [Smooth p] (chart : Fiber.Charts p f (frames l) r)
    (e : (a ≫ₘ f) = b ≫ₘ f) (ev : (v ≫ₘ D.space.f ≫ₘ ι) = a)
    (t : S K ⟶ T) [SurjectiveOnStalks t] (vert : Vertical f D (v (t (pt K))))
    (d : K) (hd : d ≠ 0)
    (dir : ∀ (C : Trivialization p f l r) (i : Fin (r+1)), (t ≫ₘ a) (pt K) ∈ C.W i →
      ∀ j : Fin r, C.delta i (t ≫ₘ a) (t ≫ₘ b) j =
        d * atPoint (t ≫ₘ a) (C.row i) *
          atPoint (t ≫ₘ v) ((C.frame i).entries D.quotient (Fin.natAdd C.dim j).succ)) :
    ∃ s : kappa (t (pt K)), s ≠ 0 ∧ ∀ y : T, ∀ h : t (pt K) ⤳ y,
      (T.fromSpecResidueField y ≫ₘ a) ≠ (T.fromSpecResidueField y ≫ₘ b) →
      RegularRatio (frames (difference (l.pull b) (l.pull a)))
        (frames (D.hyperplane.pull v)) s h := by
  let M := D.hyperplane.pull v
  have nz : atPoint t (selfValue M) ≠ 0 := (point_unit _ _).2 (Units.isUnit _)
  obtain ⟨s,hs,hg⟩ := descend_scale t _ (mul_ne_zero hd nz)
  refine ⟨s,hs,fun y h ne => ?_⟩
  obtain ⟨C,i,hy⟩ := Trivialization.frames_at chart (a y)
  have hw : a y ∈ C.W i := hy
  have hx : a (t (pt K)) ∈ C.W i := (h.map a.continuous).mem_open (C.W i).isOpen hw
  let B := read a (C.row i)
  have hb : germ h (B y) = (frames (l.pull a)).ratioGerm h * B (t (pt K)) := by
    rw [pulled_ratio]
    exact read_law a h _ (C.row_germ _ _ (C.inside i hw))
  have pairs (j : Fin r) :
      Matches (frames (l.pull b)) (frames ((l.pull a).tensor M)) s h
        (C.equation i a b j y) (B y * localValues M (C.velocity i D v j) y) := by
    apply product_matches h _ B (localValues M (C.velocity i D v j))
      (C.equation_germ i e h hw j) hb (localEq_germ M _ h (C.velocity_regular i ev y hw j))
    apply hg
    have q : atPoint t (C.velocity i D v j) =
        atPoint t (selfValue M) * atPoint t (localValues M (C.velocity i D v j)) := by
      rw [← map_mul,value_times_frame]
    rw [C.equation_value,dir C i hx,← point_comp t a,← point_comp t v,map_mul]
    change d * atPoint t B * atPoint t (C.velocity i D v j) = _
    rw [q]
    ring
  obtain ⟨j,uj⟩ := C.equation_unit i e y hw ne
  obtain ⟨k,uk⟩ := C.velocity_unit i ev y hw (vertical_down f D (h.map v.continuous) vert)
  have ub : IsUnit (B y) := (read_unit _ _ _).2 (C.row_pivot i hw).1
  exact regular_difference (regular_of_matches uj (ub.mul ((localEq_unit M _ _).2 uk))
    (pairs j) (pairs k))

end

/- ## 対角に残る余次元 1 の点
-/
section
open Cotangent
variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {l : Line Y} {n : ℕ}
    {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ Y}
    {D : Projectivization (f ≫ₘ p) q₀ ι}
    {R : Source q₀} {u : R.Y ⟶ Y}

def diag (sq : IsPullback u R.f f (ι ≫ₘ f)) : T₀ ⟶ R.Y :=
  sq.lift ι (𝟙 T₀) (Category.id_comp _).symm

theorem diag_base (sq : IsPullback u R.f f (ι ≫ₘ f)) : (diag sq ≫ₘ R.f) = 𝟙 T₀ := sq.lift_snd ..
theorem diag_other (sq : IsPullback u R.f f (ι ≫ₘ f)) : (diag sq ≫ₘ u) = ι := sq.lift_fst ..

instance diag_closed (sq : IsPullback u R.f f (ι ≫ₘ f)) : IsClosedImmersion (diag sq) :=
  section_closed R.f _ (diag_base sq)

theorem diag_identity (sq : IsPullback u R.f f (ι ≫ₘ f)) {T : Scheme.{0}} (w : T ⟶ R.Y)
    (e : (w ≫ₘ R.f ≫ₘ ι) = w ≫ₘ u) : (w ≫ₘ R.f ≫ₘ diag sq) = w := by
  apply sq.hom_ext
  · rw [Category.assoc,Category.assoc,diag_other,e]
  · rw [Category.assoc,Category.assoc,diag_base,Category.comp_id]

theorem section_at {T Z : Scheme.{0}} (g : T ⟶ Z) (s : Z ⟶ T) (t : T)
    (e : (T.fromSpecResidueField t ≫ₘ g ≫ₘ s) = T.fromSpecResidueField t) :
    s (g t) = t := by
  let a : Spec (T.residueField t) := default
  have h := congrArg (fun j => j a) e
  simpa only [Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply] using h

variable [LocallyOfFiniteType q₀] [Smooth R.f] [GeometricallyIntegral R.f]

theorem generic_distinct [CharZero k] (c : Fiber.Charts p f (frames l) (n+1))
    (sq : IsPullback u R.f f (ι ≫ₘ f)) (x : T₀) :
    let w := R.Y.fromSpecResidueField (Flag.liftPoint R.f x)
    (w ≫ₘ R.f ≫ₘ ι) ≠ w ≫ₘ u := by
  intro w eq
  have h := section_at R.f (diag sq) _ (diag_identity sq w eq)
  rw [Flag.projection] at h
  have a := closed_height (diag sq) x
  rw [h,Fiber.lift_height (c.base_change q₀ sq)] at a
  have lt : Order.height x < Order.height x + ((n+1 : ℕ) : ℕ∞) := by
    simpa only [add_zero] using (ENat.add_lt_add_iff_left (finite_height q₀ x).ne).2
      (by exact_mod_cast Nat.zero_lt_succ n : (0 : ℕ∞) < ((n+1 : ℕ) : ℕ∞))
  exact lt.ne a.symm

abbrev diagOn (D : Projectivization (f ≫ₘ p) q₀ ι) (sq : IsPullback u R.f f (ι ≫ₘ f)) :=
  diagonal R D.space (diag sq) (diag_base sq)

omit [LocallyOfFiniteType q₀] [Smooth R.f] [GeometricallyIntegral R.f] in
theorem exceptional_point (sq : IsPullback u R.f f (ι ≫ₘ f))
    (t : ↥(pullback R.f D.space.f))
    (e : let w := (pullback R.f D.space.f).fromSpecResidueField t
         (w ≫ₘ prod₁ R D.space ≫ₘ R.f ≫ₘ ι) = w ≫ₘ prod₁ R D.space ≫ₘ u) :
    diagOn D sq (prod₂ R D.space t) = t := by
  let w := (pullback R.f D.space.f).fromSpecResidueField t
  apply section_at
  apply pullback.hom_ext
  · have q : (w ≫ₘ prod₁ R D.space) ≫ₘ R.f ≫ₘ ι = (w ≫ₘ prod₁ R D.space) ≫ₘ u := by
      rw [Category.assoc,Category.assoc]; exact e
    have a := diag_identity sq _ q
    rw [Category.assoc] at a
    rw [Category.assoc,Category.assoc,diagonal_front,← Category.assoc (prod₂ R D.space),
      show (prod₂ R D.space ≫ₘ D.space.f) = prod₁ R D.space ≫ₘ R.f from pullback.condition.symm,
      Category.assoc]
    exact a
  · rw [Category.assoc,Category.assoc,diagonal_back,Category.comp_id]

omit [GeometricallyIntegral R.f] in
theorem direction_exception (c : Center D n) (sq : IsPullback u R.f f (ι ≫ₘ f))
    {x : T₀} {g y : ↥(pullback R.f D.space.f)}
    (ev : D.space.f (prod₂ R D.space g) = x)
    (ht : Order.height g = Order.height x + n + 1)
    (vert : Vertical f D (prod₂ R D.space g))
    (hy : y ⋖ g) (same : diagOn D sq (prod₂ R D.space y) = y) :
    y = diagOn D sq (c.point x) := by
  let b (z : T₀) := diagOn D sq (c.point z)
  have hb (z : T₀) : Order.height (b z) = Order.height z + n :=
    (closed_height (diagOn D sq) _).trans (c.height z)
  have le : prod₂ R D.space y ≤ prod₂ R D.space g := hy.1.le.map (prod₂ R D.space).continuous
  have im : D.space.f (prod₂ R D.space y) ≤ x := by
    rw [← ev]
    exact (show prod₂ R D.space g ⤳ prod₂ R D.space y from le).map D.space.f.continuous
  apply cover_image q₀ (prod₂ R D.space ≫ₘ D.space.f ≫ₘ q₀) b n hb ht hy im
  have q := c.upper _ (vertical_down f D le vert)
  have h : diagOn D sq (prod₂ R D.space y) ≤ b (D.space.f (prod₂ R D.space y)) :=
    q.map (diagOn D sq).continuous
  rwa [same] at h

end

/- ## 二点の方向が与える第二のグラフ

生成点の剰余体上で二点を結ぶ直線の微分を使う。
対角以外で超平面束の差と接空間の超平面束が一致する。
-/
section
open Cotangent
variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {l : Line Y} {n : ℕ}
    {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ Y}
    {D : Projectivization (f ≫ₘ p) q₀ ι}
    {R : Source q₀} {u : R.Y ⟶ Y}

open H4.LM.Bertini
variable [CharZero k] [Smooth p] [LocallyOfFiniteType q₀]
    [Smooth R.f] [GeometricallyIntegral R.f]

theorem second_graph (c : Fiber.Charts p f (frames l) (n+1))
    (D : Projectivization (f ≫ₘ p) q₀ ι)
    (sq : IsPullback u R.f f (ι ≫ₘ f)) (x : T₀) :
    Graph R D.space (difference (l.pull u) (l.pull (R.f ≫ₘ ι))) D.hyperplane x
      (diagOn D sq ((verticalCenter c D).point x)) := by
  let z := Flag.liftPoint R.f x
  let K := R.Y.residueField z
  let : Infinite K := Fiber.infiniteResidue (R.f ≫ₘ q₀) z
  let w : S K ⟶ R.Y := R.Y.fromSpecResidueField z
  let a := w ≫ₘ R.f ≫ₘ ι
  let b := w ≫ₘ u
  have e : (a ≫ₘ f) = b ≫ₘ f := by unfold a b; simp only [Category.assoc,sq.w]
  have ne : a ≠ b := generic_distinct c sq x
  obtain ⟨v,ev,vert,d,hd,dir⟩ := tangent_point c D (Category.assoc w R.f ι) e ne
  let j := pullback.lift w v ev.symm
  let t := pt K
  let P := prod₁ R D.space
  let Q := prod₂ R D.space
  let a' := P ≫ₘ R.f ≫ₘ ι
  let b' := P ≫ₘ u
  have jp : (j ≫ₘ P) = w := pullback.lift_fst ..
  have jq : (j ≫ₘ Q) = v := pullback.lift_snd ..
  have ja : (j ≫ₘ a') = a := by unfold a'; rw [← Category.assoc,jp]
  have jb : (j ≫ₘ b') = b := by unfold b'; rw [← Category.assoc,jp]
  have : SurjectiveOnStalks (j ≫ₘ P) := by rw [jp]; infer_instance
  have : SurjectiveOnStalks j := SurjectiveOnStalks.of_comp _ P
  have eq₀ : (Q ≫ₘ D.space.f) = P ≫ₘ R.f := pullback.condition.symm
  have eq : (Q ≫ₘ D.space.f ≫ₘ ι) = a' := by rw [← Category.assoc,eq₀,Category.assoc]
  have vert' : Vertical f D (Q (j t)) := by rw [← Scheme.Hom.comp_apply,jq]; exact vert
  obtain ⟨s,hs,reg⟩ := direction_regular (a:=a') (b:=b') (D:=D) c
    (by unfold a' b'; simp only [Category.assoc,sq.w]) eq j vert' d hd
    (by rw [ja,jb,jq]; exact dir)
  have ef : P (j t) = z := by
    rw [← Scheme.Hom.comp_apply,jp]
    exact Scheme.fromSpecResidueField_apply z _
  have deg := degree_one P j t
  have hg : Order.height (j t) = Order.height x + n + 1 := by
    rw [← ResidueHeight.height_image (R.f ≫ₘ q₀) P _ (by rw [deg]; decide),ef]
    unfold z
    rw [Fiber.lift_height (c.base_change q₀ sq),Nat.cast_succ,add_assoc]
  have qg : D.space.f (Q (j t)) = x := by
    rw [← Scheme.Hom.comp_apply,eq₀]
    change R.f (P (j t)) = x
    rw [ef]
    exact Flag.projection _ _
  let B := verticalCenter c D
  refine ⟨j t,ef,deg,?_,s,hs,fun y hy hne => ?_⟩
  · apply lt_of_le_of_lt (Order.height_mono (B.upper _ vert'))
    rw [B.height,qg,hg,add_assoc,ENat.add_lt_add_iff_left (finite_height q₀ x).ne]
    exact_mod_cast Nat.lt_succ_self n
  · rw [pull_difference,← Line.pull_comp,← Line.pull_comp]
    exact reg y hy.1.le (fun h => hne
      (direction_exception B sq qg hg vert' hy (exceptional_point (D:=D) sq y h)))

end

/- ## 射影束の接束に対する Segre 作用の積公式

二つの有理射のグラフを垂直接空間の射影化に沿って比較する。
各素サイクル上の例外因子の係数は、超平面切断の順像で消去できる。
-/
section
open Cotangent
variable (m : ℤ)
variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {l : Line Y} {n : ℕ}
    {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ Y}
    {D : Projectivization (f ≫ₘ p) q₀ ι}
    {R : Source q₀} {u : R.Y ⟶ Y}
variable [CharZero k] [IsIntegral X] [Smooth p] [IsIntegral Y] [Smooth (f ≫ₘ p)]
    [LocallyOfFiniteType q₀] [QuasiCompact q₀] [AlgebraicGeometry.IsNoetherian T₀]
    [Smooth R.f] [GeometricallyIntegral R.f]

omit [IsIntegral X] [IsIntegral Y] [Smooth (f ≫ₘ p)] [QuasiCompact q₀] in
theorem second_formula_at (c : Fiber.Charts p f (frames l) (n+1))
    (D : Projectivization (f ≫ₘ p) q₀ ι) (sq : IsPullback u R.f f (ι ≫ₘ f)) (x : T₀) :
    ∃ a : ℤ, ∀ i : ℕ, momAt m R (difference (l.pull u) (l.pull (R.f ≫ₘ ι))) (i+1) (prime m x) =
      a • sendAt m D.space ((c₁ D.space m D.hyperplane ^ i) (prime m ((verticalCenter c D).point x))) := by
  let b := (verticalCenter c D).point x
  have sec := section_point (prod₂ R D.space) (diagOn D sq)
    (diagonal_back R D.space (diag sq) (diag_base sq)) b
  exact (second_graph c D sq x).second_formula m sec.1 sec.2
    (diagonal_vanish m R D.space (diag sq) (diag_base sq) u (R.f ≫ₘ ι) l
      (by rw [diag_other,← Category.assoc,diag_base,Category.id_comp]) b)

/-- 射影束の相対接束を、超平面束の差の順像で表す。 -/
theorem tangent_product_at (q : QuasiProjective q₀) {r : ℕ} (hr : 0 < r)
    (c : Fiber.Charts p f (frames l) r)
    (D : Projectivization (f ≫ₘ p) q₀ ι) (A : Projectivization p q₀ (ι ≫ₘ f))
    (sq : IsPullback u R.f f (ι ≫ₘ f)) (i : ℕ) :
    momAt m D.space D.hyperplane ((Order.height (genericPoint X)).toNat + r + i) =
      convolution (momAt m A.space A.hyperplane) (momAt m R (difference (l.pull u) (l.pull (R.f ≫ₘ ι))))
        (Order.height (genericPoint X)).toNat r i := by
  obtain _ | n := r
  · exact (Nat.lt_irrefl 0 hr).elim
  have ha := normalized_at m A.space A.hyperplane ((covered p).charts A).fibers
  have hd := normalized_at m D.space D.hyperplane (tangent_charts c D).fibers
  have hb := twist_normalized_at m R q _ (l.pull ι) (c.base_change_line q₀ sq)
  rw [← Line.pull_comp] at hb
  apply ext_prime
  intro x
  let C := verticalCenter c D
  let w (j : ℕ) := sendAt m D.space ((c₁ D.space m D.hyperplane ^ j) (prime m (C.point x)))
  obtain ⟨a,first⟩ := (first_graph c D A x).first_formula m
  obtain ⟨b,second⟩ := second_formula_at m c D sq x
  refine compare_graphs ha hb hd hr _ w a b first second ?_ i
  have := source_noetherian _ D.space
  exact push_at_height q₀ D.space.f D.space.qp D.hyperplane m
    (Work.T03.descend _ D.space) n (C.point x) x (C.lies x) (C.height x).ge

omit [IsIntegral X] [IsIntegral Y] [Smooth (f ≫ₘ p)] in
theorem second_formula (c : Fiber.Charts p f (frames l) (n+1))
    (D : Projectivization (f ≫ₘ p) q₀ ι) (sq : IsPullback u R.f f (ι ≫ₘ f)) (x : T₀) :
    ∃ a : ℤ, ∀ i : ℕ, mom R (difference (l.pull u) (l.pull (R.f ≫ₘ ι))) (i+1) (prime 8 x) =
      a • send D.space ((c₁ D.space 8 D.hyperplane ^ i) (prime 8 ((verticalCenter c D).point x))) :=
  second_formula_at 8 c D sq x

/-- 射影束の相対接束を、超平面束の差の順像で表す。 -/
theorem tangent_product_over (q : QuasiProjective q₀) {r : ℕ} (hr : 0 < r)
    (c : Fiber.Charts p f (frames l) r)
    (D : Projectivization (f ≫ₘ p) q₀ ι) (A : Projectivization p q₀ (ι ≫ₘ f))
    (sq : IsPullback u R.f f (ι ≫ₘ f)) (i : ℕ) :
    mom D.space D.hyperplane ((Order.height (genericPoint X)).toNat + r + i) =
      convolution (mom A.space A.hyperplane) (mom R (difference (l.pull u) (l.pull (R.f ≫ₘ ι))))
        (Order.height (genericPoint X)).toNat r i :=
  tangent_product_at 8 q hr c D A sq i

end

#print axioms second_graph
#print axioms tangent_product_at
#print axioms tangent_product_over

end H4.Stacks433.EulerGeometry
