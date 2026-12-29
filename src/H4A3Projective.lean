import H4A3Fiber
import H4A4
import H4A3Split
import H4FlagMomentCharts
import H4Work10ChernBundle
import H4Work10DegreePush

/-! # A3　局所自明な射影束での射影公式

任意の点 x の剰余体上に座標旗を取り、ファイバーでの交点数を
全空間の切断の順像と比較する。切断を基底上に延長する必要はない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
open H4.LM (QuasiProjective projectiveSpace projectiveMap Source Line source_noetherian)
open H4.LM.ProjectiveBaseChange H4.Work.T04 H4.Work.T04.Hyperplane
open H4.Work.FlagProbe.Plane H4.Work.T10.Family
namespace H4.Stacks433.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k K : Type} [Field k] [Field K] {X Y : Scheme.{0}}

section
variable (K : Type) [Field K]

theorem face_step (n r : ℕ) (hr : r < n) : face K n (r+1) ⋖ face K n r := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases r with
    | succ r =>
      rw [face,face,closed_covBy_iff]
      exact ih r (by omega)
    | zero =>
      rw [face,face,show face K n 0 = eta K n by cases n <;> rfl]
      obtain ⟨s,hs⟩ := tautological K (n+1) (Fin.last (n+1))
      have lt : edge K n < eta K (n+1) := by
        refine ⟨genericPoint_specializes _,fun h => ?_⟩
        exact avoid_last K n (eta K n) (h.mem_open (lastOpen K n).isOpen (meets K n))
      apply Flag.cover_of_colength lt (a:=s.eqn (edge K n))
      · rw [← maximal K s hs]
        exact Ideal.subset_span (Set.mem_singleton _)
      · rw [multiplicity K s hs]; decide

variable [Infinite K]

/-- 超平面束の条件をファイバー上の整数交点で読む。 -/
def Normalized (n : ℕ) (L : Frames (projectiveSpace K n)) : Prop :=
  ∀ r : ℕ, r ≤ n →
    cycleDegree (projectiveMap K n) (Work.T03.criterion (𝟙 _) (projectiveMap K n))
      ((first L 0 (qp K n) ^ r) (prime 0 (eta K n))) = if r = n then 1 else 0

theorem normalized_standard {n : ℕ} {L : Frames (projectiveSpace K n)}
    (standard : Standard K L) : Normalized K n L := by
  intro r hr
  have e : (first L 0 (qp K n) ^ r) (prime 0 (eta K n)) = prime 0 (face K n r) := by
    induction r with
    | zero => rw [pow_zero]; cases n <;> rfl
    | succ r ih =>
      rw [pow_succ']
      exact (congrArg (first L 0 (qp K n)) (ih (by omega))).trans (cut_face K standard r hr)
  rw [e]
  refine (cycleDegree_single _ _ (face K n r) 1).trans ?_
  rw [face_degree K n r hr,mul_one]
  split <;> simp

theorem normalized_change {n : ℕ} {L M : Frames (projectiveSpace K n)}
    (h : Frames.FrameChange L M) (a : Normalized K n M) : Normalized K n L := by
  have e : first L 0 (qp K n) = first M 0 (qp K n) := by
    apply ext_prime
    intro t
    rw [first_prime,first_prime]
    exact (Frames.firstPrime_invariant _ h 0 t).symm
  intro r hr
  rw [e]
  exact a r hr
end

section
variable [CharZero k] [Infinite K] {n : ℕ} {u : k →+* K}
    {g : projectiveSpace K n ⟶ projectiveSpace k n}

theorem normalized_extension
    (sq : IsPullback g (projectiveMap K n) (projectiveMap k n) (Spec.map (CommRingCat.ofHom u)))
    {L : Frames (projectiveSpace k n)} (a : Normalized k n L) :
    Normalized K n (L.pull g) := by
  let R := Work.T10.onChow g 0 (principal_of_field sq 0)
  intro r hr
  have e : (first (L.pull g) 0 (qp K n) ^ r) (prime 0 (eta K n)) =
      R ((first L 0 (qp k n) ^ r) (prime 0 (eta k n))) := by
    induction r with
    | zero => rw [pow_zero,pow_zero]; exact (field_unit sq 0).symm
    | succ r ih =>
      rw [pow_succ',pow_succ']
      exact (congrArg (first (L.pull g) 0 (qp K n)) (ih (by omega))).trans
        (field_first sq (qp k n) (qp K n) L 0 _).symm
  rw [e,← a r hr]
  obtain ⟨z,ez⟩ := cl_surj 0 ((first L 0 (qp k n) ^ r) (prime 0 (eta k n)))
  rw [← ez]
  exact field_degree sq (Work.T03.criterion (𝟙 _) (projectiveMap k n))
    (Work.T03.criterion (𝟙 _) (projectiveMap K n)) z
end

section
variable (p : X ⟶ Spec (.of k)) (f : Y ⟶ X) (L : Frames Y) (n : ℕ)

/-- 直線束も含めて各開集合で相対射影空間と同型。T09.Charts の任意次元版。 -/
def Charts : Prop :=
  ∃ 𝒰 : X.OpenCover.{0}, ∀ i,
    let t := 𝒰.f i ≫ₘ p
    ∃ j : pullback (projectiveMap k n) t ⟶ Y,
      IsPullback j (pullback.snd (projectiveMap k n) t) f (𝒰.f i) ∧
      Nonempty (Frames.FrameChange (L.pull j)
        ((bundle (𝟙 (projectiveSpace k n))).pull (pullback.fst (projectiveMap k n) t)))

variable [Infinite k]

include p in
theorem infiniteResidue (x : X) : Infinite (X.residueField x) :=
  Infinite.of_injective _ (Spec.preimage (X.fromSpecResidueField x ≫ₘ p)).hom.injective

def Fibers : Prop :=
  ∀ x : X,
    letI := infiniteResidue p x
    ∃ j : projectiveSpace (X.residueField x) n ⟶ Y,
      IsPullback j (projectiveMap (X.residueField x) n) f (X.fromSpecResidueField x) ∧
      Normalized (X.residueField x) n (L.pull j)
end

variable {p : X ⟶ Spec (.of k)} {f : Y ⟶ X} {L : Frames Y} {n : ℕ}

theorem Charts.at_field [CharZero k] [Infinite K] (c : Charts p f L n)
    (b : Spec (.of K) ⟶ X) :
    ∃ j : projectiveSpace K n ⟶ Y, IsPullback j (projectiveMap K n) f b ∧
      Normalized K n (L.pull j) := by
  obtain ⟨𝒰,h⟩ := c
  obtain ⟨i,y,hy⟩ := 𝒰.exists_eq (b (genericPoint _))
  have hr : Set.range b ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (genericPoint _)]
    exact ⟨y,hy⟩
  let u := IsOpenImmersion.lift (𝒰.f i) b hr
  have hu : u ≫ₘ 𝒰.f i = b := IsOpenImmersion.lift_fac ..
  let t := 𝒰.f i ≫ₘ p
  let φ := (Spec.preimage (u ≫ₘ t)).hom
  let g := projectiveSpaceBaseChangeMap φ n
  let s := projectiveMap K n
  have base : IsPullback g s (projectiveMap k n) (Spec.map (CommRingCat.ofHom φ)) :=
    isPullback_projectiveSpaceOfDim φ n
  have outer : IsPullback g s (projectiveMap k n) (u ≫ₘ t) := by
    rw [← Spec.map_preimage (u ≫ₘ t)]
    exact base
  have small := IsPullback.of_hasPullback (projectiveMap k n) t
  obtain ⟨r,er,top⟩ : ∃ r, r ≫ₘ pullback.fst (projectiveMap k n) t = g ∧
      IsPullback r s (pullback.snd (projectiveMap k n) t) u :=
    ⟨_,small.lift_fst _ _ _,outer.of_right' small⟩
  obtain ⟨j,sq,⟨chg⟩⟩ := h i
  have pb := top.paste_horiz sq
  rw [hu] at pb
  refine ⟨r ≫ₘ j,pb,?_⟩
  obtain ⟨e⟩ := Work.T09.Direct.pull_change r chg
  have ep : ((bundle (𝟙 (projectiveSpace k n))).pull (pullback.fst (projectiveMap k n) t)).pull r =
      (bundle (𝟙 (projectiveSpace k n))).pull g := by rw [← er]; rfl
  rw [ep] at e
  exact normalized_change _ e (normalized_extension base (normalized_standard k (tautological k n)))

theorem Charts.fibers [CharZero k] (c : Charts p f L n) : Fibers p f L n := by
  intro x
  have := infiniteResidue p x
  exact c.at_field (K := X.residueField x) (X.fromSpecResidueField x)

/-- 元の基底上で一度だけ座標を与えれば、任意の基底変換後の全ファイバーで使える。 -/
theorem Charts.base_change [CharZero k] [Infinite K] (c : Charts p f L n)
    {V W : Scheme.{0}} (q : V ⟶ Spec (.of K)) {r : W ⟶ V} {g : W ⟶ Y} {d : V ⟶ X}
    (sq : IsPullback g r f d) : Fibers q r (L.pull g) n := by
  intro x
  have := infiniteResidue q x
  obtain ⟨j,b,hj⟩ := c.at_field (K := V.residueField x) (V.fromSpecResidueField x ≫ₘ d)
  obtain ⟨i,ei,top⟩ : ∃ i, i ≫ₘ g = j ∧
      IsPullback i (projectiveMap (V.residueField x) n) r (V.fromSpecResidueField x) :=
    ⟨_,sq.lift_fst _ _ _,b.of_right' sq⟩
  refine ⟨i,top,?_⟩
  rw [← ei] at hj
  exact hj

theorem Charts.base_change_line [CharZero k] [Infinite K] {h : Line Y}
    (c : Charts p f (Work.T06.frames h) n)
    {V W : Scheme.{0}} (q : V ⟶ Spec (.of K)) {r : W ⟶ V} {g : W ⟶ Y} {d : V ⟶ X}
    (sq : IsPullback g r f d) : Fibers q r (Work.T06.frames (h.pull g)) n := by
  have e : Frames.FrameChange (Work.T06.frames (h.pull g)) ((Work.T06.frames h).pull g) := by
    refine ⟨fun _ => 1,?_⟩
    intro y z hy
    rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,Frames.pull_ratio,
      Work.T06.ratio,Work.T06.ratio]
    exact (congrArg Units.val (map_div (Units.map (g.stalkMap y).hom.toMonoidHom)
      (h.frame (g y) (g y)) (h.frame (g z) (g y)))).symm
  intro x
  have := infiniteResidue q x
  obtain ⟨i,top,hi⟩ := c.base_change q sq x
  obtain ⟨a⟩ := Work.T09.Direct.pull_change i e
  exact ⟨i,top,normalized_change _ a hi⟩

#print axioms Charts.fibers
#print axioms Charts.base_change_line

section
variable [LocallyOfFiniteType p] [LocallyOfFiniteType f] {x : X}
    {j : projectiveSpace K n ⟶ Y} [IsPreimmersion j]

include p in
theorem height (a : Over f x j) (deg : ∀ z, residueDegree f (j z) = residueDegree (projectiveMap K n) z) :
    Order.height (j (eta K n)) = Order.height x + n := by
  have h (r : ℕ) (hr : r ≤ n) :
      Order.height (j (face K n r)) + r = Order.height (j (eta K n)) := by
    induction r with
    | zero => rw [Nat.cast_zero,add_zero]; cases n <;> rfl
    | succ r ih =>
      rw [Nat.cast_succ,add_comm (r : ℕ∞),← add_assoc,
        Work.T03.step_at (f ≫ₘ p) _ _ (a.cov.mpr (face_step K n r hr)),ih (by omega)]
  have hd : residueDegree f (j (face K n n)) ≠ 0 := by
    rw [deg,face_degree K n n le_rfl,if_pos rfl]; decide
  rw [← h n le_rfl,← ResidueHeight.height_image p f _ hd,a.image]

end

section
variable [Infinite k] [LocallyOfFiniteType p] [IsProper f] [Flat f]
    [GeometricallyIntegral f] [QuasiCompact (f ≫ₘ p)]
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian X]
    (q : QuasiProjective (f ≫ₘ p)) (a : Fibers p f L n)

omit [IsProper f] [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian X] in
private theorem lift_image {x : X} {T : Scheme.{0}} [IsIntegral T] {j : T ⟶ Y}
    (b : Over f x j) : j (genericPoint T) = Flag.liftPoint f x := by
  obtain ⟨t,ht⟩ := (b _).mpr (Flag.projection f x)
  exact (Specializes.antisymm
    (show j (genericPoint T) ⤳ Flag.liftPoint f x by
      rw [← ht]; exact (genericPoint_specializes t).map j.continuous)
    ((Flag.le_lift f (j (genericPoint T)) x).mpr (le_of_eq (b.image _)))).eq

omit [QuasiCompact (f ≫ₘ p)] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
include a in
theorem lift_height (x : X) : Order.height (Flag.liftPoint f x) = Order.height x + n := by
  obtain ⟨j,sq,_⟩ := a x
  have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have b := over_of_square sq (X.fromSpecResidueField_apply x)
  rw [← lift_image b]
  exact height (p:=p) b (degree_of_square sq)

omit [AlgebraicGeometry.IsNoetherian X] in
include a in
theorem push_prime (x : X) (r : ℕ) (hr : r ≤ n) :
    properPush f (Work.T03.criterion p f) 0
        ((first L 0 q ^ r) (prime 0 (Flag.liftPoint f x))) =
      if r = n then prime 0 x else 0 := by
  have := infiniteResidue p x
  obtain ⟨j,sq,calcDeg⟩ := a x
  have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have b := over_of_square sq (X.fromSpecResidueField_apply x)
  have z (t : Y) (ht : (Finsupp.single (Flag.liftPoint f x) (1 : ℤ)) t ≠ 0) :
      f t ≤ x ∧ Order.height x + r ≤ Order.height t := by
    have he : t = Flag.liftPoint f x := by_contra fun ne => ht (Finsupp.single_eq_of_ne ne)
    rw [he,Flag.projection,lift_height a]
    exact ⟨le_rfl,add_le_add_right (by exact_mod_cast hr) _⟩
  refine (compare b (degree_of_square sq) q (qp (X.residueField x) n) L r _ z).trans ?_
  rw [← lift_image b,Low.onOpen_single]
  change (cycleDegree (projectiveMap (X.residueField x) n)
      (Work.T03.criterion (𝟙 _) (projectiveMap (X.residueField x) n))
      ((first (L.pull j) 0 (qp (X.residueField x) n) ^ r)
        (prime 0 (eta (X.residueField x) n)))) • prime 0 x = _
  rw [calcDeg r hr]
  split <;> simp

include a in
theorem projection (m : ℤ) (r : ℕ) (hr : r ≤ n) (z : CH X m) :
    properPush f (Work.T03.criterion p f) m
      ((first L m q ^ r) (flatCH f m z)) = if r = n then z else 0 := by
  let P := (properPush f (Work.T03.criterion p f) m).comp ((first L m q ^ r).comp (flatCH f m))
  suffices P = (if r = n then AddMonoidHom.id _ else 0) by
    change P z = _
    rw [this]; split <;> rfl
  apply ext_prime
  intro x
  have red (i : ℕ) (u : CH Y 0) :
      (first L m q ^ i) (reduce m u) = reduce m ((first L 0 q ^ i) u) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ']
      exact (congrArg (first L m q) ih).trans (first_reduce q L m _).symm
  change properPush f (Work.T03.criterion p f) m ((first L m q ^ r) (flatCH f m (prime m x))) = _
  rw [flat_prime,show prime m (Flag.liftPoint f x) = reduce m (prime 0 (Flag.liftPoint f x)) from rfl,
    red,properPush_reduce,push_prime q a x r hr]
  split
  · rfl
  · rw [map_zero]; rfl

#print axioms lift_height
#print axioms projection
end

section
theorem Charts.property (c : Charts p f L n) (P : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]
    (hp : P (projectiveMap k n)) : P f := by
  obtain ⟨𝒰,h⟩ := c
  apply IsZariskiLocalAtTarget.of_openCover 𝒰
  intro i
  obtain ⟨j,sq,_⟩ := h i
  change P (pullback.snd f (𝒰.f i))
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=P) sq.isoPullback.hom,
      sq.isoPullback_hom_snd]
  exact MorphismProperty.pullback_snd _ _ hp

theorem Charts.integral (c : Charts p f L n) : GeometricallyIntegral f := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) (IsIntegral ·) :=
    ⟨fun e hX => have := hX; IsIntegral.of_isIso e.hom⟩
  have : IsZariskiLocalAtTarget @GeometricallyIntegral := by
    rw [GeometricallyIntegral.eq_geometrically]; infer_instance
  exact c.property _ inferInstance

variable [CharZero k] [LocallyOfFiniteType p] [QuasiCompact p]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (c : Charts p f L n)
include c in
theorem Charts.projection (q : QuasiProjective (f ≫ₘ p)) (m : ℤ) (r : ℕ) (hr : r ≤ n)
    (z : CH X m) :
    letI : IsProper f := c.property _ inferInstance
    letI : Flat f := c.property _ inferInstance
    letI := c.integral
    properPush f (Work.T03.criterion p f) m
      ((first L m q ^ r) (flatCH f m z)) = if r = n then z else 0 := by
  have : IsProper f := c.property _ inferInstance
  have : Flat f := c.property _ inferInstance
  have := c.integral
  exact Fiber.projection q c.fibers m r hr z

include c in
theorem Charts.injective (q : QuasiProjective (f ≫ₘ p)) (m : ℤ) :
    letI : IsProper f := c.property _ inferInstance
    letI : Flat f := c.property _ inferInstance
    letI := c.integral
    Function.Injective (fun z : Fin (n+1) → CH X m =>
      ∑ i : Fin (n+1), (first L m q ^ i.val) (flatCH f m (z i))) := by
  have : IsProper f := c.property _ inferInstance
  have : Flat f := c.property _ inferInstance
  have := c.integral
  apply A3.triangular (flatCH f m) (properPush f (Work.T03.criterion p f) m) (first L m q) n
  · intro j hj x
    exact (c.projection q m j hj.le x).trans (if_neg hj.ne)
  · intro x
    exact (c.projection q m n le_rfl x).trans (if_pos rfl)

#print axioms Charts.injective
end

section
open Work.T06 (frames c₁ pullB EulerSix Models CutWhitney BundleWhitney ProjectiveRelation)
open H4.LM.Truncated H4.LM.LogModel
variable [CharZero k] [LocallyOfFiniteType p] [QuasiCompact p]
    [AlgebraicGeometry.IsNoetherian X]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (h : Line B.Y)

theorem pull_injective (c : Charts p B.f (frames h) n) (m : ℤ) :
    Function.Injective (pullB B m) := by
  have := source_noetherian p B
  have left : Function.LeftInverse
      ((properPush B.f (Work.T03.descend p B) m).comp (c₁ B m h ^ n)) (pullB B m) :=
    fun z => (c.projection B.qp m n le_rfl z).trans (if_pos rfl)
  exact left.injective

theorem relation (c : Charts p B.f (frames h) 5) (a : A3.Series p)
    (e : EulerSix B h (A3.act p 0 a)) :
    ProjectiveRelation (A3.act p 0 a) (pullB B 0) (properPush B.f (Work.T03.descend p B) 0)
      (c₁ B 0 h) := by
  have := source_noetherian p B
  exact ⟨fun j hj x => (c.projection B.qp 0 j hj.le x).trans (if_neg hj.ne),
    fun x => (c.projection B.qp 0 5 le_rfl x).trans (if_pos rfl),e⟩

variable [IsIntegral X]

/-- 二つの Whitney 公式と Euler 関係から、旗や別の次元仮定なしで補正作用を得る。 -/
def from_charts (c : Charts p B.f (frames h) 5) (M : Models p) (a : A3.Series p)
    (e : EulerSix B h (A3.act p 0 a))
    (cuts : CutWhitney A3.projections M) (bundle : BundleWhitney B M A3.projections) :
    Operators (A3.chernData M).terms (A3.act p 0 (Stacks.Chow.gradedRightInv (A3.six p a))) := by
  have := source_noetherian p B
  refine A7.of_head_mod8 B (A3.chernData M) h
    (A7.total_dim_of_height B 5 (lift_height c.fibers)) _ ?_
    (Work.T06.whitney M A3.projections (fun W => Work.T03.norm_formula p W.f)
      (Work.T03.curve_degree p) (Work.T06.normal_whitney A3.projections M cuts))
    (Work.T06.relative B M A3.projections (fun W => Work.T03.norm_formula p W.f)
      (Work.T03.curve_degree p) bundle)
  intro i _ _ x
  rw [A3.quotient]
  exact congrArg (reduce 8) (Work.T06.segre _ _ _ _ (relation B h c a e) i (prime 0 x))

#print axioms pull_injective
#print axioms from_charts
end

section
open Work.T06 (frames Models)
variable [CharZero k] [LocallyOfFiniteType p] [IsIntegral X]

theorem relative_dim (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (h : Line B.Y)
    (a : Charts p B.f (frames h) n) : A4.RelativeDim B n := by
  have e := lift_height a.fibers (genericPoint X)
  have top : Flag.liftPoint B.f (genericPoint X) = genericPoint B.Y :=
    (Specializes.antisymm
      ((Flag.le_lift B.f (genericPoint B.Y) _).mpr (genericPoint_specializes _))
      (genericPoint_specializes _)).eq
  rw [top,ResidueHeight.tr_point p (genericPoint X),← ENat.natCast_add] at e
  unfold A4.RelativeDim
  rw [e,ResidueHeight.tr_point p (genericPoint X),ENat.toNat_natCast,ENat.toNat_natCast]

/-- 接束の二つの射影化に対する局所座標。 -/
def TangentCharts (M : Models p) : Prop :=
  ∀ W : Source p,
    Charts (W.f ≫ₘ p) (M W).1.space.f (frames (M W).1.hyperplane)
      (Order.height (genericPoint W.Y)).toNat ∧
    Charts (W.f ≫ₘ p) (M W).2.space.f (frames (M W).2.hyperplane)
      (Order.height (genericPoint X)).toNat

theorem dimensions (M : Models p) (c : TangentCharts M) : A4.Dimensions M :=
  fun W => ⟨relative_dim _ _ (c W).1,relative_dim _ _ (c W).2⟩

#print axioms dimensions
end


/-- 平坦引き戻しの素サイクルでの公式を任意の代表サイクルに延長する。 -/
theorem flatPull_cl [IsLocallyNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (g : Y ⟶ X) [Smooth g] [GeometricallyIntegral g] (m : ℤ)
    (z : H4.Generic.Cycles.Cycle X) :
    Work.T06.flatPull g m (cl m z) = cl m (pullCycle g z) := by
  have e : z = ∑ y ∈ z.support, Finsupp.single y (z y) := (Finsupp.sum_single z).symm
  rw [e,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro y _
  have b : Finsupp.single y (z y) = z y • Finsupp.single y (1 : ℤ) := by
    rw [Finsupp.smul_single,zsmul_eq_mul,Int.cast_id,mul_one]
  rw [b,map_zsmul,map_zsmul,map_zsmul,map_zsmul,Flag.pull_eq]
  change z y • Work.T06.flatPull g m (prime m y) =
    z y • cl m (Finsupp.mapDomain (Flag.liftPoint g) (Finsupp.single y 1))
  rw [Work.T06.flatPull_prime,Finsupp.mapDomain_single]
  rfl

end H4.Stacks433.Fiber
end
