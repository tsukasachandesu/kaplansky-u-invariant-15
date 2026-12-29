import H4EulerRays
import H4A5Whitney
import H4EulerOperators

/-!
# 無限遠の超平面の法束

閉埋め込みの茎の核を局所環を用いて決め、射影閉包での超平面切断に
法直線の Whitney 公式を適用する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
open H4.Generic H4.Generic.IncidenceChart H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Six.Local.Plane
local infixr:80 " ≫ₘ " => CategoryStruct.comp


open H4.Stacks433.Homogeneous H4.Stacks433.A5.Conormal H4.Work.T04.Hyperplane
open H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3

variable {K : Type} [Field K] (z : Plane K)

/-- 茎の核は斉次座標の生成する主イデアルそのものである。 -/
theorem edge_kernel (y : z.atInfinity) :
    RingHom.ker (z.edge.stalkMap y).hom = Ideal.span {std z.homogeneous 0 (z.edge y)} := by
  let a := std z.homogeneous 0
  have h : Homogeneous.read z.edge (std z.homogeneous) 0 = 0 := by
    rw [std_read]
    exact (z.at_infinity z.edge).mpr ⟨𝟙 _,Category.id_comp _⟩
  have le : Ideal.span {a (z.edge y)} ≤ RingHom.ker (z.edge.stalkMap y).hom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (congrFun h y)))
  refine le_antisymm ?_ le
  apply kernel_of_lies
  let P := fun (x : z.closure) (I : Ideal (LocalRing x)) => a x ∈ I → Lies z.edge x I
  suffices ∀ (R : CommRingCat.{0}) [IsLocalRing R] (f : Spec R ⟶ z.closure),
      P (f (center R)) (RingHom.ker (f.stalkMap (center R)).hom) from
    local_test P this (z.edge y) (Ideal.span {a (z.edge y)})
      (ne_top_of_le_ne_top (RingHom.ker_ne_top _) le) (Ideal.subset_span rfl)
  intro R _ f hf
  have van : std (f ≫ₘ z.homogeneous) 0 = 0 := by
    have e : std (f ≫ₘ z.homogeneous) 0 (center R) = 0 := by
      rw [← std_read]
      exact RingHom.mem_ker.mp hf
    funext t
    have w := Work.T04.Surface.span_germ (std_regular (f ≫ₘ z.homogeneous) 0)
      (IsLocalRing.specializes_closedPoint t)
    rw [e,map_zero,Ideal.span_singleton_eq_bot.mpr rfl]
      at w
    exact Ideal.span_singleton_eq_bot.mp w.symm
  obtain ⟨u,hu⟩ := (z.at_infinity f).mp van
  subst f
  refine ⟨u (center R),rfl,?_⟩
  change RingHom.ker (z.edge.stalkMap (u (center R))).hom ≤ _
  rw [Scheme.Hom.stalkMap_comp]
  intro b hb
  exact RingHom.mem_ker.mpr ((congrArg (u.stalkMap (center R)).hom (RingHom.mem_ker.mp hb)).trans
    (map_zero _))

#print axioms edge_kernel

variable [CharZero K] [AlgebraicGeometry.IsNoetherian z.Y] [Smooth z.field]
    [IsIntegral z.Y] (q : QuasiProjective (z.projective ≫ₘ z.field))

def edgeComponent : Component z.field (z.source q) where
  D := z.raySource q
  i := z.edge
  closed := inferInstanceAs (IsClosedImmersion z.edge)
  overBase := rfl
  codim := by
    have e := Fiber.relative_dim (z.raySource q) z.rayLine z.ray_charts
    have f := Fiber.relative_dim (z.source q) z.hyper z.charts
    unfold A4.RelativeDim at e f
    unfold Source.dim
    rw [e,f]

omit [CharZero K] in
theorem edge_unit : IsUnit (std z.homogeneous 0 (genericPoint (z.source q).Y)) := by
  by_contra bad
  obtain ⟨t,ht⟩ := (z.edge_support _).mp bad
  have : IsIntegral z.closure := (z.source q).integral
  let x := genericPoint z.Y
  have h : z.edge t ⤳ z.origin x := by
    rw [ht]
    exact genericPoint_specializes _
  exact (z.edge_support _).mpr (closed_specializations z.edge h) (z.origin_unit x)

theorem edge_cut :
    Cut z.field (z.source q) z.hyper [⟨z.raySource q,Line.pull z.edge⟩] := by
  refine ⟨std z.homogeneous 0,[z.edgeComponent q],std_regular _ _,z.edge_unit q,
    List.pairwise_singleton _ _,?_,?_,rfl⟩
  · intro x
    simp only [List.mem_singleton,exists_eq_left]
    exact z.edge_support x
  intro c hc
  rw [List.mem_singleton] at hc
  subst c
  exact z.edge_kernel

theorem edge_normal : Work.T06.Normal z.hyper (z.edgeComponent q) :=
  Work.T06.normal _ (std_regular _ _) (z.edge_unit q) z.edge_kernel

#print axioms edge_cut
#print axioms edge_normal

section
variable {P : Scheme.{0}} {p : P ⟶ Spec (.of K)} [AlgebraicGeometry.IsNoetherian P]
    {W : Source p} [Smooth W.f] [GeometricallyIntegral W.f] {l : Line W.Y}
    (c : Component p W) [Smooth c.D.f] [GeometricallyIntegral c.D.f]

/-- 法束の第一 Chern 作用が切断一回分を与える。二つの補正項も同じ順像を通る。 -/
private theorem normal_step (D : ChernData p) (hw : Whitney D) (hc : Work.T06.Normal l c)
    (cut : letI := c.closed
           ∀ x, c₁ W 8 l (pullB W 8 x) = closedPush c.i 8 (pullB c.D 8 x))
    (n : ℕ) :
    cuts W l D (n+1) = cuts c.D (l.pull c.i) D n := by
  have := c.closed
  let b := c₁ W 8 l
  let a := c₁ c.D 8 (l.pull c.i)
  have push (z : Carrier c.D.Y) : (H b ^ n) (into c z) = into c ((H a ^ n) z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact (congrArg (H b) ih).trans
        (H_project (closedPush c.i 8) a b (Work.T06.project 8 c l) _).symm
  have pair (X : Scheme.{0}) (d : ℕ → AddMonoid.End (CH X 8)) (u : CH P 8 →+ CH X 8)
      (x : CH P 8) :
      tau d (Work.T06.lift u (constTerm P x)) = (u x,Todd.t d (u x),Todd.t2 d (u x)) := by
    change (u x,u 0 + Todd.t d (u x),u 0 + Todd.t d (u 0) + Todd.t2 d (u x)) = _
    rw [map_zero,map_zero,zero_add,zero_add,zero_add]
  have first (x : CH P 8) :
      H b (tau (D.cap W) (Work.T06.lift (pullB W 8) (constTerm P x))) =
        into c (tau (D.cap c.D) (Work.T06.lift (pullB c.D 8) (constTerm P x))) := by
    rw [pair,pair]
    let y := pullB W 8 x
    let t := Todd.t (D.cap W)
    let u := Todd.t2 (D.cap W)
    have w := whitney_push D hw c hc (pullB c.D 8 x)
    rw (occs := .pos [1]) [← cut] at w
    refine Eq.trans ?_ w
    obtain ⟨e,f⟩ := Todd.commute b (D.cap W) (D.cap W)
      (fun i v => DFunLike.congr_fun (hw.2.2.1 W l i).eq v) y
    change (b y,b (t y) + (b^4) y,b (u y) + (b^4) (t y) + (4 : ℕ) • (b^7) y) =
      (b y,t (b y) + (b^3) (b y),u (b y) + (b^3) (t (b y)) + (4 : ℕ) • (b^6) (b y))
    change b (t y) = t (b y) at e
    change b (u y) = u (b y) at f
    rw [← e,← f]
    rfl
  have eq (x : CH P 8) :
      cuts W l D (n+1) (constTerm P x) = cuts c.D (l.pull c.i) D n (constTerm P x) := by
    change Work.T06.send D W ((H b ^ (n+1))
      (tau (D.cap W) (Work.T06.lift (pullB W 8) (constTerm P x)))) = _
    rw [pow_succ]
    change Work.T06.send D W ((H b ^ n) (H b
      (tau (D.cap W) (Work.T06.lift (pullB W 8) (constTerm P x))))) = _
    rw [first,push,send_into]
    rfl
  apply DFunLike.ext
  rintro ⟨x,y,w⟩
  have dec : (x,y,w) = constTerm P x + timesT (constTerm P y) +
      timesT (timesT (constTerm P w)) := by simp [constTerm,timesT]
  rw [dec]
  simp only [map_add,cuts_shift,eq]
end

theorem edge_cuts (M : Models z.field) (n : ℕ) :
    cuts (z.source q) z.hyper (chernData M) (n+1) =
      cuts (z.raySource q) z.rayLine (chernData M) n := by
  have : Smooth (z.edgeComponent q).D.f := z.ray_charts.smooth
  have : GeometricallyIntegral (z.edgeComponent q).D.f := z.ray_charts.integral
  exact normal_step (z.edgeComponent q) (chernData M)
    (Work.T06.whitney M projections (fun W => Work.T03.norm_formula z.field W.f)
      (Work.T03.curve_degree z.field) (A5.normal_whitney M))
    (z.edge_normal q) (z.edge_class q 8) n

#print axioms edge_cuts

end Six.Local.Plane
end H4.Stacks433.Two
end
