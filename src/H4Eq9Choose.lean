import H4Eq9Descent
import H4Eq9Extend

/-! # 式 (9)　列とその双対行を選ぶ二つの開 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Bertini H4.Work.T06 H4.Stacks433.Homogeneous
open H4.Stacks433.EulerGeometry H4.Stacks433.A3
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] [CharZero k] {V : Scheme.{0}} {p : V ⟶ Spec (.of k)}
    {A D : Source p} {L : Line A.Y} {H : Line D.Y} {S : Place p}
    {I : Type} [Fintype I] [DecidableEq I] (F : Rows S.X I)
    (B : Source S.t) [Smooth B.f] [GeometricallyIntegral B.f] {M : Line B.Y}
    {v : Vec B.Y} (hv : ∀ j, M.IsSection (v j)) (gv : Spans v)

def active (hv : ∀ j, M.IsSection (v j)) : B.Y.Opens :=
  let G := F.pull B.f
  ⟨{x | ∃ j, IsUnit (project G.a G.b v j x)}, by
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun j => units_open (project_regular G.col G.row hv j)⟩

include gv in
theorem active_injective {r : ℕ} (c : Fiber.Fibers S.t B.f (frames M) r)
    (hr : Fintype.card I ≤ r) : Function.Injective (readOpen B (active F B hv)) := by
  let G := F.pull B.f
  let ls := List.ofFn (Fintype.equivFin I).symm
  have len : ls.length ≤ r := by simpa [ls] using hr
  apply avoid_injective S.qp B M (fun i => dual (F.L i)) c ls len
    (fun i => Polar.form (G.b i) v) (fun i => Polar.regular (G.row i) hv)
  intro x hx
  obtain ⟨i,hi⟩ := project_boundary G.a G.b gv x (fun h => hx ⟨⟨x,h⟩,rfl⟩)
  exact ⟨i,List.mem_ofFn.mpr ((Fintype.equivFin I).symm.surjective i),hi⟩

omit [CharZero k] in
open H4.Work.T04.Hyperplane in
theorem ambient (S : Place p) : ∃ (B : Source S.t) (M : Line B.Y) (v : Vec B.Y),
    Fiber.Charts S.t B.f (frames M) 14 ∧ (∀ j, M.IsSection (v j)) ∧ Spans v ∧ Represents B.f v := by
  let B := Polar.ambient S.qp 14
  let a : B.Y ⟶ projectiveSpace k 14 := pullback.fst _ _
  have sq : IsPullback a B.f (projectiveMap k 14) S.t := .of_hasPullback _ _
  exact ⟨B,_,std a,Polar.ambient_charts sq,std_regular a,std_spans a,Polar.projective_coordinates sq⟩

variable (w : Witness L H S)

include w in
theorem give_row {N : Line S.X} {u : Vec S.X} (hu : ∀ j, N.IsSection (u j)) (gu : Spans u)
    (per : ∀ i x, Polar.form (F.b i) u x = 0) :
    ∃ (T : Place p) (g : T.X ⟶ S.X) (_ : Witness L H T) (G : Rows T.X (Option I)),
      g ≫ₘ S.g = T.g ∧ G.a none = Homogeneous.read g u ∧
      ∀ i, G.a (some i) = Homogeneous.read g (F.a i) ∧
        G.b (some i) = Homogeneous.read g (F.b i) ∧ G.L (some i) = (F.L i).pull g := by
  obtain ⟨C,J,t,c,h,g,r⟩ := ambient S
  have := c.smooth
  have := c.integral
  let s := Polar.form (Homogeneous.read C.f u) t
  let U : C.Y.Opens := ⟨{x | IsUnit (s x)},units_open (Polar.regular
    (x := Homogeneous.read C.f u) (fun i => section_read (hu i) C.f) h)⟩
  have inj : Function.Injective (readOpen C U) := polar_injective S.qp C N J c.fibers hu gu h g r
    U.ι (fun y hy => ⟨⟨y,hy⟩,rfl⟩)
  have := w.inhabited C U inj
  obtain ⟨z⟩ := w.advance C U inj
  let f := U.ι ≫ₘ C.f
  have unit (x : U) : IsUnit (Polar.form (Homogeneous.read f u) (Homogeneous.read U.ι t) x) := by
    rw [Homogeneous.read_comp,← Polar.form_base]
    exact (show IsUnit (s (U.ι x)) from x.property).map (U.ι.stalkMap x).hom
  exact ⟨nextPlace C U,f,z,(F.pull f).extend (fun i => section_read (hu i) f)
    (fun i => section_read (h i) U.ι) (F.perp_pull per f) unit,
    Category.assoc _ _ _,rfl,fun i => ⟨rfl,rfl,rfl⟩⟩

include w hv gv in
theorem choose_pair {r : ℕ} (c : Fiber.Fibers S.t B.f (frames M) r)
    (hr : Fintype.card I ≤ r) :
    ∃ (T : Place p) (g : T.X ⟶ B.Y) (_ : Witness L H T) (G : Rows T.X (Option I)),
      (g ≫ₘ B.f) ≫ₘ S.g = T.g ∧
      G.a none = Homogeneous.read g (project (F.pull B.f).a (F.pull B.f).b v) ∧
      ∀ i, G.a (some i) = Homogeneous.read (g ≫ₘ B.f) (F.a i) ∧
        G.b (some i) = Homogeneous.read (g ≫ₘ B.f) (F.b i) ∧
        G.L (some i) = (F.L i).pull (g ≫ₘ B.f) := by
  let U := active F B hv
  have inj := active_injective F B hv gv c hr
  have := w.inhabited B U inj
  obtain ⟨z⟩ := w.advance B U inj
  let G := F.pull B.f
  let u := project G.a G.b v
  have span : Spans (Homogeneous.read U.ι u) := by
    intro x
    obtain ⟨j,hj⟩ : ∃ j, IsUnit (u j (U.ι x)) := x.property
    exact ⟨j,hj.map (U.ι.stalkMap x).hom⟩
  have h (j) := section_read (project_regular G.col G.row hv j) U.ι
  obtain ⟨T,g,t,R,e,a,b⟩ := give_row (S := nextPlace B U) (G.pull U.ι) z h span (G.perp_pull (G.perp v) U.ι)
  refine ⟨T,g ≫ₘ U.ι,t,R,?_,?_,?_⟩
  · simp only [Category.assoc]
    exact e
  · rw [Homogeneous.read_comp]; exact a
  · intro i
    simp only [Homogeneous.read_comp,Line.pull_comp]
    exact b i

#print axioms active_injective
#print axioms ambient
#print axioms give_row
#print axioms choose_pair
end H4.Stacks433.Eq9
end
