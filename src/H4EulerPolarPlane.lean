import H4EulerPolarSpace
import H4EulerGroundQuadric

/-!
# 一つの等方六平面から来る二直線

一つの二次式を偏極して、同じ平面に含まれる二つのベクトルの直交を得る。
剰余体に落とさず、共通の開集合で計算して各点の局所環に移す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Work.T04.Hyperplane
open H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

namespace Split
open H4.Stacks433.Eighth.ComplexModel (germ_on)
open H4.LM.Bertini

variable {T : Scheme.{0}}

theorem polar_equation (f : T ⟶ Gr.ground) {v w : V → Γ(T,⊤)}
    (hv : Contains (f ≫ₘ Gr.groundPlane) v) (hw : Contains (f ≫ₘ Gr.groundPlane) w) :
    ∑ i, Segre.read (f ≫ₘ Gr.groundMap) (coeff₀ i) * v i * w i = 0 := by
  let r := Segre.read (f ≫ₘ Gr.groundMap)
  have two : IsUnit (2 : Γ(T,⊤)) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K₀) ≠ 0)).map r
  have hs : Contains (f ≫ₘ Gr.groundPlane) (v+w) :=
    (Work.T05.sections _).add_mem hv hw
  apply two.mul_right_inj.mp
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans ?_ (show ((∑ i, r (coeff₀ i) * (v+w) i ^ 2) -
    (∑ i, r (coeff₀ i) * v i ^ 2) - (∑ i, r (coeff₀ i) * w i ^ 2)) = 0 from ?_)
  · rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,r]
    ring
  · rw [ground_equation f hs,ground_equation f hv,ground_equation f hw,sub_zero,sub_zero]

theorem chart_contains (a : T ⟶ plane.closure) {W : T.Opens} {j : Fin 16}
    (h : W ≤ Hyperplane.patch (a ≫ₘ plane.homogeneous) j) :
    Contains ((W.ι ≫ₘ a ≫ₘ closure.f) ≫ₘ Gr.groundPlane)
      (fun i => Segre.coord (Hyperplane.lift (a ≫ₘ plane.homogeneous) h) i.succ) := by
  let U := Hyperplane.patch plane.homogeneous j
  let u := Hyperplane.lift plane.homogeneous (show U ≤ Hyperplane.patch plane.homogeneous j from le_rfl)
  let b := IsOpenImmersion.lift U.ι (W.ι ≫ₘ a) (by
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨a (W.ι t),h t.2⟩,rfl⟩)
  have e : b ≫ₘ U.ι = W.ι ≫ₘ a := IsOpenImmersion.lift_fac ..
  have d : Hyperplane.lift (a ≫ₘ plane.homogeneous) h = b ≫ₘ u := by
    apply (cancel_mono (Segre.chart K₀ j)).mp
    rw [Hyperplane.lift_chart,Category.assoc,Hyperplane.lift_chart,← Category.assoc b,e,Category.assoc]
  have c : Contains (U.ι ≫ₘ closure.f ≫ₘ Gr.groundPlane)
      (fun i => Segre.coord u i.succ) :=
    plane.chart_vector U.ι u (Hyperplane.lift_chart ..)
  intro Y v k y eq
  have p : (v ≫ₘ b) ≫ₘ U.ι ≫ₘ closure.f ≫ₘ Gr.groundPlane = y ≫ₘ Gr.ι k := by
    rw [Category.assoc,← Category.assoc b,e]
    simp only [Category.assoc] at eq ⊢
    exact eq
  obtain ⟨t,ht⟩ := c (v ≫ₘ b) k y p
  refine ⟨t,?_⟩
  rw [d,← ht,Scheme.Hom.comp_appTop]
  funext i
  simp only [Function.comp_apply,Segre.coord_comp,CommRingCat.comp_apply]


#print axioms polar_equation
#print axioms chart_contains

def planeVector (a : T ⟶ plane.closure) : Homogeneous.Family T 14 :=
  fun i => Homogeneous.read a (std plane.homogeneous) i.succ

def normalRow (a : T ⟶ plane.closure) : Homogeneous.Family T 14 :=
  fun i => EulerGeometry.constant (a ≫ₘ scalar₀) (coeff₀ i) * planeVector a i

theorem chart_germ (a : T ⟶ plane.closure) (x : T) {W : T.Opens} (hx : x ∈ W)
    (p : W ≤ chartAt (a ≫ₘ plane.homogeneous) x) (i : V) :
    T.presheaf.germ W x hx (W.topIso.hom (Segre.coord
      (Hyperplane.lift (a ≫ₘ plane.homogeneous) (i:=idx (a ≫ₘ plane.homogeneous) x) p)
      i.succ)) = planeVector a i x := by
  rw [planeVector,std_read]
  exact Hyperplane.at_point _ hx le_rfl p i.succ

theorem pair_zero (a b : T ⟶ plane.closure) (e : a ≫ₘ closure.f = b ≫ₘ closure.f) :
    Polar.form (normalRow a) (planeVector b) = 0 := by
  funext x
  let A := chartAt (a ≫ₘ plane.homogeneous) x
  let B := chartAt (b ≫ₘ plane.homogeneous) x
  let W := A ⊓ B
  have hx : x ∈ W := ⟨(exists_chart _ x).choose_spec,(exists_chart _ x).choose_spec⟩
  let l : W ≤ A := inf_le_left
  let r : W ≤ B := inf_le_right
  have u := @chart_contains T a W (idx (a ≫ₘ plane.homogeneous) x) l
  have v := @chart_contains T b W (idx (b ≫ₘ plane.homogeneous) x) r
  rw [← e] at v
  have h := polar_equation (W.ι ≫ₘ a ≫ₘ closure.f) u v
  rw [Category.assoc,Category.assoc] at h
  let F := (T.presheaf.germ W x hx).hom.comp W.topIso.hom.hom
  have d := congrArg F h
  rw [map_sum,map_zero] at d
  refine Eq.trans ?_ d
  apply Finset.sum_congr rfl
  intro i _
  have t : F (Segre.read (W.ι ≫ₘ a ≫ₘ scalar₀) (coeff₀ i)) =
      EulerGeometry.constant (a ≫ₘ scalar₀) (coeff₀ i) x := by
    rw [Segre.read_comp]
    exact germ_on W x hx _
  rw [map_mul,map_mul,t]
  exact congrArg₂ (· * ·) (congrArg (_ * ·) (chart_germ a x hx l i).symm)
    (chart_germ b x hx r i).symm

#print axioms pair_zero

theorem regular_vector (a : T ⟶ plane.closure) (i : V) :
    (hyper.pull a).IsSection (planeVector a i) :=
  section_read (std_regular plane.homogeneous i.succ) a

theorem regular_normal (a : T ⟶ plane.closure) (i : V) :
    (hyper.pull a).IsSection (normalRow a i) := by
  intro x
  have h : GermAt x (EulerGeometry.constant (a ≫ₘ scalar₀) (coeff₀ i)) :=
    ⟨⊤,trivial,Segre.read (a ≫ₘ scalar₀) (coeff₀ i),fun _ _ => rfl⟩
  simpa only [normalRow,Pi.mul_apply,mul_assoc] using h.mul (regular_vector a i x)

theorem spans_vector (a : T ⟶ space.Y) : Spans (planeVector (a ≫ₘ plane.edge)) := by
  intro x
  have e : Homogeneous.read (a ≫ₘ plane.edge) (std plane.homogeneous) 0 = 0 := by
    rw [std_read]
    exact (plane.at_infinity _).mpr ⟨a,rfl⟩
  obtain ⟨i,hi⟩ := (std_spans plane.homogeneous).base (a ≫ₘ plane.edge) x
  cases i using Fin.cases with
  | zero =>
    rw [e,Pi.zero_apply] at hi
    exact (not_isUnit_zero hi).elim
  | succ i => exact ⟨i,hi⟩

theorem spans_normal (a : T ⟶ space.Y) : Spans (normalRow (a ≫ₘ plane.edge)) := by
  intro x
  obtain ⟨i,hi⟩ := spans_vector a x
  exact ⟨i,((isUnit_iff_ne_zero.mpr (coeff₀_ne i)).map
    (constAt ((a ≫ₘ plane.edge) ≫ₘ scalar₀) x)).mul hi⟩

theorem polar_pairing {F : Type} [Field F] [CharZero F] {p : T ⟶ Spec (.of F)}
    [Smooth p] [QuasiCompact p] [IsIntegral T] [AlgebraicGeometry.IsNoetherian T]
    (q : QuasiProjective p) (a b : T ⟶ space.Y) (e : a ≫ₘ space.f = b ≫ₘ space.f) (m : ℤ) :
    Polar.pairing (Work.T06.first (line.pull a) q m) (Work.T06.first (line.pull b) q m) 14 = 0 := by
  have d : (a ≫ₘ plane.edge) ≫ₘ closure.f = (b ≫ₘ plane.edge) ≫ₘ closure.f := by
    rw [Category.assoc,Category.assoc]
    exact e
  have h := Polar.orthogonal q (n:=13) (regular_normal (a ≫ₘ plane.edge)) (spans_normal a)
    (regular_vector (b ≫ₘ plane.edge)) (spans_vector b) (pair_zero (a ≫ₘ plane.edge) (b ≫ₘ plane.edge) d) m
  rw [Line.pull_comp,Line.pull_comp] at h
  exact h

#print axioms polar_pairing

theorem on_product {F : Type} [Field F] [CharZero F] {X : Scheme.{0}} {p : X ⟶ Spec (.of F)}
    (D : Source p) [Smooth D.f] [GeometricallyIntegral D.f]
    (a : D.Y ⟶ space.Y) (u : X ⟶ Gr.ground) (ha : a ≫ₘ space.f = D.f ≫ₘ u) (m : ℤ) :
    Polar.pairing (rightOp m D D (line.pull a)) (leftOp m D D (line.pull a)) 14 = 0 := by
  have : AlgebraicGeometry.IsNoetherian (pullback D.f D.f) :=
    source_noetherian p (totalSpace D D)
  have : IsIntegral (pullback D.f D.f) := (totalSpace D D).integral
  have e : (prod₂ D D ≫ₘ a) ≫ₘ space.f = (prod₁ D D ≫ₘ a) ≫ₘ space.f := by
    unfold prod₁ prod₂
    rw [Category.assoc,Category.assoc,ha,← Category.assoc,← pullback.condition,Category.assoc]
  have w := polar_pairing (square_qp D D) _ _ e m
  rw [Line.pull_comp,Line.pull_comp] at w
  have l : leftOp m D D (line.pull a) =
      Work.T06.first ((line.pull a).pull (prod₁ D D)) (square_qp D D) m :=
    same_first_at m (front D D).qp (square_qp D D) _
  rw [l]
  exact w

theorem self_product {F : Type} [Field F] (f : K₀ →+* F) (m : ℤ) :
    letI := charZero_stage f
    Polar.pairing (rightOp m (bundle f) (bundle f) (hyperplane f))
      (leftOp m (bundle f) (bundle f) (hyperplane f)) 14 = 0 := by
  have := charZero_stage f
  exact on_product (bundle f) (top f) (Family.forget f) (Ground.square f).w m

#print axioms self_product

theorem right_nil {F : Type} [Field F] [CharZero F] {X : Scheme.{0}} {p : X ⟶ Spec (.of F)}
    (D : Source p) [Smooth D.f] [GeometricallyIntegral D.f]
    (a : D.Y ⟶ space.Y) (m : ℤ) : rightOp m D D (line.pull a) ^ 15 = 0 := by
  have : AlgebraicGeometry.IsNoetherian (pullback D.f D.f) :=
    source_noetherian p (totalSpace D D)
  have w := Polar.family_zero (square_qp D D)
    (regular_vector ((prod₂ D D ≫ₘ a) ≫ₘ plane.edge)) (spans_vector (prod₂ D D ≫ₘ a)) m
  rw [Line.pull_comp,Line.pull_comp] at w
  exact w

#print axioms right_nil

end Split
end H4.Stacks433.Two.Ground
end
