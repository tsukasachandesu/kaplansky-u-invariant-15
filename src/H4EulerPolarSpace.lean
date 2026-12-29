import H4EulerPolarLocus
import H4EulerPolarCut
import H4A3Euler
import H4Segre

/-! # 射影空間上の直交超平面と直線の交代関係 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Work.T06
open H4.Stacks433.Homogeneous
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry.Polar
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X Y : Scheme.{0}} {n : ℕ}

theorem same_first {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p]
    [Infinite k] [AlgebraicGeometry.IsNoetherian X] (q : QuasiProjective p)
    {L M : Line X} {s t : Family X n} (hs : ∀ i, L.IsSection (s i))
    (ht : ∀ i, M.IsSection (t i)) (gen : Spans t) (h : Homogeneous.Same s t) (m : ℤ) :
    first L q m = first M q m := by
  choose a ha using fun i => Work.T06.coordinates L (hs i)
  choose b hb using fun i => Work.T06.coordinates M (ht i)
  have l : Homogeneous.Same (fun i => (a i).eqn) s :=
    fun x => ⟨(L.frame x x)⁻¹,fun i => (ha i x x (L.mem x)).trans (mul_comm _ _)⟩
  have r : Homogeneous.Same (fun i => (b i).eqn) t :=
    fun x => ⟨(M.frame x x)⁻¹,fun i => (hb i x x (M.mem x)).trans (mul_comm _ _)⟩
  have gr : Spans (fun i => (b i).eqn) := by
    intro x
    obtain ⟨i,hi⟩ := gen x
    exact ⟨i,(r.unit i x).mpr hi⟩
  obtain ⟨e⟩ := change_of_sections a b gr (l.trans (h.trans r.symm))
  apply ext_prime
  intro x
  unfold first
  rw [Work.T04.first_prime,Work.T04.first_prime]
  exact (Frames.firstPrime_invariant _ e m x).symm

theorem projective_coordinates {p : X ⟶ Spec (.of k)} {g : Y ⟶ projectiveSpace k n}
    {π : Y ⟶ X} (sq : IsPullback g π (projectiveMap k n) p) :
    Homogeneous.Represents π (std g) := by
  intro T f L v hv gv
  obtain ⟨a,⟨ha,he⟩,uniq⟩ := classify (f ≫ₘ p) hv gv
  refine ⟨sq.lift a f ha,⟨sq.lift_snd ..,?_⟩,?_⟩
  · rw [std_read,sq.lift_fst]
    exact he
  rintro u ⟨hu,h⟩
  refine sq.hom_ext ?_ (by rw [sq.lift_snd,hu])
  rw [sq.lift_fst]
  rw [std_read] at h
  exact uniq _ ⟨by rw [Category.assoc,sq.w,← Category.assoc,hu],h⟩

open H4.Work.T04.Hyperplane

theorem ambient_charts {p : X ⟶ Spec (.of k)} {g : Y ⟶ projectiveSpace k n}
    {π : Y ⟶ X} (sq : IsPullback g π (projectiveMap k n) p) :
    Fiber.Charts p π (frames (Work.T04.asLine (bundle g))) n := by
  apply Homogeneous.charts _ _ _ X.affineCover
  intro i
  let u := X.affineCover.f i
  let a := pullback.fst π u
  refine ⟨Homogeneous.read a (std g),fun j => section_read (std_regular g j) a,
    (std_spans g).base a,?_⟩
  rw [std_read]
  exact projective_coordinates ((IsPullback.of_hasPullback π u).paste_horiz sq)

variable {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (q : QuasiProjective p)

def ambient (n : ℕ) : Source p :=
  have := properProjectiveMap k n
  have := Cotangent.smooth_projective k n
  { Y := pullback (projectiveMap k n) p
    f := pullback.snd _ _
    integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.snd (projectiveMap k n) p)
    qp := by
      rw [← pullback.condition]
      exact quasiProjective_product _ _ (Work.FlagProbe.Plane.qp k n) q }

def inside (B : Source p) (j : Y ⟶ B.Y) [IsClosedImmersion j] (l : Line B.Y)
    (d : Fiber.Charts p (j ≫ₘ B.f) (frames (l.pull j)) n) : Source p :=
  have := d.smooth
  have := d.integral
  { Y := Y, f := j ≫ₘ B.f
    integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (j ≫ₘ B.f)
    qp := by
      obtain ⟨r,a,ha,e⟩ := B.qp
      exact ⟨r,j ≫ₘ a,inferInstance,by rw [Category.assoc,e,Category.assoc]⟩ }

#print axioms ambient
#print axioms projective_coordinates
#print axioms ambient_charts
#print axioms inside

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem family_zero {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [Infinite k]
    [AlgebraicGeometry.IsNoetherian X] (q : QuasiProjective p)
    {M : Line X} {y : Family X n} (hy : ∀ i, M.IsSection (y i)) (gy : Spans y) (m : ℤ) :
    first M q m ^ (n+1) = 0 := by
  have h := Euler.no_common_zero q (fun _ : Fin (n+1) => M) y hy m (List.finRange (n+1))
    (fun t => by
      obtain ⟨i,hi⟩ := gy t
      exact ⟨i,List.mem_finRange i,hi⟩)
  simpa only [Euler.word,List.map_const',List.length_finRange,List.prod_replicate] using h

variable [CharZero k] {L M : Line X} {x z : Family X (n+1)}

private theorem relative (B : Source p) (l : Line B.Y)
    (c : Fiber.Charts p B.f (frames l) (n+1)) {y : Family B.Y (n+1)}
    (hy : ∀ i, l.IsSection (y i)) (gy : Spans y) (rep : Homogeneous.Represents B.f y)
    (hx : ∀ i, L.IsSection (x i)) (gx : Spans x)
    (hz : ∀ i, M.IsSection (z i)) (gz : Spans z) (orth : form x z = 0) (m : ℤ) :
    pairing (first L q m) (first M q m) (n+1) = 0 := by
  obtain ⟨D,j,hj,h,zero⟩ := incidence p B.f hx gx hy gy rep
  have hd := Incidence.charts p h hx gx (M:=l.pull j)
    (fun i => section_read (hy i) j) (gy.base j)
  let A := inside B j l hd
  obtain ⟨t,⟨et,he⟩,_⟩ := h.lift X (𝟙 X) M z hz gz (by rw [Homogeneous.read_id]; exact orth)
  have := source_noetherian p B
  have stop : c₁ B m l ^ (n+2) = 0 := family_zero B.qp hy gy m
  have hh := on_hyperplane B A j rfl l c hd q L (form (Homogeneous.read B.f x) y)
    (regular (L:=L.pull B.f) (fun i => section_read (hx i) B.f) hy) zero m stop t et
  have eq := same_first q (L:=M) (M:=(l.pull j).pull t) hz
    (fun i => section_read (section_read (hy i) j) t) ((gy.base j).base t) he m
  rw [eq]
  exact hh

/-- 互いに直交する二つの生成系は、二つの第一 Chern 作用素の交代関係を与える。 -/
theorem orthogonal (hx : ∀ i, L.IsSection (x i)) (gx : Spans x)
    (hz : ∀ i, M.IsSection (z i)) (gz : Spans z) (orth : form x z = 0) (m : ℤ) :
    pairing (first L q m) (first M q m) (n+1) = 0 := by
  let B := ambient q (n+1)
  let g : B.Y ⟶ projectiveSpace k (n+1) := pullback.fst _ _
  have sq : IsPullback g B.f (projectiveMap k (n+1)) p :=
    IsPullback.of_hasPullback (projectiveMap k (n+1)) p
  exact relative q B _ (ambient_charts sq) (std_regular g) (std_spans g)
    (projective_coordinates sq) hx gx hz gz orth m

#print axioms family_zero
#print axioms orthogonal

end H4.Stacks433.EulerGeometry.Polar
end
