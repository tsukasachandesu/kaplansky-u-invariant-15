import H4EulerPlaneBack
import H4EulerIncidencePull
import H4EulerGrassmannian

/-! # 通常の Gr の六段で一様に使える射影閉包 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T04.Hyperplane H4.Work.T05 H4.Work.T05.Infinity
open H4.Work.T05.OnFiber H4.Work.T06
open H4.Stacks433.Two.Six.Local
namespace H4.Stacks433.EulerGeometry.Grass
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {n : ℕ} (a : Level n)
abbrev ground := a.s.π ≫ₘ Gr.structureMap

instance geom : GeometricallyIntegral (Work.T05.project a.s) :=
  (ambient_rank a.s 0 (by decide)).integral

def family : Plane ℚ where
  X := Work.T05.ambient a.s
  Y := a.X
  field := ground a
  ground := a.s.π
  π := Work.T05.project a.s
  vector := pullback.snd a.s.π Work.T05.Taut.bundle
  square := IsPullback.of_hasPullback _ _
  noeth := inferInstance
  reduced := by
    have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (Work.T05.project a.s)
    infer_instance

theorem projective_qp (h : QuasiProjective (ground a)) :
    QuasiProjective ((family a).projective ≫ₘ ground a) := by
  obtain ⟨d,f,hf,e⟩ := projectiveAmbient_of_qp _ h 15
  exact ⟨d,(family a).embed.imageι ≫ₘ f,inferInstance,by rw [Category.assoc,e]; rfl⟩

theorem level_data (n : ℕ) (h : n ≤ 6) :
    Smooth (ground (level n h)) ∧ QuasiProjective (ground (level n h)) := by
  induction n with
  | zero =>
    change Smooth (𝟙 _ ≫ₘ Gr.structureMap) ∧ QuasiProjective (𝟙 _ ≫ₘ Gr.structureMap)
    rw [Category.id_comp]
    exact ⟨Gr.smooth_gr,Two.Plucker.qp⟩
  | succ n ih =>
    let i : I := ⟨n,by omega⟩
    let a := level n (by omega)
    let r := standardChoice (i:=i) a.good
    obtain ⟨sm,q⟩ := ih (by omega)
    have : Smooth (ground a) := sm
    have : Smooth (family a).projective := (family a).charts.smooth
    have := open_plane (family a)
    let j := r.complement.ι ≫ₘ (family a).affine
    have e : ground (level (n+1) h) = j ≫ₘ (family a).projective ≫ₘ ground a := by
      unfold j
      rw [Category.assoc,← Category.assoc (family a).affine,affine_base]
      change ((r.complement.ι ≫ₘ Work.T05.project a.s) ≫ₘ a.s.π) ≫ₘ Gr.structureMap = _
      rw [Category.assoc,Category.assoc]; rfl
    rw [e]
    refine ⟨inferInstance,?_⟩
    obtain ⟨d,f,hf,hg⟩ := projective_qp a q
    exact ⟨d,j ≫ₘ f,inferInstance,by rw [Category.assoc,hg]⟩

#print axioms level_data


instance family_sm [Smooth (ground a)] : Smooth (family a).field :=
  inferInstanceAs (Smooth (ground a))
instance family_int : IsIntegral (family a).Y := a.integral
instance family_nc : AlgebraicGeometry.IsNoetherian (family a).Y := a.noetherian
instance family_open : IsOpenImmersion (family a).affine := open_plane (family a)

variable (i : I) (hi : i.val < 6) (b : Level i.val) [Smooth (ground b)]
    (q : QuasiProjective (ground b))

theorem open_up (x : CH b.X 0) :
    openChow (family b).affine 0 (up (family b) (projective_qp b q) x) =
      (ambient_rank b.s i hi).pull x := by
  let z := family b
  have : Smooth (family b).projective := z.charts.smooth
  have : GeometricallyIntegral (family b).projective := z.charts.integral
  have : AlgebraicGeometry.IsNoetherian (family b).closure :=
    source_noetherian _ (z.source (projective_qp b q))
  have red {T : Scheme.{0}} (x : CH T 0) : reduce 0 x = x := by
    obtain ⟨v,hv⟩ := cl_surj 0 x
    rw [← hv]
    rfl
  have : AlgebraicGeometry.IsNoetherian (family b).X := (family b).noeth
  have h := Envelope.Incidence.open_pull (family b).projective (family b).affine
    (Work.T05.project b.s) _ (ambient_rank b.s i hi) (affine_base (family b)) 0 x
  rw [red,red] at h
  exact h

include q in
theorem back :
    let z := family b
    let v := projective_qp b q
    ∃ r : CH (Work.T05.ambient b.s) 0 →+ CH b.X 0,
      (∀ x, r (openChow z.affine 0 x) = read z v x) ∧
      ∀ x, r ((ambient_rank b.s i hi).pull x) = x := by
  obtain ⟨r,h⟩ := descends (family b) (projective_qp b q)
  refine ⟨r,h,fun x => ?_⟩
  rw [← open_up i hi b q]
  refine (h _).trans ?_
  exact evaluate_power _ _ _ (norm_plane (family b) (projective_qp b q)) 0 (by decide) x

include q in
theorem zero_section : ZeroSection i hi b := by
  obtain ⟨r,_,h⟩ := back i hi b q
  exact ⟨r,fun x => h (prime 0 x)⟩

#print axioms zero_section


omit [Smooth (ground b)] in
theorem onto : Function.Surjective (ambient_rank b.s i hi).pull := by
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (Work.T05.project b.s)
  have g := Low.graded_of_finiteType ((Work.T05.project b.s ≫ₘ b.s.π) ≫ₘ Gr.structureMap)
  intro x
  let r := ambient_rank b.s i hi
  change x ∈ r.pull.range
  obtain ⟨z,rfl⟩ := cl_surj 0 x
  apply Low.of_primes
  intro y _
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (Frame.finite_height _ y)
  have hy : prime 0 y ∈ degree (Work.T05.ambient b.s) 0 d :=
    ⟨_,Low.single_hom hd.symm,rfl⟩
  have pre : ∃ v ∈ degree b.X 0 d, r.pull v = prime 0 y := Frame.pull_onto (Work.T05.project b.s)
    (Flag.conditions_of_geometricallyReduced _) g r.affine hy
  exact ⟨pre.choose, pre.choose_spec.2⟩

/-- 相対 i 次元の線形空間のモーメントから Euler 類を取り出す。 -/
theorem recover (x : CH b.X 0) (v : CH (family b).closure 0)
    (hv : ∀ t : ℕ, t ≤ 6 → down (family b) (projective_qp b q)
      ((H (family b) (projective_qp b q) ^ t) v) = if t = i.val then x else 0) :
    openChow (family b).affine 0 v =
      (ambient_rank b.s i hi).pull (Moments.chern
        (Infinity.series (up (family b) (projective_qp b q)) (H (family b) (projective_qp b q))
          (down (family b) (projective_qp b q))) (6-i.val) x) := by
  obtain ⟨r,h,g⟩ := back i hi b q
  obtain ⟨w,e⟩ := onto i hi b (openChow (family b).affine 0 v)
  have hz := (g w).symm.trans ((congrArg r e).trans (h v))
  exact e.symm.trans (congrArg _ (hz.trans (evaluate_plane _ _ _ _ _ hi.le _ hv)))

#print axioms recover

end H4.Stacks433.EulerGeometry.Grass
end
