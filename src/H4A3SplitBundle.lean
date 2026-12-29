import H4A3LocalFrames
import H4A3Euler

/-! # 分裂束の射影化から射影公式と Euler 関係を同時に得る
直線を表す規約を使う。商直線 H 上の斉次座標は H ⊗ π*Lᵢ の切断である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source framePull RegularUnit QuasiProjective)
open H4.LM.Bertini (Values)
namespace H4.Stacks433.Homogeneous
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {X Y T U : Scheme.{0}} {n : ℕ} {k : Type} [Field k]

section
variable {L G : Line T} {s : Values T} {a : H4.LM.Frames T}

theorem twist_section (ha : ∀ x : T, RegularUnit x (a / G.frame x)) :
    (L.tensor G).IsSection (fun z => s z * (a z).val) ↔ L.IsSection s := by
  have eq (x : T) :
      (fun z => s z * (a z).val * (((L.tensor G).frame x z)⁻¹).val) =
      fun z => s z * ((L.frame x z)⁻¹).val * ((a / G.frame x) z).val := by
    funext z
    simp only [Line.tensor,Pi.mul_apply,Pi.div_apply,div_eq_mul_inv,mul_inv_rev,Units.val_mul]
    rw [mul_comm ((G.frame x z)⁻¹).val,mul_mul_mul_comm]
  constructor
  · intro h x
    have t := h x
    rw [eq] at t
    have e := t.mul (ha x).2
    simpa only [mul_assoc,Units.mul_inv,mul_one] using e
  · intro h x
    rw [eq]
    exact (h x).mul (ha x).1

private theorem tensor_pull (j : T ⟶ Y) (H M : Line Y) :
    (H.tensor M).pull j = (H.pull j).tensor (M.pull j) := by
  unfold Line.tensor Line.pull
  congr 1
  funext z
  exact map_mul (framePull j) _ _
end

abbrev Scales (X : Scheme.{0}) (n : ℕ) := Fin (n+1) → H4.LM.Frames X

def twist (a : Scales T n) (s : Family T n) : Family T n :=
  fun i z => s i z * (a i z).val

theorem twist_inv (a : Scales T n) (s : Family T n) : twist a (twist a⁻¹ s) = s := by
  funext i z
  simp only [twist,Pi.inv_apply,mul_assoc,Units.inv_mul,mul_one]

theorem twist_gen (a : Scales T n) {s : Family T n} (h : Spans s) : Spans (twist a s) := by
  intro t
  obtain ⟨i,hi⟩ := h t
  exact ⟨i,hi.mul (a i t).isUnit⟩

theorem same_twist (a : Scales T n) (s t : Family T n) :
    Same (twist a s) t ↔ Same s (twist a⁻¹ t) := by
  constructor
  · intro h z
    obtain ⟨u,hu⟩ := h z
    refine ⟨u,fun i => ?_⟩
    have e : s i z * (a i z).val = u.val * t i z := hu i
    simp only [twist,Pi.inv_apply]
    rw [← mul_assoc,← e,mul_assoc,Units.mul_inv,mul_one]
  · intro h z
    obtain ⟨u,hu⟩ := h z
    refine ⟨u,fun i => ?_⟩
    change s i z * (a i z).val = _
    rw [hu]
    simp only [twist,Pi.inv_apply,mul_assoc,Units.inv_mul,mul_one]

variable (M : Fin (n+1) → Line X)

def pivots (x : X) (f : T ⟶ X) : Scales T n := fun i => framePull f ((M i).frame x)

theorem pivot_regular (x : X) (f : T ⟶ X) (h : ∀ i t, f t ∈ (M i).chart x)
    (i : Fin (n+1)) (t : T) :
    RegularUnit t (pivots M x f i / ((M i).pull f).frame t) := by
  change RegularUnit t (framePull f ((M i).frame x) / framePull f ((M i).frame (f t)))
  rw [← map_div]
  exact ((M i).regular x (f t) (f t) (h i t) ((M i).mem _)).pull f

theorem read_untwist (x : X) (f : Y ⟶ X) (j : T ⟶ Y) (s : Family Y n) :
    read j (twist (pivots M x f)⁻¹ s) =
      twist (pivots M x (j ≫ₘ f))⁻¹ (read j s) := by
  funext i t
  simp only [read,twist,Pi.inv_apply,pivots,framePull,MonoidHom.coe_mk,OneHom.coe_mk,
    Scheme.Hom.stalkMap_comp,map_mul,← map_inv]
  rfl

/-- 射影化の入力はねじった切断と商直線の普遍性だけ。 -/
structure SplitBundle (π : Y ⟶ X) (H : Line Y) where
  s : Family Y n
  sections : ∀ i, (H.tensor ((M i).pull π)).IsSection (s i)
  spans : Spans s
  universal : ∀ (T : Scheme.{0}) (f : T ⟶ X) (L : Line T) (v : Family T n),
    (∀ i, (L.tensor ((M i).pull f)).IsSection (v i)) → Spans v →
    ∃! j : T ⟶ Y, j ≫ₘ π = f ∧ Same v (read j s)

variable {M} {π : Y ⟶ X} {H : Line Y} (B : SplitBundle M π H)

include B in
theorem SplitBundle.in_frame (x : X) (u : U ⟶ X) (h : ∀ i z, u z ∈ (M i).chart x) :
    InFrame (pullback.snd π u) (H.pull (pullback.fst π u)) n := by
  let a := pullback.fst π u
  let b := pullback.snd π u
  let w := twist (pivots M x (a ≫ₘ π))⁻¹ (read a B.s)
  have square : a ≫ₘ π = b ≫ₘ u := pullback.condition
  have e (i : Fin (n+1)) (z : ↥(pullback π u)) : (a ≫ₘ π) z ∈ (M i).chart x := by
    rw [square]
    exact h i (b z)
  refine ⟨w,?_,twist_gen _ (B.spans.base a),?_⟩
  · intro i
    have t := section_read (B.sections i) a
    rw [tensor_pull,← Line.pull_comp] at t
    apply (twist_section (pivot_regular M x (a ≫ₘ π) e i) (L:=H.pull a) (s:=w i)).mp
    change ((H.pull a).tensor ((M i).pull (a ≫ₘ π))).IsSection
      (twist (pivots M x (a ≫ₘ π)) (twist (pivots M x (a ≫ₘ π))⁻¹ (read a B.s)) i)
    rw [twist_inv]
    exact t
  · intro S f L v sec gen
    let d := pivots M x (f ≫ₘ u)
    have hs (i : Fin (n+1)) : (L.tensor ((M i).pull (f ≫ₘ u))).IsSection (twist d v i) :=
      (twist_section (pivot_regular M x (f ≫ₘ u) (fun m t => h m (f t)) i)).mpr (sec i)
    obtain ⟨g,⟨hg,hc⟩,he⟩ := B.universal S (f ≫ₘ u) L _ hs (twist_gen d gen)
    have eq (j : S ⟶ pullback π u) (hj : j ≫ₘ b = f) :
        Same v (read j w) ↔ Same (twist d v) (read (j ≫ₘ a) B.s) := by
      rw [same_twist]
      unfold w d
      rw [read_untwist,← read_comp,square,← Category.assoc,hj]
    let m := pullback.lift g f hg
    have ma : m ≫ₘ a = g := pullback.lift_fst ..
    have mb : m ≫ₘ b = f := pullback.lift_snd ..
    refine ⟨m,⟨mb,(eq m mb).mpr (by rw [ma];exact hc)⟩,?_⟩
    rintro j ⟨hj,hv⟩
    apply pullback.hom_ext
    · exact (he (j ≫ₘ a) ⟨by rw [Category.assoc,square,← Category.assoc,hj],(eq j hj).mp hv⟩).trans ma.symm
    · exact hj.trans mb.symm

include B in
theorem SplitBundle.charts (p : X ⟶ Spec (.of k)) :
    Fiber.Charts p π (frames H) n := by
  let V (x : X) : X.Opens :=
    ⟨⋂ i, ((M i).chart x : Set X),isOpen_iInter_of_finite fun i => ((M i).chart x).isOpen⟩
  let 𝒰 := X.openCoverOfIsOpenCover V (by
    apply top_unique
    intro x _
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨x,?_⟩
    exact Set.mem_iInter.mpr (fun i => (M i).mem x))
  refine Homogeneous.charts p π H 𝒰 fun x => B.in_frame x (V x).ι ?_
  intro i z
  exact Set.mem_iInter.mp (show z.val ∈ ⋂ j, ((M j).chart x : Set X) from z.property) i

#print axioms SplitBundle.charts

section
open H4.LM.Truncated H4.LM.LogModel

variable {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
    [AlgebraicGeometry.IsNoetherian X] [Infinite k] (q : QuasiProjective p)
    (P : Source p) [Smooth P.f] [GeometricallyIntegral P.f]
    (l : Line P.Y) (N : Fin 6 → Line X)
    (rep : SplitBundle (n:=5) N P.f l)

abbrev sixLines (N : Fin 6 → Line X) := (List.finRange 6).map N

include rep in
theorem SplitBundle.euler :
    EulerSix P l (A3.act p 0 (A3.splitSeries q (sixLines N))) :=
  Euler.six q P l N (List.finRange 6) (by simp) rep.s rep.sections fun x => by
    obtain ⟨i,hi⟩ := rep.spans x
    exact ⟨i,by simp,hi⟩

include rep in
/-- 一つの商直線のデータで射影公式、単射性、六次式を同時に供給する。 -/
def SplitBundle.operators [CharZero k] [IsIntegral X] (A : Models p)
    (cuts : CutWhitney A3.projections A) (bundle : BundleWhitney P A A3.projections) :
    Operators (A3.chernData A).terms
      (A3.act p 0 (Stacks.Chow.gradedRightInv (A3.six p (A3.splitSeries q (sixLines N))))) :=
  Fiber.from_charts P l (rep.charts p) A _ (SplitBundle.euler q P l N rep) cuts bundle

#print axioms SplitBundle.euler
#print axioms SplitBundle.operators
end

end H4.Stacks433.Homogeneous
end
