import H4Work06ToddInfinitesimal
import H4Work06ToddFlag
import H4Work06ToddOperators
import H4Work06ToddPull

/-!
# 接束の射影化から補正順像と補正 Chern 作用の閉性へ

* 切断と法束は `smooth_cut`、因子の三成分は `corrected_divisor`。
* `tangent_square` は無限小肥厚に対する接方向の持ち上げと貼り合わせ。
* `data` は各接束の射影化から `fromCycles` の cap を構成する。
* `closed_word` は一般の固有始域に対する直線束列の閉性。
* `from_geometry` は階数六の射影束関係から `Operators` を得る。

射影化の存在、通常の主因子公式、二種類の完全列の Whitney 公式、
階数六の射影束の開チャート・超平面旗・六次関係は入力として明記する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

open H4.LM H4.LM.Truncated H4.LM.Corrected
open _root_.Kaplansky.Twist

open CategoryTheory.Limits
open H4.Generic (eta flatStalk)
set_option backward.isDefEq.respectTransparency.types false
variable (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]

open H4.Generic.Cycles.Frame (Op)
open H4.Generic.Cycles.Diagonal (quotientChern)
set_option maxHeartbeats 450000

variable [Infinite k] [IsIntegral P] [LocallyOfFiniteType p]
    (M : Models p) (N : ∀ W : Source p, ProjectionNorm (W.f ≫ p))
    (norm : ∀ W : Source p, NormFormula W.f) (curve : ∀ W : Source p, CurveDegree W)

/-- Y = W ×ₚ B 上で T_{Y/P} = g* T_{B/P} + r* T_{W/P} の通常の Chern 公式。 -/
def BundleWhitney : Prop :=
  ∀ W : Source p, ∀ j, 1 ≤ j → j ≤ 6 →
    cap M N (totalSpace B W) j =
      whitneySum
        (pulledCap (W:=B) (Y:=totalSpace B W) (square B W).f rfl N M)
        (pulledCap (W:=W) (Y:=totalSpace B W) (pullback.fst W.f B.f)
          pullback.condition N M) j

theorem relative (e : BundleWhitney B M N) (W : Source p) :
    Relative B (data M N norm curve) W ((N B).source (square B W)) := by
  let g := (square B W).f
  let r := pullback.fst W.f B.f
  let S := totalSpace B W
  have hg : (g ≫ B.f) = S.f := rfl
  have hr : (r ≫ W.f) = S.f := pullback.condition
  refine ⟨pulledCap (Y:=S) (W:=B) g hg N M,pulledCap (Y:=S) (W:=W) r hr N M,
    Todd.virtual_zero _ _,Todd.virtual_zero _ _,?_,?_,?_,e W,?_,?_⟩
  · exact pulled_commute (Y:=S) (W:=B) (V:=B) g hg N M g hg
  · exact pulled_commute (Y:=S) (W:=B) (V:=W) g hg N M r hr
  · exact pulled_commute (Y:=S) (W:=W) (V:=W) r hr N M r hr
  · exact cap_push (Y:=S) (W:=B) g hg N M (descent B W ((N B).source _))
  · exact cap_pull (Y:=S) (W:=W) r hr N M

theorem closed_word [CharZero k] (cuts : CutWhitney N M) (W : Source p)
    (ls : List (Line W.Y)) :
    let D := data M N norm curve
    send D W (act W ls (fundamental D W)) ∈ (corrected D.terms).M
      (Corrected.codim W + ls.length) :=
  closed _ (whitney M N norm curve (normal_whitney N M cuts)) W ls

variable [CharZero k] [IsLocallyNoetherian P]

/-- 余次元を問わず、実際の補正作用は M を保つ。Euler 関係も超平面旗も使わない。 -/
theorem bundle_closed (h : Line B.Y) (chart : ChartFive B)
    (cuts : CutWhitney N M) (bundle : BundleWhitney B M N)
    (d : ℤ) (i : ℕ) {z : Carrier P}
    (hz : z ∈ (corrected (data M N norm curve).terms).M d) :
    bundleOp B (data M N norm curve) h i z ∈
      (corrected (data M N norm curve).terms).M (d+i) := by
  let D := data M N norm curve
  let C := corrected D.terms
  let F := bundleOp B D h i
  have v (x : Carrier P) : C.v x = (-2 : ℤ) • timesT x := by
    change (0,(-2 : ℤ) • x.1,(-2 : ℤ) • x.2.1) =
      (-2 : ℤ) • ((0,x.1,x.2.1) : Carrier P)
    rw [Prod.smul_mk,Prod.smul_mk,smul_zero]
  have step (j : ℕ) (x : Carrier P) (hx : F x ∈ C.M (d+i+3*j)) :
      F ((C.v ^ j) x) ∈ C.M (d+i) := by
    induction j generalizing x with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ,Module.End.mul_apply]
      apply ih
      have e : F (C.v x) = C.v (F x) := by
        rw [v,v,map_zsmul]
        exact congrArg ((-2 : ℤ) • ·) (bundle_t B D h i x)
      rw [e]
      apply C.v_mem
      rwa [show d+i+3*j+3 = d+i+3*↑(j+1 : ℕ) by omega]
  change F z ∈ C.M (d+i)
  change z ∈ C.M d at hz
  unfold Corrected.M at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W,j,_,hw,rfl⟩ := hx
    apply step
    rw [show d+i+3*j = Corrected.codim W+i by omega]
    exact on_gen B D W chart (whitney M N norm curve (normal_whitney N M cuts))
      ((N B).source _) (relative B M N norm curve bundle W) h i
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [← ZMod.natCast_zmod_val r,Nat.cast_smul_eq_nsmul,map_nsmul]
    exact (C.M _).toAddSubgroup.nsmul_mem hx _

/-- 一次項と二次項はともに同じ射影束の補正順像から計算する。 -/
def from_geometry (h : Line B.Y) (U : Op P) (chart : ChartFive B)
    (flags : ∀ x : P, FiberFlag B h 5 (Flag.liftPoint B.f x)) (euler : EulerSix B h U)
    (cuts : CutWhitney N M) (bundle : BundleWhitney B M N) :
    Operators (data M N norm curve).terms (quotientChern U) :=
  operators B _ h U (relation B h _ U chart flags euler) chart
    (whitney M N norm curve (normal_whitney N M cuts))
    (fun W => (N B).source (square B W)) (relative B M N norm curve bundle)

#check @smooth_cut
#check @corrected_divisor
#check @tangent_square
#check @closed_word
#check @bundle_closed
#check @from_geometry
#print axioms smooth_cut
#print axioms corrected_divisor
#print axioms tangent_square
#print axioms cap
#print axioms closed_word
#print axioms bundle_closed
#print axioms from_geometry
end H4.Work.T06
end
