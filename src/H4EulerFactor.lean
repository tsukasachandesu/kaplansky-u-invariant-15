import H4EulerExplicit
import H4EulerPush

/-!
# 射影束の補正順像を中間の底で v 倍に分解する

個々の成分と二重射影束による一次の代表を計算する。
最終的な v 倍表示は全ての成分を同時に与える切断の明示式を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open B Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]
    (W : Source p)
variable (V : Source (W.f ≫ₘ p)) (l : Line V.Y)
    {r : ℕ} (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)

abbrev pushed : Carrier W.Y :=
  Work.T06.lift (send V) (fundamental (data p) (composite W V))

theorem pushed_zero (hr : 0 < r) (chart : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) :
    (pushed W V).1 = 0 := by
  have := source_noetherian p W
  have := source_noetherian _ V
  have := chart.smooth
  have := chart.integral
  let x := prime 8 (genericPoint W.Y)
  have t : prime 8 (genericPoint V.Y) = pullB V 8 x := (flatPull_top V.f 8).symm
  change send V (prime 8 (genericPoint V.Y)) = 0
  rw [t]
  exact (chart.projection V.qp 8 0 hr.le x).trans (if_neg hr.ne)

include c

theorem pushed_linear (hr : 0 < r) :
    letI := c.smooth
    letI := c.integral
    let x := prime 8 (genericPoint W.Y)
    let a := baseSeries W V l r 1
    (pushed W V).2.1 =
      if r = 1 then (-2 : ℤ) • a (a x) else if r = 3 then (-4 : ℤ) • x else 0 := by
  have := source_noetherian p W
  have := source_noetherian _ V
  have := c.smooth
  have := c.integral
  let x := prime 8 (genericPoint W.Y)
  have h := projective_first_exact W V l c (models p) hr x
  dsimp only at h
  have top : pullB V 8 x = prime 8 (genericPoint V.Y) := flatPull_top V.f 8
  rw [top] at h
  exact h

theorem pushed_quadratic (hr : 0 < r) :
    ∃ z, (pushed W V).2.2 = Todd.t (cap (models p) projections W) (pushed W V).2.1 +
      (4 : ℤ) • z := by
  have := source_noetherian p W
  have := source_noetherian _ V
  have := c.smooth
  have := c.integral
  let x := prime 8 (genericPoint W.Y)
  have h := second_push (models p) W V l r hr c x
  dsimp only at h
  have top : pullB V 8 x = prime 8 (genericPoint V.Y) := flatPull_top V.f 8
  rw [top] at h
  exact h

theorem choose_rep (hr : 0 < r) :
    ∃ w : Carrier W.Y, Representative W (Corrected.codim V + 3) w ∧
      (pushed W V).2.1 = (-2 : ℤ) • w.1 ∧
      ∃ e, w.2.1 = Todd.t (cap (models p) projections W) w.1 + 2 • e := by
  have := c.smooth
  have := c.integral
  have s := pushed_linear W V l c hr
  dsimp only at s
  rw [fiber_codim W V l c]
  by_cases h₁ : r = 1
  · subst r
    let w := doublePoint (models p) W V l
    obtain ⟨a,b⟩ := double_point (models p) W V l c
    refine ⟨w,rep_double W V l c,?_,baseSeries W V l 1 1
      (extra (baseSeries W V l 1) (prime 8 (genericPoint W.Y))),?_⟩
    · rw [if_pos rfl] at s
      exact s.trans (congrArg ((-2 : ℤ) • ·) a.symm)
    · change w.1 = _ at a
      rw [a]
      exact b
  rw [if_neg h₁] at s
  by_cases h₃ : r = 3
  · subst r
    rw [if_pos rfl] at s
    let z := fundamental (data p) W
    have rep := rep_basic W
    refine ⟨(2 : ℤ) • z,⟨(localM W 0).zsmul_mem rep.mem _,
      (chow W.Y 0).zsmul_mem rep.top _,(chow W.Y 3).zsmul_mem rep.linear _⟩,?_,0,?_⟩
    · change _ = (-2 : ℤ) • (2 : ℤ) • prime 8 (genericPoint W.Y)
      rw [smul_smul]
      exact s
    · change (2 : ℤ) • z.2.1 = Todd.t (cap (models p) projections W) ((2 : ℤ) • z.1) + 2 • (0 : CH W.Y 8)
      rw [map_zsmul,smul_zero,add_zero]
      rfl
  rw [if_neg h₃] at s
  refine ⟨0,⟨(localM W _).zero_mem,(chow W.Y _).zero_mem,(chow W.Y _).zero_mem⟩,?_,0,?_⟩
  · simpa only [Prod.fst_zero,smul_zero] using s
  · simp only [Prod.snd_zero,Prod.fst_zero,map_zero,smul_zero,add_zero]

theorem factor (hr : 0 < r) :
    ∃ w ∈ localM W (Corrected.codim V + 3), pushed W V = timesV W.Y w := by
  exact ⟨explicitLocal W V l c (models p) (models _),
    explicit_local_mem W V l c (models p) (models _),
    explicit_local W V l c (models p) (models _) hr⟩

#print axioms choose_rep
#print axioms factor
end H4.Stacks433.EulerGeometry
