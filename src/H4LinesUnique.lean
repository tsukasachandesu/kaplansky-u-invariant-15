import H4LinesLocalization
import H4BOperation

/-! # 補正群の三成分の余次元と延長の一意性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open H4.LM.Corrected H4.Stacks433.A3
variable (A : Tuple 6)

abbrev classes := corrected (B.canonical A.p)

/-- H4TwoSmall の次数の議論を積上で使う。 -/
private theorem linear_mem (d : ℤ) {y : Carrier A.Y}
    (hy : y ∈ (classes A).M d) : y.2.1 ∈ chow A.Y (d+3) := by
  let p : Carrier A.Y →+ CH A.Y 8 :=
    (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  refine (classes A).M_le d ((chow A.Y (d+3)).comap p) ?_ ?_ hy
  · intro W hw
    have h := (B.term_degrees (Cotangent.models A.p) W).1
    rw [hw] at h
    exact h
  · rintro _ ⟨z,hz,rfl⟩
    exact (chow A.Y (d+3)).zsmul_mem ((reduction (B.canonical A.p)).red_mem _ hz) (-2)

private theorem quadratic_mem (d : ℤ) {y : Carrier A.Y}
    (hy : y ∈ (classes A).M d) : y.2.2 ∈ chow A.Y (d+6) := by
  let p : Carrier A.Y →+ CH A.Y 8 :=
    (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
  refine (classes A).M_le d ((chow A.Y (d+6)).comap p) ?_ ?_ hy
  · intro W hw
    have h := (B.term_degrees (Cotangent.models A.p) W).2
    rw [hw] at h
    exact h
  · rintro _ ⟨z,hz,rfl⟩
    have h := linear_mem A (d+3) hz
    rw [show d+3+3 = d+6 by omega] at h
    exact (chow A.Y (d+6)).zsmul_mem h (-2)

theorem degrees {y : Carrier A.Y} (hy : y ∈ (classes A).M 2) :
    y.1 ∈ degree A.Y 8 2 ∧ y.2.1 ∈ degree A.Y 8 5 ∧ y.2.2 ∈ degree A.Y 8 8 :=
  ⟨(Low.chow_eq A.p 2).le ((reduction (B.canonical A.p)).red_mem _ hy),
   (Low.chow_eq A.p 5).le (linear_mem A 2 hy),
   (Low.chow_eq A.p 8).le (quadratic_mem A 2 hy)⟩

/-- 通常の三成分との比較にも使えるように、比較相手は補正群の外に取れる。 -/
theorem identify {y z : Carrier A.Y} (hy : y ∈ (classes A).M 2)
    (h₀ : z.1 ∈ degree A.Y 8 2) (h₁ : z.2.1 ∈ degree A.Y 8 5)
    (h₂ : z.2.2 ∈ degree A.Y 8 8)
    (e : Work.T06.lift (openChow (j A) 8) y = Work.T06.lift (openChow (j A) 8) z) :
    y = z := by
  have eq {i : ℕ} (hi : i < 10) {u v : CH A.Y 8} (hu : u ∈ degree A.Y 8 i)
      (hv : v ∈ degree A.Y 8 i) (h : openChow (j A) 8 u = openChow (j A) 8 v) : u = v :=
    sub_eq_zero.mp (zero_of_restrict A 8 i hi ((degree A.Y 8 i).sub_mem hu hv)
      (by rw [map_sub,h,sub_self]))
  obtain ⟨a,b,c⟩ := degrees A hy
  exact Prod.ext (eq (by decide) a h₀ (congrArg Prod.fst e))
    (Prod.ext (eq (by decide) b h₁ (congrArg (fun x => x.2.1) e))
      (eq (by decide) c h₂ (congrArg (fun x => x.2.2) e)))

#check identify
#print axioms identify
end H4.Stacks433.EulerGeometry.Lines
end
