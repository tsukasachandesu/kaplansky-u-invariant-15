import H4LinesDominance
import H4EulerFive
import H4EulerSpreadPullback

/-!
# 普遍六平面の中で直線を順に選ぶ塔

AxiomMath/Stacks の FlagTower.Grassmannian の二つの塔を比較する方法を使う。
ここでは商を順次取らず同じ射影束の引き戻しを反復する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open H4.Generic.IncidenceChart H4.Stacks433.Two
namespace Rays

abbrev B := Universal.projectivization
abbrev line := Universal.ray
abbrev dir : B.Y ⟶ P := Universal.plane.direction

def tower : ℕ → Source Gr.structureMap
  | 0 => baseSource Two.Plucker.qp
  | n+1 => composite (tower n) (crossed B (tower n))

abbrev root (n : ℕ) := (tower n).f
abbrev ground (n : ℕ) := root n ≫ₘ Gr.structureMap
abbrev prev (n : ℕ) : (tower (n+1)).Y ⟶ (tower n).Y := (crossed B (tower n)).f
abbrev firstRay (n : ℕ) : (tower (n+1)).Y ⟶ B.Y := across B (tower n)

def ray : (n : ℕ) → Fin n → ((tower n).Y ⟶ B.Y)
  | 0 => Fin.elim0
  | n+1 => Fin.cases (motive:=fun _ => ((tower (n+1)).Y ⟶ B.Y))
      (firstRay n) (fun i => prev n ≫ₘ ray n i)

theorem dim (n : ℕ) : (Order.height (genericPoint (tower n).Y)).toNat = 54 + 5*n := by
  induction n with
  | zero => exact grass_dimension
  | succ n ih =>
    have h := Fiber.relative_dim (crossed B (tower n)) _
      (across_charts B (tower n) line Universal.ray_charts)
    unfold A4.RelativeDim at h
    change (Order.height (genericPoint (crossed B (tower n)).Y)).toNat = _
    rw [h,ih,Nat.mul_succ]; omega

/-- 一つの平面内に n 本の直線を指定すると、塔への射を得る。 -/
theorem choose_rays {T : Scheme.{0}} (s : T ⟶ Gr.scheme) (n : ℕ)
    (v : Fin n → (T ⟶ B.Y)) (hv : ∀ i, v i ≫ₘ B.f = s) :
    ∃ a : T ⟶ (tower n).Y, a ≫ₘ root n = s ∧ ∀ i, a ≫ₘ ray n i = v i := by
  induction n with
  | zero => exact ⟨s,Category.comp_id _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    let b := pullback.lift a (v 0) (ha.trans (hv 0).symm)
    have hb : b ≫ₘ prev n = a := pullback.lift_fst ..
    refine ⟨b,?_,?_⟩
    · change b ≫ₘ prev n ≫ₘ root n = s
      rw [← Category.assoc,hb,ha]
    intro i
    cases i using Fin.cases with
    | zero => exact pullback.lift_snd ..
    | succ i =>
      change b ≫ₘ prev n ≫ₘ ray n i = v i.succ
      rw [← Category.assoc,hb,h]

/-- 忘却射。 -/
def forget (A : Tuple 6) : (tower 6).Y ⟶ A.Y :=
  (A.exists_map (ground 6) (fun i => ray 6 i ≫ₘ dir)).choose

theorem forget_proj (A : Tuple 6) (i : Fin 6) :
    forget A ≫ₘ A.proj i = ray 6 i ≫ₘ dir :=
  (A.exists_map (ground 6) (fun i => ray 6 i ≫ₘ dir)).choose_spec i

#check choose_rays
#print axioms dim
#print axioms choose_rays
end Rays
end H4.Stacks433.EulerGeometry.Lines
end
