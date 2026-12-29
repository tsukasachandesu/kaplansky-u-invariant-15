import H4TowerPlaneIterate

/-! # 重複度 2 の平面と n 本の超平面で二つの整数類を同時に半分にする
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Bertini H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3 H4.Stacks433.Cotangent
variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]
local infixr:80 " ≫ᵤ₁ " => CategoryStruct.comp

def Twice (p : P ⟶ Spec (.of k)) [Smooth p] (d : ℤ) (x y : CH P 0) : Prop :=
  ∃ a b, Realized p d a b ∧ x = (2 : ℤ) • a ∧ y = (2 : ℤ) • b

namespace Twice
variable {d : ℤ} {w x y z : CH P 0}

theorem zero : Twice p d 0 0 :=
  ⟨0,0,.zero,(smul_zero _).symm,(smul_zero _).symm⟩

theorem add (h : Twice p d w x) (g : Twice p d y z) : Twice p d (w+y) (x+z) := by
  obtain ⟨a,b,ha,rfl,rfl⟩ := h
  obtain ⟨c,u,hc,rfl,rfl⟩ := g
  exact ⟨a+c,b+u,ha.add hc,(zsmul_add _ _ _).symm,(zsmul_add _ _ _).symm⟩

theorem error (u : CH P 0) : Twice p d 0 ((4 : ℤ) • u) :=
  ⟨0,(2:ℤ) • u,.even u,(smul_zero _).symm,by rw [← mul_smul]; rfl⟩
end Twice

variable (W : Source p) (L : Line W.Y)

def planeFirst (n : ℕ) : CH P 0 :=
  let z := prime 0 (genericPoint W.Y)
  let h := c₁ W 0 L
  sendAt 0 W ((h ^ (7+n)) (Todd.t (tangentAt W 0) z) + n • (h ^ (7+n+3)) z)

/-- The seven plane equations contribute no cubic term modulo four.
Only the remaining n hyperplanes contribute to the coefficient. -/
theorem plane_half (gen : Bertini.Generated L)
    (inc :
      let h := c₁ W 0 L ^ 7
      let a := prime 0 (genericPoint W.Y)
      h = 0 ∨ ∃ (B : Source p) (j : B.Y ⟶ W.Y), ∃ _ : IsClosedImmersion j,
        j ≫ᵤ₁ W.f = B.f ∧ W.dim = B.dim + 7 ∧
        (2 : ℤ) • closedPush j 0 (prime 0 (genericPoint B.Y)) = h a ∧
        ∃ u : CH W.Y 0,
          (2 : ℤ) • closedPush j 0 (Todd.t (tangentAt B 0) (prime 0 (genericPoint B.Y))) =
            h (Todd.t (tangentAt W 0) a) + (4 : ℤ) • u)
    (n : ℕ) : Twice p (Corrected.codim W + ↑(7+n : ℕ))
      (powerTop W L (7+n)) (planeFirst W L n) := by
  rcases inc with empty | ⟨B,j,hj,e,dim,top,u,adj⟩
  · simp only [powerTop,planeFirst,pow_add,empty,zero_mul,
      smul_zero,add_zero,map_zero]
    exact .zero
  have good := ordinary B (L.pull j) (generated_pull gen j) n
  have grade : Corrected.codim B + n = Corrected.codim W + ↑(7+n : ℕ) := by
    unfold Corrected.codim
    omega
  rw [grade] at good
  let h := c₁ W 0 L
  let f (r : ℕ) := (sendAt 0 W).comp (h^r)
  have push (r : ℕ) (t : CH B.Y 0) :
      sendAt 0 B ((c₁ B 0 (L.pull j) ^ r) t) = f r (closedPush j 0 t) :=
    (Polar.through W B j e L 0 r t).symm
  have split (r : ℕ) (t : CH W.Y 0) :
      sendAt 0 W ((h ^ (7+r)) t) = f r ((h ^ 7) t) := by
    rw [Nat.add_comm,pow_add]
    rfl
  refine ⟨_,_,good.add (.even (-(f n u))),?_,?_⟩
  · rw [add_zero,powerTop,powerTop,push,← map_zsmul,top]
    exact split _ _
  · rw [planeFirst,powerFirst,map_add,map_nsmul,map_add,map_nsmul,push,push,
      zsmul_add,zsmul_add,← map_zsmul,adj,map_add,map_zsmul,
      show ∀ t : CH P 0, (2:ℤ) • n • t = n • (2:ℤ) • t from
        fun t => by simp only [two_zsmul,nsmul_add],
      ← map_zsmul (f (n+3)),top,Nat.add_assoc 7 n 3]
    rw [split,split]
    dsimp only [h]
    abel

#print axioms Twice.add
#print axioms Twice.error
#print axioms plane_half
end H4.Stacks433.Plane
end
