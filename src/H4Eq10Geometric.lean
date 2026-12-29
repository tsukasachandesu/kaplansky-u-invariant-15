import H4Eq10Sum

/-! # 四双曲面の幾何から二つの補正式を作る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}
open EulerGeometry.Spread Transverse
variable {c : Fin 3 → k}
open LocalCut Hironaka H4.Work.T17 H4.LM.BaseChange
open scoped Classical
open H4.Work.T06
variable {ι : Type} {P : Scheme.{0}} {q : P ⟶ Spec (.of k)}
open H4.LM.Truncated H4.LM.Corrected Kap15

variable [CharZero k] [IsIntegral P] [Smooth q] (W B : Source q)
    {b : B.Y ⟶ W.Y} [Mono b] {M : Line W.Y}

theorem geometric (base : b ≫ₘ W.f = B.f) (dim : W.dim = B.dim + 14)
    (A : (Fin 16 → k) ≃ₗ[k] (Axis → k)) (s : Fin 16 → k)
    (hd : d 0 ≠ 0) (eq : ∀ x, quad d (A x) = Diag s x)
    (v : Fin 16 → k) (e : A v = pole k) (u : Family W.Y 15)
    (hu : ∀ j, M.IsSection (u j)) (sp : Spans u)
    (onq : On (W.f ≫ₘ q) s u) (pt : PointFiber (W.f ≫ₘ q) u v b) :
    ∃ (U : (group q).M (codim W + 11)) (R : Carrier P),
      cut W M = (2:ℤ) • R + (22:ℤ) • S P ((group q).gen B) ∧
      U.val = R + (12:ℤ) • S P ((group q).gen B) := by
  have := source_noetherian q W
  obtain ⟨a,h,m⟩ := marked A s eq v e u hu sp onq pt
  obtain ⟨r,c,g,m'⟩ := choose_grid h m
  have := closed_of_equations g.toGrid m'
  obtain ⟨T,t,ht,hz⟩ := zero_list (W.f ≫ₘ q) g.regular g.spans (planeEq r)
    (fun j => g.regular (planeId j))
  exact combined W B b g hz m' base dim hd

#print axioms geometric
end H4.Stacks433.Eq10
end
