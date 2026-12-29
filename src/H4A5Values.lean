import H4A5LocalRows

/-! # A5　閉点で与えた微分の線形形式を商直線に戻す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000


open H4.Generic Hironaka Topology IsLocalRing
namespace Conormal
variable {k : Type} [Field k] {n m : ℕ}

open KaehlerDifferential
variable {X Y T : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {q : Y ⟶ Spec (.of k)} {s : T}

def Expands (q : Y ⟶ Spec (.of k)) (g : T ⟶ Y) (s : T)
    (w : LocalRing (g s) → LocalRing s) : Prop :=
  letI := stalkAlgebra k q (g s)
  ∀ {l : ℕ} (x : LocalRing (g s)) (d c : Fin l → LocalRing (g s)),
    D k _ x = ∑ i, c i • D k _ (d i) →
    w x = ∑ i, (g.stalkMap s).hom (c i) * w (d i)

variable (B : Projectivization q q (𝟙 Y)) (G : Cotangent.Frame q n) {g : T ⟶ Y}
    {w : LocalRing (g s) → LocalRing s} (hw : Expands q g s w)

include hw in
theorem all_values (u : T ⟶ B.space.Y) (e : u ≫ₘ B.space.f = g)
    (mem : g s ∈ G.V) (c : (LocalRing s)ˣ)
    (hc : ∀ i, w (Y.presheaf.germ G.V (g s) mem (G.a i)) =
      c.val * (u.stalkMap s).hom (G.entries B.quotient i.succ (u s)))
    (O : Y.Opens) (b : Γ(Y,O)) (ho : g s ∈ O) (ho' : B.space.f (u s) ∈ O) :
    w (Y.presheaf.germ O (g s) ho b) = c.val * (u.stalkMap s).hom
      (evaluate q _ B.quotient.d O b (u s) ho') := by
  subst g
  let y := (B.space.f ≫ₘ 𝟙 Y) (u s)
  let _ := stalkAlgebra k q y
  let _ : Algebra (LocalRing y) (LocalRing (u s)) := ((B.space.f ≫ₘ 𝟙 Y).stalkMap (u s)).hom.toAlgebra
  obtain ⟨a,ha⟩ := (G.at_stalk y mem).expansion (Y.presheaf.germ O y ho b)
  have e' := tensor_expansion (k:=k) (R:=LocalRing y) (S:=LocalRing (u s)) ha (B.quotient.d (u s))
  change _ = c.val * (u.stalkMap s).hom
    (B.quotient.d (u s) (df k (LocalRing (u s)) (Y.presheaf.germ O y ho b)))
  erw [hw _ _ a ha,e',map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [hc,G.entry B.quotient i (u s) mem,map_mul,Scheme.Hom.stalkMap_comp]
  have ee : ((B.space.f ≫ₘ 𝟙 Y).stalkMap (u s)).hom (a i) =
      (B.space.f.stalkMap (u s)).hom (a i) := by
    rw [Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_id]
    rfl
  change (u.stalkMap s).hom ((B.space.f.stalkMap (u s)).hom (a i)) * _ =
    c.val * ((u.stalkMap s).hom (((B.space.f ≫ₘ 𝟙 Y).stalkMap (u s)).hom (a i)) * _)
  rw [ee,mul_left_comm]
  rfl

include hw in
theorem realize_values (hs : ∀ z : T, z ⤳ s) (mem : g s ∈ G.V)
    (a : LocalRing s) (gen : IsUnit a ∨ ∃ x, IsUnit (w x)) :
    ∃ u : T ⟶ B.space.Y, u ≫ₘ B.space.f = g ∧ ∃ c : (LocalRing s)ˣ,
      a = c.val * (u.stalkMap s).hom (B.quotient.scalar (u s)) ∧
      ∀ (O : Y.Opens) (b : Γ(Y,O)) (ho : g s ∈ O) (ho' : B.space.f (u s) ∈ O),
        w (Y.presheaf.germ O (g s) ho b) = c.val * (u.stalkMap s).hom
          (evaluate q _ B.quotient.d O b (u s) ho') := by
  let t : Fin (n+1) → LocalRing s :=
    Fin.cons a (fun i => w (Y.presheaf.germ G.V (g s) mem (G.a i)))
  have span : ∃ i, IsUnit (t i) := by
    rcases gen with ha|⟨x,hx⟩
    · exact ⟨0,ha⟩
    let _ := stalkAlgebra k q (g s)
    obtain ⟨l,hl⟩ := (G.at_stalk _ mem).expansion x
    by_contra! bad
    apply (mem_maximalIdeal _).mp _ hx
    rw [hw _ _ l hl]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).mpr
      (by have h := bad i.succ; rw [show t i.succ = _ from Fin.cons_succ ..] at h; exact h))
  obtain ⟨u,e,c,hc⟩ := realize B G hs g mem t span
  refine ⟨u,e,c,hc 0,all_values B G hw u e mem c ?_⟩
  intro i
  simpa only [t,Fin.cons_succ] using hc i.succ

#print axioms realize_values

end Conormal
end H4.Stacks433.A5
end
