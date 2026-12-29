import H4A5Values

/-! # A5　法方向で消える商の射影束への持ち上げ -/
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

variable {X Y T : Scheme.{0}} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsIntegral Y] [Smooth p] [Smooth q]
    {i : Y ⟶ X} {A : Projectivization p p (𝟙 X)} {B : Projectivization q q (𝟙 Y)}
    {r : B.space.Y ⟶ A.space.Y} {f : T ⟶ A.space.Y} {g : T ⟶ Y} {s : T}

def Horizontal (A : Projectivization p p (𝟙 X)) (q : Y ⟶ Spec (.of k))
    (i : Y ⟶ X) (f : T ⟶ A.space.Y) (g : T ⟶ Y) (s : T) : Prop :=
  ∃ w : LocalRing (g s) → LocalRing s, Expands q g s w ∧
    ∀ (O : X.Opens) (b : Γ(X,O)) (h : A.space.f (f s) ∈ O) (hy : i (g s) ∈ O),
      (f.stalkMap s).hom (evaluate p _ A.quotient.d O b (f s) h) =
        w (Y.presheaf.germ (i ⁻¹ᵁ O) (g s) hy (i.app O b))

theorem lift (pr : r ≫ₘ A.space.f = B.space.f ≫ₘ i) (ind : ClosedLift.Induced i A B r)
    (hs : ∀ t : T, t ⤳ s) (e : f ≫ₘ A.space.f = g ≫ₘ i)
    (h : Horizontal A q i f g s) : ∃ u : T ⟶ B.space.Y, u ≫ₘ r = f := by
  obtain ⟨w,hw,ev⟩ := h
  have ey : A.space.f (f s) = i (g s) := congrArg (fun a : T ⟶ X => a s) e
  let a := (f.stalkMap s).hom (A.quotient.scalar (f s))
  have gen : IsUnit a ∨ ∃ x, IsUnit (w x) := by
    rcases A.quotient.onto (f s) with h|⟨O,b,ho,hb⟩
    · exact Or.inl (h.map _)
    · have hy : i (g s) ∈ O := ey ▸ (show A.space.f (f s) ∈ O from ho)
      exact Or.inr ⟨_,(ev O b ho hy) ▸ hb.map (f.stalkMap s).hom⟩
  obtain ⟨G,hG⟩ := covered q (g s)
  obtain ⟨u,eu,c,sc,hc⟩ := realize_values B G hw hs hG a gen
  obtain ⟨d,hd⟩ := ind (u s)
  have he : B.space.f (u s) = g s := congrArg (fun b : T ⟶ Y => b s) eu
  have eq : f ≫ₘ A.space.f = (u ≫ₘ r) ≫ₘ A.space.f := by
    rw [Category.assoc,pr,← Category.assoc u,eu,e]
  obtain ⟨F,hF⟩ := covered p (A.space.f (f s))
  have hY : i (g s) ∈ F.V := ey ▸ hF
  have hU : i (B.space.f (u s)) ∈ F.V := by rw [he]; exact hY
  have hR : A.space.f (r (u s)) ∈ F.V := by
    change (r ≫ₘ A.space.f) (u s) ∈ F.V
    rw [pr]
    exact hU
  refine ⟨u,Eq.symm (equal A F hs f (u ≫ₘ r) eq hF
    (c * Units.map (u.stalkMap s).hom.toMonoidHom d) ?_)⟩
  intro j
  rw [Units.val_mul,Scheme.Hom.stalkMap_comp,mul_assoc]
  cases j using Fin.cases with
  | zero =>
    have m := hd none
    change B.quotient.scalar (u s) = d.val * r.stalkMap _ (A.quotient.scalar _) at m
    rw [m,map_mul] at sc
    exact sc
  | succ j =>
    have m := hd (some ⟨F.V,F.a j⟩)
    rw [ClosedLift.liftTest,Raw.eval (Raw.ofDirection B.quotient) (i.app F.V (F.a j)) (u s) hU,
      Raw.eval (Raw.ofDirection A.quotient) (F.a j) (r (u s)) hR] at m
    have hh := (ev _ (F.a j) hF hY).trans (hc _ (i.app _ (F.a j)) hY hU)
    change evaluate q _ B.quotient.d _ _ _ _ = d.val * r.stalkMap _ (evaluate p _ A.quotient.d _ _ _ _) at m
    rw [m,map_mul] at hh
    rw [F.entry A.quotient _ _ hF,F.entry A.quotient j ((u ≫ₘ r) s) hR]
    exact hh

#print axioms lift

end Conormal
end H4.Stacks433.A5
end
