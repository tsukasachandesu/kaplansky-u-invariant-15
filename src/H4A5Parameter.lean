import H4A5Conormal

/-! # A5　法直線の枠変換と任意の係数での微分の降下 -/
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
variable {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {W : Source p}
    {l : Line W.Y} {c : Component p W}

def Good (c : Component p W) (t : (frames l).Section) : Prop :=
  ∀ x : c.D.Y,
    letI := stalkAlgebra k (W.f ≫ₘ p) (c.i x)
    letI := stalkAlgebra k (c.D.f ≫ₘ p) x
    letI := (c.i.stalkMap x).hom.toAlgebra
    letI := stalk_tower c x
    let q := mapBaseChange k (LocalRing (c.i x)) (LocalRing x)
    let d := fun (j : c.D.Y) (hj : c.i x ∈ l.chart (c.i j)) =>
      df k (LocalRing x) (W.Y.presheaf.germ (l.chart (c.i j)) (c.i x) hj (t.coord (c.i j)))
    let V := Module.Dual (LocalRing x) (Forms k (LocalRing (c.i x)) (LocalRing x))
    (∀ j hj, Function.Injective q.dualMap ∧
      Function.Exact q.dualMap (fun v : V => v (d j hj)) ∧
      Function.Surjective (fun v : V => v (d j hj))) ∧
    ∀ j r hj hr (v : V), v (d j hj) =
      ((l.pull c.i).frame r x / (l.pull c.i).frame j x).val * v (d r hr)

theorem good_of_normal (h : Normal l c) : ∃ t : (frames l).Section, Good c t := h

variable {C K : CommRingCat.{0}}

abbrev Vec (x : W.Y) (α : LocalRing x →+* C) :=
  letI := stalkAlgebra k (W.f ≫ₘ p) x
  letI := α.toAlgebra
  Module.Dual C (Forms k (LocalRing x) C)

def value {x : W.Y} {α : LocalRing x →+* C} (v : Vec (W:=W) x α)
    (O : W.Y.Opens) (a : Γ(W.Y,O)) (hx : x ∈ O) : C :=
  letI := stalkAlgebra k (W.f ≫ₘ p) x
  letI := α.toAlgebra
  v (df k C (W.Y.presheaf.germ O x hx a))

variable (t : (frames l).Section) (ht : Good c t)
    {x : W.Y} {y : c.D.Y} {α : LocalRing x →+* C} (v : Vec (W:=W) x α)
    (φ : C →+* K) (θ : LocalRing y →+* K)
    (e : x = c.i y)
    (sq : ∀ (O : W.Y.Opens) (a : Γ(W.Y,O)) (hx : x ∈ O) (hy : c.i y ∈ O),
      φ (α (W.Y.presheaf.germ O x hx a)) =
        θ (c.D.Y.presheaf.germ (c.i ⁻¹ᵁ O) y hy (c.i.app O a)))

private theorem square_stalk {α : LocalRing (c.i y) →+* C}
    (sq : ∀ (O : W.Y.Opens) (a : Γ(W.Y,O)) (hx hy : c.i y ∈ O),
      φ (α (W.Y.presheaf.germ O _ hx a)) =
        θ (c.D.Y.presheaf.germ (c.i ⁻¹ᵁ O) y hy (c.i.app O a))) :
    ∀ r, φ (α r) = θ ((c.i.stalkMap y).hom r) := by
  intro r
  obtain ⟨O,h,a,rfl⟩ := W.Y.presheaf.exists_germ_eq r
  rw [sq _ _ h h,c.i.germ_stalkMap_apply]

include ht e sq in
theorem descend_at (j : c.D.Y) (hx : x ∈ l.chart (c.i j))
    (hz : φ (value v _ (t.coord (c.i j)) hx) = 0) :
    ∃ w : LocalRing y → K,
      (∀ (O : W.Y.Opens) (b : Γ(W.Y,O)) (h : x ∈ O) (hy : c.i y ∈ O),
        φ (value v O b h) =
          w (c.D.Y.presheaf.germ (c.i ⁻¹ᵁ O) y hy (c.i.app O b))) ∧
      (letI := stalkAlgebra k (c.D.f ≫ₘ p) y
       ∀ {m : ℕ} (a : LocalRing y) (b d : Fin m → LocalRing y),
         D k _ a = ∑ i, d i • D k _ (b i) → w a = ∑ i, θ (d i) * w (b i)) := by
  subst x
  let _ := stalkAlgebra k (W.f ≫ₘ p) (c.i y)
  let _ := stalkAlgebra k (c.D.f ≫ₘ p) y
  let _ := (c.i.stalkMap y).hom.toAlgebra
  let _ := α.toAlgebra
  have := stalk_tower c y
  obtain ⟨F,hF⟩ := covered (W.f ≫ₘ p) (c.i y)
  obtain ⟨_,ex,sur⟩ := (ht y).1 j hx
  obtain ⟨w,hw,exp⟩ := descend (F.at_stalk _ hF) v φ θ (square_stalk φ θ sq) ex sur hz
  refine ⟨w,?_,exp⟩
  intro O b h hy
  exact (hw _).trans (congrArg w (c.i.germ_stalkMap_apply O y hy b))

include ht e sq in
theorem change_at (j r : c.D.Y) (hj : x ∈ l.chart (c.i j)) (hr : x ∈ l.chart (c.i r)) :
    φ (value v _ (t.coord (c.i j)) hj) =
      θ ((l.pull c.i).frame r y / (l.pull c.i).frame j y).val *
        φ (value v _ (t.coord (c.i r)) hr) := by
  subst x
  let _ := stalkAlgebra k (W.f ≫ₘ p) (c.i y)
  let _ := stalkAlgebra k (c.D.f ≫ₘ p) y
  let _ := (c.i.stalkMap y).hom.toAlgebra
  let _ := α.toAlgebra
  obtain ⟨F,hF⟩ := covered (W.f ≫ₘ p) (c.i y)
  exact transfer (F.at_stalk _ hF) v φ θ (square_stalk φ θ sq) ((ht y).2 j r hj hr)

#print axioms descend_at
#print axioms change_at

end Conormal
end H4.Stacks433.A5
end
