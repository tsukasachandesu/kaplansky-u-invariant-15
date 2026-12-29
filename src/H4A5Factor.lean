import H4A5Linear
import H4A5Lift

/-! # A5　法方向の値が零なら閉部分の射影束を経由する -/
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

variable {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {W : Source p}
    {l : Line W.Y} {c : Component p W} {t : (frames l).Section}
    (ht : Good c t) (M : Models p)

variable [CharZero k] [Smooth p]
section
variable {T : Scheme.{0}} {s : T} {g : T ⟶ c.D.Y} {f : T ⟶ (M W).1.space.Y}
    (e : f ≫ₘ (M W).1.space.f = g ≫ₘ c.i)

include e in
theorem probe_square (s : T) (O : W.Y.Opens) (a : Γ(W.Y,O))
    (hx : (M W).1.space.f (f s) ∈ O) (hy : c.i (g s) ∈ O) :
    (f.stalkMap s).hom ((((M W).1.space.f ≫ₘ 𝟙 W.Y).stalkMap (f s)).hom
      (W.Y.presheaf.germ O _ hx a)) =
    (g.stalkMap s).hom (c.D.Y.presheaf.germ (c.i ⁻¹ᵁ O) _ hy (c.i.app O a)) := by
  rw [Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_id]
  change ((M W).1.space.f.stalkMap (f s) ≫ₘ f.stalkMap s).hom
      (W.Y.presheaf.germ O ((f ≫ₘ (M W).1.space.f) s) hx a) = _
  rw [← Scheme.Hom.stalkMap_comp]
  have aux (u : T ⟶ W.Y) (hu : u = g ≫ₘ c.i) (m : u s ∈ O) :
      (u.stalkMap s).hom (W.Y.presheaf.germ O _ m a) =
      (g.stalkMap s).hom (c.D.Y.presheaf.germ (c.i ⁻¹ᵁ O) _ hy (c.i.app O a)) := by
    subst u
    rw [Scheme.Hom.stalkMap_comp,← c.i.germ_stalkMap_apply]
    rfl
  exact aux _ e hx

include ht e in
theorem lift_zero (hs : ∀ z : T, z ⤳ s) (j : c.D.Y)
    (hx : (M W).1.space.f (f s) ∈ l.chart (c.i j))
    (hz : (f.stalkMap s).hom (linear (c:=c) M t j (f s) hx) = 0) :
    ∃ u : T ⟶ (M c.D).1.space.Y, u ≫ₘ cutMap M c = f := by
  have ey : (M W).1.space.f (f s) = c.i (g s) := congrArg (fun b : T ⟶ W.Y => b s) e
  obtain ⟨w,hw,exp⟩ := descend_at (C:=LocalRing (f s)) (K:=LocalRing s)
    (α:=(((M W).1.space.f ≫ₘ 𝟙 W.Y).stalkMap (f s)).hom)
    t ht ((M W).1.quotient.d (f s)) (f.stalkMap s).hom (g.stalkMap s).hom ey
    (probe_square M e s) j hx hz
  exact lift (exists_cut_map M c).choose_spec.2.1 (cutMap_induced M c) hs e ⟨w,exp,hw⟩

end

include ht in
theorem lies_zero {x : (M W).1.space.Y} {y : c.D.Y} (e : (M W).1.space.f x = c.i y)
    (j : c.D.Y) (z : (M W).1.space.Y) (I : Ideal (LocalRing z)) (hi : I ≠ ⊤)
    (h : x ⤳ z) (van : vanishing h ≤ I) (hz : (M W).1.space.f z ∈ l.chart (c.i j))
    (zero : linear (c:=c) M t j z hz ∈ I) : Lies (cutMap M c) z I := by
  have := c.closed
  let P := fun (w : (M W).1.space.Y) (J : Ideal (LocalRing w)) =>
    ∀ b : x ⤳ w, vanishing b ≤ J → ∀ m : (M W).1.space.f w ∈ l.chart (c.i j),
      linear (c:=c) M t j w m ∈ J → Lies (cutMap M c) w J
  suffices ∀ (R : CommRingCat.{0}) [IsLocalRing R] (f : Spec R ⟶ (M W).1.space.Y),
      P (f (center R)) (RingHom.ker (f.stalkMap (center R)).hom) from
    local_test P this z I hi h van hz zero
  intro R inst f b hv m a
  obtain ⟨g,hg⟩ := lies_above c.i (M W).1.space.f e f b hv
  obtain ⟨u,hu⟩ := lift_zero ht M hg.symm (s:=center R)
    (fun z => specializes_closedPoint z) j m (RingHom.mem_ker.mp a)
  subst f
  refine ⟨u (center R),rfl,?_⟩
  change RingHom.ker ((cutMap M c).stalkMap (u (center R))).hom ≤ _
  rw [Scheme.Hom.stalkMap_comp]
  intro a ha
  exact RingHom.mem_ker.mpr ((congrArg (u.stalkMap (center R)).hom (RingHom.mem_ker.mp ha)).trans
    (map_zero _))

#print axioms lies_zero

end Conormal
end H4.Stacks433.A5
end
