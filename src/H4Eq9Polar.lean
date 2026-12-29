import H4EulerPolarSpace
import H4EulerGraph
import H4Work05Infinity

/-! # 式 (9)　双対行を取る開での整数 Chow 群の単射性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Bertini H4.Work.T05 H4.Work.T06
open H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {X Y Z : Scheme.{0}}

theorem open_injective [AlgebraicGeometry.IsNoetherian Y] (j : Z ⟶ Y) [IsOpenImmersion j]
    (u : CH X 0 →+ CH Y 0) (r : CH Y 0 →+ CH X 0) (left : ∀ x, r (u x) = x)
    (edge : ∀ y, y ∉ Set.range j → r (prime 0 y) = 0) :
    Function.Injective ((openChow j 0).comp u) := by
  intro a b e
  have h : openChow j 0 (u (a-b)) = 0 := by rw [map_sub,map_sub]; exact sub_eq_zero.mpr e
  have t : r (u (a-b)) = 0 := Infinity.boundary j r.ker edge _ h
  rwa [left,sub_eq_zero] at t

section
variable {G D : Type} [AddCommGroup G] [AddCommGroup D]

theorem pair_map (f : G →+ D) (a b : AddMonoid.End G) (c d : AddMonoid.End D)
    (ac : ∀ x, f (a x) = c (f x)) (bd : ∀ x, f (b x) = d (f x)) (n : ℕ) (z : G) :
    f (Polar.pairing a b n z) = Polar.pairing c d n (f z) := by
  have power (u : AddMonoid.End G) (v : AddMonoid.End D) (h : ∀ x, f (u x) = v (f x))
      (i : ℕ) (x : G) : f ((u^i) x) = (v^i) (f x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ' v]
      change f (u ((u^i) x)) = v ((v^i) (f x))
      rw [h,ih]
  rw [Polar.pair_apply,Polar.pair_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [power (-a) (-c) (by intro x; rw [AddMonoidHom.neg_apply,map_neg,ac]; rfl),power b d bd]
end

variable {k : Type} [Field k] [CharZero k] {p : X ⟶ Spec (.of k)}
    [Smooth p] [QuasiCompact p] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (q : QuasiProjective p) (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]
    (L : Line X) (H : Line B.Y) {n : ℕ}

def polarRead (n : ℕ) : CH B.Y 0 →+ CH X 0 :=
  (sendAt 0 B).comp (Polar.pairing (c₁ B 0 (L.pull B.f)) (c₁ B 0 H) n)

omit [IsIntegral X] in
include q in
theorem polar_left (chart : Fiber.Fibers p B.f (frames H) n) (x : CH X 0) :
    polarRead B L H n (pullB B 0 x) = x := by
  have h := normalized_at 0 B H chart
  rw [polarRead,AddMonoidHom.comp_apply,Polar.pair_apply,map_sum,Finset.sum_eq_single 0]
  · rw [pow_zero,Nat.sub_zero]
    exact h.2 x
  · intro i hi hn
    rw [send_neg_power 0 B q]
    have e : sendAt 0 B ((c₁ B 0 H ^ (n-i)) (pullB B 0 x)) = 0 :=
      h.1 _ (by have := Finset.mem_range.mp hi; omega) x
    rw [e,map_zero]
  · simp

theorem polar_edge (e : Y ⟶ B.Y) [IsClosedImmersion e] [AlgebraicGeometry.IsNoetherian Y]
    (a : QuasiProjective (e ≫ₘ B.f ≫ₘ p))
    (h : Polar.pairing (first ((L.pull B.f).pull e) a 0) (first (H.pull e) a 0) n = 0)
    (x : CH Y 0) : polarRead B L H n (closedPush e 0 x) = 0 := by
  have := source_noetherian p B
  have t := pair_map (closedPush e 0) _ _ _ _ (first_closed (L.pull B.f) B.qp 0 e a)
    (first_closed H B.qp 0 e a) n x
  rw [h,AddMonoidHom.zero_apply,map_zero] at t
  exact (congrArg (sendAt 0 B) t.symm).trans (map_zero _)

include q in
/-- A row paired invertibly with a generating column can be chosen without losing classes. -/
theorem polar_injective (chart : Fiber.Fibers p B.f (frames H) (n+1))
    {u : Family X (n+1)} {w : Family B.Y (n+1)}
    (hu : ∀ i, L.IsSection (u i)) (gu : Spans u)
    (hw : ∀ i, H.IsSection (w i)) (gw : Spans w) (rep : Represents B.f w)
    (j : Z ⟶ B.Y) [IsOpenImmersion j]
    (covers : ∀ y, IsUnit (Polar.form (Homogeneous.read B.f u) w y) → y ∈ Set.range j) :
    Function.Injective ((openChow j 0).comp (pullB B 0)) := by
  have := source_noetherian p B
  apply open_injective j _ _ (polar_left q B L H chart)
  obtain ⟨D,e,he,h,zero⟩ := Polar.incidence p B.f hu gu hw gw rep
  have hw' (i) : (H.pull e).IsSection (Homogeneous.read e w i) := section_read (hw i) e
  let A := Polar.inside B e H (h.charts p hu gu hw' (gw.base e))
  have : IsIntegral D := A.integral
  have : AlgebraicGeometry.IsNoetherian D := source_noetherian p A
  have : Smooth (e ≫ₘ B.f ≫ₘ p) := by rw [← Category.assoc]; exact A.smooth
  have : QuasiCompact (e ≫ₘ B.f ≫ₘ p) := by rw [← Category.assoc]; exact A.compact
  have a : QuasiProjective (e ≫ₘ B.f ≫ₘ p) := by rw [← Category.assoc]; exact A.qp
  intro y hy
  obtain ⟨t,rfl⟩ := zero y (fun unit => hy (covers _ unit))
  rw [← show closedPush e 0 (prime 0 t) = prime 0 (e t) from closedPush_single _ _ _ _]
  apply polar_edge B L H e a
  apply Polar.orthogonal a (fun i => section_read (section_read (hu i) B.f) e)
    ((gu.base B.f).base e) hw' (gw.base e)
  have hz := h.zero
  rw [Homogeneous.read_comp] at hz
  exact hz

#check polar_injective
#print axioms open_injective
#print axioms pair_map
#print axioms polar_left
#print axioms polar_edge
#print axioms polar_injective
end H4.Stacks433.Eq9
end
