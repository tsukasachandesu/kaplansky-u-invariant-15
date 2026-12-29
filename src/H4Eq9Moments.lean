import H4Eq9Polar
import H4EulerBase

/-! # 式 (9)　独立な列を取る開とねじった射影モーメント -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Bertini H4.Work.T06 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [Infinite k] {X Z : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
    [AlgebraicGeometry.IsNoetherian X] (q : QuasiProjective p)
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (H : Line B.Y)
    {ι : Type} (M : ι → Line X) {r : ℕ}

def cut (ls : List ι) (d : ℕ) : CH B.Y 0 →+ CH X 0 :=
  letI := source_noetherian p B
  (sendAt 0 B).comp ((c₁ B 0 H ^ d).comp (Euler.word B.qp (Euler.factors B H M) 0 ls))

def mixed (ls : List ι) (d : ℕ) : AddMonoid.End (CH X 0) :=
  (cut B H M ls d).comp (pullB B 0)

omit [QuasiCompact p] in
theorem mixed_nil (d : ℕ) : mixed B H M [] d = momAt 0 B H d := by
  apply AddMonoidHom.ext
  intro x
  rfl

theorem mixed_cons (i : ι) (ls : List ι) (d : ℕ) :
    mixed B H M (i :: ls) d = mixed B H M ls (d+1) + first (M i) q 0 * mixed B H M ls d := by
  have := source_noetherian p B
  let a := c₁ B 0 H
  let b := c₁ B 0 ((M i).pull B.f)
  have h : Commute (a ^ d) b := (first_commute B.qp 0 H _).pow_left d
  apply AddMonoidHom.ext
  intro x
  let z := Euler.word B.qp (Euler.factors B H M) 0 ls (pullB B 0 x)
  unfold mixed cut
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    Euler.word_cons,Euler.factors,first_tensor]
  change sendAt 0 B ((a^d) (a z + b z)) = sendAt 0 B ((a^(d+1)) z) +
    first (M i) q 0 (sendAt 0 B ((a^d) z))
  rw [map_add,map_add,pow_succ,show (a^d) (b z) = b ((a^d) z) from DFunLike.congr_fun h.eq z]
  exact congrArg (_ + ·) (send_power 0 B q (M i) 1 _)

include q in
theorem mixed_low (c : Fiber.Fibers p B.f (frames H) r) (ls : List ι) (d : ℕ)
    (le : ls.length + d ≤ r) :
    mixed B H M ls d = if ls.length + d = r then 1 else 0 := by
  induction ls generalizing d with
  | nil =>
    simp only [List.length_nil,zero_add] at le ⊢
    rw [mixed_nil]
    split
    · subst d; exact AddMonoidHom.ext (normalized_at 0 B H c).2
    · exact AddMonoidHom.ext ((normalized_at 0 B H c).1 d (by omega))
  | cons i ls ih =>
    rw [List.length_cons] at le ⊢
    rw [mixed_cons q,ih _ (by omega),ih d (by omega),if_neg (show ls.length + d ≠ r by omega),
      mul_zero,add_zero (M := AddMonoid.End (CH X 0)),
      show ls.length + (d+1) = ls.length + 1 + d by omega]

include q in
theorem avoid_injective (c : Fiber.Fibers p B.f (frames H) r)
    (ls : List ι) (len : ls.length ≤ r) (s : ι → Values B.Y)
    (hs : ∀ i, (Euler.factors B H M i).IsSection (s i)) (j : Z ⟶ B.Y) [IsOpenImmersion j]
    (boundary : ∀ y, y ∉ Set.range j → ∃ i ∈ ls, IsUnit (s i y)) :
    Function.Injective ((openChow j 0).comp (pullB B 0)) := by
  have := source_noetherian p B
  apply open_injective j _ (cut B H M ls (r-ls.length))
  · intro x
    have e := mixed_low q B H M c ls (r-ls.length) (by omega)
    rw [if_pos (by omega)] at e
    exact DFunLike.congr_fun e x
  intro y hy
  have h := Euler.empty_at B.qp _ s hs 0 ls y (fun t ht => boundary t fun h =>
    hy (ht.mem_open j.isOpenEmbedding.isOpen_range h))
  rw [cut,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,h,map_zero,map_zero]

theorem mixed_commute (L : Line X) (ls : List ι) (d : ℕ) :
    Commute (first L q 0) (mixed B H M ls d) := by
  induction ls generalizing d with
  | nil => rw [mixed_nil]; exact moment_line_at 0 B H q L d
  | cons i ls ih =>
    rw [mixed_cons q]
    exact (ih _).add_right ((first_commute q 0 L (M i)).mul_right (ih d))

omit [QuasiCompact p] in
theorem mixed_zero (ls : List ι) (s : ι → Values B.Y)
    (hs : ∀ i, (Euler.factors B H M i).IsSection (s i))
    (cover : ∀ y, ∃ i ∈ ls, IsUnit (s i y)) (d : ℕ) : mixed B H M ls d = 0 := by
  have := source_noetherian p B
  unfold mixed cut
  rw [Euler.no_common_zero B.qp _ s hs 0 ls cover]
  ext x
  simp

#print axioms mixed_nil
#print axioms mixed_cons
#print axioms mixed_low
#print axioms avoid_injective
#print axioms mixed_commute
#print axioms mixed_zero
end H4.Stacks433.Eq9
end
