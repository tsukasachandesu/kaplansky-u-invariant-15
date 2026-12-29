import H4Cycles

/-!
# Geometric base change of the residue-degree pushforward

For restriction along a flat preimmersion, a component either disappears
or has a unique lift, with residue field unchanged. We work on cycles
first, then descend along rational equivalence, as in Stacks 02RG and
TauCeti/AlgebraicGeometry/Chow/BaseChange.lean. This also applies to the
generic point, without a finite-type assumption on its inclusion.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace H4.Generic.Cycles.Change
open Product
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section Square
variable {A B U V : Scheme.{0}}
  (i : U ⟶ A) (j : V ⟶ B) [IsPreimmersion i] [IsPreimmersion j]

/-- Restrict coefficients to the image. Used for generic and open restrictions.
For a general closed immersion this is not a Gysin pullback. -/
def sliceCycles : Cycle A →+ Cycle U :=
  Finsupp.comapDomain.addMonoidHom i.isEmbedding.injective

theorem inside (x : U) (n : ℤ) :
    sliceCycles i (Finsupp.single (i x) n) = Finsupp.single x n := by
  ext y
  change Finsupp.single (i x) n (i y) = _
  by_cases h : y = x
  · subst y; simp
  · rw [Finsupp.single_eq_of_ne (show i y ≠ i x from fun e => h (i.isEmbedding.injective e)), Finsupp.single_eq_of_ne h]

theorem outside (x : A) (h : x ∉ Set.range i) (n : ℤ) :
    sliceCycles i (Finsupp.single x n) = 0 := by
  ext y
  exact Finsupp.single_eq_of_ne (show i y ≠ x from fun e => h ⟨y,e⟩)

variable {i j} {f : A ⟶ B} {g : U ⟶ V}

theorem degree_eq (sq : i ≫ f = g ≫ j) (z : U) :
    residueDegree f (i z) = residueDegree g z := by
  have h := congrArg (fun a : U ⟶ B => residueDegree a z) sq
  simpa only [residueDegree_comp, residueDegree_one i, residueDegree_one j,
    one_mul, mul_one] using h

theorem push_restrict (sq : i ≫ f = g ≫ j)
    (cover : ∀ a, f a ∈ Set.range j → a ∈ Set.range i) (z : Cycle A) :
    sliceCycles j (pushCycle f z) = pushCycle g (sliceCycles i z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single a n =>
    by_cases h : a ∈ Set.range i
    · obtain ⟨x,rfl⟩ := h
      have hx : f (i x) = j (g x) := by rw [← Scheme.Hom.comp_apply, sq]; rfl
      rw [pushCycle_single, inside i, pushCycle_single, degree_eq sq, hx, inside j]
    · rw [pushCycle_single, outside i _ h, map_zero, outside j _ (mt (cover a) h)]

theorem cartesian (sq : IsPullback i g f j) (z : Cycle A) :
    sliceCycles j (pushCycle f z) = pushCycle g (sliceCycles i z) := by
  apply push_restrict sq.w
  rintro a ⟨v,hv⟩
  obtain ⟨u,hu,_⟩ := Scheme.exists_preimage_of_isPullback sq a v hv.symm
  exact ⟨u,hu⟩

end Square
end H4.Generic.Cycles.Change
end
