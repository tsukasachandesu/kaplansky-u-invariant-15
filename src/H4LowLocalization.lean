import H4FlagDescent
import H4Resolution

/-!
# Localization in the two projections of V × Y

Adapted for H4's finite cycles and generic fibers from AxiomMath/Stacks
(d759079e, Apache-2.0), StacksFrontier/AlgebraicGeometry/Chow/
RationalEquivalence/LocalizationSequence.lean, in particular
`exists_rationallyEquivalent_properPushforward_of_cycleGroupRestrict`.
Here the lift of a rational equivalence uses `relations_image`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace H4.Generic.Cycles.Low
open Product
variable {S V Y T : Scheme.{0}} [IsIntegral V] (v : V ⟶ S) (s : Y ⟶ S)
open scoped Classical

/-- Lift an equality on the generic fiber. The error is a cycle over a
proper closed subset. No condition on the grading of the error is needed. -/
theorem lift_relation [AlgebraicGeometry.IsNoetherian (total v s)]
    (m : ℤ) (a b : Cycle (total v s))
    (h : cl m (restrict v s a) = cl m (restrict v s b)) :
    ∃ z : Cycle (total v s), cl m a = cl m b + cl m z ∧
      ∀ t, z t ≠ 0 → pullback.fst v s t ≠ genericPoint V := by
  have hz : restrict v s (a-b) ∈ relations (fiber v s) m := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [map_sub, QuotientAddGroup.mk_sub]
    exact sub_eq_zero.mpr h
  rw [← relations_image v s (finiteDivisors_of_noetherian _) m] at hz
  obtain ⟨e,he,heq⟩ := AddSubgroup.mem_map.mp hz
  have zero : cl m e = 0 := (QuotientAddGroup.eq_zero_iff _).mpr he
  have hv := (ker_restrict_iff v s (a-b-e)).mp (by rw [map_sub,heq,sub_self])
  refine ⟨a-b-e, ?_, fun t ht h' => ht (hv t h')⟩
  rw [map_sub,zero,sub_zero,map_sub,add_sub_cancel]

theorem of_primes {m : ℤ} (P : AddSubgroup (CH T m)) (z : Cycle T)
    (hp : ∀ t, z t ≠ 0 → prime m t ∈ P) : cl m z ∈ P := by
  have e : z = ∑ t ∈ z.support, Finsupp.single t (z t) := (Finsupp.sum_single z).symm
  rw [e]
  rw [map_sum]
  exact P.sum_mem fun t ht => by
    rw [cl_single]
    exact P.zsmul_mem (hp t (Finsupp.mem_support_iff.mp ht)) _

/-- A representative for H or H² over F(V), supported over a proper
subset of Y, as for the base change of a hyperplane section of Y. -/
def GeneratedAt [IsIntegral Y] (k : ℕ) (m : ℤ) : Prop :=
  ∃ h : Cycle (fiber v s), Homogeneous k h ∧
    (∀ x, h x ≠ 0 → pullback.snd (eta V ≫ v) s x ≠ genericPoint Y) ∧
    ∀ a : Cycle (fiber v s), Homogeneous k a → ∃ n : ℤ, cl m a = n • cl m h

abbrev Generated [IsIntegral Y] (k : ℕ) := GeneratedAt v s k 0

variable [IsIntegral Y]

theorem Generated.at_coeff {k : ℕ} (gen : Generated v s k) (m : ℤ) : GeneratedAt v s k m := by
  obtain ⟨h,d,hs,hg⟩ := gen
  refine ⟨h,d,hs,fun a ha => ?_⟩
  obtain ⟨n,hn⟩ := hg a ha
  have e := congrArg (reduce m) hn
  rw [map_zsmul] at e
  exact ⟨n,e⟩

set_option backward.isDefEq.respectTransparency false in
theorem eliminateAt [AlgebraicGeometry.IsNoetherian (total v s)] {k : ℕ}
    {m : ℤ} (gen : GeneratedAt v s k m) (P : AddSubgroup (CH (total v s) m))
    (left : ∀ t, pullback.fst v s t ≠ genericPoint V → prime m t ∈ P)
    (right : ∀ t, pullback.snd v s t ≠ genericPoint Y → prime m t ∈ P)
    {a : Cycle (total v s)} (ha : Homogeneous k a) : cl m a ∈ P := by
  obtain ⟨h,_,hs,hg⟩ := gen
  obtain ⟨n,hn⟩ := hg _ (homogeneous_restrict v s ha)
  have hr : cl m (restrict v s a) = cl m (restrict v s (n • spread v s h)) := by
    rw [map_zsmul,restrict_spread,map_zsmul]
    exact hn
  obtain ⟨z,hz,hv⟩ := lift_relation v s m _ _ hr
  rw [hz,map_zsmul]
  refine P.add_mem (P.zsmul_mem (of_primes P _ ?_) n)
    (of_primes P _ (fun t ht => left t (hv t ht)))
  intro t ht
  apply right
  by_cases he : t ∈ Set.range (incl v s)
  · obtain ⟨x,rfl⟩ := he
    have eq : (incl v s ≫ pullback.snd v s) = pullback.snd (eta V ≫ v) s := by
      simp [incl, slice, pullback.map]
    rw [← Scheme.Hom.comp_apply, eq]
    exact hs x (by simpa only [← restrict_apply, restrict_spread] using ht)
  · exact (ht (spread_outside v s h t he)).elim

theorem eliminate [AlgebraicGeometry.IsNoetherian (total v s)] {k : ℕ}
    (gen : Generated v s k) {m : ℤ} (P : AddSubgroup (CH (total v s) m))
    (left : ∀ t, pullback.fst v s t ≠ genericPoint V → prime m t ∈ P)
    (right : ∀ t, pullback.snd v s t ≠ genericPoint Y → prime m t ∈ P)
    {a : Cycle (total v s)} (ha : Homogeneous k a) : cl m a ∈ P :=
  eliminateAt v s (Generated.at_coeff v s gen m) P left right ha

theorem single_hom {x : T} {k : ℕ} (hx : Order.coheight x = k) :
    Homogeneous k (Finsupp.single x 1) := by
  intro t ht
  by_cases e : x = t
  · exact e ▸ hx
  · exact (ht (Finsupp.single_eq_of_ne (Ne.symm e))).elim

/-- The other projection, restricted at the generic point of Y. -/
def other (m : ℤ) : CH (total v s) m →+ CH (fiber s v) m :=
  (resCH s v m).comp (closedPush (pullbackSymmetry v s).hom m)

omit [IsIntegral V] in
theorem other_vertical (m : ℤ) (x : total v s)
    (hx : pullback.snd v s x ≠ genericPoint Y) : other v s m (prime m x) = 0 := by
  change resCH s v m (closedPush _ m (QuotientAddGroup.mk (Finsupp.single x 1))) = _
  rw [closedPush_single,resCH_mk]
  suffices restrict s v (Finsupp.single ((pullbackSymmetry v s).hom x) 1) = 0 by
    rw [this]; rfl
  apply (ker_restrict_iff s v _).mpr
  intro y hy
  apply Finsupp.single_eq_of_ne
  rintro rfl
  rw [← Scheme.Hom.comp_apply,pullbackSymmetry_hom_comp_fst] at hy
  exact hx hy

end H4.Generic.Cycles.Low
end
