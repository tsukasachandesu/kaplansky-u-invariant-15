import H4LowSurjection

/-! # 一つの類についての積上の降下
Y 上の一般ファイバーへ戻すときは、V 上の一般ファイバーでその類に限り
Y の一般点を避ける代表があればよい。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag Product
variable {S V Y T D : Scheme.{0}} [IsIntegral V] [IsIntegral Y]
    (v : V ⟶ S) (s : Y ⟶ S)
open scoped Classical

variable [AlgebraicGeometry.IsNoetherian (total v s)]
  [∀ x, IrreducibleSpace ((pullback.fst v s).fiber x)]
  [Flat (pullback.fst v s)] [LocallyOfFinitePresentation (pullback.fst v s)]
  (a : FiberConditions (pullback.fst v s)) (g : Graded (total v s))

open private H4.Generic.Cycles.Low.full from H4LowSurjection

/-- The first localization is only needed for the class being descended.
A representative over F(V) away from the generic point of Y suffices. -/
theorem other_descends {m : ℤ}
    (linear : ∀ {D : Scheme.{0}} [IsIntegral D] (i : D ⟶ V) [IsClosedImmersion i],
      Order.coheight (i (genericPoint D)) = 1 → Generated (i ≫ v) s 1)
    {b : CH (total v s) m} (hb : b ∈ degree (total v s) m 2)
    {c : Cycle (fiber v s)} (hc : resCH v s m b = cl m c)
    (hs : ∀ x, c x ≠ 0 → pullback.snd (eta V ≫ v) s x ≠ genericPoint Y) :
    ∃ x : degree V m 2, (resTwo v s a g m x).val = other v s m b := by
  let P := ((degree V m 2).map (changeBase v s a m)).comap
    ((other v s m).comp (projectCH (uniform_of_dimension_formula g) m 2))
  have mem (t : total v s) : prime m t ∈ P ↔ (if Order.coheight t = 2 then
      other v s m (prime m t) else 0) ∈ (degree V m 2).map (changeBase v s a m) := by
    rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,project_prime g,apply_ite (other v s m),map_zero]
  have r (t : total v s) (ht : pullback.snd v s t ≠ genericPoint Y) : prime m t ∈ P := by
    rw [mem,other_vertical v s m t ht,ite_self]
    exact AddSubgroup.zero_mem _
  have l : ∀ t, pullback.fst v s t ≠ genericPoint V → prime m t ∈ P := by
    -- In vertical the coefficient of SectionsAt is independent of m.
    -- The linear component is integral. The unused square component is zero over ℤ/1.
    have sec : SectionsAt v s 1 := by
      refine ⟨⟨0,fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,?_⟩,linear⟩
      intro w _
      refine ⟨0,?_⟩
      rw [map_zero,smul_zero]
      exact (reduce_exact 1 (cl 0 w)).mpr ⟨cl 0 w,(one_smul ℤ _).symm⟩
    refine vertical v s a g sec P ?_ ?_ r
    · intro t ht
      rw [mem,if_neg ht]
      exact AddSubgroup.zero_mem _
    · intro t ht e
      rw [mem]
      split
      · exact H4.Generic.Cycles.Low.full v s a ht e
      · exact AddSubgroup.zero_mem _
  have hP : b ∈ P := by
    obtain ⟨w,_,rfl⟩ := hb
    have hr : cl m (restrict v s w) = cl m (restrict v s (spread v s c)) := by
      rw [restrict_spread]
      exact hc
    obtain ⟨z,hz,hv⟩ := lift_relation v s m _ _ hr
    change cl m w ∈ P
    rw [hz]
    refine P.add_mem (of_primes P _ ?_) (of_primes P _ (fun t ht => l t (hv t ht)))
    intro t ht
    apply r
    by_cases he : t ∈ Set.range (incl v s)
    · obtain ⟨x,rfl⟩ := he
      have eq : (incl v s ≫ pullback.snd v s) = pullback.snd (eta V ≫ v) s := by
        simp only [incl, slice, pullback.map, pullback.lift_snd, Category.comp_id]
      rw [← Scheme.Hom.comp_apply,eq]
      exact hs x (by simpa only [← restrict_apply,restrict_spread] using ht)
    · exact (ht (spread_outside v s c t he)).elim
  rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,projectCH_fix _ hb] at hP
  obtain ⟨x,hx,hxy⟩ := AddSubgroup.mem_map.mp hP
  exact ⟨⟨x,hx⟩,hxy⟩

#print axioms other_descends
end H4.Generic.Cycles.Low
end
