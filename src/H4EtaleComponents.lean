import H4EtalePoints

/-! # 有限平坦基底変換での pullCycle の各係数 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
namespace H4.Etale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped Classical
variable {X W : Scheme.{0}} (p : W ⟶ X) [Flat p] [∀ x, T1Space (p.fiber x)] (x : X)

theorem generic_iff (w : (p ⁻¹' closure {x})) :
    w ∈ genericPoints (p ⁻¹' closure {x}) ↔ p w.val = x := by
  let S := p ⁻¹' closure {x}
  have hs : IsClosed S := isClosed_closure.preimage p.continuous
  have : QuasiSober S := hs.isClosedEmbedding_subtypeVal.quasiSober
  constructor
  · intro h
    obtain ⟨z,a,e⟩ := Flat.generalizingMap p (specializes_iff_mem_closure.mpr w.property)
    let v : S := ⟨z,show p z ∈ closure {x} by rw [e]; exact subset_closure (Set.mem_singleton _)⟩
    have vw : v ⤳ w := IsInducing.subtypeVal.specializes_iff.mp a
    have back : closure {v} ⊆ closure {w} :=
      h.2 isIrreducible_singleton.closure
        (closure_minimal (Set.singleton_subset_iff.mpr vw.mem_closure) isClosed_closure)
    have wv : w ⤳ v := specializes_iff_mem_closure.mpr (back (subset_closure (Set.mem_singleton _)))
    exact (congrArg (fun u : S => p u.val) (Specializes.antisymm wv vw).eq).trans e
  · intro e
    refine ⟨isIrreducible_singleton.closure,?_⟩
    intro T hT le
    obtain ⟨u,hu⟩ := QuasiSober.sober hT.closure isClosed_closure
    have a : u ⤳ w := hu.specializes (subset_closure (le (subset_closure (Set.mem_singleton _))))
    have b : u.val ⤳ w.val := IsInducing.subtypeVal.specializes_iff.mpr a
    have c : x ⤳ p u.val := specializes_iff_mem_closure.mpr u.property
    have c := (specializes_of_eq e).trans c
    have eq := single_specialization p b (Specializes.antisymm (b.map p.continuous) c).eq
    rw [← show u = w from Subtype.ext eq,hu.def]
    exact subset_closure

variable [AlgebraicGeometry.IsNoetherian W]

theorem components_at (t : W) :
    components (p ⁻¹' closure {x}) t = if p t = x then 1 else 0 := by
  let S := p ⁻¹' closure {x}
  let h : (genericPoints S).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  change (∑ w ∈ h.toFinset, Finsupp.single w.val (1:ℤ)) t = _
  rw [Finsupp.finsetSum_apply]
  split
  · rename_i e
    let w : S := ⟨t,show p t ∈ closure {x} by rw [e]; exact subset_closure (Set.mem_singleton _)⟩
    rw [Finset.sum_eq_single_of_mem w (h.mem_toFinset.mpr ((generic_iff p x w).mpr e))]
    · exact Finsupp.single_eq_same
    · exact fun u _ ne => Finsupp.single_eq_of_ne (fun he => ne (Subtype.ext he.symm))
  · rename_i e
    refine Finset.sum_eq_zero fun u hu => Finsupp.single_eq_of_ne ?_
    intro he
    apply e
    rw [he]
    exact (generic_iff p x u).mp (h.mem_toFinset.mp hu)

theorem pull_at (z : H4.Generic.Cycles.Cycle X) (t : W) : pullCycle p z t = z (p t) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add u v hu hv => rw [map_add,Finsupp.add_apply,hu,hv,Finsupp.add_apply]
  | single y n =>
    rw [pull_single,Finsupp.smul_apply,components_at,Finsupp.single_apply]
    by_cases h : p t = y <;> simp [h,eq_comm (a:=y)]

#print axioms pull_at
end H4.Etale
end
