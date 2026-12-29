import H4Work17EndpointIncidence
import H4Work17Endpoint

/-! # 入射集合の余次元 8 の成分を分裂体に移す
平坦かつ局所準有限な射について閉集合の全既約成分を扱う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange H4.Orthogonal.BigCell
namespace H4.Work.T17
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X W : Scheme.{0}}

theorem generic_closed {Z : Set X} (h : IsClosed Z) (t : Z) :
    t ∈ genericPoints Z ↔ ∀ x ∈ Z, x ⤳ t.val → x = t.val := by
  have : QuasiSober Z := h.isClosedEmbedding_subtypeVal.quasiSober
  constructor
  · intro ht x hx a
    let u : Z := ⟨x,hx⟩
    have b : u ⤳ t := IsInducing.subtypeVal.specializes_iff.mp a
    have back : closure {u} ⊆ closure {t} :=
      ht.2 isIrreducible_singleton.closure
        (closure_minimal (Set.singleton_subset_iff.mpr b.mem_closure) isClosed_closure)
    have c : t ⤳ u := specializes_iff_mem_closure.mpr (back (subset_closure (Set.mem_singleton _)))
    exact congrArg Subtype.val (Specializes.antisymm b c).eq
  · intro a
    refine ⟨isIrreducible_singleton.closure,?_⟩
    intro T hT le
    obtain ⟨u,hu⟩ := QuasiSober.sober hT.closure isClosed_closure
    have b : u ⤳ t := hu.specializes (subset_closure (le (subset_closure (Set.mem_singleton _))))
    have e : u = t := Subtype.ext (a _ u.property (IsInducing.subtypeVal.specializes_iff.mpr b))
    rw [← e,hu.def]
    exact subset_closure

def maximalIn (Z : Set X) (x : X) := x ∈ Z ∧ ∀ y ∈ Z, y ⤳ x → y = x

theorem components_value [AlgebraicGeometry.IsNoetherian X] {Z : Set X} (h : IsClosed Z)
    (x : X) : components Z x = if maximalIn Z x then 1 else 0 := by
  let b : (genericPoints Z).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  change (∑ w ∈ b.toFinset, Finsupp.single w.val (1:ℤ)) x = _
  rw [Finsupp.finsetSum_apply]
  split
  · rename_i e
    let w : Z := ⟨x,e.1⟩
    rw [Finset.sum_eq_single_of_mem w (b.mem_toFinset.mpr ((generic_closed h w).mpr e.2))]
    · exact Finsupp.single_eq_same
    · exact fun u _ ne => Finsupp.single_eq_of_ne (fun he => ne (Subtype.ext he.symm))
  · rename_i e
    refine Finset.sum_eq_zero fun u hu => Finsupp.single_eq_of_ne ?_
    intro he
    apply e
    rw [he]
    exact ⟨u.property,(generic_closed h u).mp (b.mem_toFinset.mp hu)⟩

variable (p : W ⟶ X) [Flat p] [LocallyQuasiFinite p]

theorem maximal_preimage (Z : Set X) (t : W) :
    maximalIn (p ⁻¹' Z) t ↔ maximalIn Z (p t) := by
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht,fun x hx a => ?_⟩
    obtain ⟨w,b,rfl⟩ := Flat.generalizingMap p a
    exact congrArg p (h w hx b)
  · rintro ⟨ht,h⟩
    refine ⟨ht,fun w hw a => ?_⟩
    exact H4.Etale.single_specialization p a (h _ hw (a.map p.continuous))

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian W]

theorem pull_components_part {Z : Set X} (h : IsClosed Z) (n : ℕ) :
    pullCycle p (part n (components Z)) = part n (components (p ⁻¹' Z)) := by
  ext w
  rw [H4.Etale.pull_at,part_apply,part_apply,coheight_flat_quasiFinite p,
    components_value h,components_value (h.preimage p.continuous),maximal_preimage]

#print axioms pull_components_part
end H4.Work.T17
end
