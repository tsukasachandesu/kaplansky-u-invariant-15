import H4Eq10Affine
import H4EulerLocalIndependent

/-! # 特殊化した微分を茎で独立なパラメータ列にする -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing H4.LM H4.LM.Bertini
open H4.Generic.Cycles H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.LocalCut
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 630000
variable {ι R S : Type} [CommRing R] [CommRing S]

/-- 各元が他の全てを法として独立な一次パラメータになる。 -/
def Free [IsLocalRing S] (a : ι → S) : Prop :=
  ∀ (i : ι) (I : Ideal S), I ≤ Ideal.span (a '' {i}ᶜ) → Parameter I (a i)

open TrivSqZeroExt

theorem Independent.localize [IsLocalRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {s : ι → R}
    (h : Independent s) (z : ∀ l, residue S (algebraMap R S (s l)) = 0) :
    Free (fun l => algebraMap R S (s l)) := by
  classical
  intro i I hi
  let u := (residue S).comp (algebraMap R S)
  obtain ⟨q,hq,eq⟩ := h u z (Pi.single i 1)
  have unit (m : M) : IsUnit (q m) := by
    rw [isUnit_iff_isUnit_fst,hq,isUnit_iff_ne_zero]
    exact (residue_ne_zero_iff_isUnit _).mpr (IsLocalization.map_units S m)
  let d : S →+* Dual (ResidueField S) := IsLocalization.lift unit
  have e (x : R) : d (algebraMap R S x) = q x := IsLocalization.lift_eq unit x
  have ed : (fstHom (ResidueField S) _ _).toRingHom.comp d = residue S := by
    apply IsLocalization.ringHom_ext M
    ext x
    change (d (algebraMap R S x)).fst = u x
    rw [e,hq]
  have : IsLocalHom d := by
    constructor
    intro a ha
    rw [← residue_ne_zero_iff_isUnit,← ed]
    exact (isUnit_iff_isUnit_fst.mp ha).ne_zero
  apply dual_parameter d
  · apply le_trans hi
    rw [Ideal.span_le]
    rintro _ ⟨l,hl,rfl⟩
    change d (algebraMap R S (s l)) = 0
    rw [e]
    exact TrivSqZeroExt.ext ((hq _).trans (z l)) ((eq l).trans (Pi.single_eq_of_ne hl _))
  rw [e]
  exact TrivSqZeroExt.ext ((hq _).trans (z i)) ((eq i).trans (Pi.single_eq_same _ _))

theorem Free.scale [IsLocalRing S] {a b : ι → S} (u : Sˣ)
    (h : Free b) (e : ∀ l, b l = a l * u.val) : Free a := by
  intro i I hi
  have ht : I ≤ Ideal.span (b '' {i}ᶜ) := by
    refine hi.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨l,hl,rfl⟩
    have m := Ideal.mul_mem_right (↑u⁻¹ : S) (Ideal.span (b '' {i}ᶜ)) (Ideal.subset_span ⟨l,hl,rfl⟩)
    rw [e,mul_assoc,Units.mul_inv,mul_one] at m
    exact m
  obtain ⟨hm,hn⟩ := h i I ht
  rw [e] at hm hn
  exact ⟨(mem_maximalIdeal _).mpr (fun t => (mem_maximalIdeal _).mp hm (t.mul u.isUnit)),
    fun w => hn (Ideal.mul_mem_right _ _ w)⟩

#print axioms Independent.localize
#print axioms Free.scale
end H4.Stacks433.Eq10.Transverse
end
