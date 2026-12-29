import H4DeformFresh

/-! # The old terms miss the generic point of the original integral divisor -/
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.LogModel
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) {I : V.Y.IdealSheafData} [IsIntegral I.subscheme]
    (hn : NonzeroOnComponents I)

/-- If the controlled ideal still vanishes above the generic point, no earlier
    centre has met it. Otherwise the exceptional ideal would have order ≥ 2. -/
theorem generic_fresh (t : MarkedSeq (V.f ≫ₘ p) I []) (n : ℕ) (hn' : n ≤ t.length)
    (x : t.obj n) (hx : x ∈ (t.ideal n).support)
    (he : t.structMap n x = I.subschemeι (genericPoint I.subscheme)) : Fresh t n x := by
  have := isNoetherian_of_locallyOfFiniteType (V.f ≫ₘ p)
  induction n with
  | zero => simp [Fresh,t.boundary_zero]
  | succ n ih =>
    rw [fresh_succ t n hn' x]
    rw [BlowupSeq.structMap_succ,Scheme.Hom.comp_apply] at he
    have hm : t.blowupMap n x ∈ (t.ideal n).support := by
      apply Scheme.IdealSheafData.mem_support_comap.mp
      rw [← t.ideal_succ n hn', Scheme.IdealSheafData.support_mul]
      exact Or.inr hx
    have hf := ih (Nat.le_of_succ_le hn') _ hm he
    refine ⟨hf,fun hc => ?_⟩
    obtain ⟨U,hu,ho,eq⟩ := center_near V t ⟨n,hn'⟩ _ hf he hc
    have hle : (t.center n).comap U.ι ≤ (t.ideal n).comap U.ι := by
      obtain ⟨D,hd,_⟩ := total_factor V t n (Nat.le_of_succ_le hn')
      rw [eq, Scheme.IdealSheafData.comap_comp, hd]
      exact Scheme.IdealSheafData.comap_mono _ (Scheme.IdealSheafData.mul_le_left _ _)
    have hp : stalkIdeal (t.center n) (t.blowupMap n x) ≤ stalkIdeal (t.ideal n) (t.blowupMap n x) := by
      let y : U := ⟨_,hu⟩
      have h := stalkIdeal_mono hle y
      rw [stalkIdeal_comap,stalkIdeal_comap] at h
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective _
        (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap y))] at h
      exact h
    have hl : stalkIdeal (t.exceptional n) x ≤
        stalkIdeal (t.exceptional n) x * stalkIdeal (t.ideal (n+1)) x := by
      have heq : t.exceptional n * t.ideal (n+1) = (t.ideal n).comap (t.blowupMap n) :=
        t.ideal_succ n hn'
      rw [← stalkIdeal_mul, heq, t.exceptional_eq, stalkIdeal_comap, stalkIdeal_comap]
      exact Ideal.map_mono hp
    have hy : x ∈ (t.exceptional n).support := Scheme.IdealSheafData.mem_support_comap.mpr hc
    have h1 := exceptional_order V t ⟨n,hn'⟩ x hy
    obtain ⟨hm₁,hm₂⟩ := (orderAt_eq_one_iff _ _).mp h1
    apply hm₂
    rw [pow_two]
    exact hl.trans (Ideal.mul_mono hm₁
      (IsLocalRing.le_maximalIdeal ((mem_support_iff_stalkIdeal_ne_top _ _).mp hx)))

variable (t : MarkedSeq (V.f ≫ₘ p) I []) (K : PrimeLists V t hn)

theorem old_vertical (i : Fin t.length) (e : StepPrime V t hn i) (he : e ∈ oldPrimes V t hn K i) :
    ∀ y : e.c.D.Y, ((e.c.i ≫ₘ t.blowupMap i.val) ≫ₘ t.structMap i.val) y ≠
      I.subschemeι (genericPoint I.subscheme) := by
  classical
  obtain ⟨hm,hf⟩ := List.mem_filter.mp he
  have hs := of_decide_eq_true (List.mem_filter.mp hm).2
  obtain ⟨b,_,_,hb⟩ := hs
  change b ≫ₘ (t.center i.val).subschemeι = e.c.i ≫ₘ t.blowupMap i.val at hb
  intro y hy
  apply of_decide_eq_true hf
  have hc : (e.c.i ≫ₘ t.blowupMap i.val) y ∈ ((t.center i.val).support : Set _) := by
    rw [← hb,Scheme.Hom.comp_apply,← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self _
  have h := generic_fresh V t i.val i.isLt.le ((e.c.i ≫ₘ t.blowupMap i.val) y)
    (Scheme.IdealSheafData.support_antitone (t.ideal_vanishes i.val i.isLt) hc) hy
  intro D hD hmem
  exact h D hD (((genericPoint_specializes y).map (e.c.i ≫ₘ t.blowupMap i.val).continuous).mem_closed
    D.support.isClosed hmem)

#print axioms generic_fresh
#print axioms old_vertical
end H4.LM.Corrected.Pencil.Deformation
