import H4Work10CoordinatesPull
import H4EtalePoints

/-! # 平坦な射で閉集合の余次元別の成分和を引き戻す

ファイバーの一般点だけに局所次元公式を適用する。重複度 1 の pullCycle
についての主張であり、Chow 群への降下は別に D2 で与える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
open H4.Work.T04.Surface H4.Work.T10 H4.Work.T17 H4.Etale
namespace H4.CommonField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem local_height {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) [IsLocalHom f] (hf : f.Flat)
    (h : maximalIdeal S ∈ ((maximalIdeal R).map f).minimalPrimes) :
    (maximalIdeal S).height = (maximalIdeal R).height := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  have : (maximalIdeal S).LiesOver (maximalIdeal R) := by
    rw [Ideal.liesOver_iff,Ideal.under_def]
    ext x
    change ¬IsUnit x ↔ ¬IsUnit (f x)
    rw [isUnit_map_iff]
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R)]
  rw [Ideal.minimalPrimes_eq_comap] at h
  obtain ⟨P,hP,e⟩ := h
  have := hP.isPrime
  change _ + ((maximalIdeal S).map (Ideal.Quotient.mk ((maximalIdeal R).map f))).height = _
  rw [← e,Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.height_eq_zero_iff.mpr hP,add_zero]

variable {X W : Scheme.{0}} (p : W ⟶ X) [Flat p]

theorem coheight_generic [IsLocallyNoetherian X] [IsLocallyNoetherian W] (t : W)
    (ht : fiberGeneric p t) : Order.coheight t = Order.coheight (p t) := by
  apply WithBot.coe_injective
  rw [← ringKrullDim_stalk_eq_coheight,← ringKrullDim_stalk_eq_coheight,
    ← maximalIdeal_height_eq_ringKrullDim,← maximalIdeal_height_eq_ringKrullDim]
  apply congrArg WithBot.some
  apply local_height (closedStalk p t) (Flat.stalkMap p t)
  let h := specializes_refl (p t)
  rw [← (point_max h).mpr rfl]
  refine ⟨⟨inferInstance,?_⟩,?_⟩
  · rw [← (point_max (specializes_refl t)).mpr rfl]
    exact (over_le p h _).mpr h
  · rintro J ⟨hj,le⟩ _
    obtain ⟨u,a,rfl⟩ := of_prime J
    have eq := (Specializes.antisymm (a.map p.continuous) ((over_le p h a).mp le)).eq
    exact ((point_max a).mpr (ht u a eq)).ge

theorem maximal_iff (Z : Set X) (w : W) :
    maximalIn (p ⁻¹' Z) w ↔ fiberGeneric p w ∧ maximalIn Z (p w) := by
  constructor
  · rintro ⟨hw,h⟩
    refine ⟨fun v b e => h v (show p v ∈ Z by rw [e]; exact hw) b,hw,fun x hx a => ?_⟩
    obtain ⟨v,b,rfl⟩ := Flat.generalizingMap p a
    exact congrArg p (h v hx b)
  · rintro ⟨hg,hw,h⟩
    exact ⟨hw,fun v hv a => hg v a (h _ hv (a.map p.continuous))⟩

theorem pull_part [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian W]
    {Z : Set X} (h : IsClosed Z) (n : ℕ) :
    pullCycle p (part n (components Z)) = part n (components (p ⁻¹' Z)) := by
  ext w
  rw [pull_value,part_apply,part_apply,components_value h,
    components_value (h.preimage p.continuous),maximal_iff]
  by_cases hw : fiberGeneric p w
  · simp only [hw,if_true,true_and,coheight_generic p w hw]
  · simp [hw]

#print axioms coheight_generic
#print axioms pull_part
end H4.CommonField
end
