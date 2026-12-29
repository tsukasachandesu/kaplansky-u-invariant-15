import H4SurfaceIntersection
import H4LowDegrees

/-!
# 局所交点数の添字と H4 の素因子の対応

整スキームの余次元 2 の点 y とその局所環の非零元 b を固定。
(b) の極小素イデアルを、y を含む余次元 1 の零点と一対一に対応させる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Work.T04.Surface
open OAI.AlgebraicGeometry.Divisors.LineBundles.SurfacePrimeFactors.BundleCycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {X : Scheme.{0}} {x y : X}

theorem at_point (h : x ⤳ y) :
    X.fromSpecStalk y (⟨vanishing h,inferInstance⟩ : PrimeSpectrum (LocalRing y)) = x := by
  change X.fromSpecStalk y (Spec.map (X.presheaf.stalkSpecializes h)
    (IsLocalRing.closedPoint (LocalRing x))) = _
  erw [← Scheme.Hom.comp_apply,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.fromSpecStalk_closedPoint]

theorem of_prime (P : Ideal (LocalRing y)) [P.IsPrime] :
    ∃ x : X, ∃ h : x ⤳ y, vanishing h = P := by
  let p : PrimeSpectrum (LocalRing y) := ⟨P,inferInstance⟩
  let x := X.fromSpecStalk y p
  have h : x ⤳ y := ((IsLocalRing.specializes_closedPoint p).map
    (X.fromSpecStalk y).continuous).trans (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
  exact ⟨x,h,congrArg PrimeSpectrum.asIdeal ((X.fromSpecStalk y).isEmbedding.injective
    (show X.fromSpecStalk y (⟨vanishing h,inferInstance⟩ : PrimeSpectrum (LocalRing y)) =
      X.fromSpecStalk y p from at_point h))⟩

theorem unique_point {z : X} (h : x ⤳ y) (k : z ⤳ y) (e : vanishing h = vanishing k) :
    x = z := by
  have he : (⟨vanishing h,inferInstance⟩ : PrimeSpectrum (LocalRing y)) =
      ⟨vanishing k,inferInstance⟩ := PrimeSpectrum.ext e
  exact (at_point h).symm.trans ((congrArg (X.fromSpecStalk y) he).trans (at_point k))

theorem point_max (h : x ⤳ y) : vanishing h = maximalIdeal (LocalRing y) ↔ x = y := by
  constructor
  · intro e
    exact unique_point h (specializes_refl y) (by simp [vanishing,germ] at e ⊢; exact e)
  · rintro rfl
    simp [vanishing,germ]

variable [IsIntegral X] [IsLocallyNoetherian X]

omit [IsIntegral X] [IsLocallyNoetherian X] in
theorem surface_dim (hy : Order.coheight y = 2) : ringKrullDim (LocalRing y) = 2 := by
  rw [ringKrullDim_stalk_eq_coheight,hy]
  rfl

omit [IsLocallyNoetherian X] in
theorem generic_zero (y : X) : vanishing (genericPoint_specializes y) = ⊥ := by
  have inj : Function.Injective (germ (genericPoint_specializes y)) :=
    IsFractionRing.injective (LocalRing y) X.functionField
  ext b
  change germ (genericPoint_specializes y) b ∈ IsLocalRing.maximalIdeal X.functionField ↔ b = 0
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot,map_eq_zero_iff _ inj]

theorem minimal_iff {b : LocalRing y} (hb : b ≠ 0) (hy : Order.coheight y = 2) (h : x ⤳ y) :
    vanishing h ∈ (Ideal.span {b}).minimalPrimes ↔
      b ∈ vanishing h ∧ y ⋖ x ∧ x ⋖ genericPoint X := by
  have dim := surface_dim hy
  let : Ring.KrullDimLE 2 (LocalRing y) := Ring.krullDimLE_iff.mpr dim.le
  constructor
  · intro hp
    have mem : b ∈ vanishing h := hp.le (Ideal.subset_span (Set.mem_singleton b))
    have nmax : x ≠ y := by
      intro e
      have le : ((vanishing h).height : WithBot ℕ∞) ≤ 1 :=
        WithBot.coe_le_coe.mpr (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
          (Ideal.span {b}) _ hp)
      rw [(point_max h).mpr e,maximalIdeal_height_eq_ringKrullDim,dim] at le
      exact (by norm_num : ¬ (2 : WithBot ℕ∞) ≤ 1) le
    have ng : x ≠ genericPoint X := by
      rintro rfl
      rw [generic_zero] at mem
      exact hb mem
    have lo : y < x := ⟨h,fun e => nmax (Specializes.antisymm h e).eq⟩
    have hi : x < genericPoint X := Low.strict_generic ng
    refine ⟨mem,⟨lo,?_⟩,⟨hi,?_⟩⟩
    · intro z a c
      have le := (Order.coheight_add_one_le hi)
      have le' := Order.coheight_add_one_le c
      have le'' := Order.coheight_add_one_le a
      have bad := (add_le_add_left ((add_le_add_left le 1).trans le') 1).trans le''
      rw [hy,Curve.generic_height] at bad
      exact (by decide : ¬ (0 : ℕ∞) + 1 + 1 + 1 ≤ 2) bad
    · intro z a c
      have le := Order.coheight_add_one_le lo
      have le' := Order.coheight_add_one_le a
      have le'' := Order.coheight_add_one_le c
      have bad := (add_le_add_left ((add_le_add_left le'' 1).trans le') 1).trans le
      rw [hy,Curve.generic_height] at bad
      exact (by decide : ¬ (0 : ℕ∞) + 1 + 1 + 1 ≤ 2) bad
  · rintro ⟨mem,lo,_⟩
    exact (surfacePrime_minimal_or_maximal b hb (vanishing h) mem).resolve_right
      (fun e => lo.1.ne ((point_max h).mp e).symm)

#print axioms minimal_iff
end H4.Work.T04.Surface
end
