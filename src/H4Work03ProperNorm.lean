import H4StacksCoefficient
import H4Work03ProperOrd
import H4CurveGraph

/-! # 02RT の係数公式から H4 の整数サイクルのノルム公式へ

固有射を像で分解する。余次元 1 の近傍で有限となることは
H4 の高さの公式から導く。係数と関数体のノルムを別々に比較する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
open Stacks.Chow
namespace H4.Work.T03
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type} [Field k] {X Y S : Scheme.{0}}

theorem push_apply (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (z : Z X) (y : Y) :
    directImage f z y = ∑ᶠ x ∈ f.base ⁻¹' {y}, z x * (f.residueDegree x : ℤ) := by
  classical
  have e : z = ∑ x ∈ z.support, Finsupp.single x (z x) := (Finsupp.sum_single z).symm
  conv => lhs; rw [e,map_sum,Finsupp.finsetSum_apply]
  rw [finsum_mem_def,finsum_eq_sum_of_support_subset _ (s := z.support) ?_]
  · apply Finset.sum_congr rfl
    intro x _
    rw [directImage_single,Finsupp.single_apply,Set.indicator]
    by_cases h : f.residueDegree x = 0
    · simp [h]
    · simp [(ResidueHeight.height_image p f x h).symm,eq_comm]
  · intro x hx
    by_contra hn
    have hz : z x = 0 := Finsupp.notMem_support_iff.mp hn
    exact hx (by simp [Set.indicator,hz])

theorem height_fin [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (y : Y) : Order.height y ≠ ⊤ := by
  have h := Order.height_le_krullDim y
  rw [(krullDim_trdeg p).1] at h
  exact ne_of_lt ((WithBot.coe_le_coe.mp h).trans_lt (by simp))

variable [IsIntegral X]

theorem image_integral (f : X ⟶ Y) [QuasiCompact f] : IsIntegral f.image := by
  have red : AlgebraicGeometry.IsReduced f.ker.subscheme := by
    apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ f.ker.subschemeCover.openCover).mpr
    intro U
    change Y.affineOpens at U
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(Y,U) ⧸ f.ker.ideal U)))
    apply (affine_isReduced_iff _).mpr
    rw [Scheme.Hom.ker_apply]
    exact isReduced_of_injective _ (RingHom.kerLift_injective (f.app U).hom)
  have h : IsGenericPoint (f.toImage (genericPoint X)) Set.univ := by
    simpa [f.toImage.denseRange.closure_range] using
      (genericPoint_spec X).image f.toImage.continuous
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨(irreducibleSpace_def _).mpr h.isIrreducible,red⟩

section Dominant
variable [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [IsProper f] [IsDominant f]

theorem generic_eq : f (genericPoint X) = genericPoint Y :=
  ((tfae_isDominant_of_isIntegral f).out 0 1).mp (inferInstance : IsDominant f)

include p in
theorem fiber_one (dim : Order.height (genericPoint X) = Order.height (genericPoint Y))
    (y : Y) (hy : Order.coheight y = 1) (x : X) (hx : f x = y) :
    Order.coheight x = 1 := by
  have hxg : x ≠ genericPoint X := by
    rintro rfl
    rw [← hx,generic_eq,Curve.generic_height] at hy
    exact zero_ne_one hy
  have ge := Low.height_add (f ≫ p) x
  rw [dim,← Low.height_add p y,hy] at ge
  have le := height_proper_le f x
  rw [hx] at le
  apply le_antisymm _ (Order.coheight_pos_of_lt_top (Low.strict_generic hxg) |>
    Order.one_le_iff_pos.mpr)
  exact (WithTop.add_le_add_iff_left (height_fin p y)).mp
    ((add_le_add_left le _).trans ge.le)

include p in
theorem push_ord (dim : Order.height (genericPoint X) = Order.height (genericPoint Y))
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (u : (LocalRing (genericPoint X))ˣ) (z : Z X) (hz : DivOf (genericPoint X) u z)
    [Algebra Y.functionField X.functionField]
    (alg : algebraMap Y.functionField X.functionField = dominantFunctionFieldMap f)
    (y : Y) :
    directImage f z y = Y.ord (Algebra.norm Y.functionField (u.val : X.functionField)) y := by
  have eu (x : X) : z x = X.ord u.val x :=
    Int.cast_injective (α := ℚ) ((divOf_iff_ord (f ≫ p) u z).mp hz x)
  rw [push_apply p f]
  by_cases hy : Order.coheight y = 1
  · have co := fiber_one p f dim y hy
    have fin := finite_preimage_singleton_of_specializes_imp_eq f y (by
      intro x x' hx hx' h
      by_contra ne
      have lt : x' < x := ⟨h,fun a => ne (Specializes.antisymm h a).eq⟩
      have l := Order.coheight_add_one_le lt
      rw [co _ hx,co _ hx'] at l
      norm_num at l)
    obtain ⟨V,hyV,hV⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y fin
    simp_rw [eu]
    exact finsum_ord_mul_residueDegree_of_coheight_eq_one f alg _ u.ne_zero y hy co V hyV hV
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hy]
    apply finsum_mem_eq_zero_of_forall_eq_zero
    intro x hx
    change f x = y at hx
    by_cases hd : f.residueDegree x = 0
    · simp [hd]
    by_cases h : z x = 0
    · simp [h]
    have ht := generic_step (f ≫ p) x (hz.1 x h)
    rw [← ResidueHeight.height_image p f x hd,hx,dim,← Low.height_add p y] at ht
    exact (hy (WithTop.add_left_cancel (height_fin p y) ht.symm)).elim

end Dominant
end H4.Work.T03
end
