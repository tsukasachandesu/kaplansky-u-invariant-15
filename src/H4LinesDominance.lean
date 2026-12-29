import H4OpenAIImage
import H4LinesSpan
import H4EulerGrassmannian

/-! # 六直線の開埋め込みを次元だけで判定する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open H4.Generic.IncidenceChart

theorem grass_dimension : (Order.height (genericPoint Gr.scheme)).toNat = 54 := by
  let R := CommRingCat.of (MvPolynomial (W × IncidenceChart.U) ℚ)
  let e : Spec R ⟶ Gr.scheme :=
    (AffineSpace.SpecIso (W × IncidenceChart.U) (.of ℚ)).inv ≫ₘ Gr.ι finSumFinEquiv
  rw [genericHeightOpen Gr.structureMap e]
  have h : (Order.height (⊤ : Spec R) : WithBot ℕ∞) = (54 : WithBot ℕ∞) := by
    rw [Order.height_top_eq_krullDim,Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum R),
      Order.krullDim_orderDual]
    change ringKrullDim (MvPolynomial (W × IncidenceChart.U) ℚ) = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]
    simp [W,IncidenceChart.U]
  change (Order.height (⊤ : Spec R)).toNat = 54
  have ht : Order.height (⊤ : Spec R) = 54 := by
    apply WithBot.coe_injective
    simpa using h
  rw [ht]; rfl

/-- 積への射の上で独立六直線を持ち上げれば、逆射の構成を省ける。
    同じ次元の整スキームへの局所閉埋め込みは稠密である。 -/
theorem open_of_lift (A : Tuple 6) {Y : Scheme.{0}} [IsIntegral Y]
    (p : Y ⟶ pt) [LocallyOfFiniteType p]
    (dim : (Order.height (genericPoint Y)).toNat = 84)
    (f : D A ⟶ Y) (g : Y ⟶ A.Y) (e : f ≫ₘ g = j A) : IsOpenImmersion f := by
  have : IsImmersion (f ≫ₘ g) := by rw [e]; infer_instance
  have : IsImmersion f := IsImmersion.of_comp _ g
  have hy : Order.height (genericPoint Y) = 84 := by
    rw [ResidueHeight.tr_point p,ENat.toNat_natCast] at dim
    rw [ResidueHeight.tr_point p,dim]; norm_num
  have hx : Order.height (genericPoint (D A)) = 84 := by
    have h := A.dim
    rw [ResidueHeight.tr_point A.p,ENat.toNat_natCast] at h
    rw [← genericHeightOpen A.p (j A),ResidueHeight.tr_point A.p,h]; norm_num
  have h : f (genericPoint (D A)) = genericPoint Y := by
    by_contra hne
    have he := ResidueHeight.height_image p f (genericPoint (D A)) (by rw [residueDegree_one]; decide)
    have le : f (genericPoint (D A)) ≤ genericPoint Y := genericPoint_specializes _
    have lt := Order.height_strictMono (lt_of_le_not_ge le
      (fun ge => hne (Specializes.antisymm ge le).eq))
      (by rw [he,hx]; exact ENat.natCast_lt_top 84)
    rw [hy,he,hx] at lt
    exact lt_irrefl _ lt
  have : IsDominant f := by
    rw [isDominant_iff,denseRange_iff_closure_range]
    refine (Set.subset_univ _).antisymm ?_
    rw [← (genericPoint_spec Y).def,← h]
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  exact OAI.NumberTheory.Vojta.Geometry.isOpenImmersion_of_isDominant f

#check open_of_lift
#print axioms grass_dimension
#print axioms open_of_lift
end H4.Stacks433.EulerGeometry.Lines
end
