import H4SeedGrProperties
import H4SeedGrFiber
import H4SeedGenericTower

/-!
# §8.1 の具体的な Gr から一般ファイバーへの Chow 群の全射

入射束・パラメータ射・非空性はすべて標準座標で構成済み。
普通の Chow 群については一般ファイバーの滑らかさは不要である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Product
  H4.Generic.Cycles.Low H4.Generic.Cycles.Diagonal H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

instance integralTotal : IsIntegral atlas.total := by
  have := atlas.rank.integral
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian atlas.bundle

instance integralFiber : IsIntegral fiber := generic_integral π

instance compactFiber : QuasiCompact (genericMap π) := by
  have : TopologicalSpace.NoetherianSpace fiber :=
    (inclusion π).isEmbedding.isInducing.noetherianSpace
  infer_instance

/-- 実際の Gr(6,15) の整数係数 Chow 群からの制限。 -/
def restrictCH : CH scheme 0 →+ CH fiber 0 := toFiber atlas.rank (inclusion π)

theorem restrict_unit :
    restrictCH (prime 0 (genericPoint scheme)) = prime 0 (genericPoint fiber) :=
  toFiber_unit atlas.rank (inclusion π)

theorem restrict_onto (d : ℕ) :
    degree fiber 0 d ≤ (degree scheme 0 d).map restrictCH :=
  toFiber_onto atlas.rank (inclusion π) (graded_of_finiteType (atlas.bundle ≫ structureMap)) d

/-- 任意の余次元で法 8 の一般ファイバーの類を Gr 上の整数係数の類から得る。 -/
theorem chow_onto (d : ℕ) :
    chow fiber d ≤ (degree scheme 0 d).map ((reduce 8).comp restrictCH) := by
  rw [Low.chow_eq (genericMap π) d]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,e⟩ := restrict_onto d (show cl 0 z ∈ degree fiber 0 d from ⟨z,hz,rfl⟩)
  exact ⟨x,hx,by rw [AddMonoidHom.comp_apply,e]; rfl⟩

#print axioms integralFiber
#check generic_span atlas structureMap
#print axioms parameterFiniteType
#print axioms compactFiber
#print axioms restrict_unit
#print axioms restrict_onto
#print axioms chow_onto
end H4.Generic.IncidenceChart.Gr
end
