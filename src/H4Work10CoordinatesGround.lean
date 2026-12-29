import H4Work10CoordinatesFamily
import H4SeedGrSmooth

/-! # 初期模型の整性と一般ファイバーへの基底変換の正方形 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr H4.Generic.Cycles.Diagonal
namespace H4.Work.T10.Family
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

theorem integral_ground : IsIntegral Gr.ground := by
  obtain ⟨e,_,_⟩ := diagonal_iso
  have : IsIntegral Gr.extended := IsIntegral.of_isIso e.hom
  have : Surjective Gr.embed := (fpqc_field Symmetric.embed).1.1
  let j : Gr.extended ⟶ Gr.ground := pullback.snd Gr.embed groundMap
  have : Surjective j := by unfold j; infer_instance
  have : IrreducibleSpace Gr.ground :=
    Function.Surjective.irreducibleSpace j.continuous (Scheme.Hom.surjective j)
  have := Hironaka.isReduced_of_smooth groundMap
  exact isIntegral_of_irreducibleSpace_of_isReduced Gr.ground

theorem id_base : toBase (RingHom.id K₀) = 𝟙 Gr.initial := by
  change Spec.map (𝟙 (CommRingCat.of K₀)) = _
  simp

def initialIso : model (RingHom.id K₀) ≅ Gr.ground := by
  have : IsIso (toBase (RingHom.id K₀)) := by rw [id_base]; infer_instance
  exact asIso (pullback.snd (toBase (RingHom.id K₀)) groundMap)

instance integral_initial : IsIntegral (model (RingHom.id K₀)) := by
  have := integral_ground
  exact IsIntegral.of_isIso initialIso.inv

theorem initial_over : initialIso.hom ≫ₛ groundMap = proj (RingHom.id K₀) := by
  change pullback.snd (toBase (RingHom.id K₀)) groundMap ≫ₛ groundMap = _
  rw [← pullback.condition]
  exact (congrArg (proj (RingHom.id K₀) ≫ₛ ·) id_base).trans (Category.comp_id _)

/-- 左の縦射が初期座標を一般対称形式へ移すための実際の模型の射。 -/
theorem initial_square :
    ∃ j : Gr.fiber ⟶ model (RingHom.id K₀),
      IsPullback Gr.scalar j Gr.embed (proj (RingHom.id K₀)) := by
  obtain ⟨e,he,_⟩ := diagonal_iso
  refine ⟨e.hom ≫ₛ pullback.snd Gr.embed groundMap ≫ₛ initialIso.inv,?_⟩
  refine (IsPullback.of_hasPullback Gr.embed groundMap).of_iso e.symm (Iso.refl _)
    initialIso.symm (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,← he,← Category.assoc,
      e.inv_hom_id,Category.id_comp]
  · simp
  · simp
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,← initial_over,← Category.assoc,
      initialIso.inv_hom_id,Category.id_comp]

#print axioms integral_initial
#print axioms initial_square
end H4.Work.T10.Family
end
