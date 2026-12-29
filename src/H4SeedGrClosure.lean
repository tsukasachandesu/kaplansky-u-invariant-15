import H4SeedGrCompact
import H4SeedGrBox
import H4ProjectiveMoments

/-!
# 既選の列を固定したときの相対射影閉包と無限遠

各段での E の射影閉包を構成して、E 上で零になるサイクルを
無限遠に台を持つサイクルに移す。係数は整数のまま扱う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

abbrev field (i : I) {a : Level i.val} (z : StageOver a) := z.down ≫ fieldMap

def embed : totalSpace i z ⟶ Box.B (field i z) :=
  intoAffine (q i z) (t i z ≫ pullback.snd a.s.π Taut.bundle) ≫ Box.affine (field i z)

instance embedded : IsImmersion (embed z) := by
  have := immersion _ _ _ (squares z)
  unfold embed
  exact IsImmersion.comp _ _

instance qc : QuasiCompact (embed z) := by infer_instance

abbrev closure := (embed z).image
abbrev affine : totalSpace i z ⟶ closure z := (embed z).toImage
abbrev projective : closure z ⟶ z.Y := (embed z).imageι ≫ Box.base (field i z)

instance opened : IsOpenImmersion (affine z) := by unfold affine; infer_instance
instance dense : IsDominant (affine z) := by unfold affine; infer_instance
instance proper : IsProper (projective z) := by unfold projective; infer_instance

theorem over_stage : (affine z ≫ projective z) = q i z := by
  rw [affine,projective,← Category.assoc,Scheme.Hom.toImage_imageι,embed,Category.assoc,
    Box.affine_base]
  exact vector_base .. 

instance noeth : AlgebraicGeometry.IsNoetherian (closure z) := Diagonal.noeth (projective z)

/-- 無限遠には被約閉部分スキームの構造を入れる。 -/
def infinityIdeal : (closure z).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (X:=closure z)
    ⟨(Set.range (affine z))ᶜ,(affine z).isOpenEmbedding.isOpen_range.isClosed_compl⟩
abbrev infinity := (infinityIdeal z).subscheme
abbrev boundary : infinity z ⟶ closure z := (infinityIdeal z).subschemeι
abbrev projection : infinity z ⟶ z.Y := boundary z ≫ projective z

instance closed : IsClosedImmersion (boundary z) := by unfold boundary; infer_instance
instance closedProper : IsProper (projection z) := by unfold projection; infer_instance

theorem outside_iff (y : closure z) : y ∉ Set.range (affine z) ↔ y ∈ Set.range (boundary z) := by
  rw [boundary,Scheme.IdealSheafData.range_subschemeι]; rfl

theorem remove_infinity (c : CH (infinity z) 0) :
    openChow (affine z) 0 (closedPush (boundary z) 0 c) = 0 := by
  have eq : (openChow (affine z) 0).comp (closedPush (boundary z) 0) = 0 := by
    apply ext_prime
    intro y
    rw [AddMonoidHom.comp_apply,show closedPush (boundary z) 0 (prime 0 y) =
      prime 0 (boundary z y) from closedPush_single _ _ _ _]
    exact openChow_boundary _ _ ((outside_iff _ _).mpr ⟨y,rfl⟩)
  exact DFunLike.congr_fun eq c

#print axioms over_stage
#print axioms remove_infinity
end H4.Work.T05.OnFiber.Compactification
end
