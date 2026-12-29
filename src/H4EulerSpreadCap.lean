import H4EulerSpreadSegre
import H4A3
import H4Work06ToddAction

/-! # 補正付き順像の三つの成分すべてに対する制限公式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open Low A3 H4.Work.T06
variable {ι : Type} [Fintype ι] {φ : k →+* K}
    (b : Parameters k φ ι) (dim : (ResidueHeight.tr (Spec.map (CommRingCat.ofHom φ))).toNat =
      Fintype.card ι) [CharZero k] [CharZero K]
    [IsIntegral P] [IsIntegral V] {s : P ⟶ Spec (.of k)} [Smooth s] {t : V ⟶ Spec (.of K)}
    [Smooth t] {j : V ⟶ P} [IsPreimmersion j] [Flat j]
    (w : j ≫ₘ s = t ≫ₘ Spec.map (CommRingCat.ofHom φ))
    (M : Models s) (N : Models t) (A : Source t) (D : Source s)
    {a : A.Y ⟶ D.Y} (h : IsPullback a A.f D.f j)

include b dim w h in
theorem cap_open [IsPreimmersion a] [Flat a] (n : ℕ) (z : CH D.Y 8) :
    openChow a 8 ((chernData M).cap D n z) = (chernData N).cap A n (openChow a 8 z) := by
  have := source_noetherian s D
  have := source_noetherian t A
  have e : a ≫ₘ D.f ≫ₘ s = (A.f ≫ₘ t) ≫ₘ Spec.map (CommRingCat.ofHom φ) := by
    rw [← Category.assoc,h.w,Category.assoc,w,Category.assoc]
  change openChow a 8 (cap M projections D n z) = cap N projections A n (openChow a 8 z)
  unfold cap tangentData
  exact Todd.virtual_natural (openChow a 8) _ _ _ _
    (chern (A:=(M D).1) (B:=(N A).1) e b dim e A.qp _ _
      (by rw [Category.id_comp,Category.comp_id]))
    (chern (A:=(M D).2) (B:=(N A).2) w b dim e A.qp _ _ h.w.symm) n z

include b dim w h in
theorem generator :
    restrictAll (openChow j 8) ((corrected (chernData M).terms).gen D) =
      (corrected (chernData N).terms).gen A := by
  have : Flat a := by rw [← h.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion a := by rw [← h.isoPullback_hom_fst]; infer_instance
  have push := Change.proper_open h ((chernData M).descend D) ((chernData N).descend A) 8
  have top := fundamental_open a 8
  refine Prod.ext ?_ ?_
  · have eq := push (prime 8 (genericPoint D.Y))
    rw [top] at eq
    rw [← Work.T06.basic,← Work.T06.basic]
    exact eq
  · have e := Todd.commute (openChow a 8) ((chernData M).cap D) ((chernData N).cap A)
      (cap_open b dim w M N A D h) (prime 8 (genericPoint D.Y))
    rw [top] at e
    change (openChow j 8 ((chernData M).terms D).1,
      openChow j 8 ((chernData M).terms D).2) = (chernData N).terms A
    simp only [ChernData.terms,push,e.1,e.2]

include b dim w in
theorem compatible :
    Corrected.Compatible (corrected (chernData M).terms) (corrected (chernData N).terms)
      j (restrictAll (openChow j 8)) where
  mul_v x := by
    change (openChow j 8 0,openChow j 8 ((-2 : ℤ) • x.1),openChow j 8 ((-2 : ℤ) • x.2.1)) =
      (0,(-2 : ℤ) • openChow j 8 x.1,(-2 : ℤ) • openChow j 8 x.2.1)
    rw [map_zero,map_zsmul,map_zsmul]
  baseChange A D _ h := generator b dim w M N A D h

#print axioms cap_open
#print axioms compatible

end H4.Stacks433.EulerGeometry.Spread
end
