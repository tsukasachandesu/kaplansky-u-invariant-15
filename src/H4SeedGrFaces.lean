import H4SeedGrProjectDegree

/-!
# 既選列の張る平面の座標旗

係数の末尾を零に置いて d 列の係数空間を各段の従属部分に埋め込む。
この構成は基底上の射であり、体に値を取る点への選択を使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 770000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

namespace Faces

abbrev A (d : ℕ) := 𝔸(Fin d; z.Y)
abbrev proj (d : ℕ) : A z d ⟶ z.Y := 𝔸(Fin d; z.Y) ↘ z.Y
abbrev coeff : sub i z ⟶ Small i a.X := pullback.snd (t i z) (chosen i a).b

theorem rank (d : ℕ) : Rank (proj z d) d := by
  simpa only [Fintype.card_fin] using free_rank (Fin d) z.Y

instance flat (d : ℕ) : Flat (proj z d) := flat_small _ (z.map ≫ a.s.π ≫ structureMap)
instance noetherian (d : ℕ) : AlgebraicGeometry.IsNoetherian (A z d) := Diagonal.noeth (proj z d)

def pad (d : ℕ) (j : Fin i.val) : Γ(A z d, ⊤) :=
  if h : j.val < d then AffineSpace.coord z.Y (⟨j.val,h⟩ : Fin d) else 0

def insert (d : ℕ) : A z d ⟶ sub i z :=
  (subSquare z).lift (AffineSpace.homOfVector (proj z d ≫ z.map) (pad z d)) (proj z d)
    (AffineSpace.homOfVector_over ..)

theorem insert_over (d : ℕ) : (insert z d ≫ w i z) = proj z d := (subSquare z).lift_snd ..
theorem coord (d : ℕ) (j : Fin i.val) :
    (insert z d ≫ coeff z).appTop.hom (AffineSpace.coord a.X j) = pad z d j := by
  rw [show (insert z d ≫ coeff z) = AffineSpace.homOfVector (proj z d ≫ z.map) (pad z d)
    from (subSquare z).lift_fst ..]
  exact AffineSpace.homOfVector_appTop_coord .. 

variable {d : ℕ} (hd : d ≤ i.val)
def forget (hd : d ≤ i.val) : sub i z ⟶ A z d :=
  AffineSpace.homOfVector (w i z) fun j : Fin d =>
    (coeff z).appTop.hom (AffineSpace.coord a.X (Fin.castLE hd j))

theorem forget_over (hd : d ≤ i.val) : (forget z hd ≫ proj z d) = w i z :=
  AffineSpace.homOfVector_over ..

theorem retract (hd : d ≤ i.val) : (insert z d ≫ forget z hd) = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · change ((insert z d ≫ forget z hd) ≫ proj z d) = (𝟙 _ ≫ proj z d)
    rw [Category.assoc,forget_over,insert_over,Category.id_comp]
  · intro j
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,forget,
      AffineSpace.homOfVector_appTop_coord,Scheme.Hom.id_appTop]
    change (insert z d ≫ coeff z).appTop.hom (AffineSpace.coord a.X (Fin.castLE hd j)) = _
    rw [coord,pad,dif_pos (show (Fin.castLE hd j).val < d from j.isLt)]
    rfl

theorem closed_insert (hd : d ≤ i.val) : IsClosedImmersion (insert z d) := by
  have hw : IsSeparated (w i z) :=
    MorphismProperty.of_isPullback (subSquare z) (inferInstanceAs
      (IsSeparated (𝔸(Fin i.val; a.X) ↘ a.X)))
  have : IsSeparated (forget z hd ≫ proj z d) := by rw [forget_over]; exact hw
  have := IsSeparated.of_comp (forget z hd) (proj z d)
  have : IsClosedImmersion (insert z d ≫ forget z hd) := by rw [retract]; infer_instance
  exact IsClosedImmersion.of_comp _ (forget z hd)

theorem identity : (forget z (le_refl i.val) ≫ insert z i.val) = 𝟙 _ := by
  apply (subSquare z).hom_ext
  · apply AffineSpace.hom_ext
    · rw [Category.id_comp,Category.assoc,(subSquare z).w,Category.assoc,
        ← Category.assoc (insert z i.val),insert_over,← Category.assoc,forget_over]
    · intro j
      change ((forget z (le_refl i.val) ≫ insert z i.val) ≫ coeff z).appTop.hom
        (AffineSpace.coord a.X j) = (𝟙 _ ≫ coeff z).appTop.hom _
      rw [Category.id_comp,Category.assoc,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
        coord,pad,dif_pos j.isLt,forget,AffineSpace.homOfVector_appTop_coord]
      rfl
  · rw [Category.id_comp,Category.assoc,insert_over,forget_over]

#print axioms closed_insert
#print axioms identity
end Faces
end H4.Work.T05.OnFiber.Compactification
end
