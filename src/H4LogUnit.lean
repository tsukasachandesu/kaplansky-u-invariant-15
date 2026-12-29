import H4LogBoundary

/-!
# H4 の点と局所単元に対して零・極を同じ SNC 境界に収める

単元を表す切断を選び、単元である開集合の補集合を IAS で主化する。
最初の解消との合成に対し、高さ、剰余体、引き戻した単元を確認する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
open Scheme.IdealSheafData
namespace H4.LM.IAS
open LogModel
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

private def compose (W : Source p) (Y : Source (W.f ≫ p)) : Source p where
  Y := Y.Y
  f := Y.f ≫ W.f
  smooth := by rw [Category.assoc]; infer_instance
  compact := by rw [Category.assoc]; infer_instance
  qp := by rw [Category.assoc]; exact Y.qp

private theorem birational_comp (W : Source p) (Y : Source (W.f ≫ p))
    (hw : birational W) (hy : birational Y) (he : Y.image = genericPoint W.Y) :
    birational (compose W Y) := by
  constructor
  · change Order.height (genericPoint Y.Y) = Order.height (W.f Y.image)
    rw [hy.1,he]
    exact hw.1
  · change Function.Bijective ((Y.f ≫ W.f).residueFieldMap (genericPoint Y.Y)).hom
    rw [Scheme.residueFieldMap_comp]
    apply hy.2.comp
    change Function.Bijective (W.f.residueFieldMap Y.image).hom
    rw [he]
    exact hw.2

private theorem unit_of_basic (Y : Source p) {x : P} (e : Y.image = x)
    (u : (LocalRing x)ˣ) (U : P.Opens) (hx : x ∈ U) (a : Γ(P,U))
    (ha : P.presheaf.germ U x hx a = u.val) (y : Y.Y) (hy : Y.f y ∈ P.basicOpen a) :
    ∃ v : (LocalRing y)ˣ, atGenericUnit y v = pullFunction Y (e.symm ▸ u) := by
  subst x
  have hu := ((P.mem_basicOpen a _ (P.basicOpen_le a hy)).mp hy).map (Y.f.stalkMap y).hom
  refine ⟨hu.unit,Units.ext ?_⟩
  let h := genericPoint_specializes y
  change germ h ((Y.f.stalkMap y).hom (P.presheaf.germ U _ _ a)) =
    (Y.f.stalkMap (genericPoint Y.Y)).hom u.val
  rw [← Y.f.stalkSpecializes_stalkMap_apply _ _ h,germ_of_section]
  exact congrArg (Y.f.stalkMap (genericPoint Y.Y)).hom ha

set_option backward.isDefEq.respectTransparency false in
/-- 任意の点の閉包の双有理モデルと有限個の滑らかな Cartier 因子を構成する。
その和集合の外で引き戻した関数は局所単元である。 -/
theorem resolve_unit [CharZero k] (r : Resolution p)
    (x : P) (u : (LocalRing x)ˣ) :
    ∃ (Y : Source p) (e : Y.image = x), birational Y ∧
      ∃ E : List Y.Y.IdealSheafData, Hironaka.IsSNCPosition (Y.f ≫ p) E ∧
        ∀ y : Y.Y, (∀ D ∈ E, y ∉ D.support) →
          ∃ v : (LocalRing y)ˣ, atGenericUnit y v = pullFunction Y (e.symm ▸ u) := by
  let W := r.model x
  obtain ⟨U,hx,a,ha⟩ := P.presheaf.exists_germ_eq u.val
  have hu : x ∈ P.basicOpen a := (P.mem_basicOpen a _ hx).mpr (ha.symm ▸ u.isUnit)
  let V := W.f ⁻¹ᵁ P.basicOpen a
  let I := vanishingIdeal (X := W.Y) V.compl
  have off : genericPoint W.Y ∉ I.support := by
    intro h
    apply (show W.f (genericPoint W.Y) ∉ P.basicOpen a from h)
    rw [show W.f (genericPoint W.Y) = x from r.image x]
    exact hu
  obtain ⟨Z,hz,hb,_,E,hs,hcov⟩ := resolve_support (W.f ≫ p) W.qp I off
  have e : (compose W Z).image = x := (congrArg W.f hz).trans (r.image x)
  refine ⟨_,e,birational_comp W Z ⟨r.dim x,r.birational x⟩ hb hz,E,?_,?_⟩
  · change Hironaka.IsSNCPosition ((Z.f ≫ W.f) ≫ p) E
    rw [Category.assoc]
    exact hs
  · intro y hy
    refine unit_of_basic _ e u U hx a ha y (Classical.byContradiction fun h => ?_)
    obtain ⟨D,hD,hmem⟩ := hcov y h
    exact hy D hD hmem

#check @resolve_unit
#print axioms resolve_unit
end H4.LM.IAS
end
