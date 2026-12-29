import H4FlagCycles
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! 入射の第一射影による主因子の引き戻し。 -/
noncomputable section
open AlgebraicGeometry Topology CategoryTheory IsLocalRing
namespace H4.Generic.Cycles.Flag

set_option maxHeartbeats 850000

/-- 閉ファイバーが体である平坦局所準同型は全ての商の長さを保つ。 -/
theorem coheight_flat {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (f : A →+* B) [IsLocalHom f] (hf : f.Flat)
    (hm : (maximalIdeal A).map f = maximalIdeal B) (I : Ideal A) :
    Order.coheight (I.map f) = Order.coheight I := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom f›
  change (maximalIdeal A).map (algebraMap A B) = _ at hm
  change Order.coheight (I.map (algebraMap A B)) = _
  have : IsSimpleModule B (B ⧸ maximalIdeal B) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal B, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
  rw [← Module.length_quotient,← Module.length_quotient (N := I),
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv.length_eq,
    IsLocalRing.length_baseChange,hm,Module.length_eq_one (R := B) (M := B ⧸ maximalIdeal B),mul_one]

variable {F Q : Scheme.{0}} (p : F ⟶ Q)

def Extends {s t : F} (h : s ⤳ t) : Prop :=
  (vanishing (h.map p.continuous)).map (p.stalkMap t).hom = vanishing h

theorem colength_flat [Flat p] {s t : F} (h : s ⤳ t) (e : Extends p h)
    (hm : (maximalIdeal _).map (p.stalkMap t).hom = maximalIdeal _)
    (a : LocalRing (p t)) :
    colength h ((p.stalkMap t).hom a) = colength (h.map p.continuous) a := by
  unfold colength
  rw [← coheight_flat (p.stalkMap t).hom (Flat.stalkMap p t) hm,
    Ideal.map_sup, Ideal.map_span, Set.image_singleton,e]

theorem order_flat [Flat p] {s t : F} (h : s ⤳ t) (e : Extends p h)
    (hm : (maximalIdeal _).map (p.stalkMap t).hom = maximalIdeal _)
    (u : LocalRing (p s)) (r : ℤ) (ho : HasOrder (h.map p.continuous) u r) :
    HasOrder h ((p.stalkMap s).hom u) r := by
  obtain ⟨a,b,m,n,ha,hb,he,ea,eb,rfl⟩ := ho
  refine ⟨(p.stalkMap t).hom a,(p.stalkMap t).hom b,m,n,?_,?_,?_,
    (colength_flat p h e hm a).trans ea,(colength_flat p h e hm b).trans eb,rfl⟩
  all_goals
    have nat (a) : (p.stalkMap s).hom (germ (h.map p.continuous) a) =
      germ h ((p.stalkMap t).hom a) := p.stalkSpecializes_stalkMap_apply s t h a
  · rw [← nat]; exact ha.map _
  · rw [← nat]; exact hb.map _
  · rw [← nat,← nat,← map_mul,← map_sub]
    change ¬ IsUnit ((p.stalkMap s).hom _)
    rw [isUnit_map_iff]
    exact he

private theorem unit_lift {x y : Q} (h : x ⤳ y) (he : x = y)
    (u : LocalRing x) (hu : IsUnit u) :
    ∃ a : LocalRing y, IsUnit a ∧ germ h a = u := by
  subst y
  refine ⟨u,hu,?_⟩
  change (Q.presheaf.stalkSpecializes (specializes_refl x)).hom u = u
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem order_vertical {s t : F} (h : s ⤳ t) (he : p s = p t)
    (u : LocalRing (p s)) (hu : IsUnit u) :
    HasOrder h ((p.stalkMap s).hom u) 0 := by
  obtain ⟨a,ha,rfl⟩ := unit_lift (h.map p.continuous) he u hu
  have e : (p.stalkMap s).hom (germ (h.map p.continuous) a) =
      germ h ((p.stalkMap t).hom a) := p.stalkSpecializes_stalkMap_apply s t h a
  rw [e]
  exact order_zero_of_unit h _ (ha.map _)

end H4.Generic.Cycles.Flag
#print axioms H4.Generic.Cycles.Flag.order_flat
end
