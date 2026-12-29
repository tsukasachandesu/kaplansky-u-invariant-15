import H4SeedGrFaceDivisor

/-!
# 一般ファイバー上での閉切断の重複度

同じ基底点の上にある特殊化に限る。閉切断の茎の核で割った後に
基底点の極大イデアルを足すと剰余体が得られるので、重複度は 1 となる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Flag
namespace H4.Work.T05.OnFiber.Compactification.Faces
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {D X Y : Scheme.{0}}

private theorem stays {s t : Y} (h : s ⤳ t) (e : s = t) :
    vanishing h = maximalIdeal (LocalRing t) := by
  subst s
  simp [vanishing,germ]

theorem vertical_le (p : X ⟶ Y) {s t : X} (h : s ⤳ t) (e : p s = p t) :
    Ideal.map (p.stalkMap t).hom (maximalIdeal _) ≤ vanishing h := by
  rw [← stays (h.map p.continuous) e]
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change ¬ IsUnit (germ (h.map p.continuous) a) at ha
  change ¬ IsUnit (germ h ((p.stalkMap t).hom a))
  have eq : (p.stalkMap s).hom (germ (h.map p.continuous) a) =
    germ h ((p.stalkMap t).hom a) := p.stalkSpecializes_stalkMap_apply s t h a
  rwa [← eq,isUnit_map_iff]

theorem length_one (k : D ⟶ X) [IsClosedImmersion k] (p : X ⟶ Y)
    (u : D) {s : X} (h : s ⤳ k u) (e : p s = p (k u))
    (hm : Ideal.map ((k ≫ p).stalkMap u).hom (maximalIdeal _) = maximalIdeal _)
    (f : LocalRing (k u)) (ker : RingHom.ker (k.stalkMap u).hom = Ideal.span {f}) :
    colength h f = 1 := by
  let b := (k.stalkMap u).hom
  let J := Ideal.map (p.stalkMap (k u)).hom (maximalIdeal _)
  have map : Ideal.map b J = maximalIdeal _ := by
    rw [Scheme.Hom.stalkMap_comp,CommRingCat.hom_comp] at hm
    unfold J
    rw [Ideal.map_map]
    exact hm
  have supl : J ⊔ RingHom.ker b = maximalIdeal _ := by
    rw [RingHom.ker_eq_comap_bot,← Ideal.comap_map_of_surjective b (k.stalkMap_surjective u),map,maximalIdeal_comap]
  have eq : vanishing h ⊔ Ideal.span {f} = maximalIdeal _ := by
    rw [← ker]
    have hv : (vanishing h).IsPrime := Ideal.comap_isPrime _ _
    refine le_antisymm (sup_le (le_maximalIdeal hv.ne_top) ?_) ?_
    · exact le_trans le_sup_right supl.le
    · exact le_trans supl.ge (sup_le_sup_right (vertical_le p h e) _)
  rw [colength,eq,← Module.length_quotient]
  have : IsSimpleModule (LocalRing (k u)) (LocalRing (k u) ⧸ maximalIdeal _) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal _, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
  exact Module.length_eq_one (R:=LocalRing (k u)) (M:=LocalRing (k u) ⧸ maximalIdeal _)

#print axioms length_one
end H4.Work.T05.OnFiber.Compactification.Faces
end
