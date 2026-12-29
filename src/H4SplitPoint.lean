import H4Codimension
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! 分裂体上の標準開集合で判定した入射条件を、元の体上の余次元と結び付ける。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
namespace H4.Orthogonal.BigCell
variable {W Y : Scheme.{0}} (s : W ⟶ Y)

/-- 有限分離拡大への基底変換で使う。鎖の持ち上げは平坦性、
    鎖に沿った狭義単調性はファイバーの離散性から従う。 -/
theorem coheight_flat_quasiFinite [Flat s] [LocallyQuasiFinite s] (w : W) :
    Order.coheight w = Order.coheight (s w) := by
  apply Order.coheight_eq_of_strictMono s
  · intro a b hab
    have h : b ⤳ a := hab.le
    refine ⟨h.map s.continuous,fun back => ?_⟩
    have e : s a = s b := (Specializes.antisymm back (h.map s.continuous)).eq
    exact hab.ne ((s.isDiscrete_preimage_singleton (s b)).eq_of_specializes h rfl e).symm
  · intro a y hy
    obtain ⟨b,hb,e⟩ := Flat.generalizingMap s (show y ⤳ s a from hy.le)
    refine ⟨b,⟨hb,fun back => hy.not_ge ?_⟩,e⟩
    rw [← e]
    exact (show a ⤳ b from back).map s.continuous

variable {K : Type} [Field K] {j : affine 5 K ⟶ W} [IsOpenImmersion j]
  (d : Realization j 15)

include d in
/-- 入射の一般点と同じ像を持つ点だけで旗条件を確認すれば十分。
    平坦性がそれらの点の特殊化をすべて持ち上げる。 -/
theorem Realization.split_point [Flat s] [LocallyQuasiFinite s]
    [AlgebraicGeometry.IsNoetherian W]
    (flags : ∀ w, s w = s (j (incidencePt 5 K)) →
      (d.frame w).line.val.submodule ≤ (d.plane w).U) :
    Order.coheight (s (j (incidencePt 5 K))) = 8 ∧
    pullCycle s (Finsupp.single (s (j (incidencePt 5 K))) 1) =
      Finsupp.single (j (incidencePt 5 K)) 1 := by
  let y := s (j (incidencePt 5 K))
  have h : IsGenericPoint (j (incidencePt 5 K)) (s ⁻¹' closure {y}) := by
    rw [isGenericPoint_def]
    ext w
    rw [Set.mem_preimage,← specializes_iff_mem_closure,← specializes_iff_mem_closure]
    constructor
    · exact fun hw => hw.map s.continuous
    · intro hw
      obtain ⟨t,ht,e⟩ := Flat.generalizingMap s hw
      have hi := (d.incidence t).mpr (flags t e)
      exact (specializes_iff_mem_closure.mpr hi).trans ht
  constructor
  · rw [← coheight_flat_quasiFinite,coheight_eq_of_isOpenImmersion,
      (codimensions 5 K).1,dimensions15.1]
    rfl
  · rw [pull_single,one_smul,Flag.components_of_generic h]

open Transverse MvPolynomial

def chartBase (K : Type) [Field K] : affine 5 K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (C.comp C))

omit [IsOpenImmersion j] in
theorem origin_degree (π : W ⟶ Spec (.of K)) (e : j ≫ π = chartBase K) :
    residueDegree π (j (originPt 5 K)) = 1 := by
  let o : Spec (.of K) ⟶ affine 5 K :=
    Spec.map (CommRingCat.ofHom (origin (Normal 5) (Along 5) K))
  have ho : (o ≫ j) ≫ π = 𝟙 _ := by
    rw [Category.assoc,e]
    unfold o chartBase
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    have h : (origin (Normal 5) (Along 5) K).comp (C.comp C) = RingHom.id K := by
      apply RingHom.ext
      intro z
      simp [origin]
    rw [h]
    exact Spec.map_id _
  let z := genericPoint (Spec (.of K))
  have hz : o z = originPt 5 K := by
    unfold z
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap _ ⊥ = RingHom.ker _
    rw [RingHom.ker_eq_comap_bot]
    rfl
  apply Nat.eq_one_of_dvd_one
  exact ⟨residueDegree (o ≫ j) z,by
    rw [← hz, ← Scheme.Hom.comp_apply, ← residueDegree_comp,ho,residueDegree_id]⟩

#print axioms Realization.split_point
#print axioms origin_degree
end H4.Orthogonal.BigCell
end
