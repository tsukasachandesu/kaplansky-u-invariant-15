import H4TowerCommuting
import Volume

/-! # 五つの反交換作用の分解

中央で作用する五つの積 J に四作用の同時分解を適用。
最後に四作用の積を消し、定数項 C を持つ直和分解を得る。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil
open Module
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {F : Type} [Field F] [Algebra F K] [NeZero (2:F)]

theorem replace_half (C T : End K V) {a : K} (ha : a ≠ 0)
    (sq : T * T = algebraMap K _ a) {U : Submodule K V}
    (st : ∀ x ∈ U, T x ∈ U) (ind : IndependentPair (C*T) U) (full : PairSpans (C*T) U ⊤) :
    IndependentPair C U ∧ PairSpans C U ⊤ := by
  constructor
  · intro x hx y hy eq
    let z := a⁻¹ • T y
    have hz : z ∈ U := U.smul_mem _ (st _ hy)
    have ht : T z = y := by
      change T (a⁻¹ • T y) = y
      rw [map_smul,← Module.End.mul_apply,sq]
      exact inv_smul_smul₀ ha y
    obtain ⟨h₁,h₂⟩ := ind _ hx _ hz (by rw [Module.End.mul_apply,ht,eq])
    exact ⟨h₁,by rw [←ht,h₂,map_zero]⟩
  · intro v hv
    obtain ⟨x,hx,y,hy,h⟩ := full v hv
    exact ⟨_,hx,_,st _ hy,h⟩

abbrev fourValues (w : Fin 4 → F) := (([0,1,2,3] : List (Fin 4)).map w).prod

theorem fourValues_ne {w : Fin 4 → F} (hw : ∀ i, w i ≠ 0) : fourValues w ≠ 0 :=
  mul_ne_zero (hw 0) (mul_ne_zero (hw 1) (mul_ne_zero (hw 2) (mul_ne_zero (hw 3) one_ne_zero)))

theorem split_five_for [FiniteDimensional K V]
    {c : K} {s : F} {w : Fin 4 → F} (keep : PreservesFrame F c w (s * fourValues w))
    (hw : ∀ i, w i ≠ 0)
    (C : End K V) (g : Fin 4 → End K V)
    (hC : C * C = algebraMap K _ (algebraMap F K s * c))
    (hs : ∀ i, g i * g i = algebraMap K _ (algebraMap F K (w i)))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (ha : ∀ i, g i * C = -(C * g i)) :
    ∃ U : Submodule K V, (∀ i x, x ∈ U → g i x ∈ U) ∧
      IndependentPair C U ∧ PairSpans C U ⊤ := by
  let l : List (Fin 4) := [0,1,2,3]
  let T := (l.map g).prod
  let p := (l.map w).prod
  have hp : p ≠ 0 := fourValues_ne hw
  have hsT : T * T = algebraMap K _ (algebraMap F K p) := by
    rw [Volume.volume_sq g (algebraMap F K ∘ w) hs ht l (by decide),
      show l.length.choose 2 = 6 by decide,(show Even 6 by decide).neg_one_pow,one_mul,
      ← List.map_map,← map_list_prod]
  have flip (i) : T * g i = -(g i * T) := by
    have cnt : l.countP (fun j => decide (j ≠ i)) = 3 := by fin_cases i <;> decide
    rw [Volume.move_letter g ht i l,cnt,(show Odd 3 by decide).neg_one_pow,neg_one_mul]
  have comm : T * C = C * T := by
    change (g 0 * (g 1 * (g 2 * (g 3 * 1)))) * C = C * _
    rw [mul_one,mul_assoc,mul_assoc,mul_assoc,ha,mul_neg,← mul_assoc (g 2) C,ha,neg_mul,neg_neg,
      mul_assoc C (g 2),←mul_assoc (g 1) C,ha,neg_mul,mul_neg,mul_assoc C (g 1),
      ←mul_assoc (g 0) C,ha,neg_mul,neg_neg]
    simp only [T,l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
  have j_sq : (C*T)*(C*T) = algebraMap K _ (algebraMap F K (s*p) * c) := by
    rw [mul_assoc,←mul_assoc T C,comm,mul_assoc C T,← mul_assoc,hC,hsT,←map_mul,map_mul (algebraMap F K)]
    congr 1
    ring
  have j_comm (i) : (C*T)*g i = g i*(C*T) := by
    rw [mul_assoc,flip,mul_neg,←mul_assoc,←mul_assoc (g i),ha,neg_mul]
  obtain ⟨U,hu,ind,span⟩ := frame_half_for keep hw g hs ht _ j_sq j_comm
  refine ⟨U,hu,replace_half C T ((map_ne_zero_iff _ (algebraMap F K).injective).mpr hp)
    hsT ?_ ind span⟩
  intro x hx
  simpa only [T,l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Module.End.mul_apply] using hu 0 _ (hu 1 _ (hu 2 _ (hu 3 _ hx)))

theorem split_five [FiniteDimensional K V]
    {c : K} (keep : PreservesSmall F c)
    {s : F} (hne : s ≠ 0) {w : Fin 4 → F} (hw : ∀ i, w i ≠ 0)
    (C : End K V) (g : Fin 4 → End K V)
    (hC : C * C = algebraMap K _ (algebraMap F K s * c))
    (hs : ∀ i, g i * g i = algebraMap K _ (algebraMap F K (w i)))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (ha : ∀ i, g i * C = -(C * g i)) :
    ∃ U : Submodule K V, (∀ i x, x ∈ U → g i x ∈ U) ∧
      IndependentPair C U ∧ PairSpans C U ⊤ := by
  exact split_five_for (keep.for_frame w (mul_ne_zero hne (fourValues_ne hw))) hw C g hC hs ht ha

#print axioms replace_half
#print axioms split_five
end Kap15.H4Coordinates.Cuts.Pencil
end
