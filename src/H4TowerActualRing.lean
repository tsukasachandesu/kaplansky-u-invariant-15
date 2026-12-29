import H4TowerRoot

/-! # 塔から得られる切片の座標環での有限自由分解 -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]

theorem ring_properties [CharZero K] (c : K) (b : Fin 5 → K) (hb : ∀ i, b i ≠ 0) :
    IsDomain (R (equation c b)) ∧ UniqueFactorizationMonoid (R (equation c b)) ∧
      IsNoetherianRing (R (equation c b)) := by
  let e := modelEquiv c b (hb 0)
  obtain ⟨hd,hu⟩ := factorial c b hb
  have := e.symm.injective.isDomain e.symm
  exact ⟨this,e.toMulEquiv.uniqueFactorizationMonoid hu,IsNoetherianRing.of_finite (B K) _⟩

def AllResolved (S : Type) [CommRing S] : Prop :=
  ∀ (I : Type) [Fintype I], ∀ M : Submodule S (I → S), Resolved M

theorem equation_split_for {F : Type} [Field F] [Algebra F K] [CharZero F] [CharZero K]
    {c : K} (b : Fin 5 → F) (hb : ∀ i, b i ≠ 0)
    (keep : PreservesFrame F c (rest b) (scale b * fourValues (rest b))) :
    Splits (equation c (algebraMap F K ∘ b)) := by
  have nz : scale b ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hb _))
  have rest_eq : rest (algebraMap F K ∘ b) = algebraMap F K ∘ rest b := by
    ext i
    simp only [rest,Function.comp_apply,scale,map_mul,map_neg,map_inv₀]
  have scale_eq : scale (algebraMap F K ∘ b) = algebraMap F K (scale b) := by
    simp [scale]
  rw [equation,rest_eq,scale_eq]
  exact splits_for keep (fun i => mul_ne_zero nz (hb i.succ))

theorem equation_split {F : Type} [Field F] [Algebra F K] [CharZero F] [CharZero K]
    {c : K} (keep : PreservesSmall F c) (b : Fin 5 → F) (hb : ∀ i, b i ≠ 0) :
    Splits (equation c (algebraMap F K ∘ b)) := by
  have nz : scale b ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hb _))
  exact equation_split_for b hb (keep.for_frame (rest b)
    (mul_ne_zero nz (fourValues_ne (fun i => mul_ne_zero nz (hb i.succ)))))

theorem all_resolved {F : Type} [Field F] [Algebra F K] [CharZero F] [CharZero K]
    {c : K} (keep : PreservesSmall F c) (b : Fin 5 → F) (hb : ∀ i, b i ≠ 0) :
    AllResolved (R (equation c (algebraMap F K ∘ b))) := by
  intro I _ M
  exact resolve (equation_split keep b hb) (diag_pure _) M

#print axioms ring_properties
#print axioms all_resolved
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
