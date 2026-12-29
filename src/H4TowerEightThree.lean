import H4TowerEightPeel
import H4AffineIsometry
import ThreeFlags

/-! # 三つの双曲平面を除き三変数の台だけを残す
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open Kap15 Pencil
variable {P : Witness F} {n : ℕ}

theorem value_on_model (c : F) (b : Fin n → F) (j : Model c b →+* E) :
    let p := j.comp (algebraMap F (Model c b))
    ∃ x : Fin n → E, p c + (∑ i, p (b i) * x i ^ 2) = 0 := by
  let g := Ideal.Quotient.mk (Ideal.span {quad c b})
  have h : g (quad c b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have eq : (j.comp g) (quad c b) = 0 := (congrArg j h).trans (map_zero j)
  simp only [quad,map_add,map_sum,map_mul,map_pow] at eq
  exact ⟨fun i => j (g (MvPolynomial.X i)), eq⟩

theorem first_pair {b : Fin 3 → F} (c : F)
    (h : ∀ (E : Type) [Field E] (p : F →+* E) (x : Fin 3 → E),
      p c + (∑ i, p (b i) * x i ^ 2) = 0 → P E p) : Over P c b := by
  intro N _ good y
  apply good y
  intro E _ j _
  obtain ⟨x,hx⟩ := value_on_model c b (j.comp Polynomial.C)
  exact h E _ x hx

theorem pair_ne {b : Fin n → F} (h : ∀ i, b i ≠ 0) : ∀ i, prefixPlane b i ≠ 0 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [prefixPlane]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp [prefixPlane]
    · simpa [prefixPlane] using h k

theorem tail_pair (b : Fin n → F) : Tail (prefixPlane b) = b := by
  ext i
  simp [Tail,prefixPlane]

variable [CharZero F]

theorem three_pairs {b : Fin 3 → F} (hb : ∀ i, b i ≠ 0) (c : F)
    (h : ∀ (E : Type) [Field E] (p : F →+* E) (x : Fin 3 → E),
      p c + (∑ i, p (b i) * x i ^ 2) = 0 → P E p) :
    On P c (prefixPlane (prefixPlane (prefixPlane b))) := by
  refine peel_cylinder _ _ (pair_ne (pair_ne (pair_ne hb))) (by simp [prefixPlane]) ?_
  rw [tail_pair]
  refine peel_cylinder _ _ (pair_ne (pair_ne hb)) (by simp [prefixPlane]) ?_
  rw [tail_pair]
  refine peel _ _ (pair_ne hb) (by simp [prefixPlane]) ?_
  rw [tail_pair]
  exact first_pair c h

theorem nine {a : Fin 9 → F} {b : Fin 3 → F} (hb : ∀ i, b i ≠ 0)
    (s : SplitsThree (m:=2) a b) (c : F)
    (h : ∀ (E : Type) [Field E] (p : F →+* E) (x : Fin 3 → E),
      p c + (∑ i, p (b i) * x i ^ 2) = 0 → P E p) :
    On P c a := by
  let := invertibleOfNonzero (two_ne_zero (α:=F))
  let H := QuadraticMap.IsometryEquiv.refl (Kap15.PfTenKNWittSplitting.hyperbolicPlane F)
  let v := (pairIso (prefixPlane (prefixPlane b))).trans
    (((pairIso (prefixPlane b)).prod H).trans (((pairIso b).prod H).prod H))
  obtain ⟨u⟩ := s
  let e := modelOfIsometry c (u.trans v.symm)
  exact Generates.iso (three_pairs hb c h) e.toRingEquiv (RingHom.ext fun x => e.commutes x)

#print axioms value_on_model
#print axioms three_pairs
#print axioms nine
end H4.Tower.Eight
end
