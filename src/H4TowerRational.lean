import H4TowerPencil
import H4TowerSmall

/-! # H4 の一変数射影と Index.lean の多変数の関数体の照合

`Index.mvPoly_pencil_induction` の体の同型・変数の順序を再利用する。
係数をこの同型で移すと、余次元 2 の消滅の試験は同じものである。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Kap15.H4Coordinates.Cuts.Pencil
open Index Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 630000

variable {F K : Type} [Field F] [Field K] {n k : ℕ}

def modelChange (e : F ≃+* K) (c : F) (b : Fin n → F) :
    Model c b ≃+* Model (e c) (e ∘ b) := by
  refine Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv _ e) ?_
  rw [Ideal.map_span,Set.image_singleton]
  congr 2
  change quad _ _ = MvPolynomial.mapEquiv _ e _
  simp only [MvPolynomial.mapEquiv_apply,quad,map_add,map_sum,map_mul,map_pow,
    MvPolynomial.map_C,MvPolynomial.map_X,RingEquiv.coe_toRingHom,Function.comp_apply]

abbrev Clear (m : ℤ) (c : F) (b : Fin n → F) :=
  AffineTwoZeroAt m (Spec (.of (Model c b)))

theorem clear_change {m : ℤ} {c : F} {b : Fin n → F}
    {d : K} {w : Fin n → K} (e : F ≃+* K) (ec : e c = d) (eb : e ∘ b = w)
    (h : Clear m d w) : Clear m c b := by
  subst d w
  exact affineTwo_of_equiv (modelChange e c b) h

theorem rational_zero (K : Type) [Field K] :
    Function.Bijective (algebraMap K (Rational K 0)) := by
  let R := MvPolynomial (Fin 0) K
  let L := FractionRing R
  have hK_eq : Function.Bijective (algebraMap K L) := by
    refine ⟨(algebraMap K L).injective, fun z => ?_⟩
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) z
    let e0 := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
    have hp : p = MvPolynomial.C (e0 p) := by
      apply e0.injective
      change e0 p = e0 (algebraMap K R (e0 p))
      rw [AlgEquiv.commutes]; rfl
    have hq : (q : R) = MvPolynomial.C (e0 q) := by
      apply e0.injective
      change e0 q = e0 (algebraMap K R (e0 q))
      rw [AlgEquiv.commutes]; rfl
    have hq0 : e0 q ≠ 0 := by
      intro h0
      apply nonZeroDivisors.ne_zero q.2
      rw [hq, h0, map_zero]
    refine ⟨e0 p / e0 q, ?_⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hq0)]
    change algebraMap R L (MvPolynomial.C (e0 p)) = z * algebraMap R L (MvPolynomial.C (e0 q))
    rw [← hq, ← hp, hpq]
  exact hK_eq

abbrev stageValue (c b : F) : RatFunc F :=
  algebraMap F (RatFunc F) b * RatFunc.X ^ 2 + algebraMap F (RatFunc F) c

theorem switch_value (a : K) (c : Fin (k+1) → K) :
    fracMvPolySuccEquiv k K (diagonalValue a c) =
      diagonalValue (stageValue a (c 0)) (fun i => algebraMap K (RatFunc K) (c i.succ)) := by
  let S := RatFunc K
  let a' : S := algebraMap K S (c 0) * RatFunc.X ^ 2 + algebraMap K S a
  let c' : Fin k → S := fun i => algebraMap K S (c i.succ)
  let Rk := MvPolynomial (Fin k) S
  let Lk := FractionRing Rk
  let R := MvPolynomial (Fin (k + 1)) K
  let L := FractionRing R
  let eL : L ≃ₐ[K] Lk := fracMvPolySuccEquiv k K
  letI : IsScalarTower K S Lk := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hδ_map : eL (algebraMap K L a +
      ∑ i : Fin (k + 1), algebraMap K L (c i) * (algebraMap R L (MvPolynomial.X i)) ^ 2) =
    algebraMap S Lk a' +
      ∑ i : Fin k, algebraMap S Lk (c' i) * (algebraMap Rk Lk (MvPolynomial.X i)) ^ 2 := by
    rw [Fin.sum_univ_succ, map_add, map_add, map_sum, eL.commutes, map_mul, map_pow,
      eL.commutes, fracMvPolySuccEquiv_X_zero]
    have htail : ∀ i : Fin k,
        eL (algebraMap K L (c i.succ) * (algebraMap R L (MvPolynomial.X i.succ)) ^ 2) =
          algebraMap S Lk (c' i) * (algebraMap Rk Lk (MvPolynomial.X i)) ^ 2 := by
      intro i
      rw [map_mul, map_pow, eL.commutes, fracMvPolySuccEquiv_X_succ]
      rfl
    simp_rw [htail]
    simp only [a', map_add, map_mul, map_pow]
    change algebraMap K Lk a + (algebraMap K Lk (c 0) * algebraMap S Lk RatFunc.X ^ 2 + _) =
      algebraMap S Lk (algebraMap K S (c 0)) * algebraMap S Lk RatFunc.X ^ 2 +
        algebraMap S Lk (algebraMap K S a) + _
    simp only [← IsScalarTower.algebraMap_apply K S Lk]
    ring
  exact hδ_map

theorem reduce_rat [CharZero K] (c : K) (b : Fin (n+6) → K) (hb : ∀ i, b i ≠ 0)
    {m : ℤ} (h : Clear m (stageValue c (b 0)) (algebraMap K (RatFunc K) ∘ tail b)) :
    Clear m c b := by
  apply reduce_one c b hb
  let e : FractionRing K[X] ≃+* RatFunc K :=
    IsFractionRing.ringEquivOfRingEquiv (RingEquiv.refl K[X])
  refine clear_change e ?_ ?_ h
  · simp only [e,IsFractionRing.ringEquivOfRingEquiv_algebraMap,RingEquiv.refl_apply,
      map_add,map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
    rw [add_comm]
    rfl
  · funext i
    simp only [e,Function.comp_apply,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      RingEquiv.refl_apply,RatFunc.algebraMap_C]
    rfl

#print axioms modelChange
#print axioms switch_value
#print axioms reduce_rat
end Kap15.H4Coordinates.Cuts.Pencil
end
