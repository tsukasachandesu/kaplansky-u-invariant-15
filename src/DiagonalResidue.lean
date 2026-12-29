import Vertical

/-!
# Vertical primes of diagonal affine charts

The generic diagonal sum in at least one free variable is not a square
even after rescaling by a nonzero constant. This also controls the
exceptional coefficient prime dividing the constant term of the chart.
-/

namespace Kap15.Subform

variable {R S : Type*} [CommRing R] [CommRing S] {p b : R} {q : S}

theorem inert_contract (j : R →+* S) (h : ∀ z : R, q ∣ j z ↔ p ∣ z)
    (hi : InertAt q (j b)) : InertAt p b := by
  intro x y he
  have e := (h _).mpr he
  rw [map_add,map_mul,map_pow,map_pow] at e
  obtain ⟨hx,hy⟩ := hi _ _ e
  exact ⟨(h _).mp hx,(h _).mp hy⟩

open Polynomial in
theorem monic_inert {A K : Type*} [CommRing A] [IsDomain A] [Field K] [NeZero (2 : K)]
    (j : A →+* K) (hj : Function.Injective j) {D u : A}
    (hd : ∀ z : K, z^2 ≠ j D) (hu : ∀ z : K, z^2 ≠ -j u)
    (hdu : ∀ z : K, z^2 ≠ -j u * j D)
    {p : A[X]} (hp : Prime p) (hpD : p ∣ X^2-C D) : InertAt p (C u) := by
  let f := mapRingHom j
  let m : A[X] := X^2-C D
  have hmo : m.Monic := monic_X_pow_sub_C _ (by decide)
  have hmf : f m = X^2-C (j D) := by
    change (X^2-C D).map j = _
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
  have hprime : Prime (f m) := hmf.symm ▸
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two hd).prime
  have h (x : A[X]) : f m ∣ f x ↔ m ∣ x := map_dvd_map j hj hmo
  have hm : Prime m := by
    refine ⟨hmo.ne_zero,fun he => hprime.not_isUnit (he.map f),?_⟩
    intro x y hxy
    have hxy' := (h _).mpr hxy
    rw [map_mul] at hxy'
    exact (hprime.dvd_or_dvd hxy').imp (h x).mp (h y).mp
  have hmp : m ∣ p := hp.irreducible.dvd_symm hm.irreducible hpD
  apply inert_contract (q := f m) f (fun z => (h z).trans
    ⟨fun e => hpD.trans e,fun e => hmp.trans e⟩)
  rw [hmf,show f (C u) = C (j u) from map_C j]
  exact quadratic_inert hd hu hdu

open MvPolynomial
variable {F : Type} [Field F] {m : ℕ}

theorem succ_gen (b : Fin (m+1) → F) (c : F) :
    finSuccEquiv F m (gen b c) =
    Polynomial.C (C (b 0)) * Polynomial.X^2 +
      Polynomial.C (gen (fun i : Fin m => b i.succ) c) := by
  have e (x : F) : finSuccEquiv F m (C x) = Polynomial.C (C x) := by
    rw [finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
  unfold gen
  rw [Fin.sum_univ_succ]
  simp only [map_add,map_mul,map_pow,map_sum,e,finSuccEquiv_X_zero,finSuccEquiv_X_succ]
  abel

theorem gen_not_sq [Infinite F] [NeZero (2 : F)] {d : Fin (m+1) → F} {c k : F}
    (hd : ∀ i, d i ≠ 0) (hc : c ≠ 0) (hk : k ≠ 0) (z : Rat F (m+1)) :
    z^2 ≠ algebraMap F (Rat F (m+1)) k *
      algebraMap (Poly F (m+1)) (Rat F (m+1)) (gen d c) := by
  intro he
  let a : Fin 1 → F := fun _ => 1
  have ha : ∀ x, Q a x = 0 → x = 0 := by
    intro x hx
    funext i
    fin_cases i
    simpa [a,Q] using hx
  let w : Fin 0 → Fin 1 → F := Fin.elim0
  have hw : Frame a w := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hr : Rep a w (gen (fun i => k*d i) (k*c)) := by
    refine of_rat (fun _ => z) ?_ (fun i => Fin.elim0 i)
    rw [gen_scale,map_mul]
    rw [show algebraMap (Poly F (m+1)) (Rat F (m+1)) (C k) = algebraMap F (Rat F (m+1)) k from rfl]
    simpa [a,Q] using he
  have h := rep_bound ha hw (fun i => mul_ne_zero hk (hd i)) (mul_ne_zero hk hc) hr
  omega

theorem gen_prime_inert [Infinite F] [NeZero (2 : F)] {b : Fin (m+2) → F} {c u : F}
    (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0)
    (hn : ∀ z : Rat F (m+1), z^2 ≠ -algebraMap F (Rat F (m+1)) u)
    {p : Poly F (m+2)} (hp : Prime p) (he : p ∣ gen b c) : InertAt p (C u) := by
  let e := finSuccEquiv F (m+1)
  let A := Poly F (m+1)
  let K := Rat F (m+1)
  let j := algebraMap A K
  let i := algebraMap F K
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) i.injective
  have hC (x : F) : j (C x) = i x := rfl
  let d := fun i : Fin (m+1) => b i.succ
  let k := -(b 0)⁻¹
  have hk : k ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hb 0))
  let D := C k * gen d c
  have hd : ∀ z : K, z^2 ≠ j D := by
    dsimp only [D]; rw [map_mul,hC]
    exact gen_not_sq (fun l => hb l.succ) hc hk
  have hdu : ∀ z : K, z^2 ≠ -j (C u) * j D := by
    dsimp only [D]
    rw [map_mul,hC,hC,← mul_assoc,← map_neg,← map_mul]
    exact gen_not_sq (fun l => hb l.succ) hc (mul_ne_zero (neg_ne_zero.mpr hu) hk)
  have he' : e p ∣ Polynomial.X^2 - Polynomial.C D := by
    have h : Polynomial.X^2 - Polynomial.C D =
        Polynomial.C (C (b 0)⁻¹) * e (gen b c) := by
      rw [show e (gen b c) = _ from succ_gen b c]
      dsimp only [D,d,k]
      rw [map_mul,map_neg,map_neg,mul_add,← mul_assoc,← map_mul,← map_mul,
        inv_mul_cancel₀ (hb 0),map_one,map_one]
      ring
    rw [h]
    exact dvd_mul_of_dvd_right (map_dvd e he) _
  have hp' : Prime (e p) := (MulEquiv.prime_iff e).mpr hp
  apply inert_contract (q := e p) e.toRingHom (fun _ => map_dvd_iff e)
  have eu : e.toRingHom (C u) = Polynomial.C (C u) := by
    change finSuccEquiv F (m+1) (C u) = _
    rw [finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
  rw [eu]
  exact monic_inert j (IsFractionRing.injective A K) hd hn hdu hp' he'

end Kap15.Subform
