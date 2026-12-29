import Mathlib

/-!
# Odd degree descent for the curve argument

Reused with credit from the locally supplied LTS proof by @xdaybreakerx,
tmp/kap15/Q9class.lean, namespace PfTenKNSpringer. Only the independent
odd-degree descent section is used. Namespace changed to avoid collisions.
-/

namespace Kap15.Curve.Springer

open Polynomial
open scoped Polynomial

private theorem odd_natDegree_has_odd_irreducible_factor {F : Type*} [Field F]
    (p : F[X]) (h : Odd p.natDegree) :
    ∃ r : F[X], Irreducible r ∧ Odd r.natDegree ∧ r ∣ p := by
  generalize hn : p.natDegree = n at h
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hp : Irreducible p
    · exact ⟨p, hp, hn ▸ h, dvd_rfl⟩
    have hpdeg : p.natDegree ≠ 0 := by have := Nat.odd_iff.mp h; omega
    have hpu : ¬ IsUnit p := fun hu => hpdeg (natDegree_eq_zero_of_isUnit hu)
    rw [irreducible_iff, not_and_or] at hp
    rcases hp with hu | hp
    · exact (hpu (not_not.mp hu)).elim
    push Not at hp
    obtain ⟨a, b, rfl, ha, hb⟩ := hp
    have hab : a * b ≠ 0 := fun hz => hpdeg (by simp [hz])
    have han : a ≠ 0 := fun hz => hab (by simp [hz])
    have hbn : b ≠ 0 := fun hz => hab (by simp [hz])
    have ha0 : 0 < a.natDegree := by
      by_contra! hle
      apply ha
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hz
        exact han (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle), hz, C_0])))
    have hb0 : 0 < b.natDegree := by
      by_contra! hle
      apply hb
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hz
        exact hbn (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle), hz, C_0])))
    rw [natDegree_mul han hbn] at hn
    by_cases hoa : Odd a.natDegree
    · obtain ⟨r, hr, hor, hd⟩ := ih a.natDegree (by omega) a rfl hoa
      exact ⟨r, hr, hor, hd.trans (dvd_mul_right a b)⟩
    · have hob : Odd b.natDegree := by
        have hm := Nat.odd_iff.mp h
        rw [Nat.odd_iff] at hoa ⊢
        omega
      obtain ⟨r, hr, hor, hd⟩ := ih b.natDegree (by omega) b rfl hob
      exact ⟨r, hr, hor, hd.trans (dvd_mul_left b a)⟩

theorem natDegree_diagonal_sum {F I : Type*} [Field F] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (y : I → F[X]) (j : I) (hj : y j ≠ 0)
    (hmax : ∀ i, (y i).natDegree ≤ (y j).natDegree) :
    (∑ i, C (a i) * y i ^ 2).natDegree = 2 * (y j).natDegree ∧
      (∑ i, C (a i) * y i ^ 2) ≠ 0 := by
  classical
  let d := (y j).natDegree
  let z := fun i => (y i).coeff d
  have hcoeff (i : I) : (C (a i) * y i ^ 2).coeff (2 * d) = a i * z i ^ 2 := by
    rw [coeff_C_mul]
    rcases (hmax i).lt_or_eq with hlt | heq
    · have hsquare : (y i ^ 2).natDegree < 2 * d :=
        natDegree_pow_le.trans_lt (by dsimp [d] at *; omega)
      have hz : z i = 0 := coeff_eq_zero_of_natDegree_lt hlt
      simp only [coeff_eq_zero_of_natDegree_lt hsquare, hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · simp only [z, d, ← heq, coeff_pow_mul_natDegree, coeff_natDegree]
  have hleading : (∑ i, C (a i) * y i ^ 2).coeff (2 * d) ≠ 0 := by
    rw [finsetSum_coeff]
    simp only [hcoeff]
    intro hz
    have hc := congrFun (ha z hz) j
    exact (leadingCoeff_ne_zero.mpr hj) hc
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ hleading, fun h => hleading (by simp [h])⟩
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans
    (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (hmax i)))

/-- Polynomial form of Springer's odd-degree theorem. -/
theorem dvd_coordinates_of_odd_irreducible {F I : Type*} [Field F] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (p : F[X]) (hp : Irreducible p) (hodd : Odd p.natDegree)
    (x : I → F[X]) (hx : p ∣ ∑ i, C (a i) * x i ^ 2) :
    ∀ i, p ∣ x i := by
  classical
  by_contra! hfail
  let W (n : ℕ) : Prop :=
    ∃ (p : F[X]) (x : I → F[X]), p.natDegree = n ∧ Irreducible p ∧ Odd n ∧
      (p ∣ ∑ i, C (a i) * x i ^ 2) ∧ ∃ j, ¬ p ∣ x j
  have hex : ∃ n, W n := ⟨_, p, x, rfl, hp, hodd, hx, hfail⟩
  obtain ⟨p, x, hdeg, hp, hodd, hx, j, hj⟩ := Nat.find_spec hex
  have hp0 : p.natDegree ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
  let y (i : I) := x i % p
  have hydeg (i : I) : (y i).natDegree < p.natDegree := natDegree_mod_lt _ hp0
  have hyj : ¬ p ∣ y j := fun h => hj ((EuclideanDomain.dvd_mod_iff dvd_rfl).mp h)
  have hy : p ∣ ∑ i, C (a i) * y i ^ 2 := by
    let f := AdjoinRoot.mk p
    have hf (i : I) : f (y i) = f (x i) := by
      have h := congrArg f (EuclideanDomain.mod_add_div (x i) p)
      simpa only [y, map_add, map_mul, show f p = 0 from AdjoinRoot.mk_eq_zero.mpr dvd_rfl,
        zero_mul, add_zero] using h
    apply AdjoinRoot.mk_eq_zero.mp
    have h0 := AdjoinRoot.mk_eq_zero.mpr hx
    simpa only [f, map_sum, map_mul, map_pow, hf] using h0
  let g := Finset.univ.gcd y
  have hg (i : I) : g ∣ y i := Finset.gcd_dvd (Finset.mem_univ i)
  have hg0 : g ≠ 0 := fun h => hyj (by rw [show y j = 0 by simpa [h] using hg j]; exact dvd_zero _)
  have hpg : ¬ p ∣ g := fun h => hyj (h.trans (hg j))
  choose z hz using hg
  have hprimitive (r : F[X]) (hr : Irreducible r) : ∃ i, ¬ r ∣ z i := by
    by_contra! hn
    have hd : g * r ∣ g := Finset.dvd_gcd fun i _ => by
      rw [hz]
      exact mul_dvd_mul_left g (hn i)
    have hgr := natDegree_le_of_dvd hd hg0
    rw [natDegree_mul hg0 hr.ne_zero] at hgr
    have hzdeg : r.natDegree = 0 := by omega
    exact hr.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hr.ne_zero, hzdeg]
      rfl))
  have hzd (i : I) : (z i).natDegree < p.natDegree := by
    by_cases h0 : z i = 0
    · simp [h0, Nat.pos_of_ne_zero hp0]
    · have h := hydeg i
      rw [hz, natDegree_mul hg0 h0] at h
      omega
  have hscale :
      (∑ i, C (a i) * y i ^ 2) = g ^ 2 * (∑ i, C (a i) * z i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz]
    ring
  have hprime := irreducible_iff_prime.mp hp
  have hpq : p ∣ ∑ i, C (a i) * z i ^ 2 := by
    rw [hscale] at hy
    exact (hprime.dvd_mul.mp hy).resolve_left (fun h => hpg (hprime.dvd_of_dvd_pow h))
  have hzj : z j ≠ 0 := fun h => hyj (by simp [hz j, h])
  obtain ⟨k, hk, hmax⟩ := (Finset.univ.filter fun i => z i ≠ 0).exists_max_image
    (fun i => (z i).natDegree) ⟨j, by simp [hzj]⟩
  have hdegmax (i : I) : (z i).natDegree ≤ (z k).natDegree := by
    by_cases h0 : z i = 0
    · simp [h0]
    · exact hmax i (by simp [h0])
  obtain ⟨heven, hq0⟩ := natDegree_diagonal_sum a ha z k (Finset.mem_filter.mp hk).2 hdegmax
  obtain ⟨f, hf⟩ := hpq
  have hf0 : f ≠ 0 := fun h => hq0 (by simp [hf, h])
  have hsum : p.natDegree + f.natDegree = 2 * (z k).natDegree := by
    rw [← natDegree_mul hp.ne_zero hf0, ← hf, heven]
  have hfd : f.natDegree < p.natDegree := by
    have hklt := hzd k
    omega
  have hfodd : Odd f.natDegree := by
    rw [Nat.odd_iff] at *
    omega
  obtain ⟨r, hr, hrodd, hrf⟩ := odd_natDegree_has_odd_irreducible_factor f hfodd
  have hrd : r.natDegree < Nat.find hex := (natDegree_le_of_dvd hrf hf0).trans_lt (hdeg ▸ hfd)
  apply Nat.find_min hex hrd
  exact ⟨r, z, rfl, hr, hrodd, hf ▸ hrf.trans (dvd_mul_left f p), hprimitive r hr⟩

/-- A diagonal form anisotropic over a field remains anisotropic over the
simple extension defined by an irreducible polynomial of odd degree. -/
theorem anisotropic_adjoinRoot_of_odd_degree {F I : Type*} [Field F] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (p : F[X]) (hp : Irreducible p) (hodd : Odd p.natDegree)
    (x : I → AdjoinRoot p)
    (hx : (∑ i, AdjoinRoot.of p (a i) * x i ^ 2) = 0) :
    x = 0 := by
  choose y hy using fun i => AdjoinRoot.mk_surjective (g := p) (x i)
  have hd : p ∣ ∑ i, C (a i) * y i ^ 2 := by
    apply AdjoinRoot.mk_eq_zero.mp
    have hC (c : F) : AdjoinRoot.mk p (C c) = AdjoinRoot.of p c := rfl
    simpa only [map_sum, map_mul, map_pow, hC, hy] using hx
  funext i
  rw [Pi.zero_apply, ← hy i]
  exact AdjoinRoot.mk_eq_zero.mpr (dvd_coordinates_of_odd_irreducible a ha p hp hodd y hd i)

open IntermediateField
open scoped IntermediateField

/-- Transfer the simple-extension result from the polynomial quotient to the
subfield generated by an integral element. -/
theorem anisotropic_adjoin_simple_of_odd_degree {F E I : Type*}
    [Field F] [Field E] [Algebra F E] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (α : E) (hint : IsIntegral F α) (hodd : Odd (Module.finrank F F⟮α⟯))
    (x : I → F⟮α⟯) (hx : (∑ i, algebraMap F F⟮α⟯ (a i) * x i ^ 2) = 0) :
    x = 0 := by
  let e := (adjoinRootEquivAdjoin F hint).symm
  have hv : (∑ i, AdjoinRoot.of (minpoly F α) (a i) * e (x i) ^ 2) = 0 := by
    have hcoef (r : F) : e (algebraMap F F⟮α⟯ r) = AdjoinRoot.of (minpoly F α) r :=
      e.commutes r
    simpa only [map_sum, map_mul, map_pow, map_zero, hcoef] using congrArg e hx
  have hdeg : Odd (minpoly F α).natDegree := (adjoin.finrank hint) ▸ hodd
  have hzero := anisotropic_adjoinRoot_of_odd_degree a ha _ (minpoly.irreducible hint) hdeg _ hv
  funext i
  apply e.injective
  simpa only [Pi.zero_apply, map_zero] using congrFun hzero i

universe u

/-- Springer’s theorem for diagonal forms over arbitrary finite odd-degree
field extensions, obtained by repeatedly adjoining one element. -/
theorem anisotropic_of_odd_finrank {F E : Type u} {I : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Fintype I]
    (a : I → F) (ha : ∀ x : I → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hodd : Odd (Module.finrank F E))
    (x : I → E) (hx : (∑ i, algebraMap F E (a i) * x i ^ 2) = 0) :
    x = 0 := by
  generalize hn : Module.finrank F E = n at hodd
  induction n using Nat.strong_induction_on generalizing F E with
  | h n ih =>
    by_cases hbot : (⊥ : IntermediateField F E) = ⊤
    · have lifts (i : I) : ∃ c : F, algebraMap F E c = x i :=
        IntermediateField.mem_bot.mp (hbot.symm ▸ IntermediateField.mem_top)
      choose y hy using lifts
      have h0 : (∑ i, a i * y i ^ 2) = 0 := by
        apply (algebraMap F E).injective
        simpa only [map_sum, map_mul, map_pow, map_zero, hy] using hx
      obtain rfl := ha y h0
      funext i
      simpa only [Pi.zero_apply, map_zero] using (hy i).symm
    · obtain ⟨α, hα⟩ : ∃ α : E, α ∉ (⊥ : IntermediateField F E) := by
        by_contra! h
        exact hbot (eq_top_iff.mpr fun α _ => h α)
      let K := F⟮α⟯
      have hK : K ≠ ⊥ := fun h => hα (h ▸ mem_adjoin_simple_self F α)
      have hdim : 1 < Module.finrank F K := by
        have hne : Module.finrank F K ≠ 1 := mt IntermediateField.finrank_eq_one_iff.mp hK
        have hpos : 0 < Module.finrank F K := Module.finrank_pos
        omega
      let _ : FiniteDimensional K E := FiniteDimensional.right F K E
      have htower : Module.finrank F K * Module.finrank K E = n :=
        (Module.finrank_mul_finrank F K E).trans hn
      have hord := Nat.odd_mul.mp (htower.symm ▸ hodd)
      have hlt : Module.finrank K E < n := by
        rw [← htower]
        simpa only [one_mul] using
          (mul_lt_mul_of_pos_right hdim (Module.finrank_pos : 0 < Module.finrank K E))
      have hka : ∀ z : I → K, (∑ i, algebraMap F K (a i) * z i ^ 2) = 0 → z = 0 :=
        anisotropic_adjoin_simple_of_odd_degree a ha α (Algebra.IsIntegral.isIntegral α) hord.1
      have hxe : (∑ i, algebraMap K E (algebraMap F K (a i)) * x i ^ 2) = 0 := by
        simpa only [← IsScalarTower.algebraMap_apply F K E] using hx
      exact ih (Module.finrank K E) hlt (fun i => algebraMap F K (a i)) hka x hxe rfl hord.2


end Kap15.Curve.Springer
