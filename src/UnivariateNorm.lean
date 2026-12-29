import NormDescent

/-!
# A univariate norm descent

For a binary norm y²+b(X)x² with deg b ≤ 2 and no affine zeros with
x=1, a multiplier is a constant modulo norms or has odd order at a
prime where the binary residue is anisotropic. A split factor p is
replaced by (r² + b)/p, where r is the reduced square root modulo p.
-/

namespace Kap15.Subform
open Polynomial
variable {K : Type*} [Field K] {p b d : K[X]}

theorem split_remainder (hp : Prime p) (hi : ¬ InertAt p b) :
    ∃ r : K[X], r.natDegree < p.natDegree ∧ p ∣ r^2+b := by
  classical
  unfold InertAt at hi
  push Not at hi
  obtain ⟨x,y,hxy,hne⟩ := hi
  have hx : ¬p ∣ x := by
    intro hx
    have h : p ∣ y^2 := by
      simpa using dvd_sub hxy (dvd_mul_of_dvd_right (dvd_pow hx (by decide : (2:ℕ) ≠ 0)) b)
    exact hne hx (hp.dvd_of_dvd_pow h)
  obtain ⟨u,v,hu⟩ := hp.coprime_iff_not_dvd.mpr hx
  obtain ⟨t,ht⟩ := hxy
  let r := y*v % p
  have hr : p*(y*v / p)+r = y*v := EuclideanDomain.div_add_mod _ _
  refine ⟨r,natDegree_mod_lt _ hp.irreducible.natDegree_pos.ne',
    v^2*t+b*u*(1+v*x)-(y*v / p)*(y*v+r),?_⟩
  linear_combination v^2*ht - b*(1+v*x)*hu + (y*v+r)*hr

theorem lower_split_factor (hb : b.natDegree ≤ 2)
    (hn : ∀ t r : K, r^2 + b.eval t ≠ 0) (hp : Prime p) (hi : ¬InertAt p b) :
    ∃ f : K[X], f ≠ 0 ∧ f.natDegree < p.natDegree ∧ ToNorm b p f := by
  obtain ⟨r,hr,f,hf⟩ := split_remainder hp hi
  have hval (t : K) : (r^2 + b).eval t ≠ 0 := by
    rw [eval_add, eval_pow]; exact hn _ _
  have hf₀ : f ≠ 0 := by
    intro hz
    apply hval 0
    rw [hf,hz,mul_zero,eval_zero]
  have hp₂ : 1 < p.natDegree := by
    have hpos := hp.irreducible.natDegree_pos
    by_contra! he
    have hdeg : p.degree = 1 := by rw [degree_eq_natDegree hp.ne_zero,show p.natDegree = 1 by omega]; rfl
    obtain ⟨t,ht⟩ := exists_root_of_degree_eq_one hdeg
    apply hval t
    rw [hf, eval_mul, show p.eval t = 0 from ht, zero_mul]
  have hdeg := natDegree_add_le (r^2) b
  have hpow : (r^2).natDegree ≤ 2 * r.natDegree := natDegree_pow_le
  rw [hf,natDegree_mul hp.ne_zero hf₀] at hdeg
  refine ⟨f,hf₀,by omega,1,r,p,hp.ne_zero,?_⟩
  rw [one_pow,mul_one,hf]; ring

/-- We select a nonzero representative of least degree. Every prime in it
is simple and has anisotropic residue. -/
theorem norm_or_prime (hb : b.natDegree ≤ 2)
    (hn : ∀ t r : K, r^2 + b.eval t ≠ 0) (hd : d ≠ 0) :
    (∃ c : K, c ≠ 0 ∧ ToNorm b d (C c)) ∨
    ∃ p : K[X], Prime p ∧ InertAt p b ∧ OddAt p d := by
  classical
  let S : Set K[X] := {e | e ≠ 0 ∧ ToNorm b d e}
  have hS : S.Nonempty := ⟨d,hd,ToNorm.refl b d⟩
  obtain ⟨e,⟨he₀,he⟩,hmin⟩ := (measure (fun f : K[X] => f.natDegree)).wf.has_min S hS
  change ∀ g : K[X], g ∈ S → ¬ g.natDegree < e.natDegree at hmin
  by_cases hc : e.natDegree = 0
  · left
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp hc
    rw [← hc] at he₀ he
    exact ⟨c,fun hz => he₀ (by rw [hz,map_zero]),he⟩
  right
  obtain ⟨p,hp,⟨k,hk⟩⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos e (Nat.pos_of_ne_zero hc)) he₀
  have hp' := hp.prime
  have hpos := hp.natDegree_pos
  have hk₀ : k ≠ 0 := by intro hz; exact he₀ (by rw [hk,hz,mul_zero])
  rw [hk] at he hmin
  have hpk : ¬p ∣ k := by
    rintro ⟨l,hl⟩
    have hl₀ : l ≠ 0 := by intro hz; exact hk₀ (by rw [hl,hz,mul_zero])
    have hpl : ToNorm b (p*k) l := by
      rw [hl,←mul_assoc,←sq]; exact ToNorm.remove_square hp.ne_zero
    apply hmin l ⟨hl₀,he.trans hpl⟩
    rw [natDegree_mul hp.ne_zero hk₀,hl,natDegree_mul hp.ne_zero hl₀]
    omega
  have hi : InertAt p b := by
    by_contra hi
    obtain ⟨f,hf₀,hf,hpf⟩ := lower_split_factor hb hn hp' hi
    apply hmin (f*k) ⟨mul_ne_zero hf₀ hk₀,he.trans (hpf.scale k)⟩
    rw [natDegree_mul hp.ne_zero hk₀,natDegree_mul hf₀ hk₀]
    omega
  exact ⟨p,hp',hi,OddAt.pullback hp' hi he ⟨1,1,k,one_ne_zero,one_ne_zero,hpk,by ring⟩⟩

end Kap15.Subform
