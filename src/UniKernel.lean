import LineSlice

/-! The kernel of evaluation above an injective coefficient map. -/

namespace Kap15
open Polynomial

-- Related statement MO130401Rel.irreducible_relation_dvd.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/mo-130401.R1.H1.lean#L328-L354 (via LTS Wiki)
-- Here the proof follows directly from our constant Bézout identity.
theorem uni_kernel {R L : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field L] (f : R →+* L) (hf : Function.Injective f) (x : L) {p q : R[X]}
    (hp : Irreducible p) (hpx : Polynomial.eval₂ f x p = 0)
    (hqx : Polynomial.eval₂ f x q = 0) : p ∣ q := by
  letI := UniqueFactorizationMonoid.toGCDMonoid R
  have hd : p.natDegree ≠ 0 := by
    intro h
    have e := eq_C_of_natDegree_eq_zero h
    rw [e,eval₂_C] at hpx
    exact hp.ne_zero (e.trans (by rw [(map_eq_zero_iff f hf).mp hpx,map_zero]))
  by_contra h
  obtain ⟨r,u,v,hr,he⟩ := Translate.constant_bezout hp.prime hd h
  have e := congrArg (Polynomial.eval₂ f x) he
  rw [eval₂_add,eval₂_mul,eval₂_mul,hpx,hqx,mul_zero,mul_zero,zero_add,eval₂_C] at e
  exact hr ((map_eq_zero_iff f hf).mp e.symm)

end Kap15
