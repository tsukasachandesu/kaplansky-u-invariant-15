import DirtyConic
import BinaryRep

/-!
# Removing all common prime divisors on the affine conic

The argument minimizes the degree of the multiplier. At a common zero
above a split or ramified prime one multiplies by a small conjugate
scalar before cancelling that prime.
-/

namespace Kap15.Subform
open Polynomial
variable {K : Type} [Field K] {n : ℕ} {a U V : Fin n → K[X]} {b p : K[X]}

theorem lower_rep (hb : b.natDegree ≤ 2) (hn : ∀ t r : K, r^2 + b.eval t ≠ 0)
    (hp : Prime p) (hd : ∀ i j, p ∣ mixed b U V i j) (h : BinaryRep a b U V) :
    ∃ U' V' : Fin n → K[X], BinaryRep a b U' V' ∧ (Q a V').natDegree < (Q a V).natDegree := by
  rcases bad_divisor hp hd with ⟨hu,hv⟩ | ⟨r,hr,hpr,hu,hv⟩
  · choose u eu using hu
    choose v ev using hv
    have eu' : U = fun i => p * u i := funext eu
    have ev' : V = fun i => p * v i := funext ev
    rw [eu',ev'] at h
    have hg := h.unscale hp.ne_zero
    refine ⟨u,v,hg,?_⟩
    rw [ev',Qmul,natDegree_mul (pow_ne_zero _ hp.ne_zero) hg.nz,natDegree_pow]
    have := hp.irreducible.natDegree_pos
    omega
  · choose u eu using hu
    choose v ev using hv
    obtain ⟨hnr,hl⟩ := small_norm hb hn hp hr hpr
    obtain ⟨hg,he⟩ := h.multiply hnr
    rw [funext eu,funext ev] at hg
    have hg' := hg.unscale hp.ne_zero
    refine ⟨u,v,hg',?_⟩
    rw [funext ev,Qmul] at he
    have hm := congrArg Polynomial.natDegree he
    rw [natDegree_mul (pow_ne_zero _ hp.ne_zero) hg'.nz,natDegree_mul hnr h.nz,
      natDegree_pow] at hm
    omega

theorem clean_conic (hb : b.natDegree ≤ 2) (hn : ∀ t r : K, r^2 + b.eval t ≠ 0)
    (h : BinaryRep a b U V) :
    ∃ u v : Fin n → K[X], BinaryRep a b u v ∧ Clean b u v := by
  classical
  let S : Set K[X] := {d | ∃ u v, BinaryRep a b u v ∧ Q a v = d}
  have hh : S.Nonempty := ⟨_,U,V,h,rfl⟩
  obtain ⟨_,⟨u,v,hg,rfl⟩,hmin⟩ := (measure (fun f : K[X] => f.natDegree)).wf.has_min S hh
  refine ⟨u,v,hg,?_⟩
  intro p hp
  by_contra! hd
  obtain ⟨u',v',hg',hlt⟩ := lower_rep hb hn hp hd hg
  exact hmin _ ⟨u',v',hg',rfl⟩ hlt

end Kap15.Subform
