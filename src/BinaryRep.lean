import Weighted

/-!
# Polynomial presentations of a point on a quadratic extension

A representation can be multiplied by a quadratic scalar and then
divided by a common polynomial factor. Its multiplier changes by a norm.
-/

namespace Kap15.Subform
variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
variable {a U V : Fin n → R} {b : R}

structure BinaryRep (a : Fin n → R) (b : R) (U V : Fin n → R) : Prop where
  nz : Q a V ≠ 0
  norm : Q a U = b * Q a V
  orth : B a U V = 0

omit [IsDomain R] in
theorem BinaryRep.map {S : Type} [CommRing S] (h : BinaryRep a b U V)
    (j : R →+* S) (hj : Function.Injective j) :
    BinaryRep (fun i => j (a i)) (j b) (fun i => j (U i)) (fun i => j (V i)) := by
  constructor
  · rw [←Qmap]
    exact (map_ne_zero_iff j hj).mpr h.nz
  · rw [←Qmap,←Qmap,h.norm,map_mul]
  · rw [←Bmap,h.orth,map_zero]

omit [IsDomain R] in
theorem BinaryRep.of_map {S : Type} [CommRing S] (j : R →+* S)
    (hj : Function.Injective j)
    (h : BinaryRep (fun i => j (a i)) (j b) (fun i => j (U i)) (fun i => j (V i))) :
    BinaryRep a b U V := by
  obtain ⟨hn,he,ho⟩ := h
  rw [←Qmap] at hn
  rw [←Qmap,←Qmap,←map_mul] at he
  rw [←Bmap] at ho
  exact ⟨fun e => hn (by rw [e,map_zero]),hj he,hj (ho.trans (map_zero j).symm)⟩

theorem BinaryRep.scale (h : BinaryRep a b U V) (c : R) (hc : c ≠ 0) :
    BinaryRep a b (fun i => c * U i) (fun i => c * V i) := by
  constructor
  · rw [Qmul];exact mul_ne_zero (pow_ne_zero _ hc) h.nz
  · rw [Qmul,Qmul,h.norm];ring
  · rw [Bmul,Bsym,Bmul,Bsym a V U,h.orth];ring

theorem BinaryRep.unscale {c : R}
    (h : BinaryRep a b (fun i => c * U i) (fun i => c * V i)) (hc : c ≠ 0) :
    BinaryRep a b U V := by
  obtain ⟨hn,he,ho⟩ := h
  rw [Qmul] at hn
  rw [Qmul,Qmul,mul_left_comm b] at he
  rw [Bmul,Bsym,Bmul,Bsym a V U] at ho
  exact ⟨right_ne_zero_of_mul hn,mul_left_cancel₀ (pow_ne_zero _ hc) he,
    (mul_eq_zero.mp ((mul_eq_zero.mp ho).resolve_left hc)).resolve_left hc⟩

theorem BinaryRep.multiply (h : BinaryRep a b U V) {r : R} (hr : r^2 + b ≠ 0) :
    BinaryRep a b (fun i => r * U i - (-b) * V i) (fun i => r * V i - 1 * U i) ∧
    Q a (fun i => r * V i - 1 * U i) = (r^2 + b) * Q a V := by
  have hv : Q a (fun i => r * V i - 1 * U i) = (r^2 + b) * Q a V := by
    rw [Qline,Bsym a V U,h.orth,h.norm];ring
  refine ⟨⟨by rw [hv];exact mul_ne_zero hr h.nz,?_,?_⟩,hv⟩
  · rw [hv,Qline,h.orth,h.norm];ring
  · rw [Bline,Bsym a _ V,Bline,Bsym a (fun i => r * U i - (-b) * V i) U,Bline,Bsym a V U,h.orth,Bself,Bself,h.norm]
    ring

end Kap15.Subform
