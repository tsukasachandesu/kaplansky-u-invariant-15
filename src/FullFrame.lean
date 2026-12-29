import PencilPrime

/-!
# Retaining the full orthogonal frame in the subform argument

When a multiplier comes from one parameter we reach equality in the
dimension bound. The norms of the entire frame, including the last
nonconstant one, will be needed for its determinant.
-/

namespace Kap15.Subform
open MvPolynomial
variable {n m r : ℕ}

section Gram
variable {R S : Type*} [CommRing R] [CommRing S]

def Gram (a : Fin n → R) (u : Fin m → Fin n → R) (b : Fin m → R) : Prop :=
  ∀ i j, B a (u i) (u j) = if i = j then b i else 0

theorem Gram.cons {a : Fin n → R} {u : Fin m → Fin n → R} {b : Fin m → R}
    (h : Gram a u b) (v : Fin n → R) {c : R}
    (hv : Q a v = c) (ho : ∀ i, B a v (u i) = 0) :
    Gram a (Fin.cons v u) (Fin.cons c b) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [Bself,hv]
  · simp [ho,Ne.symm (Fin.succ_ne_zero _)]
  · rw [Bsym]; simp [ho]
  · simpa using h _ _

theorem Gram.scale {a : Fin n → R} {u : Fin m → Fin n → R} {b : Fin m → R}
    (h : Gram a u b) (s : R) :
    Gram a (fun i j => s * u i j) (fun i => s^2*b i) := by
  intro i k
  have he : B a (fun j => s*u i j) (fun j => s*u k j) = s^2 * B a (u i) (u k) := by
    simp only [B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he,h]
  split <;> simp

theorem Gram.map {a : Fin n → R} {u : Fin m → Fin n → R} {b : Fin m → R}
    (h : Gram a u b) (j : R →+* S) :
    Gram (fun i => j (a i)) (fun l i => j (u l i)) (fun i => j (b i)) := by
  intro k l
  rw [← Bmap,h,apply_ite j,map_zero]

theorem Gram.determinant {a : Fin n → R} {u : Fin n → Fin n → R} {b : Fin n → R}
    (h : Gram a u b) :
    (Matrix.of u).det^2 * (∏ i, a i) = ∏ i, b i := by
  let M := Matrix.of u
  have he : M * Matrix.diagonal a * M.transpose = Matrix.diagonal b := by
    ext i k
    rw [Matrix.mul_apply,Matrix.diagonal_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,M,Matrix.of_apply]
    simpa only [B,mul_comm (a _)] using h i k
  have eq := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_transpose,
    Matrix.det_diagonal] at eq
  rw [← eq]; change M.det^2 * _ = _
  ring

end Gram

variable {F : Type} [Field F] [Infinite F] [NeZero (2 : F)]

theorem rep_full {a : Fin n → F} (ha : ∀ x, Q a x = 0 → x = 0)
    {w : Fin r → Fin n → F} {b : Fin m → F} {c : F} (hrep : Rep a w (gen b c)) :
    ∃ (z : Fin n → F) (u : Fin m → Fin n → F), Q a z = c ∧ Gram a u b ∧
      (∀ i, B a z (u i) = 0) ∧ (∀ t, B a (w t) z = 0) ∧
      (∀ t i, B a (w t) (u i) = 0) := by
  induction m generalizing r with
  | zero =>
    have h : Rep a w (C c : Poly F 0) := by simpa [gen] using hrep
    obtain ⟨v,hv,hvo⟩ := specialize h
    exact ⟨v,Fin.elim0,hv,fun i => Fin.elim0 i,fun i => Fin.elim0 i,hvo,
      fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨v,hv,hvo,hrep'⟩ := take_one ha hrep
    obtain ⟨z,u,hz,hg,hzu,hz',hu'⟩ := ih hrep'
    refine ⟨z,Fin.cons v u,hz,?_,?_,?_,?_⟩
    · have he : Gram a (Fin.cons v u) (Fin.cons (b 0) (Fin.tail b)) :=
        hg.cons v hv (fun i => by simpa only [Fin.cons_zero] using hu' 0 i)
      rw [Fin.cons_self_tail] at he
      exact he
    · intro i
      cases i using Fin.cases with
      | zero => rw [Bsym]; simpa using hz' 0
      | succ i => simpa using hzu i
    · exact fun t => by simpa using hz' t.succ
    · intro t i
      cases i using Fin.cases with
      | zero => simpa using hvo t
      | succ i => simpa using hu' t.succ i

theorem pair_full {a : Fin n → F} (ha : ∀ x, Q a x = 0 → x = 0)
    {b : Fin m → F} {c l : F}
    (y z : Fin n → Rat F m)
    (hy : Q (fun i => algebraMap F (Rat F m) (a i)) y = algebraMap F (Rat F m) l)
    (hz : Q (fun i => algebraMap F (Rat F m) (a i)) z =
      algebraMap (Poly F m) (Rat F m) (gen b c))
    (ho : B (fun i => algebraMap F (Rat F m) (a i)) y z = 0) :
    ∃ (t : Fin n → F) (u : Fin (m+1) → Fin n → F), Q a t = c ∧
      Gram a u (Fin.cons l b) ∧ (∀ i, B a t (u i) = 0) := by
  let w : Fin 0 → Fin n → F := Fin.elim0
  let A := fun i => algebraMap F (Rat F m) (a i)
  have hrep : Rep a w (C l : Poly F m) := of_rat y hy (fun i => Fin.elim0 i)
  obtain ⟨v,hv,hvo⟩ := specialize hrep
  let V := fun i => algebraMap F (Rat F m) (v i)
  have hA : ∀ x, Q A x = 0 → x = 0 := anisotropic_fractionRing_mvPolynomial m a ha
  have he : Q A y = Q A V := by rw [show Q A y = _ from hy, ← hv, Qmap]
  let W : Fin 0 → Fin n → Rat F m := Fin.elim0
  obtain ⟨z',hz',hvz',_⟩ := move_ortho hA W y z V he ho
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have hrep' : Rep a (Fin.cons v w) (gen b c) := by
    refine of_rat z' (hz'.trans hz) ?_
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hvz'
    | succ j => exact Fin.elim0 j
  obtain ⟨t,u,ht,hg,htu,ht',hu'⟩ := rep_full ha hrep'
  refine ⟨t,Fin.cons v u,ht,hg.cons v hv (fun i => by simpa using hu' 0 i),?_⟩
  intro i
  cases i using Fin.cases with
  | zero => rw [Bsym]; simpa using ht' 0
  | succ i => simpa using htu i

theorem plane_full {a : Fin n → F} (ha : ∀ x, Q a x = 0 → x = 0)
    (b : Fin m → F) (c l : F) {p : Rat F m}
    (hp : p = algebraMap (Poly F m) (Rat F m) (gen b c))
    (u v : Fin n → Rat F m)
    (hu : Q (fun i => algebraMap F (Rat F m) (a i)) u =
        p * Q (fun i => algebraMap F (Rat F m) (a i)) v)
    (ho : B (fun i => algebraMap F (Rat F m) (a i)) u v = 0)
    (x y : Rat F m)
    (hs : Q (fun i => algebraMap F (Rat F m) (a i)) v *
      (y^2 + p * x^2) = algebraMap F (Rat F m) l) :
    ∃ (t : Fin n → F) (w : Fin (m+1) → Fin n → F), Q a t = l*c ∧
      Gram a w (fun i => l*(Fin.cons 1 b : Fin (m+1) → F) i) ∧
      (∀ i, B a t (w i) = 0) := by
  obtain ⟨ht,hu',ho'⟩ := turn hu ho x y
  have ht' := ht.trans hs
  have he : (fun i => l*(Fin.cons 1 b : Fin (m+1) → F) i) = Fin.cons l (fun i => l*b i) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [he]
  apply pair_full ha _ _ ht' _ ho'
  rw [hu',ht',hp,gen_scale,map_mul]
  exact mul_comm _ _

end Kap15.Subform
