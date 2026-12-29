import ThreePlane

/-!
# Odd scaling forces a three-plane in the residue

Consider a constant diagonal form q containing a scalar multiple of a
constant form r of rank at least five. If the scalar is a square times
an irreducible p, reduce the graph of this embedding at p. The source
r embeds into q up to a nonzero constant by specialization, so either
outcome of the dimension argument supplies a three-plane in q.
-/

namespace Kap15.Subform
open Polynomial
variable {m n : ℕ} {K E : Type} [Field K] [Field E]

theorem graph_norm {R : Type} [CommRing R] [IsDomain R]
    {a : Fin n → R} {b : Fin m → R} {W : Fin m → Fin n → R}
    {U : Fin m → Fin n → R} {V : Fin m → Fin m → R} {s p : R}
    (hs : s ≠ 0) (hg : Gram a W (fun i => s^2*p*b i))
    (h : ∀ i, combine W (V i) = s • U i) (x : Fin m → R) :
    Q a (combine U x) = p * Q b (combine V x) := by
  have he := hg.combine_Q (combine V x)
  rw [combine_eq h] at he
  have hq : Q a (s • combine U x) = s^2 * Q a (combine U x) := Qmul a _ _
  rw [hq] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hs)
  rw [he]
  simp only [Q,Finset.mul_sum,mul_assoc]

theorem three_odd_scale [NeZero (2 : E)] {p : K[X]} (hp : p ≠ 0)
    (j : K[X] →+* E) (hj : ∀ z, j z = 0 ↔ p ∣ z)
    (lift : ∀ z : E, ∃ w : K[X], j w = z ∧ w.natDegree < p.natDegree)
    {a : Fin n → K} {b : Fin m → K} (hm : 5 ≤ m)
    {s : K[X]} (hs : s ≠ 0) {W : Fin m → Fin n → K[X]}
    (hg : Gram (fun i => C (a i)) W (fun i => s^2*p*C (b i))) :
    Three (fun i => j (C (a i))) ∨ Three (fun i => j (C (b i))) := by
  obtain ⟨U,V,h,hi⟩ := reduce_graph hp j hj lift (combine W) s hs
  let u := combine (fun i k => j (U i k))
  let v := combine (fun i k => j (V i k))
  have norm (x : Fin m → K[X]) := graph_norm hs hg h x
  refine three_graph hm u v hi ?_ ?_
  · intro c
    choose x hx _ using fun i => lift (c i)
    have e := congrArg j (norm x)
    rw [Qmap,map_mul,(hj p).mpr dvd_rfl,zero_mul,combine_map] at e
    simp only [hx] at e
    exact e
  · intro c h₀
    choose x hx _ using fun i => lift (c i)
    obtain ⟨z,hz⟩ := lift_zero (U := U) hj hx h₀
    have e := norm x
    rw [hz] at e
    have hq : Q (fun i => C (a i)) (p • z) =
        p^2 * Q (fun i => C (a i)) z := Qmul _ _ _
    rw [hq,sq,mul_assoc] at e
    have hd : p ∣ Q (fun i => C (b i)) (combine (fun i => V i) x) :=
      ⟨_,(mul_left_cancel₀ hp e).symm⟩
    have h' := (hj _).mpr hd
    rw [Qmap,combine_map] at h'
    simp only [hx] at h'
    exact h'

theorem three_by_specialization [Infinite K] [NeZero (2 : E)] {p : K[X]} (hp : p ≠ 0)
    (j : K[X] →+* E) (hj : ∀ z, j z = 0 ↔ p ∣ z)
    (lift : ∀ z : E, ∃ w : K[X], j w = z ∧ w.natDegree < p.natDegree)
    {a : Fin n → K} {b : Fin m → K} (hm : 5 ≤ m) (hb : ∀ i, b i ≠ 0)
    {s : K[X]} (hs : s ≠ 0) {W : Fin m → Fin n → K[X]}
    (hg : Gram (fun i => C (a i)) W (fun i => s^2*p*C (b i))) :
    Three (fun i => j (C (a i))) := by
  rcases three_odd_scale hp j hj lift hm hs hg with h | h
  · exact h
  obtain ⟨t,ht⟩ : ∃ t : K, (s^2*p).eval t ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (pow_ne_zero 2 hs) hp (Polynomial.funext (fun x => by rw [h,eval_zero]))
  let i := j.comp C
  let f := i.comp (evalRingHom t)
  have hc (c : K) : f (C c) = j (C c) := by
    rw [show f (C c) = i ((C c).eval t) from rfl,eval_C]; rfl
  have e := hg.map f
  simp only [map_mul f (s^2*p),hc] at e
  have h₀ : f (s^2*p) ≠ 0 := (map_ne_zero_iff _ i.injective).mpr ht
  exact e.three_of_scale (fun k => (map_ne_zero_iff _ i.injective).mpr (hb k)) h₀ h

end Kap15.Subform
