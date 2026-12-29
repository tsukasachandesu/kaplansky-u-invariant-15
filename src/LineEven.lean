import NullLine
import NullLeading
import NoPlane

/-!
# Degrees of primitive polynomial null vectors on a line

If the target quadric has no projective line over an odd-degree
extension, a primitive tuple giving a morphism from the projective
line has even degree. Its intersection with a suitable tangent
hyperplane has a reduced isotropic plane at every odd-order prime.
-/

namespace Kap15
open Subform Polynomial
variable {F : Type} [Field F] {n : ℕ} {a : Fin n → F}

theorem Subform.even_of_odd_at {d : F[X]} (hd : d ≠ 0)
    (hp : ∀ p : F[X], Prime p → OddAt p d → Even p.natDegree) : Even d.natDegree := by
  obtain ⟨s,e,hs,he,hse,hfree⟩ := extract_squares hd
  have even : ∀ z : F[X], z ∣ e → Even z.natDegree := by
    intro z
    induction z using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
    | mul u p hu hi ih =>
      intro h
      have hpe : p ∣ e := dvd_of_mul_right_dvd h
      obtain ⟨k,hk⟩ := hpe
      have hpk : ¬p ∣ k := by
        rintro ⟨t,ht⟩
        exact hfree p hi.prime ⟨t,by rw [hk,ht,pow_two,mul_assoc]⟩
      have ho : OddAt p d := ⟨1,s,k,one_ne_zero,hs,hpk,by rw [hse,hk];ring⟩
      rw [natDegree_mul hi.ne_zero hu]
      exact (hp p hi.prime ho).add (ih (dvd_of_mul_left_dvd h))
  rw [hse,pow_two,natDegree_mul (mul_ne_zero hs hs) he,natDegree_mul hs hs]
  exact (show Even (s.natDegree + s.natDegree) from ⟨s.natDegree,rfl⟩).add (even e dvd_rfl)

theorem Subform.even_of_plane
    (hn : ∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K],
      Odd (Module.finrank F K) → NoPlane (fun i => algebraMap F K (a i)))
    {p : F[X]} (hp : Prime p) (plane : ReducedPlane p (fun i => C (a i))) :
    Even p.natDegree := by
  by_contra h
  have ho : Odd p.natDegree := Nat.not_even_iff_odd.mp h
  have : Fact (Irreducible p) := ⟨hp.irreducible⟩
  let K := AdjoinRoot p
  have he : Module.finrank F K = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  have : Module.Finite F K := Module.finite_of_finrank_pos (by rw [he];exact ho.pos)
  obtain ⟨x,y,li,hx,hy,hxy⟩ := plane.at_field (AdjoinRoot.mk p)
    (fun _ => AdjoinRoot.mk_eq_zero)
  simp only [Q,B,AdjoinRoot.mk_C] at hx hy hxy
  exact hn K (he.symm ▸ ho) x y li hx hy hxy

theorem line_even [NeZero (2 : F)] (ha : ∀ i, a i ≠ 0)
    (hn : ∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K],
      Odd (Module.finrank F K) → NoPlane (fun i => algebraMap F K (a i)))
    (y : Fin n → F[X]) (hq : (∑ i, C (a i) * y i ^ 2) = 0)
    (hp : ∀ p : F[X], Irreducible p → ∃ i, ¬p ∣ y i) :
    Even (Finset.univ.sup fun i => (y i).natDegree) := by
  let d := Finset.univ.sup fun i => (y i).natDegree
  change Even d
  by_cases hd : d = 0
  · simp [hd]
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hd (by simp [d,h])
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i => (y i).natDegree)
  have hmax (i) : (y i).natDegree ≤ d := Finset.le_sup (f := fun t => (y t).natDegree)
    (Finset.mem_univ i)
  obtain ⟨v,hv,hjv,ht⟩ := null_leading ha y hq d hd' hmax j hj.symm
  let u := fun i => C (v i)
  let A := fun i => C (a i)
  have hu : Q A u = 0 := (Qmap C a v).symm.trans ((congrArg C hv).trans (map_zero C))
  have ht₀ : B A u y ≠ 0 := fun h => hd (ht.symm.trans (by rw [h,natDegree_zero]))
  rw [← ht]
  apply even_of_odd_at ht₀
  intro p hprime ho
  have h2 : ¬p ∣ 2 :=
    fun h => hprime.not_isUnit (isUnit_of_dvd_unit h (by
      rw [← map_ofNat (C : F →+* F[X]) 2]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (NeZero.ne _))))
  have huj : ¬p ∣ u j := fun h =>
    hprime.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hjv)))
  exact even_of_plane hn hprime
    (null_odd_plane hprime h2 hu hq ht₀ ho j huj (hp p hprime.irreducible))

end Kap15
