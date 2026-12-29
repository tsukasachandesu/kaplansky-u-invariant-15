import PencilNorm

/-!
# An odd divisor of the multiplier on which the quadratic chart stays nonsplit

If a binary plane over the fraction field has odd multiplier at a prime
with anisotropic binary residue, every integral vector in the plane
has zero norm modulo that prime. We choose two integral vectors whose
reductions are linearly independent, even if the original ones become
proportional or both vanish.
-/
namespace Kap15.Subform
variable {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
variable {n : ℕ} {p : R}

/-- Parity one in the fraction field, written without choosing a valuation. -/
def OddAt (p d : R) : Prop :=
  ∃ s t k : R, s ≠ 0 ∧ t ≠ 0 ∧ ¬ p ∣ k ∧ s^2 * d = p * k * t^2

/-- Anisotropy of the reduction of the binary norm. -/
def InertAt (p b : R) : Prop :=
  ∀ x y : R, p ∣ y^2 + b * x^2 → p ∣ x ∧ p ∣ y

theorem odd_aux (hp : Prime p) {b k z : R} (hi : InertAt p b) (hk : ¬p ∣ k)
    (m : R) (hm : m ≠ 0) (x y : R)
    (h : m^2 * z = p * k * (y^2 + b * x^2)) : p ∣ z := by
  have wf : WellFounded (DvdNotUnit (α := R)) := wellFounded_dvdNotUnit
  induction m using wf.induction generalizing x y with
  | h m ih =>
    by_cases hpm : p ∣ m
    · obtain ⟨m', hm'⟩ := hpm
      have hpos : m' ≠ 0 := by rintro rfl; simp [hm'] at hm
      have he : p * (m'^2 * z) = k * (y^2 + b * x^2) := by
        apply mul_left_cancel₀ hp.ne_zero
        rw [← mul_assoc _ k, ← h, hm']; ring
      have hn : p ∣ k * (y^2 + b * x^2) := ⟨_, he.symm⟩
      obtain ⟨⟨x', hx'⟩,⟨y', hy'⟩⟩ := hi x y ((hp.dvd_or_dvd hn).resolve_left hk)
      have hlt : DvdNotUnit m' m := ⟨hpos, p, hp.not_isUnit, hm'.trans (mul_comm _ _)⟩
      apply ih m' hlt hpos x' y'
      apply mul_left_cancel₀ hp.ne_zero
      rw [he, hx', hy']; ring
    · have hs : p ∣ m^2*z := by rw [h]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact (hp.dvd_or_dvd hs).resolve_left (fun h => hpm (hp.dvd_of_dvd_pow h))

theorem odd_dvd (hp : Prime p) {b d z : R} (hi : InertAt p b) (hd : OddAt p d)
    (m : R) (hm : m ≠ 0) (x y : R) (he : m^2 * z = d * (y^2 + b * x^2)) : p ∣ z := by
  obtain ⟨s,t,k,hs,_,hk,hst⟩ := hd
  apply odd_aux hp hi hk (s*m) (mul_ne_zero hs hm) (t*x) (t*y)
  rw [mul_pow, mul_assoc, he, ← mul_assoc, hst]
  ring

/-- Divide the common prime powers out of a nonzero vector. -/
theorem primitive (hp : Prime p) (x : Fin n → R) (hx : x ≠ 0) :
    ∃ (s : R) (y : Fin n → R) (i : Fin n), s ≠ 0 ∧
      x = (fun j => s * y j) ∧ ¬ p ∣ y i := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let S : Set R := {t | ∃ (s : R) (y : Fin n → R), s ≠ 0 ∧
    x = (fun j => s * y j) ∧ t = y i}
  have hS : S.Nonempty := ⟨x i, 1, x, one_ne_zero, by simp, rfl⟩
  obtain ⟨t,⟨s,y,hs,hy,ht⟩,hmin⟩ := wellFounded_dvdNotUnit.has_min S hS
  by_cases hd : ∀ j, p ∣ y j
  · choose z hz using hd
    have hi' : z i ≠ 0 := by
      intro e
      apply hi
      rw [hy]
      simp [hz i, e]
    have hz' : z i ∈ S := by
      refine ⟨s*p,z,mul_ne_zero hs hp.ne_zero,?_,rfl⟩
      rw [hy]; funext j
      rw [hz j, mul_assoc]
    exact (hmin _ hz' ⟨hi',p,hp.not_isUnit,by rw [ht,hz i,mul_comm]⟩).elim
  push Not at hd
  obtain ⟨j,hj⟩ := hd
  exact ⟨s,y,j,hs,hy,hj⟩

/-- A plane in the reduction with a triangular pivot, hence independent
over every residue field. -/
def ReducedPlane (p : R) (a : Fin n → R) : Prop :=
  ∃ (u v : Fin n → R) (i j : Fin n),
    ¬ p ∣ u i ∧ v i = 0 ∧ ¬ p ∣ v j ∧ p ∣ Q a u ∧ p ∣ Q a v ∧ p ∣ B a u v

theorem reduced_plane (hp : Prime p) {a U V : Fin n → R} {b : R}
    (hi : InertAt p b) (hd : OddAt p (Q a V))
    (h2 : ¬ p ∣ 2) (hU : Q a U ≠ 0) (hV : Q a V ≠ 0)
    (he : Q a U = b * Q a V) (ho : B a U V = 0) : ReducedPlane p a := by
  have hU0 : U ≠ 0 := by intro hz; exact hU (by rw [hz]; simp [Q])
  obtain ⟨s,u,i,hs,hu,hiu⟩ := primitive hp U hU0
  have hui : U i ≠ 0 := by
    rw [hu]
    exact mul_ne_zero hs (fun h => hiu (h ▸ dvd_zero p))
  let W := fun j => U i * V j - V i * U j
  have hw : W ≠ 0 := by
    intro h
    have eq : B a V W = U i * Q a V := by
      dsimp only [W]
      rw [Bline, Bself, Bsym a V U, ho]; ring
    exact mul_ne_zero hui hV (by rw [←eq, h]; simp [B])
  obtain ⟨t,v,j,ht,hv,hjv⟩ := primitive hp W hw
  have hvi : v i = 0 := by
    have h : W i = 0 := by simp [W, mul_comm]
    rw [hv] at h
    exact (mul_eq_zero.mp h).resolve_left ht
  have red (z : Fin n → R) (m x y : R) (hm : m ≠ 0)
      (h : (fun l => m * z l) = (fun l => x * U l - y * V l)) : p ∣ Q a z := by
    apply odd_dvd hp hi hd m hm x y
    rw [← Qmul, h, Qline, he, ho]; ring
  have hu' : p ∣ Q a u := red u s 1 0 hs (by simpa using hu.symm)
  have hv' : p ∣ Q a v := red v t (-V i) (-U i) ht (by
    funext l
    have h := congrFun hv l
    dsimp only [W] at h
    linear_combination -h)
  have hp' : p ∣ Q a (fun l => 1 * u l - 1 * v l) := by
    apply red _ (s * t) (t+s*V i) (s*U i) (mul_ne_zero hs ht)
    funext l
    have h := congrFun hv l
    dsimp only [W] at h
    have e := congrFun hu l
    linear_combination -t*e + s*h
  rw [Qline] at hp'
  have htwo : p ∣ 2 * B a u v := by
    have h := dvd_sub (dvd_add hu' hv') hp'
    convert h using 1
    ring
  exact ⟨u,v,i,j,hiu,hvi,hjv,hu',hv',(hp.dvd_or_dvd htwo).resolve_left h2⟩

omit [IsDomain R] [WfDvdMonoid R] in
/-- A concrete pair in any field receiving the quotient by (p). -/
theorem ReducedPlane.at_field {a : Fin n → R} (h : ReducedPlane p a)
    {L : Type*} [Field L] (j : R →+* L) (hj : ∀ z, j z = 0 ↔ p ∣ z) :
    ∃ u v : Fin n → L, LinearIndependent L ![u,v] ∧
      Q (fun k => j (a k)) u = 0 ∧ Q (fun k => j (a k)) v = 0 ∧
      B (fun k => j (a k)) u v = 0 := by
  obtain ⟨u,v,i,l,hi,hv,hl,qu,qv,uv⟩ := h
  have hi' : j (u i) ≠ 0 := fun hz => hi ((hj _).mp hz)
  have hl' : j (v l) ≠ 0 := fun hz => hl ((hj _).mp hz)
  refine ⟨fun k => j (u k), fun k => j (v k), ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg t
    rw [Fin.sum_univ_two] at hg
    have ez : g 0 = 0 := by
      have h := congrFun hg i
      simpa [hv, hi'] using h
    have eo : g 1 = 0 := by
      have h := congrFun hg l
      simpa [ez, hl'] using h
    fin_cases t
    · exact ez
    · exact eo
  · rw [← Qmap]; exact (hj _).mpr qu
  · rw [← Qmap]; exact (hj _).mpr qv
  · rw [← Bmap]; exact (hj _).mpr uv

end Kap15.Subform
