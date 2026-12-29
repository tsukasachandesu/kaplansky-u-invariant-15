import PathDegree
import WeightPath
import FirstDrop
import PencilPrime

/-!
# A divisor and degree obstruction for each pencil witnessing a first loss

Every weighted total degree of the same prime is constrained. The prime
is in the original polynomial ring. The first drop of the index may have
occurred strictly before the loss of anisotropy.
-/

namespace Kap15
open MvPolynomial Subform Translate

namespace Subform

theorem OddAt.dvd {R : Type} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    {p d : R} (h : OddAt p d) (hp : Prime p) : p ∣ d := by
  obtain ⟨s,t,k,hs,ht,hk,he⟩ := h
  have wf : WellFounded (DvdNotUnit (α := R)) := wellFounded_dvdNotUnit
  induction s using wf.induction generalizing t with
  | h s ih =>
    have hm : p ∣ s^2 * d := he.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right p k) (t^2)
    rcases hp.dvd_or_dvd hm with h | h
    · obtain ⟨u, hu⟩ := hp.dvd_of_dvd_pow h
      have hu' : u ≠ 0 := fun h0 => hs (hu.trans (by rw [h0, mul_zero]))
      have ht' : p * (u^2 * d) = k * t^2 := by
        apply mul_left_cancel₀ hp.ne_zero
        rw [← mul_assoc p k, ← he, hu]
        ring
      have hpk : p ∣ k * t^2 := ⟨_,ht'.symm⟩
      obtain ⟨v,hv⟩ := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hpk).resolve_left hk)
      have hv' : v ≠ 0 := fun h0 => ht (hv.trans (by rw [h0, mul_zero]))
      have lt : DvdNotUnit u s := ⟨hu',p,hp.not_isUnit,hu.trans (mul_comm _ _)⟩
      apply ih u lt v hu' hv'
      apply mul_left_cancel₀ hp.ne_zero
      rw [ht', hv]
      ring
    · exact h

end Subform

structure DegreeConditions {F : Type} [Field F] (a : Fin 15 → F) (p : Poly14 F) : Prop where
  pos : 0 < p.totalDegree
  weighted : ∀ w : Fin 14 → ℕ, 2 ∣ p.weightedTotalDegree w ∧
    (NoZeroDivisors (EvenAlg a) → 4 ∣ p.weightedTotalDegree w)
  total : 2 ∣ p.totalDegree ∧ (NoZeroDivisors (EvenAlg a) → 4 ∣ p.totalDegree)
  each : ∀ i, 2 ∣ p.degreeOf i ∧ (NoZeroDivisors (EvenAlg a) → 4 ∣ p.degreeOf i)
  paths : ∀ h : Fin 14 → Polynomial F, 2 ∣ (path h p).natDegree ∧
    (NoZeroDivisors (EvenAlg a) → 4 ∣ (path h p).natDegree)

variable {F : Type} [Field F] {a : Fin 15 → F} {p : Poly14 F}

theorem Subform.ReducedPlane.conditions [Infinite F] [NeZero (2 : F)]
    (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a) (hp : Prime p)
    (plane : ReducedPlane p (fun i => C (a i))) : DegreeConditions a p := by
  have pos : 0 < p.totalDegree := by
    apply Nat.pos_of_ne_zero
    intro he
    have e := totalDegree_eq_zero_iff_eq_C.mp he
    have nz : p.coeff 0 ≠ 0 := fun h => hp.ne_zero (e.trans (by rw [h, map_zero]))
    exact hp.not_isUnit (e.symm ▸ nz.isUnit.map C)
  have hw (w : Fin 14 → ℕ) : 2 ∣ p.weightedTotalDegree w ∧
      (NoZeroDivisors (EvenAlg a) → 4 ∣ p.weightedTotalDegree w) := by
    obtain ⟨h,he⟩ := realize w hp.ne_zero
    rw [← he]
    exact plane.path_degree ha hi hp h
  exact ⟨pos, hw, by simpa only [weight_total] using hw (fun _ => 1),
    fun i => by simpa only [weight_single] using hw (fun j => if j = i then 1 else 0),
    plane.path_degree ha hi hp⟩

theorem DegreeConditions.lower (c : DegreeConditions a p) {d : Poly14 F}
    (hp : Prime p) (h : OddAt p d) (hd : d ≠ 0) :
    2 ≤ d.totalDegree ∧ (NoZeroDivisors (EvenAlg a) → 4 ≤ d.totalDegree) := by
  have le := totalDegree_le_of_dvd_of_isDomain (h.dvd hp) hd
  exact ⟨le_trans (Nat.le_of_dvd c.pos c.total.1) le, fun hD =>
    le_trans (Nat.le_of_dvd c.pos (c.total.2 hD)) le⟩

/-- The conclusion holds for each pair of vectors of a pencil, not just
for one specially chosen parametrization of the rational map. -/
theorem pencil_degree [Infinite F] [NeZero (2 : F)] {b : Fin 16 → F}
    (hi : LargeIndex a) (ha : Aniso a) (hb : Aniso b)
    (U V : Fin 15 → Poly14 F) (hU : normPoly a U ≠ 0) (hV : normPoly a V ≠ 0)
    (he : C (b (Fin.castSucc (Fin.last 14))) * normPoly a U =
      chartPoly b * normPoly a V) (ho : dotPoly a U V = 0) :
    ∃ p : Poly14 F, Prime p ∧ InertAt p (chartRatio b) ∧ OddAt p (normPoly a V) ∧
      ReducedPlane p (fun i => C (a i)) ∧ DegreeConditions a p ∧
      2 ≤ (normPoly a V).totalDegree ∧
      (NoZeroDivisors (EvenAlg a) → 4 ≤ (normPoly a V).totalDegree) := by
  obtain ⟨p,hp,hb',hd,hr⟩ := pencil_prime ha hb U V hU hV he ho
  have cond := hr.conditions (anisotropic_coeff_ne_zero a ha) hi hp
  exact ⟨p,hp,hb',hd,hr,cond,cond.lower hp hd hV⟩

theorem FirstLoss.degree_obstruction (h : FirstLoss) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (f : K₀ →+* K)
      (b : Fin 16 → K) (U V : Fin 15 → Poly14 K) (p : Poly14 K),
      Reached K f ∧ Aniso (coeff f) ∧ Aniso b ∧
      normPoly (coeff f) U ≠ 0 ∧ normPoly (coeff f) V ≠ 0 ∧
      C (b (Fin.castSucc (Fin.last 14))) * normPoly (coeff f) U =
        chartPoly b * normPoly (coeff f) V ∧ dotPoly (coeff f) U V = 0 ∧
      Prime p ∧ InertAt p (chartRatio b) ∧ OddAt p (normPoly (coeff f) V) ∧
      ReducedPlane p (fun i => C (coeff f i)) ∧ DegreeConditions (coeff f) p ∧
      ((NoZeroDivisors (EvenAlg (coeff f)) ∧
        Index.Frame (A := EvenAlg (coeff f)) (Drop.weights b) ∧
        IsSquare (∏ i, b i) ∧ 4 ≤ p.totalDegree) ∨
       (Drop.Passed K f ∧ MatrixCase (coeff f) ∧ 2 ≤ p.totalDegree)) := by
  obtain ⟨K,inst,cz,f,b,hf,ha,hb,⟨U,V,hU,hV,he,ho⟩,step⟩ := Drop.first_loss_cases h
  obtain ⟨p,hp,hi,hd,hr,c,_⟩ := pencil_degree (index_tower hf) ha hb U V hU hV he ho
  refine ⟨K,inst,cz,f,b,U,V,p,hf,ha,hb,hU,hV,he,ho,hp,hi,hd,hr,c,?_⟩
  rcases step with ⟨d,g,s⟩ | ⟨passed,mat⟩
  · exact Or.inl ⟨d,g,s,Nat.le_of_dvd c.pos (c.total.2 d)⟩
  · exact Or.inr ⟨passed,mat,Nat.le_of_dvd c.pos c.total.1⟩

end Kap15
