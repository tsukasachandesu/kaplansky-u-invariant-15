import PrimitiveWitness
import PlaneLine

/-!
# Degrees of totally isotropic planes from the parity of small sections

Use the generic point of the plane, retaining the field of definition as
the auxiliary space. The affine polynomial ring has top difference one.
-/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F L T : Type} [Field F] [Field L] [Field T]
variable {k n d : ℕ}

theorem independent_coefficients {u : Fin d → Fin n → L} (hi : LinearIndependent L u)
    (r : Fin d) : ∃ c : Fin n → L, ∀ s, (∑ i, c i * u s i) = if s = r then 1 else 0 := by
  classical
  obtain ⟨g,hg⟩ := hi.repr.exists_extend
  let f : (Fin n → L) →ₗ[L] L := (Finsupp.lapply r).comp g
  refine ⟨fun i => f (Pi.single i 1),fun s => ?_⟩
  have h : g (u s) = Finsupp.single s 1 := by
    let w : span L (Set.range u) := ⟨u s,subset_span ⟨s,rfl⟩⟩
    change (g.comp (span L (Set.range u)).subtype) w = _
    rw [hg,hi.repr_eq_single s w rfl]
  have hw : ∑ i, u s i • (Pi.single i 1 : Fin n → L) = u s := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ i, u s i • (Pi.single i 1 : Fin n → L)) := by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [hw]; change g (u s) r = _; rw [h,Finsupp.single_apply]

theorem independent_span [Algebra L T] {u : Fin d → Fin n → L}
    (hi : LinearIndependent L u) (t : Fin d → T) :
    space L (fun i => ∑ r, u r i • t r) = space L t := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Submodule.sum_mem _ fun r _ => smul_mem _ _ (subset_span ⟨r,rfl⟩)
  refine span_le.mpr ?_
  rintro _ ⟨r,rfl⟩
  obtain ⟨c,hc⟩ := independent_coefficients hi r
  have he : ∑ i, c i • (∑ s, u s i • t s) = t r := by
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul,hc]
    simp
  exact he ▸ (show ∑ i, c i • (∑ s, u s i • t s) ∈
      space L (fun i => ∑ s, u s i • t s) from
    Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span ⟨i,rfl⟩))

theorem on_plane [Algebra L T] {a : Fin n → L} {u : Fin d → Fin n → L}
    (hq : ∀ r s, (∑ i, a i * u r i * u s i) = 0) (t : Fin d → T) :
    (∑ i, algebraMap L T (a i) * (∑ r, u r i • t r) ^ 2) = 0 := by
  let p := algebraMap L T
  calc
    _ = ∑ i, ∑ r, ∑ s, p (a i * u r i * u s i) * (t r * t s) := by
      simp only [Algebra.smul_def,pow_two,Finset.sum_mul,Finset.mul_sum,map_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun s _ => ?_
      unfold p
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← Finset.sum_mul,← map_sum,hq,map_zero,zero_mul]

theorem linear_growth (L : Type) [Field L] (k : ℕ) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra L T) (t : Fin (k+1) → T),
      t 0 = 1 ∧ Lead k (growth (space L t)) 1 := by
  let A := MvPolynomial (Fin k) L
  let T := FractionRing A
  let p := IsScalarTower.toAlgHom L A T
  let x : Fin k → T := fun i => p (MvPolynomial.X i)
  let t : Fin (k+1) → T := Fin.cons (α := fun _ => T) 1 x
  have h0 : t 0 = 1 := by simp [t]
  refine ⟨T,inferInstance,inferInstance,t,h0,?_⟩
  have hp : MvPolynomial.aeval (R := L) x = p := by
    ext i : 1
    rw [MvPolynomial.aeval_X]
  have hinj : Function.Injective (MvPolynomial.aeval (R := L) x) := by
    rw [hp]
    exact IsFractionRing.injective A T
  have hr : Set.range t = insert 1 (Set.range x) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl h0
      | succ j => exact Or.inr ⟨j,by simp [t]⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,h0⟩
      · exact ⟨i.succ,by simp [t]⟩
  rw [space,hr,span_insert,← Submodule.one_eq_span]
  simpa only [Fintype.card_fin,affine] using affine_independent x hinj

theorem degree_of_linear_growth {f : Seq} (d : ℕ) (hl : Lead k f 1)
    (he : EvenSection k (fun i => (d:ℤ) * f i)) : 2^(k+1) ∣ d := by
  obtain ⟨m,hm,hv⟩ := (hl.and he).exists
  have ht := tau_mod_two k (fun i => f (m+i)) (h := 1) (fun _ => one_dvd _)
  rw [mul_one,delta_shift,Nat.add_zero,hm,mul_one] at ht
  have hn : ¬(2:ℤ) ∣ tau k (fun i => f (m+i)) := by
    intro h
    have hh : (2:ℤ) ∣ (-1:ℤ)^k := by simpa using dvd_sub h ht
    exact Int.prime_two.not_dvd_one (by simpa using Int.prime_two.dvd_of_dvd_pow hh)
  have hd : (2:ℤ)^(k+1) ∣ (d:ℤ) * tau k (fun i => f (m+i)) := by
    rw [← smul_eq_mul, ← map_smul]
    exact hv
  exact_mod_cast Int.prime_two.pow_dvd_of_dvd_mul_right (k+1) hn hd

theorem GrowthParity.plane_degree [Algebra F L] [FiniteDimensional F L]
    {a : Fin n → F} (h : GrowthParity k a) (u : Fin (k+1) → Fin n → L)
    (hi : LinearIndependent L u)
    (hq : ∀ r s, (∑ i, algebraMap F L (a i) * u r i * u s i) = 0) :
    2^(k+1) ∣ finrank F L := by
  obtain ⟨T,hT,iT,t,h0,hl⟩ := linear_growth L k
  letI := ((algebraMap L T).comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F L T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z := fun i => ∑ r, u r i • t r
  have hz : z ≠ 0 := by
    intro he
    have ht : t 0 ∈ space L z := by
      rw [show space L z = space L t from independent_span hi t]
      exact subset_span ⟨0,rfl⟩
    have hle : space L z ≤ ⊥ := span_le.mpr (by rintro _ ⟨i,rfl⟩;simp [he])
    exact one_ne_zero (h0.symm.trans (show t 0 = 0 from hle ht))
  have he : (∑ i, algebraMap F T (a i) * z i ^ 2) = 0 := by
    simp only [IsScalarTower.algebraMap_apply F L T]
    exact on_plane (a := fun i => algebraMap F L (a i)) hq t
  let U := (⊤ : Submodule F L).map (IsScalarTower.toAlgHom F L T).toLinearMap
  have hu : U.FG := (Module.Finite.fg_top (R := F) (M := L)).map _
  have hd : sectionDim (space F z) U = fun i => (finrank F L:ℤ) * growth (space L t) i := by
    funext i
    have hx : extend L (space F z) = space L z := span_span_of_tower _ _ _
    unfold U sectionDim growth dim
    rw [mul_top_rank,extend_pow,hx,show space L z = space L t from independent_span hi t,
      Nat.cast_mul]
  apply degree_of_linear_growth _ hl
  rw [← hd]
  apply h T z hz he U hu
  rw [hd]
  exact (hl.scale (finrank F L)).next

end Kap15.Hilbert
end

#print axioms Kap15.Hilbert.GrowthParity.plane_degree

