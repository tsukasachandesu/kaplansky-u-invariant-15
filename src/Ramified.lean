import GraphRank
import PlanePower

/-!
# A quadratic polynomial cannot multiply a large constant subform

The field degree bound for a totally isotropic family comes from
Kap15.plane_power. The essential hypotheses are the index bound over
the ground field and an irreducible polynomial of degree two.
-/

namespace Kap15.Subform
open Polynomial Module
variable {K : Type} [Field K] {m n : ℕ}

theorem Gram.clear {a : Fin n → K} {W : Fin m → Fin n → RatFunc K} {b : Fin m → K}
    {p : K[X]}
    (hg : Gram (fun i => algebraMap K (RatFunc K) (a i)) W
      (fun i => algebraMap K[X] (RatFunc K) p * algebraMap K (RatFunc K) (b i))) :
    ∃ (s : K[X]) (U : Fin m → Fin n → K[X]), s ≠ 0 ∧
      Gram (fun i => C (a i)) U (fun i => s^2*p*C (b i)) := by
  let j := algebraMap K[X] (RatFunc K)
  let f := algebraMap K (RatFunc K)
  have hc (x : K) : j (C x) = f x := by
    simp [j,f,RatFunc.algebraMap_C]
  have hj : Function.Injective j := IsFractionRing.injective _ _
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors K[X]) (fun t : Fin m × Fin n => W t.1 t.2)
  choose y hy using hs
  let U := fun i k => y (i,k)
  have he (i) : (fun k => j (U i k)) = fun k => j s * W i k := by
    funext k
    simpa only [Algebra.smul_def,j,U] using hy (i,k)
  refine ⟨s,U,nonZeroDivisors.ne_zero s.property,?_⟩
  intro i k
  apply hj
  rw [Bmap,he,he,apply_ite j,map_zero]
  simp only [hc,map_mul,map_pow]
  simpa only [f,j,mul_assoc] using (hg.scale (j s) i k)

theorem lift_root {p : K[X]} (hp : Irreducible p) (z : AdjoinRoot p) :
    ∃ w : K[X], AdjoinRoot.mk p w = z ∧ w.natDegree < p.natDegree := by
  classical
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective z
  refine ⟨q%p,?_,natDegree_mod_lt q hp.natDegree_pos.ne'⟩
  have e := congrArg (AdjoinRoot.mk p) (EuclideanDomain.div_add_mod q p)
  rwa [map_add,map_mul,(show AdjoinRoot.mk p p = 0 from AdjoinRoot.mk_eq_zero.mpr dvd_rfl),zero_mul,zero_add] at e

theorem no_quadratic_scale [Infinite K] [NeZero (2 : K)]
    {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    {p : K[X]} (hp : Irreducible p) (hd : p.natDegree = 2)
    {b : Fin m → K} (hm : 5 ≤ m) (hb : ∀ i, b i ≠ 0)
    {W : Fin m → Fin 15 → RatFunc K}
    (hg : Gram (fun i => algebraMap K (RatFunc K) (a i)) W
      (fun i => algebraMap K[X] (RatFunc K) p * algebraMap K (RatFunc K) (b i))) :
    False := by
  have : Fact (Irreducible p) := ⟨hp⟩
  let E := AdjoinRoot p
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) (algebraMap K E).injective
  have hd' : finrank K E = 2 := by
    rw [← hd,← AdjoinRoot.powerBasis_dim hp.ne_zero]
    exact (AdjoinRoot.powerBasis hp.ne_zero).finrank
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (by rw [hd']; decide)
  obtain ⟨s,U,hs,hU⟩ := hg.clear
  have h3 : Three (fun i => algebraMap K E (a i)) :=
    three_by_specialization hp.ne_zero (AdjoinRoot.mk p) (fun _ => AdjoinRoot.mk_eq_zero)
      (lift_root hp) hm hb hs hU
  obtain ⟨w,hw,ho⟩ := h3
  have h := (plane_power (E := E) ha hi w hw
    (fun i => (Bself _ _).symm.trans (ho i i)) (fun i k _ => ho i k)).1
  rw [hd'] at h
  exact (by decide : ¬ 2^3 ∣ 2 * (2:ℕ)) h

end Kap15.Subform
