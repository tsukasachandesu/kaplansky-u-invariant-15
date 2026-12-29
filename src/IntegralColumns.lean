import BasisRank
import NodeLocal
import NodeChart
import ShiftColumns

/-!
# Coordinates integral at the intersection of the two lines
-/

noncomputable section
namespace Kap15.Line
open Submodule Section

variable {F : Type} [Field F] {b : Fin 16 → F}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

def atRoot (b : Fin 16 → F) (a c : Poly14 F) : Quad b :=
  inc b a + QuadraticAlgebra.omega * inc b c

theorem pair_unique (b : Fin 16 → F) {a c u v : Poly14 F}
    (h : atRoot b a c = atRoot b u v) : a = u ∧ c = v := by
  let j := algebraMap (Poly14 F) (Rat14 F)
  let i := algebraMap (Rat14 F) (Quad b)
  change i (j a) + QuadraticAlgebra.omega * i (j c) =
    i (j u) + QuadraticAlgebra.omega * i (j v) at h
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp [i,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at h1 h2
  exact ⟨IsFractionRing.injective _ _ h1,IsFractionRing.injective _ _ h2⟩

def quadCols (b : Fin 16 → F) (u v : κ → ι → Poly14 F) : κ → ι → Quad b :=
  fun j i => atRoot b (u j i) (v j i)

variable [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)]

set_option maxHeartbeats 1200000 in
theorem integral_columns [CharZero F] (hb : Aniso b)
    {a : κ → ι → Quad b} (ha : span (Quad b) (Set.range a) = ⊤) :
    ∃ (σ : ι → κ) (D : Poly14 F) (u v : κ → ι → Poly14 F),
      ¬chartRatio b ∣ D ∧ (∀ i, u (σ i) = Pi.single i D) ∧ (∀ i, v (σ i) = 0) ∧
      Relates a (quadCols b u v) σ (inc b D) := by
  classical
  let z : Quad b := QuadraticAlgebra.omega
  have h : Branch (inc b).toRingHom (chartRatio b) z :=
    ⟨inc_injective b,branch_prime hb,omega_sq b,den_pair b⟩
  obtain ⟨σ',hσ'⟩ := spanning_minor ha
  obtain ⟨σ,_,hn,hb'⟩ := h.best (minor a) Finset.univ ⟨σ',Finset.mem_univ _,hσ'⟩
  let c : κ → ι → Quad b := fun j i => minor a (Function.update σ i j) / minor a σ
  have hreg (u : κ × ι) : Regular (inc b).toRingHom (chartRatio b) z (c u.1 u.2) :=
    hb' _ (Finset.mem_univ _)
  obtain ⟨D,hD,hc⟩ := h.common _ hreg Finset.univ
  have hd : D ≠ 0 := fun he => hD (by rw [he]; exact dvd_zero _)
  have hpair (j : κ) (i : ι) : ∃ u v, c j i * inc b D = atRoot b u v :=
    hc (j,i) (Finset.mem_univ _)
  choose u v huv using hpair
  have hexp (j) : inc b D • a j = ∑ i, quadCols b u v j i • a (σ i) := by
    rw [cramer_expansion a hn j,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inc b D • c j i • a (σ i) = atRoot b (u j i) (v j i) • a (σ i)
    rw [←huv,←mul_smul,mul_comm]
  have hcoord (i) : quadCols b u v (σ i) = Pi.single i (inc b D) := by
    apply independent_sum hn
    change (∑ k, quadCols b u v (σ i) k • a (σ k)) =
      ∑ k, (Pi.single i (inc b D) : ι → Quad b) k • a (σ k)
    rw [← hexp,Finset.sum_eq_single i]
    · simp
    · intro k _ hk;rw [Pi.single_eq_of_ne hk];simp
    · simp
  have hbase (i k) : u (σ i) k = (Pi.single i D : ι → Poly14 F) k ∧ v (σ i) k = 0 := by
    apply pair_unique b
    have e := congrFun (hcoord i) k
    change atRoot b (u (σ i) k) (v (σ i) k) = _ at e
    rw [e]
    by_cases hk : k = i <;> simp [atRoot,hk]
  exact ⟨σ,D,u,v,hD,fun i => funext fun k => (hbase i k).1,
    fun i => funext fun k => (hbase i k).2,
    hn,(map_ne_zero_iff _ (inc_injective b)).mpr hd,hexp⟩

end Kap15.Line
#print axioms Kap15.Line.integral_columns
