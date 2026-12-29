import GrowthStep
import PlaneStep

/-! The generic point of a quadric versus a family of points on another quadric. -/
namespace Kap15.Hilbert
open Module Filter Submodule Index Kap15.Hilbert.Graded
open scoped Pointwise

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {a : Fin 15 → F} {b : Fin 16 → F} {k : ℕ}

def AllBounds (s t k : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K] : Prop :=
  ∀ (T : Type) [Field T] [Algebra K T] [Algebra F T] [IsScalarTower F K T],
    SwitchBound s t k F K T

set_option maxHeartbeats 1300000 in
theorem parity_over (hdim : k ≤ 3) (bound : AllBounds 14 13 (k+1) F K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (ha' : Aniso (fun i => algebraMap F K (a i)))
    (x : Fin 16 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 14 (growth (space F x)) 2) :
    GrowthParity k (fun i => algebraMap F K (a i)) := by
  intro T _ _ w hw he U hu hdeg
  let : Algebra F T := Algebra.compHom T (algebraMap F K)
  let : IsScalarTower F K T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨A,hA,rfl⟩ := lift_space F hu
  obtain ⟨z,hl,hz,hs⟩ := normalize_section ha' hw he (Fin.last 14)
  have he' : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0 := hz
  rw [← hs,←extend_space (F := F)] at hdeg ⊢
  exact support_generic hdim (bound T) ha hb hd hf x hx h1 hg ht z hl he' hA hdeg

theorem parity_division {a : Fin 15 → F} (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a))
    (k : ℕ) : GrowthParity k a := by
  intro T _ _ x _ hx U hu hdeg
  obtain ⟨cpl⟩ := complex_a ha hd x hx
  obtain ⟨r,hr⟩ := hdeg.exists_lead
  have h := complex_tau cpl (space_fg x) hu hr
  simpa only [EvenSection,space,Nat.cast_one,one_mul] using h

set_option maxHeartbeats 1500000 in
theorem parity_step (hdim : k ≤ 3) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) [Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r)]
    (bound : AllBounds 14 13 (k+1) F (Quad b)) :
    GrowthParity k (fun i => algebraMap F (Quad b) (a i)) := by
  haveI : Fact (∀ t : ChartFrac F 13, t ^ 2 ≠ radicand (m := 13) b + 0*t) :=
    (inferInstance : Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r))
  by_cases hd' : NoZeroDivisors (EvenAlg (fun i => algebraMap F (Quad b) (a i)))
  · exact parity_division (fun i => (map_ne_zero _).mpr (ha i)) hd' k
  have hf := Drop.frame_of_drop ha hd hd'
  exact parity_over hdim bound ha hb hd hf (division_step ha hb hd) (standard (m := 13) b)
    (standard_quad (m := 13) hb) (space_one (standard_last (m := 13) b))
    (standard_generates (m := 13) (a := b)) (standard_lead (m := 13) hb)

#print axioms parity_step
end Kap15.Hilbert
