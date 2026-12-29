import ChartReflect

/-!
# A diagonalization compatible with reflection in the last coordinate

Scaling each coordinate by the corresponding coordinate of the base
point sends the base point to the all-ones vector. The new coefficients
are fixed by conjugation, so we can diagonalize over the fixed field.
-/

namespace Kap15.Line
open Subform

variable {K L : Type} [Field K] [Field L]

def sign (K : Type) [Field K] (i : Fin 15) : K :=
  if i = Fin.last 14 then -1 else 1

@[simp] theorem map_sign (f : K →+* L) (i : Fin 15) : f (sign K i) = sign L i := by
  simp only [sign,apply_ite f,map_neg,map_one]

def Mirrors (j : K →+* K) (x : Fin 15 → K) : Prop :=
  ∀ i, j (x i) = sign K i * x i

theorem stable_perp [CharZero K] {b x : Fin 15 → K}
    (hb : ∀ i, b i ≠ 0) (hx : ∀ i, x i ≠ 0) (hq : Q b x ≠ 0)
    {j : K →+* K} (hjb : ∀ i, j (b i) = b i) (hjx : Mirrors j x) :
    ∃ (c : Fin 14 → K) (w : Fin 14 → Fin 15 → K), (∀ i, c i ≠ 0) ∧
    (∀ k, B b x (w k) = 0) ∧
    (∀ k l, B b (w k) (w l) = if k = l then c k else 0) ∧
    (∀ k, j (c k) = c k) ∧ ∀ k, Mirrors j (w k) := by
  let H := j.eqLocusField (RingHom.id K)
  let f := H.subtype
  have hf (z : H) : j (f z) = f z := z.2
  have hs (i : Fin 15) : sign K i ^ 2 = 1 := by unfold sign; split <;> simp
  have hi (i) : b i * x i ^ 2 ∈ H := by
    change j _ = b i * x i ^ 2
    rw [map_mul,hjb,map_pow,hjx,mul_pow,hs,one_mul]
  let a : Fin 15 → H := fun i => ⟨_,hi i⟩
  have ha (i) : a i ≠ 0 := fun h => mul_ne_zero (hb i) (pow_ne_zero 2 (hx i))
    (show f (a i) = 0 from (congrArg f h).trans (map_zero f))
  have hv : (∑ i, a i * (1 : H) ^ 2) ≠ 0 := by
    simp only [one_pow,mul_one]
    intro hz
    apply hq
    have hh := (congrArg f hz).trans (map_zero f)
    rw [map_sum] at hh
    exact hh
  obtain ⟨c,w,hc,he,hg⟩ := perp_basis (v := fun _ => 1) ha hv
  let e := fun k i => x i * f (w k i)
  refine ⟨f ∘ c,e,fun k => (map_ne_zero f).mpr (hc k),fun k => ?_,fun k l => ?_,
    fun k => hf _,fun k i => ?_⟩
  · have he' := (congrArg f (he k)).trans (map_zero f)
    simp only [map_sum,map_mul,mul_one] at he'
    refine Eq.trans ?_ he'
    exact Finset.sum_congr rfl fun i _ => by
      change b i * x i * (x i * f (w k i)) = b i * x i ^ 2 * f (w k i)
      ring
  · have hg' := congrArg f (hg k l)
    simp only [map_sum,map_mul,apply_ite f,map_zero] at hg'
    refine Eq.trans ?_ hg'
    exact Finset.sum_congr rfl fun i _ => by
      change b i * (x i * f (w k i)) * (x i * f (w l i)) =
        b i * x i ^ 2 * f (w k i) * f (w l i)
      ring
  · simp only [e,map_mul,hjx i,hf,mul_assoc]

end Kap15.Line
#print axioms Kap15.Line.stable_perp
