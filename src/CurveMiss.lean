import CurveSections

/-!
# A point omitted by all specializations of the chart coordinates
-/

namespace Kap15.Curve
open Module
variable {E L : Type} [Field E] [Field L] [Algebra E L] {V : Submodule E L} {r N k : ℕ}
variable {K : Type} [Field K] [Algebra E K]

theorem Axis.eval_mono (s : Axis V) (a b : V) (i : Fin (k+1)) (φ : s.chart →ₐ[E] K)
    (u : E) (hb : φ (s.linear b) = algebraMap E K u * φ (s.linear a)) :
    φ (s.lift k (monoSection a b i)) =
      algebraMap E K (u^i.val) * (φ (s.linear a))^k := by
  rw [s.lift_mono,map_mul,map_pow,map_pow,hb,mul_pow,mul_assoc,←pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),map_pow]

theorem Axis.eval_bi (s : Axis V) (a b c : V) (i : Fin (k+1) × Fin (k+1))
    (φ : s.chart →ₐ[E] K) (u v : E)
    (hb : φ (s.linear b) = algebraMap E K u * φ (s.linear a))
    (hc : φ (s.linear c) = algebraMap E K v * φ (s.linear a)) :
    φ (s.lift (k+k) (biSection a b c i)) =
      algebraMap E K (u^i.1.val * v^i.2.val) * (φ (s.linear a))^(k+k) := by
  rw [s.lift_bi,map_mul,s.eval_mono a b i.1 φ u hb,s.eval_mono a c i.2 φ v hc,
    mul_mul_mul_comm,map_mul,pow_add]

theorem rel_zero (a b c : V) (p : Fin (k+1) × Fin (k+1) → E)
    (hp : ∑ i, p i • biSection a b c i = 0) (s : Axis V) (φ : s.chart →ₐ[E] K)
    (u v : E) (ha : φ (s.linear a) ≠ 0)
    (hb : φ (s.linear b) = algebraMap E K u * φ (s.linear a))
    (hc : φ (s.linear c) = algebraMap E K v * φ (s.linear a)) :
    (∑ i, p i * (u^i.1.val * v^i.2.val)) = 0 := by
  have he := congrArg (fun z => φ (s.lift (k+k) z)) hp
  simp only [map_sum,map_smul,map_zero] at he
  apply (algebraMap E K).injective
  rw [map_zero]
  apply mul_right_cancel₀ (pow_ne_zero (k+k) ha)
  rw [map_sum,Finset.sum_mul,zero_mul,←he]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul,s.eval_bi a b c i φ u v hb hc,Algebra.smul_def,mul_assoc]

def Hits (a b c : V) (u v : E) : Prop :=
  ∃ (s : Axis V) (K : Type) (_ : Field K) (_ : Algebra E K) (φ : s.chart →ₐ[E] K),
    φ (s.linear a) ≠ 0 ∧
    φ (s.linear b) = algebraMap E K u * φ (s.linear a) ∧
    φ (s.linear c) = algebraMap E K v * φ (s.linear a)

theorem miss_ratio [Infinite E] (hV : V.FG) (hg : Growth V r N) (a b c : V) :
    ∃ u v : E, ¬ Hits a b c u v := by
  by_contra! h
  obtain ⟨k,hk⟩ := hg.small
  have : FiniteDimensional E (V^(k+k) : Submodule E L) := powers_finite hV _
  have hli : LinearIndependent E (biSection a b c (k := k)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro p hp
    apply two_coeff_unique
    intro u v
    obtain ⟨s,K,iK,aK,φ,ha,hb,hc⟩ := h u v
    exact rel_zero a b c p hp s φ u v ha hb hc
  have hb := hli.fintype_card_le_finrank
  rw [Fintype.card_prod,Fintype.card_fin] at hb
  omega

end Kap15.Curve
