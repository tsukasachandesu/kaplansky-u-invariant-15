import CurveSlope
import CurveMiss
import GeneralSpecialization
import CurveSpringer

/-!
# Parity of curve degrees on a quadric

The eventual first difference of the dimension of the powers of the
coordinate span is even if there is no totally isotropic two-plane over
any finite odd-degree extension. We specialize at a linear section in
the anisotropic case and a tangent section in the isotropic case.
-/

namespace Kap15.Curve.General
open Module
variable {D : ℕ}
variable {E L : Type} [Field E] [Infinite E] [NeZero (2 : E)] [Field L] [Algebra E L]
variable {b : Fin D → E} {x : Fin D → L} {r N : ℕ}

/-- A rational point missed by every specialization, even after extension. -/
theorem outside_vertex (hD : 4 ≤ D) (hb : ∀ i, b i ≠ 0) (hp : PlaneParity b)
    (hg : Growth (coords E x) r N) {v : Fin D → E} (hv₀ : v ≠ 0) (hv : quad b v = 0) :
    ∃ u : Fin D → E, quad b u = 0 ∧
    ∀ (s : Axis (coords E x)) (K : Type) [Field K] [Algebra E K] (φ : s.chart →ₐ[E] K),
      LinearIndependent K ![specVec x s φ,fun i => algebraMap E K (u i)] := by
  obtain ⟨l,m,n,h⟩ := two_parameters hD hb hp hv₀ hv
  obtain ⟨p,q,hpq⟩ := miss_ratio (coords_fg x) hg (tangent b x l) (tangent b x m) (tangent b x n)
  obtain ⟨u,hu,hl,hm,hn⟩ := h p q
  refine ⟨u,hu,?_⟩
  intro s K iK aK φ
  apply linearIndependent_fin2.mpr
  constructor
  · intro he
    change (fun i => algebraMap E K (u i)) = 0 at he
    have hu₀ : u = 0 := by
      funext i
      apply (algebraMap E K).injective
      rw [Pi.zero_apply,map_zero]
      exact congrFun he i
    simp [hu₀,polar] at hl
  · intro c hc
    change c • (fun i => algebraMap E K (u i)) = specVec x s φ at hc
    have hc₀ : c ≠ 0 := fun h0 => spec_ne s φ (by rw [←hc,h0,zero_smul])
    have hl' := tangent_prop s φ b u l c hc.symm
    rw [hl,map_one,mul_one] at hl'
    refine hpq ⟨s,K,iK,aK,φ,by rw [hl']; exact hc₀,?_,?_⟩
    · rw [hl',tangent_prop s φ b u m c hc.symm,hm,mul_comm]
    · rw [hl',tangent_prop s φ b u n c hc.symm,hn,mul_comm]

omit [NeZero (2 : E)] [Infinite E] in
theorem choose_section {V : Submodule E L} (w : V) (hw : w.val ≠ 0) (z : V) :
    ∃ h : V, h.val ≠ 0 ∧ ∀ s : Axis V, s.proj h (s.linear z) = 0 := by
  by_cases hz : z.val = 0
  · have he : z = 0 := Subtype.ext hz
    exact ⟨w,hw,fun s => by rw [he,map_zero,map_zero]⟩
  exact ⟨z,hz,fun s => (s.proj_zero z _).mpr (dvd_refl _)⟩

theorem curve_degree (hD : 4 ≤ D) (hb : ∀ i, b i ≠ 0) (hp : PlaneParity b)
    (hx : (∑ i, algebraMap E L (b i) * x i ^ 2) = 0)
    (hg : Growth (coords E x) r N) : 2 ∣ r := by
  by_cases hx₀ : x = 0
  · have he := hg (N+1) (by omega)
    have hz : coords E x = ⊥ := by simp [coords,hx₀]
    change finrank E ((coords E x)^(N+1+1) : Submodule E L) =
      finrank E ((coords E x)^(N+1) : Submodule E L) + r at he
    have hzz (m : ℕ) : (⊥ : Submodule E L)^(m+1) = ⊥ := by
      rw [pow_succ,Submodule.mul_bot]
    rw [hz,hzz (N+1),hzz N] at he
    have : r = 0 := by omega
    rw [this];exact dvd_zero _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx₀
  let w : coords E x := coord x i
  have hw : w.val ≠ 0 := hi
  by_cases ha : ∀ v, quad b v = 0 → v = 0
  · apply even_of_slice (coords_fg x) w hw hg
    intro s K iK aK fK ψ
    let φ := ψ.comp (s.proj w)
    by_contra he
    have hodd : Odd (finrank E K) := Nat.odd_iff.mpr (by omega)
    exact spec_ne s φ (Springer.anisotropic_of_odd_finrank b ha hodd _ (spec_quad s φ hx))
  push Not at ha
  obtain ⟨v,hv,hv₀⟩ := ha
  obtain ⟨u,hu,ho⟩ := outside_vertex hD hb hp hg hv₀ hv
  obtain ⟨h,hh,hz⟩ := choose_section w hw (tangent b x u)
  apply even_of_slice (coords_fg x) h hh hg
  intro s K iK aK fK ψ
  let φ := ψ.comp (s.proj h)
  refine hp K _ _ (ho s K φ) (spec_quad s φ hx) ?_ ?_
  · simpa only [quad,map_sum,map_mul,map_pow,map_zero] using congrArg (algebraMap E K) hu
  · change polar (fun i => algebraMap E K (b i)) (specVec x s φ) (fun i => algebraMap E K (u i)) = 0
    rw [polar_comm,←tangent_eval]
    exact (congrArg ψ (hz s)).trans (map_zero ψ)

end Kap15.Curve.General
