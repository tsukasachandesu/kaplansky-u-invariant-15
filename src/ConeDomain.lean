import ConeTransfer
import ChartPoint

/-! Irreducibility of an anisotropic quadric and its standard presentation. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial QuadraticMap Submodule
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {a : σ → F}

def quad (a : σ → F) := diagonal a (MvPolynomial σ F) X

theorem quad_hom (a : σ → F) : (quad a).IsHomogeneous 2 := by
  simp only [quad,diagonal,weightedSumSquares_apply,smul_eq_mul,algebraMap_eq]
  exact IsHomogeneous.sum _ _ _ fun i _ =>
    ((isHomogeneous_X _ i).mul (isHomogeneous_X _ i)).C_mul (a i)

theorem quad_eval {A : Type} [CommRing A] [Algebra F A] (z : σ → A) :
    aeval z (quad a) = diagonal a A z := by
  have h : (aeval z : MvPolynomial σ F →ₐ[F] A) ∘ X = z :=
    funext fun i => aeval_X (R := F) z i
  rw [quad,diagonal_map,h]

def root (a : σ → F) := quot (quad a) ∘ X
def rootD (a : σ → F) : Dilation F (root a) := dilation (quad_hom a)
theorem root_universal (a : σ → F) : Universal a (root a) := by
  constructor
  · rw [root,← diagonal_map]
    exact rel _
  · intro T _ _ y hy
    have h := (quad_eval (a := a) y).trans hy
    exact ⟨desc (aeval y) h,funext fun i => aeval_X _ i⟩

theorem linear_vanishes (hn : 1 < Fintype.card σ)
    {p : MvPolynomial σ F} (h : p.IsHomogeneous 1) :
    ∃ x : σ → F, x ≠ 0 ∧ eval x p = 0 := by
  have hs := homogeneous_layer h
  rw [Dilation.layer,pow_one] at hs
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hs
  let l := ∑ i, c i • LinearMap.proj (R := F) (φ := fun _ : σ => F) i
  have hne : ¬Function.Injective l := by
    intro hi
    have hz := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi,Module.finrank_self] at hz
    exact hn.not_ge hz
  rw [← LinearMap.ker_eq_bot] at hne
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨x,h0,?_⟩
  have hx' : l x = 0 := hx
  rw [← hc]
  change (aeval x : MvPolynomial σ F →ₐ[F] F) _ = 0
  simpa [l,LinearMap.sum_apply] using hx'

theorem zero_constant_linear {p : MvPolynomial σ F}
    (hp : p.totalDegree = 1) (h : eval 0 p = 0) : p.IsHomogeneous 1 := by
  have h0 : MvPolynomial.coeff 0 p = 0 := by
    rw [← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero]
    exact h
  have he := sum_homogeneousComponent p
  rw [hp,Finset.sum_range_succ,Finset.sum_range_one,homogeneousComponent_zero,
    h0,map_zero,zero_add] at he
  exact he ▸ homogeneousComponent_mem _ _

variable {n : ℕ} {b : Fin (n+2) → F}

theorem quad_irreducible (ha : Aniso b) : Irreducible (quad b) := by
  have hfun (v : Fin (n+2) → F) (hv : eval v (quad b) = 0) : v = 0 := by
    apply ha
    change aeval v (quad b) = 0 at hv
    rw [quad_eval] at hv
    simpa [diagonal,weightedSumSquares_apply,pow_two] using hv
  have hne : quad b ≠ 0 := by
    intro h0
    have h := hfun (fun _ => 1) (by rw [h0,map_zero])
    exact one_ne_zero (congrFun h 0)
  have hd := (quad_hom b).totalDegree hne
  constructor
  · intro hu
    have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  intro p q he
  have hm : p ≠ 0 ∧ q ≠ 0 := mul_ne_zero_iff.mp (he ▸ hne)
  have hs : p.totalDegree + q.totalDegree = 2 := by
    rw [he,totalDegree_mul_of_isDomain hm.1 hm.2] at hd
    exact hd
  have hunit (f : MvPolynomial (Fin (n+2)) F) (hf : f ≠ 0) (h : f.totalDegree = 0) :
      IsUnit f := by
    obtain ⟨r,hr⟩ : ∃ r, f = C r := ⟨_,totalDegree_eq_zero_iff_eq_C.mp h⟩
    have hx : r ≠ 0 := fun h0 => hf (by rw [hr,h0,map_zero])
    rw [hr]
    exact hx.isUnit.map _
  by_cases hp : p.totalDegree = 0
  · exact .inl (hunit p hm.1 hp)
  by_cases hq : q.totalDegree = 0
  · exact .inr (hunit q hm.2 hq)
  have h0 : eval 0 (quad b) = 0 := by
    change aeval (0 : Fin (n+2) → F) (quad b) = 0
    rw [quad_eval,map_zero]
  rw [he,map_mul,mul_eq_zero] at h0
  have hn : 1 < Fintype.card (Fin (n+2)) := by simp
  exfalso
  rcases h0 with h|h
  · obtain ⟨v,hv,hf⟩ := linear_vanishes hn (zero_constant_linear (by omega) h)
    exact hv (hfun _ (by rw [he,map_mul,hf,zero_mul]))
  · obtain ⟨v,hv,hf⟩ := linear_vanishes hn (zero_constant_linear (by omega) h)
    exact hv (hfun _ (by rw [he,map_mul,hf,mul_zero]))

theorem domain (ha : Aniso b) : IsDomain (RingOf (quad b)) := by
  haveI : (Ideal.span {quad b}).IsPrime :=
    (Ideal.span_singleton_prime (quad_irreducible ha).ne_zero).mpr (quad_irreducible ha).prime
  infer_instance

#print axioms domain
end Kap15.Moving.Cone
end

