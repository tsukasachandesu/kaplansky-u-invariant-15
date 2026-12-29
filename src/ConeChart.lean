import ConeNormalize

/-! Evaluating on the generic affine chart loses no relation within
a fixed homogeneous degree. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial QuadraticMap Submodule Kap15.Hilbert
open scoped Pointwise
variable {F : Type} [Field F] {m : ℕ} {a : Fin (m+3) → F}
    [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand a + 0*r)]

theorem generic_coordinate {L : Type} [Field L] [Algebra F L]
    (ha : Aniso a) (z : Fin (m+3) → L) (hl : z (Fin.last (m+2)) = 1)
    (hz : diagonal a L z = 0)
    (hi : Function.Injective (aeval (R := F) (front z))) :
    ∃ p : Chart a →ₐ[F] L, p ∘ standard a = z := by
  obtain ⟨p,hf,hr⟩ := chart_of_coords ha z hl
    (by simpa [diagonal,weightedSumSquares_apply,pow_two] using hz) hi
  refine ⟨p,?_⟩
  funext i
  change p (standard a i) = z i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [standard_last,map_one,hl]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [standard_root,hr]
  · rw [standard_front]
    exact hf k

theorem standard_null (ha : Aniso a) : diagonal a (Chart a) (standard a) = 0 := by
  simpa [diagonal,weightedSumSquares_apply,pow_two] using
    standard_quad (anisotropic_coeff_ne_zero a ha)

def chartEval (ha : Aniso a) : RingOf (quad a) →ₐ[F] Chart a :=
  desc (aeval (standard a)) ((quad_eval _).trans (standard_null ha))

theorem chart_root (ha : Aniso a) : chartEval ha ∘ root a = standard a :=
  by
    funext i
    simp only [Function.comp_apply,chartEval,root,desc_quot,aeval_X]

set_option maxHeartbeats 1100000 in
theorem chart_faithful (ha : Aniso a) {n : ℕ} {v : RingOf (quad a)}
    (hv : v ∈ Dilation.layer F (root a) n) (h : chartEval ha v = 0) : v = 0 := by
  let A := RingOf (quad a)
  letI : IsDomain A := domain ha
  let L := FractionRing A
  let j : A →ₐ[F] L := IsScalarTower.toAlgHom F A L
  have hj : Function.Injective j := IsFractionRing.injective A L
  let x := root a
  let k := Fin.last (m+2)
  let t := x k
  have ht : chartEval ha t = 1 := (congrFun (chart_root ha) k).trans (standard_last _)
  have hn : j t ≠ 0 := by
    intro h0
    have he := hj (h0.trans (map_zero j).symm)
    rw [he,map_zero] at ht
    exact zero_ne_one ht
  let z := (j t)⁻¹ • (j ∘ x)
  have hcoord (i) : z i * j t = j (x i) := by
    change (j t)⁻¹ * j (x i) * j t = j (x i)
    rw [mul_right_comm,inv_mul_cancel₀ hn,one_mul]
  have hl : z k = 1 := inv_mul_cancel₀ hn
  have hz : diagonal a L z = 0 := by
    rw [show z = _ from rfl,QuadraticMap.map_smul,← diagonal_map,(root_universal a).null,
      map_zero,smul_zero]
  let y : Fin (m+1) → A := fun i => x i.castSucc.castSucc
  have hy : chartEval ha ∘ y = front (standard a) :=
    funext fun i => congrFun (chart_root ha) i.castSucc.castSucc
  have hi : Function.Injective (aeval (R := F) (front z)) := by
    apply normalized_inj (x := y) ht hj (fun i => hcoord i.castSucc.castSucc)
    rw [hy,eval_standard]
    exact inc_inj
  obtain ⟨p,hp⟩ := generic_coordinate ha z hl hz hi
  have he (i) : (p.comp (chartEval ha)) (x i) * j t = j (x i) := by
    change p (chartEval ha (root a i)) * j t = _
    rw [show chartEval ha (root a i) = _ from congrFun (chart_root ha) i,
      show p (standard a i) = _ from congrFun hp i]
    exact hcoord i
  have hv' := homogeneous_pair _ _ _ he hv
  rw [AlgHom.comp_apply,h,map_zero,zero_mul] at hv'
  exact hj (hv'.symm.trans (map_zero j).symm)

#print axioms chart_faithful
end Kap15.Moving.Cone
end

