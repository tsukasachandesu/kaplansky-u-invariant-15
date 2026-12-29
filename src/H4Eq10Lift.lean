/-
Adapted from openai/math, commit 0364b3e06d1c3b91010358658966a9ae79491f15,
BSD/Plate/Bertini.lean and BSD/Common/Sch/GenericSmooth.lean.
Modified for Lean 4.33.1 for simultaneous polynomial sections over a smooth algebra.
Apache-2.0, see BSD387/LICENSE-openai-math.
-/
import H4BertiniDifferential

/-! # 任意のパラメータ方向への双対数の持ち上げ -/
noncomputable section
open TrivSqZeroExt MvPolynomial H4.LM.Bertini
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k K R σ ι : Type} [Field k] [Field K] [CommRing R]

private theorem liftDual [CharZero K] [IsDomain R] (q : R →+* Dual K)
    (h : Function.Injective ((fstHom K K K).toRingHom.comp q)) :
    ∃ i : K →+* Dual K, (∀ x, (i x).fst = x) ∧ ∀ x, i (q x).fst = q x := by
  let p := (fstHom K K K).toRingHom
  have hu (y : nonZeroDivisors R) : IsUnit (q y) :=
    isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff (p.comp q) h).mpr (nonZeroDivisors.ne_zero y.property)))
  let f : FractionRing R →+* Dual K := IsLocalization.lift hu
  let L := FractionRing R
  let := f.toAlgebra
  let := (p.comp f).toAlgebra
  have : Algebra.FormallySmooth L K := by
    obtain ⟨s,hs⟩ := exists_isTranscendenceBasis L K
    have := hs.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable hs.1
  let g : Dual K →ₐ[L] K := ⟨p,fun _ => rfl⟩
  have hg : RingHom.ker g.toRingHom ^ 2 = ⊥ := by
    rw [pow_two,eq_bot_iff,Ideal.mul_le]
    intro a ha b hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    change a * b = 0
    ext <;> simp [ha,hb]
  obtain ⟨j,hj⟩ : ∃ j, g.comp j = AlgHom.id L K :=
    Exists.intro _ (Algebra.FormallySmooth.comp_liftOfSurjective (.id L K) g
      (fun x => ⟨inl x,rfl⟩) ⟨2,hg⟩)
  refine ⟨j.toRingHom,fun x => DFunLike.congr_fun hj x, fun x => ?_⟩
  have e : f (algebraMap R L x) = q x := IsLocalization.lift_eq hu _
  rw [← e]
  exact j.commutes (algebraMap R L x)

theorem direction [CharZero k] (a : k →+* K) (b : σ → K)
    (hinj : Function.Injective (eval₂Hom a b)) (x : σ → Dual K) (hx : ∀ j, (x j).fst = b j) :
    ∃ i : K →+* Dual K, (∀ z, (i z).fst = z) ∧
      (∀ z, (i (a z)).snd = 0) ∧ ∀ j, i (b j) = x j := by
  let := a.toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k K)
  let q := eval₂Hom ((inlHom K K).comp a) x
  have w : (fstHom K K K).toRingHom.comp q = eval₂Hom a b := by
    unfold q; rw [comp_eval₂Hom]
    exact congrArg (eval₂Hom a) (funext hx)
  obtain ⟨i,h,e⟩ := liftDual q (by rwa [w])
  refine ⟨i,h,fun z => ?_,fun j => ?_⟩
  · have he := e (C z)
    rw [show q (C z) = _ from eval₂Hom_C ..] at he
    exact congrArg TrivSqZeroExt.snd he
  · have he := e (X j)
    rw [show q (X j) = _ from eval₂Hom_X' ..,hx] at he
    exact he

variable [Algebra k R] [Algebra.Smooth k R]

/-- 係数上の微分を、有限個の座標環値導分を用いて同時に表す。 -/
theorem expand (u : R →+* K) (i : K →+* Dual K)
    (hi : ∀ x, (i x).fst = x) (hk : ∀ x, (i (u (algebraMap k R x))).snd = 0) :
    ∃ (n : ℕ) (d : Fin n → Derivation k R R) (c : Fin n → K),
      ∀ x, (i (u x)).snd = ∑ t, u (d t x) * c t := by
  let := u.toAlgebra
  let := (u.comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let v : R →ₗ[k] K := {
    toFun x := (i (u x)).snd
    map_add' x y := by simp
    map_smul' a x := by
      change (i (u (a • x))).snd = a • (i (u x)).snd
      have e : (i (u (algebraMap k R a))).snd = 0 := hk a
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,snd_mul,hi,e,smul_zero,add_zero]
      rfl }
  let δ : Derivation k R K := Derivation.mk' v (by
    intro x y
    change (i (u (x * y))).snd = x • (i (u y)).snd + y • (i (u x)).snd
    rw [map_mul,map_mul,snd_mul,hi,hi,Algebra.smul_def x,Algebra.smul_def y]
    change _ + ((i (u x)).snd * u y) = _ + (u y * (i (u x)).snd)
    rw [mul_comm _ (u y)]
    rfl)
  obtain ⟨n,f,g,_,_,e⟩ := Module.Finite.exists_comp_eq_id_of_projective R Ω[R⁄k]
  let v := δ.liftKaehlerDifferential.comp f
  let d (t : Fin n) := ((LinearMap.proj t).comp g).compDer (KaehlerDifferential.D k R)
  have eq (x : R) : δ x = ∑ t, algebraMap R K (d t x) * v (Pi.single t 1) := by
    have h : f (g (KaehlerDifferential.D k R x)) = KaehlerDifferential.D k R x :=
      DFunLike.congr_fun e _
    have exp (z : Fin n → R) : z = ∑ t, z t • Pi.single t (1:R) := by
      ext t
      simp [Finset.sum_apply,Pi.single_apply]
    have hv : δ x = v (g (KaehlerDifferential.D k R x)) := by
      simp [v,h]
    rw [hv,exp (g (KaehlerDifferential.D k R x)),map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul,Algebra.smul_def]
    rfl
  exact ⟨n,d,fun t => v (Pi.single t 1),eq⟩

#print axioms direction
#print axioms expand
end H4.Stacks433.Eq10.Transverse
end
