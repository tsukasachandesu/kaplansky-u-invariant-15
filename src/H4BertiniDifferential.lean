/-
Adapted from openai/math, commit 0364b3e06d1c3b91010358658966a9ae79491f15,
BSD/Plate/Bertini.lean and BSD/Common/Sch/GenericSmooth.lean.
Modified for Lean 4.33.1 using TrivSqZeroExt and derivations on affine rings.
Apache-2.0, see BSD387/LICENSE-openai-math.
-/
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Kaehler
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# 一般係数の微分

OpenAI, BSD 387, Plate/Bertini.lean の lift_dual, coeff_lift, generic と
Common/Sch/GenericSmooth.lean の exists_splitting を参考にした。
ここでは任意の滑らかなアフィン座標環の導分で特異点を検出する。
-/
noncomputable section
open TrivSqZeroExt MvPolynomial
namespace H4.LM.Bertini
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k K R ι : Type} [Field k] [Field K] [CommRing R]
abbrev Dual (K : Type) [Field K] := TrivSqZeroExt K K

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

private theorem coefficient [CharZero k] (a : k →+* K) (b : ι → K)
    (hinj : Function.Injective (eval₂Hom a b)) (j : ι) [DecidableEq ι] :
    ∃ i : K →+* Dual K, (∀ x, (i x).fst = x) ∧
      (∀ x, (i (a x)).snd = 0) ∧ ∀ l, (i (b l)).snd = if l = j then 1 else 0 := by
  let := a.toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k K)
  let b' (l : ι) : Dual K := ⟨b l, if l = j then 1 else 0⟩
  let q := eval₂Hom ((inlHom K K).comp a) b'
  have w : (fstHom K K K).toRingHom.comp q = eval₂Hom a b := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,show q (C r) = _ from MvPolynomial.eval₂Hom_C ..,
        MvPolynomial.eval₂Hom_C]
      rfl
    · intro l
      rw [RingHom.comp_apply,show q (X l) = _ from MvPolynomial.eval₂Hom_X' ..,
        MvPolynomial.eval₂Hom_X']
      rfl
  obtain ⟨i,h,e⟩ := liftDual q (by rwa [w])
  refine ⟨i,h,fun x => ?_,fun l => ?_⟩
  · have he := e (C x)
    rw [show q (C x) = _ from MvPolynomial.eval₂Hom_C ..] at he
    exact congrArg TrivSqZeroExt.snd he
  · have he := e (X l)
    rw [show q (X l) = _ from MvPolynomial.eval₂Hom_X' ..] at he
    exact congrArg TrivSqZeroExt.snd he

variable [Algebra k R] [Algebra.Smooth k R] [Fintype ι]

/-- 拡大体に値を取る導分も、座標環に値を取る導分で検出できる。 -/
private theorem detect [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    (s : ι → R) (b : ι → K) (δ : Derivation k R K)
    (vanish : ∀ d : Derivation k R R, ∑ l, b l * algebraMap R K (d (s l)) = 0) :
    ∑ l, b l * δ (s l) = 0 := by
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
  simp_rw [eq,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun t _ => by rw [← Finset.sum_mul,vanish,zero_mul]


/-- 係数が代数的に独立なとき、特異点は基点に限られる。 -/
theorem generic [CharZero k] (s : ι → R) (u : R →+* K) (b : ι → K)
    (hinj : Function.Injective (eval₂Hom (u.comp (algebraMap k R)) b))
    (zero : ∑ l, b l * u (s l) = 0)
    (vanish : ∀ d : Derivation k R R, ∑ l, b l * u (d (s l)) = 0) (j : ι) :
    u (s j) = 0 := by
  classical
  let := u.toAlgebra
  let := (u.comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨i,hi,hk,hb⟩ := coefficient _ _ hinj j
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
  have h := detect s b δ vanish
  have e : ∑ l, (i (b l * u (s l))).snd = 0 := by
    let t : K →+ K := {
      toFun x := (i x).snd
      map_zero' := by simp
      map_add' _ _ := by simp }
    change ∑ l, t (b l * u (s l)) = 0
    rw [← map_sum,zero,map_zero]
  have hterm (l : ι) : (i (b l * u (s l))).snd =
      b l * δ (s l) + (if l = j then u (s l) else 0) := by
    rw [map_mul,snd_mul,hi,hi,hb]
    split <;> simp [δ,v]
  simp_rw [hterm] at e
  rwa [Finset.sum_add_distrib,h,zero_add,Finset.sum_ite_eq' _ j _,if_pos (Finset.mem_univ j)] at e

#print axioms generic
end H4.LM.Bertini
end
