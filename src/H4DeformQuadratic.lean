import H4DeformFixed
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! # Smoothness descends through the square-substitution chart -/
noncomputable section
open Polynomial QuadraticAlgebra
namespace H4.LM.Corrected.Pencil.Parity
variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Keep both coordinates of the nilpotent ideal, even at a branch point. -/
def thick (I : Ideal B) (b : B) : Ideal (QuadraticAlgebra B b 0) where
  carrier := {z | z.re ∈ I ∧ z.im ∈ I}
  zero_mem' := ⟨I.zero_mem,I.zero_mem⟩
  add_mem' hx hy := ⟨I.add_mem hx.1 hy.1,I.add_mem hx.2 hy.2⟩
  smul_mem' x y h := by
    change (x*y).re ∈ I ∧ (x*y).im ∈ I
    rw [re_mul,im_mul]
    exact ⟨I.add_mem (I.mul_mem_left _ h.1) (I.mul_mem_left _ h.2),
      I.add_mem (I.add_mem (I.mul_mem_left _ h.2) (I.mul_mem_left _ h.1)) (I.mul_mem_left _ h.2)⟩

theorem thick_square (I : Ideal B) (h : I ^ 2 = ⊥) (b : B) : (thick I b) ^ 2 = ⊥ := by
  rw [pow_two,eq_bot_iff,Ideal.mul_le]
  intro x hx y hy
  have hz {a c : B} (ha : a ∈ I) (hc : c ∈ I) : a*c = 0 := by
    have hm := Ideal.mul_mem_mul ha hc
    rwa [← pow_two,h,Ideal.mem_bot] at hm
  change x.re ∈ I ∧ x.im ∈ I at hx
  change y.re ∈ I ∧ y.im ∈ I at hy
  apply Ideal.mem_bot.mpr
  ext
  · rw [re_mul,hz hx.1 hy.1,mul_assoc,hz hx.2 hy.2,mul_zero,zero_add,re_zero]
  · rw [im_mul,hz hx.1 hy.2,hz hx.2 hy.1,zero_mul,zero_mul,zero_add,zero_add,im_zero]

/-- A lift whose imaginary part vanishes modulo `I` restricts to a genuine
algebra map on real parts: the only product error is quadratic in `I`. -/
theorem take_real (I : Ideal B) (h : I ^ 2 = ⊥) (b : B) (f : A →ₐ[k] QuadraticAlgebra B b 0)
    (hf : ∀ a, (f a).im ∈ I) : ∃ g : A →ₐ[k] B, ∀ a, g a = (f a).re := by
  refine ⟨{ toFun a := (f a).re, map_one' := by rw [map_one]; rfl, map_zero' := by rw [map_zero]; rfl,
            map_mul' := ?_, map_add' := fun a c => by rw [map_add,re_add],
            commutes' := fun r => by rw [f.commutes]; rfl },fun _ => rfl⟩
  intro a c
  have hm := Ideal.mul_mem_mul (hf a) (hf c)
  rw [← pow_two,h,Ideal.mem_bot] at hm
  rw [map_mul,re_mul,mul_assoc,hm,mul_zero,add_zero]

theorem test_root (I : Ideal B) (b : B) :
    ∃ (i : (B ⧸ I) →ₐ[k] (QuadraticAlgebra B b 0 ⧸ thick I b))
      (z : QuadraticAlgebra B b 0 ⧸ thick I b),
    (∀ x, i (Ideal.Quotient.mk I x) = Ideal.Quotient.mk (thick I b) (algebraMap B _ x)) ∧
      z ^ 2 = i (Ideal.Quotient.mk I b) := by
  let Q := QuadraticAlgebra B b 0
  let c := (Ideal.Quotient.mkₐ k (thick I b)).comp (IsScalarTower.toAlgHom k B Q)
  have h (x : B) (hx : x ∈ I) : c x = 0 := by
    change Ideal.Quotient.mk (thick I b) (algebraMap B Q x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨hx,I.zero_mem⟩
  refine ⟨Ideal.Quotient.liftₐ I c h, Ideal.Quotient.mk (thick I b) omega,fun _ => rfl,?_⟩
  change _ = Ideal.Quotient.mk (thick I b) (algebraMap B Q b)
  rw [← map_pow]
  congr 1
  ext <;> simp [pow_two,re_mul,im_mul] <;> rfl

variable {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Extend a map on the `s`-line to the `z`-line once a root of the value of `s` is chosen. -/
theorem extend_root (f : R[X] →ₐ[k] S) (z : S) (hz : z^2 = f X) :
    ∃ g : R[X] →ₐ[k] S, ∀ a, g (expand R 2 a) = f a := by
  let v := eval₂RingHom (f.toRingHom.comp Polynomial.C) z
  have vc (a : R) : v (Polynomial.C a) = f (Polynomial.C a) := by simp [v]
  have vx : v X = z := by simp [v]
  have e : v.comp (expand R 2).toRingHom = f.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change v (expand R 2 (Polynomial.C a)) = f _
      rw [expand_C,vc]
    · change v (expand R 2 X) = f X
      rw [expand_X,map_pow,vx,hz]
  refine ⟨{ v with commutes' := ?_ },fun a => DFunLike.congr_fun e a⟩
  intro r
  change v (algebraMap k R[X] r) = _
  rw [Polynomial.algebraMap_apply,vc,← Polynomial.algebraMap_apply,f.commutes]

variable (J : Ideal R[X])

def squareAlg : (R[X] ⧸ downIdeal J) →ₐ[k] (R[X] ⧸ J) :=
  by
    refine { squareMap J with commutes' := ?_ }
    intro r
    change Ideal.Quotient.mk J (expand R 2 (algebraMap k R[X] r)) =
        Ideal.Quotient.mk J (algebraMap k R[X] r)
    rw [Polynomial.algebraMap_apply,expand_C]

theorem root_quotient (he : Ideal.map (expand R 2) (downIdeal J) = J)
    (f : (R[X] ⧸ downIdeal J) →ₐ[k] S) (z : S) (hz : z^2 = f (Ideal.Quotient.mk (downIdeal J) X)) :
    ∃ g : (R[X] ⧸ J) →ₐ[k] S, ∀ a, g (squareAlg (k := k) J a) = f a := by
  obtain ⟨v,hv⟩ := extend_root (f.comp (Ideal.Quotient.mkₐ k (downIdeal J))) z hz
  have h : J ≤ RingHom.ker v.toRingHom := by
    refine he ▸ ?_
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change v (expand R 2 a) = 0
    rw [hv,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  refine ⟨Ideal.Quotient.liftₐ J v (fun a ha => h ha),fun a => ?_⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact hv a

/-- Descend smoothness through the explicit square-substitution presentation.
The lift into the auxiliary quadratic algebra need not be equivariant. -/
theorem smooth_down [Algebra.Smooth k (R[X] ⧸ J)] [Algebra.FiniteType k R]
    (he : Ideal.map (expand R 2) (downIdeal J) = J) : Algebra.Smooth k (R[X] ⧸ downIdeal J) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp (Algebra.FiniteType.quotient k (downIdeal J))⟩
  intro B _ _ I hi f
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f (Ideal.Quotient.mk (downIdeal J) X))
  obtain ⟨i,z,ei,hz⟩ := test_root (k := k) I b
  rw [hb] at hz
  obtain ⟨g,hg⟩ := root_quotient J he (i.comp f) z hz
  obtain ⟨v,hv⟩ := Algebra.FormallySmooth.exists_lift (thick I b) ⟨2,thick_square I hi b⟩ g
  let u := v.comp (squareAlg (k := k) J)
  have coord (a : R[X] ⧸ downIdeal J) :
      (u a).im ∈ I ∧ Ideal.Quotient.mk I (u a).re = f a := by
    obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (f a)
    have e : Ideal.Quotient.mk (thick I b) (u a) =
        Ideal.Quotient.mk (thick I b) (algebraMap B _ c) := by
      rw [← ei,hc]
      exact (DFunLike.congr_fun hv (squareAlg (k := k) J a)).trans (hg a)
    have hm := Ideal.Quotient.eq.mp e
    change (u a).re - c ∈ I ∧ (u a).im - 0 ∈ I at hm
    rw [sub_zero] at hm
    exact ⟨hm.2,(Ideal.Quotient.eq.mpr hm.1).trans hc⟩
  obtain ⟨w,hw⟩ := take_real I hi b u (fun a => (coord a).1)
  refine ⟨w,?_⟩
  apply AlgHom.ext
  intro a
  change Ideal.Quotient.mk I (w a) = f a
  rw [hw]
  exact (coord a).2

/-- The smooth affine quotient of a nonempty integral ratio chart, including `X=0`. -/
theorem smooth_ratio [CharZero k] [Algebra.Smooth k (R[X] ⧸ J)] [Algebra.FiniteType k R]
    [J.IsPrime] (hx : X ∉ J) (hs : ∀ p ∈ J, aeval (-X : R[X]) p ∈ J) :
    Algebra.Smooth k (R[X] ⧸ downIdeal J) ∧
    Ideal.map (expand R 2) (downIdeal J) = J ∧ (squareMap J).Finite ∧ (squareMap J).Flat ∧
    (letI := (squareMap J).toAlgebra
     Module.finrank (R[X] ⧸ downIdeal J) (R[X] ⧸ J) = 2) := by
  have h2 : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:k) ≠ 0)).map
      (algebraMap k R)
  have h := integral_chart J h2 hs hx
  exact ⟨smooth_down J h.1,h⟩

#print axioms thick_square
#print axioms take_real
#print axioms root_quotient
#print axioms smooth_down
#print axioms smooth_ratio
end H4.LM.Corrected.Pencil.Parity
end
