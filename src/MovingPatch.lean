import Mathlib

/-! Orthogonal moving and regularity over an arbitrary coefficient ring. -/

/- Clearing a row membership in an arbitrary localization. -/

namespace Kap15.Moving
variable {A B ι κ : Type} [CommRing A] [CommRing B] [Algebra A B]
    (S : Submonoid A) [IsLocalization S B]

include S in
theorem regular_local {h : A} (hh : Function.Injective (fun x : A => h*x)) :
    Function.Injective (fun x : B => algebraMap A B h * x) := by
  intro x y he
  change algebraMap A B h * x = algebraMap A B h * y at he
  obtain ⟨u,v,d,hx,hy⟩ := IsLocalization.surj₂ S B x y
  have ha : algebraMap A B (h*u) = algebraMap A B (h*v) := by
    rw [map_mul,map_mul,←hx,←hy,←mul_assoc,←mul_assoc,he]
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists S B).mp ha
  have eq : (c:A) * u = (c:A) * v := hh (by
    change h * (↑c * u) = h * (↑c * v)
    rwa [mul_left_comm h,mul_left_comm h])
  apply (IsLocalization.map_units B d).mul_left_inj.mp
  rw [hx,hy]
  exact (IsLocalization.eq_iff_exists S B).mpr ⟨c,eq⟩

theorem clear_same [Fintype ι] {x y : ι → A}
    (h : ∀ i, algebraMap A B (x i) = algebraMap A B (y i)) :
    ∃ d : S, ∀ i, (d:A) * x i = (d:A) * y i := by
  classical
  choose s hs using fun i => (IsLocalization.eq_iff_exists S B).mp (h i)
  refine ⟨∏ i, s i,fun i => ?_⟩
  obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  rw [ht,Submonoid.coe_mul,mul_comm (s i : A),mul_assoc,mul_assoc,hs]

theorem clear_rows [Fintype ι] [Fintype κ] (g : κ → ι → A)
    (b : ι → A) (t : κ → B)
    (ht : ∀ i, algebraMap A B (b i) = ∑ j, algebraMap A B (g j i) * t j) :
    ∃ (d : S) (v : κ → A), ∀ i, (d:A) * b i = ∑ j, g j i * v j := by
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finite S t
  have hu (j) : ∃ u, algebraMap A B u = algebraMap A B (c:A) * t j := by
    rw [← Algebra.smul_def]
    exact hc j
  choose u hu using hu
  have hm (i) : algebraMap A B ((c:A) * b i) = algebraMap A B (∑ j, g j i * u j) := by
    rw [map_mul,ht,Finset.mul_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,hu,mul_left_comm]
  obtain ⟨d,hd⟩ := clear_same S (x := fun i => (c:A) * b i)
    (y := fun i => ∑ j, g j i * u j) hm
  refine ⟨d*c, fun j => (d:A) * u j,fun i => ?_⟩
  rw [Submonoid.coe_mul,mul_assoc,hd,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end Kap15.Moving


namespace Kap15.Moving
variable {A B ι κ : Type} [CommRing A] [CommRing B] [Fintype κ]

def RowsRegular (h : A) (g : κ → ι → A) : Prop :=
  ∀ (b : ι → A) (t : κ → A), (∀ i, h * b i = ∑ j, g j i * t j) →
    ∃ v : κ → A, ∀ i, b i = ∑ j, g j i * v j

theorem RowsRegular.localize [Fintype ι] {h : A} {g : κ → ι → A}
    (hh : RowsRegular h g) (S : Submonoid A) [Algebra A B] [IsLocalization S B] :
    RowsRegular (algebraMap A B h) (fun j i => algebraMap A B (g j i)) := by
  intro b t he
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finite S b
  have hu (i) : ∃ u, algebraMap A B u = algebraMap A B (c:A) * b i := by
    rw [← Algebra.smul_def]
    exact hc i
  choose u hu using hu
  have eq (i) : algebraMap A B (h * u i) = ∑ j,
      algebraMap A B (g j i) * (algebraMap A B (c:A) * t j) := by
    rw [map_mul,hu,mul_left_comm,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  obtain ⟨d,v,hv⟩ := clear_rows S g (fun i => h * u i) _ eq
  obtain ⟨w,hw⟩ := hh (fun i => (d:A) * u i) v (fun i => (mul_left_comm _ _ _).trans (hv i))
  let a := algebraMap A B ((d*c:S):A)
  have ha : IsUnit a := IsLocalization.map_units B (d*c)
  obtain ⟨r,hr⟩ := ha.exists_right_inv
  refine ⟨fun j => r * algebraMap A B (w j),fun i => ?_⟩
  have hi : a * b i = ∑ j, algebraMap A B (g j i) * algebraMap A B (w j) := by
    unfold a
    rw [Submonoid.coe_mul,map_mul,mul_assoc,← hu,←map_mul,hw,map_sum]
    simp only [map_mul]
  apply ha.mul_right_inj.mp
  rw [hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm a,←mul_assoc a,hr,one_mul]

end Kap15.Moving


/-
# Translating the columns before taking a hyperplane section

Over the polynomial parameter ring, a translated matrix can be made
constant in the coordinates of the section. A linear retraction of
multiplication by the cutting equation then acts on its coefficients.
This works for a reducible section and for matrices with base points.
-/

noncomputable section
namespace Kap15.Moving
open MvPolynomial

variable {A F σ ι κ : Type} [CommRing A] [CommRing F] [Algebra F A]

def shift (u : σ → A) : MvPolynomial σ A →+* MvPolynomial σ A :=
  eval₂Hom C (fun j => X j + C (u j))

@[simp] theorem shift_C (u : σ → A) (a : A) : shift u (C a) = C a := by
  simp [shift]
@[simp] theorem shift_X (u : σ → A) (i : σ) : shift u (X i) = X i + C (u i) := by
  simp [shift]

theorem shift_shift (u v : σ → A) (p : MvPolynomial σ A) :
    shift u (shift v p) = shift (u+v) p := by
  suffices h : (shift u).comp (shift v) = shift (u+v) from DFunLike.congr_fun h p
  ext <;> simp [add_assoc]

@[simp] theorem shift_zero (p : MvPolynomial σ A) : shift 0 p = p := by
  suffices h : shift (0 : σ → A) = RingHom.id _ from DFunLike.congr_fun h p
  ext <;> simp

@[simp] theorem unshift (u : σ → A) (p : MvPolynomial σ A) : shift (-u) (shift u p) = p := by
  rw [shift_shift,neg_add_cancel,shift_zero]

@[simp] theorem reshift (u : σ → A) (p : MvPolynomial σ A) : shift u (shift (-u) p) = p := by
  rw [shift_shift,add_neg_cancel,shift_zero]

def retractPoly (r : A →ₗ[F] A) (p : MvPolynomial σ A) : MvPolynomial σ A :=
  AddMonoidAlgebra.map r.toAddMonoidHom p

@[simp] theorem coeff_retractPoly (r : A →ₗ[F] A) (p : MvPolynomial σ A) (m : σ →₀ ℕ) :
    MvPolynomial.coeff m (retractPoly r p) = r (MvPolynomial.coeff m p) := rfl

def SplitMul (R : Type) [CommRing R] [Algebra R A] (h : A) : Prop :=
  ∃ r : A →ₗ[R] A, ∀ x, r (h*x) = x

variable [Fintype κ]

theorem row_retract {h : A} (hh : SplitMul F h)
    (g : κ → ι → MvPolynomial σ F) (b : ι → MvPolynomial σ A) (t : κ → MvPolynomial σ A)
    (he : ∀ i, C h * b i = ∑ j, MvPolynomial.map (algebraMap F A) (g j i) * t j) :
    ∃ s : κ → MvPolynomial σ A,
      ∀ i, b i = ∑ j, MvPolynomial.map (algebraMap F A) (g j i) * s j := by
  classical
  obtain ⟨r,hl⟩ := hh
  refine ⟨fun j => retractPoly r (t j), ?_⟩
  intro i
  ext d
  have hx := congrArg (fun p : MvPolynomial σ A => r (MvPolynomial.coeff d p)) (he i)
  simp only [coeff_C_mul,hl,coeff_sum,map_sum] at hx
  rw [hx,coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coeff_mul,coeff_map,map_sum,coeff_retractPoly]
  exact Finset.sum_congr rfl fun a _ => by rw [← Algebra.smul_def,← Algebra.smul_def,map_smul]

/-- Dividing out the hyperplane equation inside the row module is valid
even when the coefficient ring has zero divisors. -/
theorem translated_cut {h : A} (hh : ∀ g : κ → ι → MvPolynomial σ F, RowsRegular (C h) (fun j i => MvPolynomial.map (algebraMap F A) (g j i)))
    (u : σ → A) (g : κ → ι → MvPolynomial σ F) (b : ι → MvPolynomial σ A)
    (t : κ → MvPolynomial σ A)
    (he : ∀ i, C h * b i =
      ∑ j, shift u (MvPolynomial.map (algebraMap F A) (g j i)) * t j) :
    ∃ s : κ → MvPolynomial σ A,
      ∀ i, b i = ∑ j, shift u (MvPolynomial.map (algebraMap F A) (g j i)) * s j := by
  have e (i) := congrArg (shift (-u)) (he i)
  simp only [map_mul,shift_C,map_sum,unshift] at e
  obtain ⟨s,hs⟩ := hh g (fun i => shift (-u) (b i)) (fun j => shift (-u) (t j)) e
  refine ⟨fun j => shift u (s j),fun i => ?_⟩
  simpa only [reshift,map_sum,map_mul] using congrArg (shift u) (hs i)

end Kap15.Moving
end

/-
# Affine translations on a quadric

For a null vector u and a vector e paired to 1 with u, the usual
orthogonal transvection with parameter projected onto u-perp is linear
in the moved point. On the chart B(u,x) ≠ 0 its normalized image
depends only on the sum of the parameter and the normalized point.
-/

noncomputable section
namespace Kap15.Moving
open QuadraticMap

variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (q : QuadraticForm A V) (u e t x : V)

def tangent : V := t - polar q u t • e

def slide (v : V) : V :=
  x + polar q u x • v - (polar q x v + polar q u x * q v) • u

def motion : V := slide q u x (tangent q u e t)

def patch : V :=
  let z := e + tangent q u e t
  z - q z • u

theorem tangent_perp (he : polar q u e = 1) : polar q u (tangent q u e t) = 0 := by
  rw [tangent,polar_sub_right,polar_smul_right,he,smul_eq_mul,mul_one,sub_self]

theorem slide_q (hu : q u = 0) {v : V} (hv : polar q u v = 0) :
    q (slide q u x v) = q x := by
  simp only [slide, sub_eq_add_neg, QuadraticMap.map_add q, q.map_neg, q.map_smul,
    polar_add_left,polar_smul_left,polar_neg_right,polar_smul_right,
    polar_comm q v u,polar_comm q x u,smul_eq_mul,hu,hv]
  ring

theorem motion_q (hu : q u = 0) (he : polar q u e = 1) : q (motion q u e t x) = q x :=
  slide_q q u x hu (tangent_perp q u e t he)

theorem linear_motion (a b : A) (y : V) :
    motion q u e t (a • x + b • y) = a • motion q u e t x + b • motion q u e t y := by
  simp only [motion,slide,polar_add_left,polar_add_right,polar_smul_left,polar_smul_right,
    smul_eq_mul]
  module

theorem patch_q (hu : q u = 0) (he : polar q u e = 1) : q (patch q u e t) = 0 := by
  let z := e + tangent q u e t
  have hz : polar q z u = 1 := by
    rw [polar_comm, show z = e + tangent q u e t from rfl,polar_add_right,tangent_perp q u e t he,he,add_zero]
  change q (z - q z • u) = 0
  simp only [sub_eq_add_neg, QuadraticMap.map_add q, q.map_neg, q.map_smul,
    polar_neg_right,polar_smul_right,smul_eq_mul,hu,hz]
  ring

@[simp] theorem motion_zero : motion q u e (0:V) x = x := by
  simp [motion,tangent,slide,polar]

/-- On a standard affine open the moving parameter disentangles the
coordinates of the point from all the row polynomials at once. -/
theorem motion_chart (hx : q x = 0) (r : A) (hr : r * polar q u x = 1) :
    motion q u e t x = polar q u x • patch q u e (t + r • x) := by
  have he : e + tangent q u e (t + r • x) = r • x + tangent q u e t := by
    rw [tangent,polar_add_right,polar_smul_right,smul_eq_mul,hr,add_smul,one_smul,tangent]
    abel
  let v := tangent q u e t
  have hv : q (r • x + v) = q v + r * polar q x v := by
    rw [QuadraticMap.map_add q, q.map_smul, hx,smul_zero,zero_add,polar_smul_left,smul_eq_mul]
  unfold patch
  rw [he]
  change slide q u x v = polar q u x • (r • x + v - q (r • x + v) • u)
  rw [hv, smul_sub, smul_add,smul_smul, mul_comm (polar q u x) r,hr,one_smul,
    smul_smul,mul_add,← mul_assoc (polar q u x) r,mul_comm (polar q u x) r,hr,one_mul,
    add_comm (polar q u x * q v)]
  rfl

end Kap15.Moving
end

/- Compatibility of the orthogonal chart with coefficient extension. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial QuadraticMap

variable {F A B σ : Type} [CommRing F] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B]

theorem homogeneous_scale {d : ℕ} {f : MvPolynomial σ F} (hf : f.IsHomogeneous d)
    (c : A) (x : σ → A) : aeval (c • x) f = c^d * aeval x f := by
  classical
  rw [f.as_sum, map_sum,map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hd : ∑ i ∈ m.support, m i = d := by
    rw [← hf (Finsupp.mem_support_iff.mp hm),Finsupp.weight_apply]
    simp [Finsupp.sum]
  rw [aeval_monomial, aeval_monomial]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finsupp.prod,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hd]
  ring

variable [Fintype σ] [DecidableEq σ]

def diagonal (a : σ → F) (A : Type) [CommRing A] [Algebra F A] : QuadraticForm A (σ → A) :=
  weightedSumSquares A (fun i => algebraMap F A (a i))

variable (a : σ → F)

theorem diagonal_map (j : A →ₐ[F] B) (x : σ → A) :
    j (diagonal a A x) = diagonal a B (j ∘ x) := by
  simp [diagonal,weightedSumSquares_apply,smul_eq_mul]

theorem polar_map (j : A →ₐ[F] B) (x y : σ → A) :
    j (polar (diagonal a A) x y) = polar (diagonal a B) (j ∘ x) (j ∘ y) := by
  have h : j ∘ (x + y) = j ∘ x + j ∘ y := funext fun i => map_add j (x i) (y i)
  simp only [polar,map_sub,diagonal_map,h]

theorem patch_map (j : A →ₐ[F] B) (u e t : σ → A) :
    j ∘ patch (diagonal a A) u e t = patch (diagonal a B) (j ∘ u) (j ∘ e) (j ∘ t) := by
  let w := e + tangent (diagonal a A) u e t
  have hw : j ∘ w = j ∘ e + tangent (diagonal a B) (j ∘ u) (j ∘ e) (j ∘ t) := by
    ext i
    simp [w,tangent,polar_map]
  change j ∘ (w - diagonal a A w • u) = _
  simp only [patch]
  rw [← hw]
  ext i
  simp [diagonal_map]

def plug (w : σ → A) : MvPolynomial σ F →ₐ[F] MvPolynomial σ A :=
  aeval (fun i => X i + C (w i))

theorem shift_map (w : σ → A) (p : MvPolynomial σ F) :
    shift w (MvPolynomial.map (algebraMap F A) p) = plug w p := by
  suffices h : (shift w).comp (MvPolynomial.map (algebraMap F A)) =
      (plug w).toRingHom from DFunLike.congr_fun h p
  ext <;> simp [plug,IsScalarTower.algebraMap_eq F A (MvPolynomial σ A)]

theorem evaluate_patch (u e : σ → F) (t : σ → A) (f : MvPolynomial σ F) :
    aeval t (aeval (patch (diagonal a (MvPolynomial σ F)) (C ∘ u) (C ∘ e) X) f) =
    aeval (patch (diagonal a A) ((algebraMap F A) ∘ u) ((algebraMap F A) ∘ e) t) f := by
  rw [comp_aeval_apply]
  change aeval (aeval t ∘ patch (diagonal a (MvPolynomial σ F)) (C ∘ u) (C ∘ e) X) f = _
  rw [patch_map]
  have h (v : σ → F) : aeval t ∘ (C ∘ v) = (algebraMap F A) ∘ v := by ext i; simp
  rw [h u,h e, show aeval t ∘ (X : σ → MvPolynomial σ F) = t by ext i; simp]

end Kap15.Moving
end

/- A general orthogonal displacement respects a regular linear section
on every standard open. The proof uses only polynomial coefficients. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial QuadraticMap

variable {F A σ ι κ : Type} [CommRing F] [CommRing A] [Algebra F A]
    [Fintype σ] [DecidableEq σ] (a u e : σ → F)

def moved (x : σ → A) : σ → MvPolynomial σ A :=
  motion (diagonal a (MvPolynomial σ A))
    (algebraMap F (MvPolynomial σ A) ∘ u) (algebraMap F (MvPolynomial σ A) ∘ e) X (C ∘ x)

def coord (x : σ → A) : A := polar (diagonal a A) (algebraMap F A ∘ u) x

def placed (f : MvPolynomial σ F) :=
  aeval (patch (diagonal a (MvPolynomial σ F)) (C ∘ u) (C ∘ e) X) f

theorem moved_entry {x : σ → A} (hx : diagonal a A x = 0) (r : A)
    (hr : r * coord a u x = 1) {d : ℕ} {f : MvPolynomial σ F} (hf : f.IsHomogeneous d) :
    aeval (moved a u e x) f =
      C (coord a u x ^ d) * shift (r • x) (MvPolynomial.map (algebraMap F A) (placed a u e f)) := by
  let j := IsScalarTower.toAlgHom F A (MvPolynomial σ A)
  have hu : algebraMap F (MvPolynomial σ A) ∘ u = j ∘ (algebraMap F A ∘ u) := by
    funext i
    exact (j.commutes (u i)).symm
  have hy : diagonal a (MvPolynomial σ A) (C ∘ x) = 0 := by
    exact (diagonal_map a j x).symm.trans (by rw [hx,map_zero])
  have hz : polar (diagonal a (MvPolynomial σ A))
      (algebraMap F (MvPolynomial σ A) ∘ u) (C ∘ x) = C (coord a u x) := by
    rw [hu]
    exact (polar_map a j (algebraMap F A ∘ u) x).symm
  have hr' : C r * polar (diagonal a (MvPolynomial σ A))
      (algebraMap F (MvPolynomial σ A) ∘ u) (C ∘ x) = 1 := by
    rw [hz,←map_mul,hr,map_one]
  have ht : (X : σ → MvPolynomial σ A) + (C r : MvPolynomial σ A) • (C ∘ x : σ → MvPolynomial σ A) =
      fun i => X i + C ((r • x) i) := by
    funext i
    simp
  rw [moved,motion_chart _ _ _ _ _ hy _ hr',hz, homogeneous_scale hf,←map_pow,
    ht,shift_map,plug,placed,evaluate_patch]

variable [Fintype κ]

theorem regular_on_chart {x : σ → A} (hx : diagonal a A x = 0)
    (r : A) (hr : r * coord a u x = 1) {h : A} (hh : ∀ g : κ → ι → MvPolynomial σ F, RowsRegular (C h) (fun j i => MvPolynomial.map (algebraMap F A) (g j i)))
    {d : κ → ℕ} (g : κ → ι → MvPolynomial σ F) (hg : ∀ j i, (g j i).IsHomogeneous (d j))
    (b : ι → MvPolynomial σ A) (t : κ → MvPolynomial σ A)
    (he : ∀ i, C h * b i = ∑ j, aeval (moved a u e x) (g j i) * t j) :
    ∃ s : κ → MvPolynomial σ A, ∀ i, b i = ∑ j, aeval (moved a u e x) (g j i) * s j := by
  let p := fun j i => placed a u e (g j i)
  let v := fun j => C (coord a u x ^ d j) * t j
  have eq (i) : C h * b i = ∑ j,
      shift (r • x) (MvPolynomial.map (algebraMap F A) (p j i)) * v j := by
    rw [he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [moved_entry a u e hx r hr (hg j i)]
    unfold p v
    ring
  obtain ⟨s,hs⟩ := translated_cut hh (r • x) p b v eq
  refine ⟨fun j => C (r ^ d j) * s j,fun i => ?_⟩
  rw [hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [moved_entry a u e hx r hr (hg j i)]
  unfold p
  rw [mul_comm (C _),mul_assoc,← mul_assoc (C _),← map_mul,← mul_pow,mul_comm (coord a u x),hr,
    one_pow,map_one,one_mul]

end Kap15.Moving
end

/- Localization on an orthogonal chart and clearing all denominators. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial QuadraticMap

variable {F A B σ ι κ : Type} [CommRing F] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [Fintype σ] [DecidableEq σ] (a u e : σ → F)

theorem motion_map (j : A →ₐ[F] B) (v w t x : σ → A) :
    j ∘ motion (diagonal a A) v w t x =
      motion (diagonal a B) (j ∘ v) (j ∘ w) (j ∘ t) (j ∘ x) := by
  have hw : j ∘ tangent (diagonal a A) v w t =
      tangent (diagonal a B) (j ∘ v) (j ∘ w) (j ∘ t) := by
    funext i
    simp [tangent,polar_map]
  unfold motion
  rw [← hw]
  funext i
  simp only [slide,Function.comp_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,map_add,map_sub,map_mul,polar_map,diagonal_map]

theorem moved_map (j : A →ₐ[F] B) (x : σ → A) (p : MvPolynomial σ F) :
    MvPolynomial.map j.toRingHom (aeval (moved a u e x) p) =
      aeval (moved a u e (j ∘ x)) p := by
  let J := MvPolynomial.mapAlgHom (σ := σ) j
  change J (aeval (moved a u e x) p) = _
  rw [comp_aeval_apply]
  change aeval (J ∘ moved a u e x) p = _
  have h (v : σ → F) : J ∘ (algebraMap F (MvPolynomial σ A) ∘ v) =
      algebraMap F (MvPolynomial σ B) ∘ v := funext fun i => J.commutes (v i)
  have hX : J ∘ (X : σ → MvPolynomial σ A) = X := by funext i; simp [J]
  have hC : J ∘ (C ∘ x) = C ∘ (j ∘ x) := by funext i; simp [J]
  rw [moved,motion_map,h u,h e,hX,hC]
  rfl

variable [Fintype ι] [Fintype κ]

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem clear_chart {x : σ → A} (hx : diagonal a A x = 0)
    {h : A} (hh : SplitMul F h)
    {d : κ → ℕ} (g : κ → ι → MvPolynomial σ F) (hg : ∀ j i, (g j i).IsHomogeneous (d j))
    (b : ι → MvPolynomial σ A) (t : κ → MvPolynomial σ A)
    (he : ∀ i, C h * b i = ∑ j, aeval (moved a u e x) (g j i) * t j) :
    ∃ (N : ℕ) (s : κ → MvPolynomial σ A), ∀ i, C (coord a u x) ^ N * b i =
      ∑ j, aeval (moved a u e x) (g j i) * s j := by
  let c := coord a u x
  let S := Submonoid.powers c
  let D := Localization.Away c
  let j := IsScalarTower.toAlgHom F A D
  let J := MvPolynomial.map (σ := σ) j.toRingHom
  have hz : diagonal a D (j ∘ x) = 0 := (diagonal_map a j x).symm.trans (by rw [hx,map_zero])
  have hc : coord a u (j ∘ x) = j c := by
    have h' : j ∘ (algebraMap F A ∘ u) = algebraMap F D ∘ u := funext fun i => j.commutes (u i)
    refine Eq.trans ?_ (polar_map a j (algebraMap F A ∘ u) x).symm
    rw [h']
    rfl
  have hi (g' : κ → ι → MvPolynomial σ F) :
      RowsRegular (C (j h)) (fun k i => MvPolynomial.map (algebraMap F D) (g' k i)) := by
    have hreg : RowsRegular (C h) (fun k i => MvPolynomial.map (algebraMap F A) (g' k i)) :=
      row_retract hh g'
    have hloc := hreg.localize (B := MvPolynomial σ D) (S.map (C (σ := σ)))
    simp only [MvPolynomial.algebraMap_def, MvPolynomial.map_C, MvPolynomial.map_map] at hloc
    rw [IsScalarTower.algebraMap_eq F A D]
    exact hloc
  let r : D := IsLocalization.Away.invSelf c
  have hr : r * coord a u (j ∘ x) = 1 := by
    rw [hc,mul_comm]
    exact IsLocalization.Away.mul_invSelf c
  have he' (i) : C (j h) * J (b i) = ∑ k, aeval (moved a u e (j ∘ x)) (g k i) * J (t k) := by
    have hmap := congrArg J (he i)
    simp only [J,map_mul,map_sum,MvPolynomial.map_C,moved_map] at hmap
    exact hmap
  obtain ⟨s,hs⟩ := regular_on_chart a u e hz r hr hi g hg _ _ he'
  let M := S.map (C (σ := σ))
  have hrow (i) : J (b i) = ∑ k, J (aeval (moved a u e x) (g k i)) * s k := by
    simp only [J,moved_map]
    exact hs i
  obtain ⟨m,v,hv⟩ := clear_rows M (fun k i => aeval (moved a u e x) (g k i)) b s hrow
  obtain ⟨l,⟨n,hn⟩,hl⟩ := m.property
  refine ⟨n,v,fun i => ?_⟩
  rw [← map_pow,show coord a u x ^ n = l from hn,hl]
  exact hv i

end Kap15.Moving
end
#print axioms Kap15.Moving.clear_chart


