import H4Moving
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! 独立な座標で切った部分空間の Serre 交点数。 -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory TensorProduct
open H4.Generic.Cycles.Product.Moving
namespace H4.Orthogonal.Transverse
set_option maxHeartbeats 1000000
variable {A R : Type} [CommRing A] [CommRing R]

section
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module A M] [Module A N] [Module A P]

/-- 分裂した射の核への全射は、中央の加群が射影的なら再び分裂する。 -/
private theorem step [Module.Projective A N] (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (ex : Function.Exact f g) (s : P →ₗ[A] N) (hs : ∀ x, g (s (g x)) = g x) :
    ∃ t : N →ₗ[A] M, ∀ x, f (t (f x)) = f x := by
  let u := LinearMap.id (R := A) (M := N) - s.comp g
  have hu (y) : u y ∈ LinearMap.range f := (ex _).mp (by
    change g (y - s (g y)) = 0
    rw [map_sub, hs, sub_self])
  obtain ⟨t,ht⟩ := Module.projective_lifting_property f.rangeRestrict
    (u.codRestrict _ hu) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  refine ⟨t, fun x => ?_⟩
  have h := congrArg Subtype.val (DFunLike.congr_fun ht (f x))
  change f (t (f x)) = f x - s (g (f x)) at h
  rwa [show g (f x) = 0 from (ex _).mpr ⟨x,rfl⟩, map_zero, sub_zero] at h
end

variable [Algebra A R]

private theorem restrictProj (A : Type) [CommRing A] [Algebra A R] [Module.Free A R]
    (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    [Module.Projective R M] : Module.Projective A M := by
  obtain ⟨s,hs⟩ := (Module.projective_def' (R := R) (P := M)).mp inferInstance
  exact Module.Projective.of_split (s.restrictScalars A)
    ((Finsupp.linearCombination R (id : M → M)).restrictScalars A)
    (LinearMap.ext fun x => DFunLike.congr_fun hs x)

private theorem preserve {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module A M] [IsScalarTower A R M]
    [Module R N] [Module A N] [IsScalarTower A R N] (I : Ideal A) (s : M →ₗ[A] N)
    {x : M} (h : x ∈ I.map (algebraMap A R) • (⊤ : Submodule R M)) :
    s x ∈ I.map (algebraMap A R) • (⊤ : Submodule R N) := by
  rw [← Submodule.restrictScalars_mem A, Submodule.restrictScalars_map_smul_eq] at h ⊢
  have e := Submodule.mem_map_of_mem (f := s) h
  rw [Submodule.map_smul''] at e
  exact (Submodule.smul_mono (le_refl I) (show Submodule.map s (⊤ : Submodule A M) ≤ ⊤ from le_top)) e

private theorem tmul_zero (I : Ideal R) {M : Type} [AddCommGroup M] [Module R M] (x : M) :
    (Ideal.Quotient.mk I 1 ⊗ₜ[R] x) = 0 ↔ x ∈ I • (⊤ : Submodule R M) := by
  rw [← (quotTensorEquivQuotSMul M I).map_eq_zero_iff,
    quotTensorEquivQuotSMul_mk_tmul, one_smul, Submodule.Quotient.mk_eq_zero]

private theorem tmul_surj (I : Ideal R) {M : Type} [AddCommGroup M] [Module R M]
    (x : (R ⧸ I) ⊗[R] M) : ∃ y : M, Ideal.Quotient.mk I 1 ⊗ₜ[R] y = x := by
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ (quotTensorEquivQuotSMul M I x)
  exact ⟨y, (quotTensorEquivQuotSMul M I).injective (by
    rw [quotTensorEquivQuotSMul_mk_tmul, one_smul]; exact hy)⟩

local instance resMod (A : Type) [CommRing A] [Algebra A R] (M : ModuleCat.{0} R) :
    Module A M := Module.compHom M (algebraMap A R)

local instance resTower (A : Type) [CommRing A] [Algebra A R] (M : ModuleCat.{0} R) :
    IsScalarTower A R M := IsScalarTower.of_compHom A R M

private theorem split_d (A : Type) [CommRing A] [Algebra A R] [Module.Free A R]
    (Y : ModuleCat.{0} R) [Module A Y] [IsScalarTower A R Y] (hY : Module.Projective A Y)
    (P : ProjectiveResolution Y) (i : ℕ) :
    let d := P.complex.d (i+1) i
    ∃ s : P.complex.X i →ₗ[A] P.complex.X (i+1), ∀ x, d (s (d x)) = d x := by
  have proj (n : ℕ) : Module.Projective A (P.complex.X n) :=
    restrictProj (R := R) A _
  induction i with
  | zero =>
    let g : P.complex.X 0 →ₗ[R] Y := (P.π.f 0).hom
    have hg : Function.Surjective g := (ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance
    obtain ⟨s,hs⟩ := Module.projective_lifting_property (g.restrictScalars A) LinearMap.id hg
    exact step ((P.complex.d 1 0).hom.restrictScalars A) (g.restrictScalars A)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp P.exact₀)
      s (fun x => DFunLike.congr_fun hs _)
  | succ i ih =>
    obtain ⟨s,hs⟩ := ih
    exact step ((P.complex.d (i+2) (i+1)).hom.restrictScalars A)
      ((P.complex.d (i+1) i).hom.restrictScalars A)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ i)) s hs

/-- 第一のイデアルは A からの拡大、第二の商は A 上射影的とする。 -/
theorem higher_zero [Module.Free A R] (I : Ideal A) (J : Ideal R)
    (hJ : Module.Projective A (R ⧸ J)) (i : ℕ) :
    higher (I.map (algebraMap A R)) J i = 0 := by
  let K := I.map (algebraMap A R)
  let X := ModuleCat.of R (R ⧸ K)
  let Y := ModuleCat.of R (R ⧸ J)
  let P := projectiveResolution Y
  have h : Limits.IsZero (((Tor (ModuleCat R) (i+1)).obj X).obj Y) := by
    refine Limits.IsZero.of_iso ?_ (P.isoLeftDerivedObj ((tensoringLeft _).obj X) (i+1))
    erw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (i+2) (i+1) i (by simp) (by simp),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    let f := P.complex.d (i+2) (i+1)
    let g := P.complex.d (i+1) i
    change Function.Exact (X ◁ f) (X ◁ g)
    have ex : Function.Exact f g :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ i)
    obtain ⟨s,hs⟩ := split_d A (ModuleCat.of R (R ⧸ J)) hJ P i
    intro z
    constructor
    · intro hz
      obtain ⟨x,rfl⟩ := tmul_surj K (M := P.complex.X (i+1)) z
      rw [ModuleCat.MonoidalCategory.whiskerLeft_apply] at hz
      have hx : g x ∈ K • (⊤ : Submodule R (P.complex.X i)) := (tmul_zero K _).mp hz
      have he : g (x - s (g x)) = 0 := by rw [map_sub, show g (s (g x)) = g x from hs x, sub_self]
      obtain ⟨y,hy⟩ := (ex _).mp he
      refine ⟨Ideal.Quotient.mk K 1 ⊗ₜ[R] y, ?_⟩
      rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, hy, tmul_sub,
        (tmul_zero K _).mpr (preserve (R := R) I s hx), sub_zero]
    · rintro ⟨w,rfl⟩
      obtain ⟨y,rfl⟩ := tmul_surj K (M := P.complex.X (i+2)) w
      rw [ModuleCat.MonoidalCategory.whiskerLeft_apply,ModuleCat.MonoidalCategory.whiskerLeft_apply,
        show g (f y) = 0 from (ex _).mpr ⟨y,rfl⟩,TensorProduct.tmul_zero]
  exact Module.length_eq_zero_iff.mpr (ModuleCat.subsingleton_of_isZero h)

end H4.Orthogonal.Transverse

namespace H4.Orthogonal.Transverse
open MvPolynomial

theorem vars_ker (σ A : Type) [CommRing A] :
    idealOfVars σ A = RingHom.ker (constantCoeff : MvPolynomial σ A →+* A) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (constantCoeff_X _ _)
  · intro x hx
    let f := Ideal.Quotient.mk (idealOfVars σ A)
    have e : f = (f.comp C).comp constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i
        simp only [RingHom.comp_apply, constantCoeff_X,map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f x = _
    exact (DFunLike.congr_fun e x).trans (by
      rw [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])

variable (α β k : Type) [Field k]
abbrev Coord := MvPolynomial β (MvPolynomial α k)
abbrev first : Ideal (Coord α β k) :=
  (idealOfVars α k).map (algebraMap (MvPolynomial α k) (Coord α β k))
abbrev second : Ideal (Coord α β k) := idealOfVars β (MvPolynomial α k)
def origin : Coord α β k →+* k := constantCoeff.comp constantCoeff

theorem sum_eq :
    first α β k ⊔ second α β k = RingHom.ker (origin α β k) := by
  unfold first second
  rw [vars_ker, vars_ker]
  apply le_antisymm
  · apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change constantCoeff (C x : Coord α β k) ∈ RingHom.ker constantCoeff
      rwa [constantCoeff_C]
    · intro x hx
      change constantCoeff (constantCoeff x) = 0
      rw [RingHom.mem_ker.mp hx, map_zero]
  · intro x hx
    have h₁ : C (constantCoeff x) ∈ first α β k := by
      apply Ideal.mem_map_of_mem
      rw [vars_ker]
      exact hx
    have h₂ : x - C (constantCoeff x) ∈ second α β k := by
      rw [second,vars_ker,RingHom.mem_ker,map_sub,constantCoeff_C,sub_self]
    rw [← vars_ker, ← vars_ker]
    exact Submodule.mem_sup.mpr ⟨_,h₁,_,h₂,add_sub_cancel _ _⟩

theorem onto : Function.Surjective (origin α β k) :=
  fun a => ⟨C (C a), by simp [origin]⟩

/-- 交点の座標環は基礎体。 -/
def pointEquiv : (Coord α β k ⧸ (first α β k ⊔ second α β k)) ≃+* k :=
  (Ideal.quotEquivOfEq (sum_eq α β k)).trans
    (RingHom.quotientKerEquivOfSurjective (onto α β k))

theorem transverse (i : ℕ) : higher (first α β k) (second α β k) i = 0 := by
  apply higher_zero
  rw [second, vars_ker]
  let A := MvPolynomial α k
  let f : Coord α β k →ₐ[A] A := aeval (fun _ => 0)
  have e : (constantCoeff : Coord α β k →+* A) = f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f]
    · intro i; simp [f]
  rw [e]
  have h : Function.Surjective f := fun a => ⟨C a, by simp [f]⟩
  exact Module.Projective.of_equiv (Ideal.quotientKerAlgEquivOfSurjective h).symm.toLinearEquiv

/-- Serre の交点数はどの打切りに対しても 1。 -/
theorem intersection (n : ℕ) : euler (first α β k) (second α β k) n = 1 := by
  rw [euler_of_vanishing _ _ n (transverse α β k),sum_eq]
  have h := RingHom.ker_isMaximal_of_surjective _ (onto α β k)
  have length : Order.coheight (RingHom.ker (origin α β k)) = 1 := by
    rw [← Module.length_quotient]
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr ⟨_, h, ⟨LinearEquiv.refl _ _⟩⟩
  simp [length]

end H4.Orthogonal.Transverse
#print axioms H4.Orthogonal.Transverse.intersection
end
