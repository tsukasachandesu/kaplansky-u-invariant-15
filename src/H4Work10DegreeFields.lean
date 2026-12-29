import H4Work10CoordinatesFG
import H4Work05SpanDegree

/-! # 分裂した零次元ファイバーの次数を全ての極大イデアルで足す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
open Kap15.H4Coordinates.Cuts.Pencil
open scoped Classical TensorProduct
namespace H4.Work.T10
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

section
variable (E A : Type) [Field E] [CommRing A] [Algebra E A]

def closedOfMax (m : MaximalSpectrum A) : Spec (.of A) :=
  (⟨m.asIdeal,inferInstance⟩ : PrimeSpectrum A)

theorem degree_max (m : MaximalSpectrum A) :
    residueDegree (Spec.map (CommRingCat.ofHom (algebraMap E A))) (closedOfMax A m) =
      Module.finrank E (A ⧸ m.asIdeal) := by
  let : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field _
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m.asIdeal))
  let p := Spec.map (CommRingCat.ofHom (algebraMap E A))
  let x := genericPoint (Spec (.of (A ⧸ m.asIdeal)))
  have e : i x = closedOfMax A m := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk m.asIdeal) x.asIdeal = m.asIdeal
    rw [show x.asIdeal = ⊥ from Ideal.eq_bot_of_prime x.asIdeal]
    exact Ideal.mk_ker
  have eq : i ≫ₛ p = Spec.map (CommRingCat.ofHom (algebraMap E (A ⧸ m.asIdeal))) := by
    unfold i p
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,IsScalarTower.algebraMap_eq E A (A ⧸ m.asIdeal)]
    rfl
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have h := residueDegree_comp i p x
  rw [eq,residue_degree_spec,degree_algebra,residueDegree_one i,mul_one,e] at h
  exact h.symm

theorem sum_degrees [Module.Finite E A] [_root_.IsReduced A]
    {ι : Type} (s : Finset ι) (w : ι → ℕ) (z : Spec (.of A) → ι)
    (inj : Function.Injective z) (mem : ∀ i, i ∈ s ↔ i ∈ Set.range z)
    (val : ∀ t, w (z t) = residueDegree (Spec.map (CommRingCat.ofHom (algebraMap E A))) t) :
    ∑ i ∈ s, w i = Module.finrank E A := by
  have : IsArtinianRing A := isArtinian_of_tower E inferInstance
  let := Fintype.ofFinite (MaximalSpectrum A)
  have eq := ((IsArtinianRing.equivPi A).restrictScalars E).toLinearEquiv.finrank_eq
  rw [Module.finrank_pi_fintype] at eq
  rw [eq]
  symm
  apply Finset.sum_bij (fun m _ => z (closedOfMax A m))
  · exact fun _ _ => (mem _).mpr ⟨_,rfl⟩
  · intro i _ j _ h
    exact MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal (inj h))
  · intro i hi
    obtain ⟨x,rfl⟩ := (mem _).mp hi
    exact ⟨⟨x.asIdeal,Ideal.isMaximal_of_isPrime _⟩,Finset.mem_univ _,rfl⟩
  · intro m _
    rw [val,degree_max]
end

theorem integral_residue {X Y : Scheme.{0}} (d : X ⟶ Y) [IsIntegralHom d] (x : X) :
    (d.residueFieldMap x).hom.IsIntegral := by
  have := integral_fiber d (d x)
  have : IsClosedImmersion (d.asFiberHom x) :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Hom.range_asFiberHom]; exact isClosed_singleton)
  have : IsIntegralHom (d.fiberToSpecResidueField (d x)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  rw [← IsIntegralHom.SpecMap_iff,← Scheme.Hom.asFiberHom_fiberToSpecResidueField]
  infer_instance

/-- 次数零は代数拡大で分かれた各枝でも零。 -/
theorem degree_zero {K E L M : Type} [Field K] [Field E] [Field L] [Field M]
    (i : K →+* E) (j : K →+* L) (a : E →+* M) (b : L →+* M)
    (sq : a.comp i = b.comp j) (alg : i.IsIntegral) (ft : j.EssFiniteType)
    (h : fieldDegree j = 0) : fieldDegree a = 0 := by
  by_contra ha
  let := a.toAlgebra
  have mf : a.Finite := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero ha)
  have al := RingHom.IsIntegral.trans i a alg mf.to_isIntegral
  rw [sq] at al
  let := j.toAlgebra
  let := (b.comp j).toAlgebra
  have : Algebra.IsIntegral K M := ⟨al⟩
  let v : L →ₐ[K] M := ⟨b,fun _ => rfl⟩
  have := Algebra.IsIntegral.of_injective v b.injective
  have : Algebra.EssFiniteType K L := ft
  have : Module.Finite K L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact (Module.finrank_pos (R:=K) (M:=L)).ne' h

#print axioms sum_degrees
#print axioms degree_zero

section
variable {K E L : Type} [Field K] [Field E] [Field L]
  {T : Scheme.{0}} {a : T ⟶ Spec (.of E)} {b : T ⟶ Spec (.of L)}
  {i : Spec (.of E) ⟶ Spec (.of K)} {j : Spec (.of L) ⟶ Spec (.of K)}

theorem field_sum [CharZero K] (pb : IsPullback a b i j)
    (alg : (Spec.preimage i).hom.IsIntegral) (ft : (Spec.preimage j).hom.EssFiniteType)
    {ι : Type} (s : Finset ι) (w : ι → ℕ) (z : T → ι)
    (inj : Function.Injective z) (mem : ∀ u, u ∈ s ↔ u ∈ Set.range z)
    (val : ∀ t, w (z t) = residueDegree a t) :
    ∑ u ∈ s, w u = fieldDegree (Spec.preimage j).hom := by
  let := (Spec.preimage i).hom.toAlgebra
  let := (Spec.preimage j).hom.toAlgebra
  by_cases hz : fieldDegree (Spec.preimage j).hom = 0
  · rw [hz]
    apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨x,rfl⟩ := (mem u).mp hu
    rw [val]
    let m := T.fromSpecResidueField x
    have eq := congrArg Spec.preimage (congrArg (fun f => m ≫ₛ f) pb.w)
    simp only [← Category.assoc,Spec.preimage_comp] at eq
    have ze := degree_zero (Spec.preimage i).hom (Spec.preimage j).hom
      (Spec.preimage (m ≫ₛ a)).hom (Spec.preimage (m ≫ₛ b)).hom
      (congrArg CommRingCat.Hom.hom eq)
      alg ft hz
    let e := genericPoint (Spec (T.residueField x))
    have h := residue_degree_spec (Spec.preimage (m ≫ₛ a)).hom e
    rw [ze] at h
    change residueDegree (Spec.map (Spec.preimage (m ≫ₛ a))) e = 0 at h
    rw [Spec.map_preimage,residueDegree_comp,residueDegree_one m,mul_one] at h
    simpa only [m,Scheme.fromSpecResidueField_apply] using h
  have : Module.Finite K L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz)
  have := Algebra.FormallyUnramified.of_isSeparable K L
  have := Algebra.FormallyUnramified.isReduced_of_field E (E ⊗[K] L)
  let c := Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[K] L)))
  let d := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : L →+* E ⊗[K] L))
  have sq : IsPullback c d i j := by
    have h := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K E L)
    have hi : Spec.map (CommRingCat.ofHom (algebraMap K E)) = i := Spec.map_preimage i
    have hj : Spec.map (CommRingCat.ofHom (algebraMap K L)) = j := Spec.map_preimage j
    rw [← hi,← hj]; exact h
  let e := sq.isoIsPullback _ _ pb
  have eq : e.hom ≫ₛ a = c := sq.isoIsPullback_hom_fst _ _ pb
  change _ = Module.finrank K L
  rw [← show Module.finrank E (E ⊗[K] L) = Module.finrank K L from Module.finrank_baseChange ..]
  apply sum_degrees E _ _ _ (fun x => z (e.hom x)) (inj.comp e.hom.isEmbedding.injective)
  · intro u
    rw [mem]
    exact ⟨fun ⟨t,h⟩ => by obtain ⟨y,rfl⟩ := e.hom.surjective t; exact ⟨y,h⟩,
      fun ⟨t,h⟩ => ⟨_,h⟩⟩
  · intro t
    rw [val,← show residueDegree (e.hom ≫ₛ a) t = residueDegree a (e.hom t) by
      rw [residueDegree_comp,residueDegree_one e.hom,mul_one],eq]
end

#print axioms field_sum
end H4.Work.T10
end
