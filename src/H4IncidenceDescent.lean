import H4Tautological
import H4SplitPoint
import H4Incidence

/-!
# Descent of incidence from the universal quotient

We use the kernel of the base changed quotient as in mathlib's
Module.Grassmannian.map and TauCeti's Grassmannian/Relative/BaseChange.
Only vectors defined over the original field are tested.
-/
noncomputable section
open Module AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace H4.Orthogonal.BigCell
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

private theorem faithful_one {A B M : Type} [Field A] [Field B] [Algebra A B]
    [AddCommGroup M] [Module A M] (x : M) :
    (1 : B) ⊗ₜ[A] x = 0 ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one A (one_ne_zero (α := B))
    have e := congrArg (TensorProduct.lid A M) (congrArg (f.rTensor M) h)
    simpa [hf] using e
  · rintro rfl
    simp

theorem quotient_line_iff {F K L : Type} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] (i : K →ₐ[F] L)
    {n r : ℕ} (P : Grassmannian K (K ⊗[F] Vec F n) r) (z : Vec F n) :
    (1 : L) ⊗ₜ[F] z ∈ (Grassmannian.map i P).toSubmodule ↔
      (1 : K) ⊗ₜ[F] z ∈ P.toSubmodule := by
  let := i.toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  change (1 : L) ⊗ₜ[K] (P.toSubmodule.mkQ ((1 : K) ⊗ₜ[F] z)) = 0 ↔ _
  rw [faithful_one,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

variable {F K L : Type} [Field F] [Field K] [Field L] {m n : ℕ}

def transported (ρ : F →+* K) (i : K →+* L)
    (P : letI := ρ.toAlgebra; Grassmannian K (K ⊗[F] Vec F n) (n-(m+1))) :
    Submodule L (Vec L n) :=
  letI := ρ.toAlgebra
  letI := (i.comp ρ).toAlgebra
  let f : K →ₐ[F] L := ⟨i,fun _ => rfl⟩
  (Grassmannian.map f P).toSubmodule.map (TensorProduct.piScalarRight F L L (Fin n)).toLinearMap

def rationalMember (ρ : F →+* K)
    (P : letI := ρ.toAlgebra; Grassmannian K (K ⊗[F] Vec F n) (n-(m+1)))
    (z : Vec F n) : Prop :=
  letI := ρ.toAlgebra
  (1 : K) ⊗ₜ[F] z ∈ P.toSubmodule

theorem transported_iff (ρ : F →+* K) (i : K →+* L)
    (P : letI := ρ.toAlgebra; Grassmannian K (K ⊗[F] Vec F n) (n-(m+1)))
    (z : Vec F n) :
    (i.comp ρ) ∘ z ∈ transported (m:=m) ρ i P ↔ rationalMember (m:=m) ρ P z := by
  let := ρ.toAlgebra
  let := (i.comp ρ).toAlgebra
  let f : K →ₐ[F] L := ⟨i,fun _ => rfl⟩
  let e := TensorProduct.piScalarRight F L L (Fin n)
  have he : e ((1 : L) ⊗ₜ[F] z) = (i.comp ρ) ∘ z := by
    ext j
    change e ((1 : L) ⊗ₜ[F] z) j = algebraMap F L (z j)
    simp [e,Algebra.smul_def]
  change (i.comp ρ) ∘ z ∈ (Grassmannian.map f P).toSubmodule.map e.toLinearMap ↔ _
  rw [← he,Submodule.mem_map_equiv,e.symm_apply_apply]
  exact quotient_line_iff f P z

variable {W Y : Scheme.{0}} {j : affine m K ⟶ W} (d : Realization j n)
    (s : W ⟶ Y) (q : Y ⟶ Spec (.of F))

def atResidue (y : Y) : F →+* Y.residueField y :=
  (Spec.preimage (Y.fromSpecResidueField y ≫ q)).hom

abbrev QuotientAt (m n : ℕ) (y : Y) :=
  letI := (atResidue q y).toAlgebra
  Grassmannian (Y.residueField y) (Y.residueField y ⊗[F] Vec F n) (n-(m+1))

def direction {Q : Form L n} (e : Frame Q m) : Vec L n :=
  e.e (Pi.single 0 1,0,0)

theorem line_iff {Q : Form L n} (e : Frame Q m) (U : Submodule L (Vec L n)) :
    e.line.val.submodule ≤ U ↔ direction e ∈ U := by
  unfold Frame.line
  rw [Projectivization.submodule_mk,Submodule.span_singleton_le_iff_mem]
  rfl

/-- The field map is the residue field map of s, not a choice of a lift
of the point. Both the quotient and the distinguished vector come from Y. -/
structure RationalChart (z : Vec F n) where
  quotient : ∀ y : Y, QuotientAt q m n y
  planes : ∀ w : W, (d.plane w).U = transported (m:=m) (atResidue q (s w))
    (s.residueFieldMap w).hom (quotient (s w))
  axis : ∀ w : W, direction (d.frame w) =
    ((s.residueFieldMap w).hom.comp (atResidue q (s w))) ∘ z

namespace RationalChart
variable {d s q} {z : Vec F n} (a : RationalChart d s q z)
include a

theorem incident_iff (w : W) :
    (d.frame w).line.val.submodule ≤ (d.plane w).U ↔
      rationalMember (m:=m) (atResidue q (s w)) (a.quotient (s w)) z := by
  rw [line_iff,a.axis,a.planes,transported_iff]

theorem flags (w : W) (h : s w = s (j (incidencePt m K))) :
    (d.frame w).line.val.submodule ≤ (d.plane w).U := by
  rw [a.incident_iff,h,← a.incident_iff]
  exact (d.incidence _).mp (subset_closure (Set.mem_singleton _))

theorem inverse_image :
    s ⁻¹' {y | rationalMember (m:=m) (atResidue q y) (a.quotient y) z} =
      closure ({j (incidencePt m K)} : Set W) := by
  ext w
  exact (a.incident_iff w).symm.trans (d.incidence w).symm

theorem flag_exists (w : W) :
    (∃ h : Incidence (d.q w) (m+1), h.x = (d.frame w).line ∧ h.W = d.plane w) ↔
      rationalMember (m:=m) (atResidue q (s w)) (a.quotient (s w)) z := by
  rw [← a.incident_iff]
  constructor
  · rintro ⟨h,hx,hW⟩
    rw [← hx,← hW]
    exact h.le
  · intro h
    exact ⟨⟨_,_,h⟩,rfl,rfl⟩

end RationalChart
#print axioms RationalChart.flags
end H4.Orthogonal.BigCell
end
