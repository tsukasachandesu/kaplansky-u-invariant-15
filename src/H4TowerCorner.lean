import H4TowerHalf
import H4TowerSmall

/-! # 基礎体の行列から対角成分だけを拡大して分解する -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil
open Module
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
open scoped TensorProduct

variable {F D : Type} [Field F] [Ring D] [Algebra F D] [Algebra F K]
    [Algebra F (End K V)] [IsScalarTower F K (End K V)]

theorem domain_half [FiniteDimensional K V] {R : Type} [Ring R] [Algebra K R]
    [FiniteDimensional K R] [Nontrivial R] [NoZeroDivisors R] (ρ : R →ₐ[K] End K V)
    (J : End K V) {δ : K} (hJ : ∀ x, J (J x) = δ • x)
    (hc : ∀ a x, J (ρ a x) = ρ a (J x)) (ns : ∀ a : R, a * a ≠ algebraMap K R δ)
    (W : Submodule K V) (hw : Stable ρ W) :
    ∃ U : Submodule K V, U ≤ W ∧ Stable ρ U ∧ IndependentPair J U ∧ PairSpans J U W := by
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  let : DivisionRing R := divisionRingOfFiniteDimensional K R
  exact stable_half ρ J hJ hc ns W hw

theorem scalar_half_of_ns [FiniteDimensional K V] [Module.Finite F D] [Nontrivial D]
    [NoZeroDivisors D] {c : K} {s : F} [NoZeroDivisors (K ⊗[F] D)]
    (ns : ∀ a : K ⊗[F] D, a * a ≠ algebraMap K _ (algebraMap F K s * c))
    (ρ : D →ₐ[F] End K V) (J : End K V)
    (hJ : ∀ x, J (J x) = (algebraMap F K s * c) • x)
    (hc : ∀ d x, J (ρ d x) = ρ d (J x)) (W : Submodule K V) (hw : Stable ρ W) :
    ∃ U : Submodule K V, U ≤ W ∧ Stable ρ U ∧ IndependentPair J U ∧ PairSpans J U W := by
  let R := K ⊗[F] D
  have : Nontrivial R := Module.nontrivial_of_finrank_pos (R:=K)
    (show 0 < finrank K (K ⊗[F] D) by rw [Module.finrank_baseChange]; exact finrank_pos)
  let f : R →ₐ[K] End K V := Algebra.TensorProduct.lift (Algebra.ofId K _) ρ
    (fun x y => Algebra.commutes x (ρ y))
  have act (x : K) (d : D) (v : V) : f (x ⊗ₜ[F] d) v = x • ρ d v := by
    unfold f
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have comm (a : R) (v : V) : J (f a v) = f a (J v) := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x d => rw [act,act,map_smul,hc]
    | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  have stable : Stable f W := by
    intro a v hv
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x d => rw [act]; exact W.smul_mem x (hw d v hv)
    | add x y hx hy =>
      rw [map_add,LinearMap.add_apply]
      exact W.add_mem hx hy
  obtain ⟨U,hle,hu,hi,ht⟩ := domain_half (R:=R) f J hJ comm ns W stable
  refine ⟨U,hle,?_,hi,ht⟩
  intro a v hv
  have h := hu (1 ⊗ₜ[F] a) v hv
  rwa [act,one_smul] at h

theorem scalar_half [FiniteDimensional K V] [Module.Finite F D] [Nontrivial D]
    [NoZeroDivisors D] {c : K} (keep : PreservesSmall F c) (bound : finrank F D ≤ 16)
    (ρ : D →ₐ[F] End K V) (J : End K V) {s : F} (hs : s ≠ 0)
    (hJ : ∀ x, J (J x) = (algebraMap F K s * c) • x)
    (hc : ∀ d x, J (ρ d x) = ρ d (J x)) (W : Submodule K V) (hw : Stable ρ W) :
    ∃ U : Submodule K V, U ≤ W ∧ Stable ρ U ∧ IndependentPair J U ∧ PairSpans J U W := by
  obtain ⟨domain,ns⟩ := keep D bound
  exact scalar_half_of_ns (ns s hs) ρ J hJ hc W hw

#print axioms scalar_half
end Kap15.H4Coordinates.Cuts.Pencil
end
