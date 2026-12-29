import H4A3Coordinates
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # アフィン開上の微分の基底と商直線の座標

Ω の基底を主開と茎に移し、任意の局所関数の微分を同じ近傍で展開する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T06 Hironaka
open scoped TensorProduct
namespace H4.Stacks433.Cotangent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
variable {k : Type} [Field k] {X T : Scheme.{0}} {n : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R]

def IsBasis (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A]
    (a : Fin n → A) : Prop :=
  ∃ b : Module.Basis (Fin n) A (KaehlerDifferential k A),
    ∀ i, b i = KaehlerDifferential.D k A (a i)

theorem IsBasis.localize [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (M : Submonoid R) [IsLocalization M S] {a : Fin n → R} (h : IsBasis k a) :
    IsBasis k (fun i => algebraMap R S (a i)) := by
  obtain ⟨b,hb⟩ := h
  have : IsLocalizedModule M (KaehlerDifferential.map k k R S) := inferInstance
  have e := IsLocalizedModule.isBaseChange M S (KaehlerDifferential.map k k R S)
  refine ⟨(b.baseChange S).map e.equiv,fun i => ?_⟩
  rw [Module.Basis.map_apply,Module.Basis.baseChange_apply,e.equiv_tmul,one_smul,
    hb,KaehlerDifferential.map_D]

theorem IsBasis.expansion {a : Fin n → R} (h : IsBasis k a) (x : R) :
    ∃ c : Fin n → R, KaehlerDifferential.D k R x =
      ∑ i, c i • KaehlerDifferential.D k R (a i) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b.repr (KaehlerDifferential.D k R x),by
    simp only [← hb]; exact (b.sum_repr _).symm⟩

theorem map_expansion [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    {a c : Fin n → R} {x : R} (e : KaehlerDifferential.D k R x =
      ∑ i, c i • KaehlerDifferential.D k R (a i)) :
    KaehlerDifferential.D k S (algebraMap R S x) =
      ∑ i, algebraMap R S (c i) • KaehlerDifferential.D k S (algebraMap R S (a i)) := by
  have w := congrArg (KaehlerDifferential.map k k R S) e
  simp only [map_sum,map_smul,KaehlerDifferential.map_D] at w
  simpa only [algebraMap_smul] using w

theorem tensor_expansion [Algebra R S] {a c : Fin n → R} {x : R}
    (e : KaehlerDifferential.D k R x =
      ∑ i, c i • KaehlerDifferential.D k R (a i))
    (d : Module.Dual S (Forms k R S)) :
    d (df k S x) = ∑ i, algebraMap R S (c i) * d (df k S (a i)) := by
  unfold df
  rw [e,TensorProduct.tmul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one,
    ← smul_eq_mul,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end

/-- 具体的な入力はアフィン開上の n 個の関数と、微分が基底であること。 -/
structure Frame (p : X ⟶ Spec (.of k)) (n : ℕ) where
  V : X.Opens
  affine : IsAffineOpen V
  a : Fin n → Γ(X,V)
  basis : letI := sectionsAlgebra k p V
          IsBasis k a

variable {p : X ⟶ Spec (.of k)} (F : Frame p n)

theorem Frame.at_stalk (x : X) (hx : x ∈ F.V) :
    letI := stalkAlgebra k p x
    IsBasis k (fun i => X.presheaf.germ F.V x hx (F.a i)) := by
  let _ := stalkAlgebra k p x
  let _ := sectionsAlgebra k p F.V
  let _ := (X.presheaf.germ F.V x hx).hom.toAlgebra
  have : IsScalarTower k Γ(X,F.V) (LocalRing x) := isScalarTower_stalk k p F.V x hx rfl rfl rfl
  have : IsLocalization (F.affine.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl (LocalRing x) :=
    F.affine.isLocalization_stalk ⟨x,hx⟩
  exact IsBasis.localize (S:=LocalRing x) (F.affine.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (k:=k) F.basis

theorem Frame.expand (U : X.Opens) (b : Γ(X,U)) (x : X) (hv : x ∈ F.V) (hu : x ∈ U) :
    ∃ (W : X.Opens) (_ : x ∈ W) (eu : W ≤ U) (ev : W ≤ F.V) (c : Fin n → Γ(X,W)),
      ∀ (y : X) (hy : y ∈ W),
        letI := stalkAlgebra k p y
        KaehlerDifferential.D k (LocalRing y) (X.presheaf.germ U y (eu hy) b) =
          ∑ i, X.presheaf.germ W y hy (c i) •
            KaehlerDifferential.D k (LocalRing y) (X.presheaf.germ F.V y (ev hy) (F.a i)) := by
  obtain ⟨f,le,hx⟩ := F.affine.exists_basicOpen_le (⟨x,hu⟩ : U) hv
  let W := X.basicOpen f
  let e : W ≤ F.V := X.basicOpen_le f
  let _ := sectionsAlgebra k p F.V
  let _ := sectionsAlgebra k p W
  let _ := (X.presheaf.map (homOfLE e).op).hom.toAlgebra
  have : IsScalarTower k Γ(X,F.V) Γ(X,W) := isScalarTower_sections k p F.V f rfl rfl rfl
  have : IsLocalization.Away f Γ(X,W) := F.affine.isLocalization_basicOpen f
  have loc : IsBasis k (fun i => X.presheaf.map (homOfLE e).op (F.a i)) :=
    IsBasis.localize (S:=Γ(X,W)) (Submonoid.powers f) (k:=k) F.basis
  obtain ⟨c,hc⟩ := loc.expansion (X.presheaf.map (homOfLE le).op b)
  refine ⟨W,hx,le,e,c,fun y hy => ?_⟩
  let _ := stalkAlgebra k p y
  let _ := (X.presheaf.germ W y hy).hom.toAlgebra
  have : IsScalarTower k Γ(X,W) (LocalRing y) := isScalarTower_stalk k p W y hy rfl rfl rfl
  have t := map_expansion (S:=LocalRing y) hc
  change KaehlerDifferential.D k (LocalRing y)
    (X.presheaf.germ W y hy (X.presheaf.map (homOfLE le).op b)) =
    ∑ i, X.presheaf.germ W y hy (c i) • KaehlerDifferential.D k (LocalRing y)
      (X.presheaf.germ W y hy (X.presheaf.map (homOfLE e).op (F.a i))) at t
  simp only [TopCat.Presheaf.germ_res_apply] at t
  rw [← X.presheaf.germ_res_apply (homOfLE le) y hy b]
  exact t

#print axioms Frame.at_stalk
#print axioms Frame.expand
end H4.Stacks433.Cotangent
end
