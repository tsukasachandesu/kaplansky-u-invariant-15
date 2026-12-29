import H4A5Equation

/-! # A5　法方向の微分を消す線形形式を任意の係数環へ移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000


open H4.Generic Hironaka Topology IsLocalRing
namespace Conormal
variable {k : Type} [Field k] {n m : ℕ}

open KaehlerDifferential

variable {R S C K : Type} [CommRing R] [CommRing S] [CommRing C] [CommRing K]
    [Algebra k R] [Algebra R C] [Algebra R S]
    {a : Fin n → R} (ha : IsBasis k a) (v : Module.Dual C (Forms k R C))
    (φ : C →+* K) (θ : S →+* K)
    (sq : ∀ x : R, φ (algebraMap R C x) = θ (algebraMap R S x))

include ha sq in
theorem combine :
    ∃ (b : Fin n → Module.Dual S (Forms k R S)) (u : Fin n → K),
      ∀ x : R, φ (v (df k C x)) = ∑ i, θ (b i (df k S x)) * u i := by
  obtain ⟨B,hB⟩ := ha
  let E := B.baseChange S
  refine ⟨E.coord,fun i => φ (v (df k C (a i))),fun x => ?_⟩
  obtain ⟨c,e⟩ := IsBasis.expansion (k:=k) (a:=a) ⟨B,hB⟩ x
  rw [tensor_expansion e v,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : Fin n) : df k S (a j) = E j := by
    unfold E
    rw [Module.Basis.baseChange_apply,hB]
    rfl
  have eq : E.coord i (df k S x) = algebraMap R S (c i) := by
    rw [tensor_expansion e]
    simp [he,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  rw [map_mul,sq,eq]

include ha sq in
theorem transfer {x y : R} {u : S}
    (h : ∀ b : Module.Dual S (Forms k R S), b (df k S x) = u * b (df k S y)) :
    φ (v (df k C x)) = θ u * φ (v (df k C y)) := by
  obtain ⟨b,c,e⟩ := combine ha v φ θ sq
  rw [e,e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h,map_mul,mul_assoc]

variable [Algebra k S] [IsScalarTower k R S]

/- 標準基底に関する展開式を保存しつつ、S 上の微分に降りる。 -/
include ha sq in
theorem descend {t : R}
    (exactD : Function.Exact (mapBaseChange k R S).dualMap
      (fun b : Module.Dual S (Forms k R S) => b (df k S t)))
    (onto : Function.Surjective (fun b : Module.Dual S (Forms k R S) => b (df k S t)))
    (zero : φ (v (df k C t)) = 0) :
    ∃ w : S → K, (∀ x : R, φ (v (df k C x)) = w (algebraMap R S x)) ∧
      ∀ {l : ℕ} (x : S) (d c : Fin l → S), D k S x = ∑ i, c i • D k S (d i) →
        w x = ∑ i, θ (c i) * w (d i) := by
  obtain ⟨b,u,e⟩ := combine ha v φ θ sq
  obtain ⟨r,hr⟩ := onto 1
  change r (df k S t) = 1 at hr
  have decomp (i : Fin n) : ∃ g : Module.Dual S (KaehlerDifferential k S),
      (mapBaseChange k R S).dualMap g = b i - b i (df k S t) • r := by
    apply (exactD _).mp
    change (b i - b i (df k S t) • r) (df k S t) = 0
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hr,smul_eq_mul,mul_one,sub_self]
  choose g hg using decomp
  refine ⟨fun x => ∑ i, θ (g i (D k S x)) * u i,fun x => ?_,?_⟩
  · have eq (i : Fin n) : g i (D k S (algebraMap R S x)) =
        b i (df k S x) - b i (df k S t) * r (df k S x) := by
      have h := DFunLike.congr_fun (hg i) (df k S x)
      change g i (mapBaseChange k R S (df k S x)) = _ at h
      simp only [df,mapBaseChange_tmul,map_D,one_smul,LinearMap.sub_apply,
        LinearMap.smul_apply,smul_eq_mul] at h
      exact h
    simp only [eq,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib]
    simp only [mul_right_comm _ (θ (r (df k S x))) _,← Finset.sum_mul,← e,zero,zero_mul,sub_zero]
  · intro l x d c he
    simp only [he,map_sum,map_smul,smul_eq_mul,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm

#print axioms descend

end Conormal
end H4.Stacks433.A5
end
