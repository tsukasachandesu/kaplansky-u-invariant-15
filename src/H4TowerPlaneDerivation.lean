import H4EulerSpreadDifferential
import H4A5Values
import Mathlib.Algebra.DualNumber

/-! # 閉埋め込みを定める全方程式の微分による接方向の降下

OpenAI/math (Apache-2.0) の Lean 4.34.1 版の dual と
mem_range_precomp_of_span_ker を 4.33.1 の Spread.Rule に合わせた。
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/RingTheory/AbsoluteDerivation/Basic.lean
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/RingTheory/AbsoluteDerivation/Evaluation.lean
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
variable {R S C K : Type} [CommRing R] [CommRing S] [CommRing C] [CommRing K]

/-- 双対数への写像を一度降ろすだけで、方程式の本数によらず処理できる。 -/
theorem descend_rule (g : R →+* S) (θ : S →+* K) (surj : Function.Surjective g)
    (s : Set R) (hs : Ideal.span s = RingHom.ker g) (δ : R → K)
    (rule : Spread.Rule (θ.comp g) δ) (zero : ∀ a ∈ s, δ a = 0) :
    ∃ w : S → K, Spread.Rule θ w ∧ ∀ a, δ a = w (g a) := by
  have z : δ 0 = 0 := by simpa using rule.mul 0 0
  have o : δ 1 = 0 := by
    have h := rule.mul 1 1
    simp only [one_mul,map_one] at h
    exact add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 by rw [add_zero]; exact h.symm)
  let D : R →+* DualNumber K :=
    { toFun := fun x => ((θ.comp g) x,δ x)
      map_one' := TrivSqZeroExt.ext (map_one _) o
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul _ x y)
        ((rule.mul x y).trans (congrArg (_ + ·) (mul_comm _ _)))
      map_zero' := TrivSqZeroExt.ext (map_zero _) z
      map_add' := fun x y => TrivSqZeroExt.ext (map_add _ x y) (rule.add x y) }
  have hk : RingHom.ker g ≤ RingHom.ker D := by
    rw [← hs,Ideal.span_le]
    intro x hx
    have he : g x = 0 := RingHom.mem_ker.mp (hs ▸ Ideal.subset_span hx)
    rw [SetLike.mem_coe, RingHom.mem_ker]
    apply TrivSqZeroExt.ext
    · exact (congrArg θ he).trans (map_zero _)
    · exact zero x hx
  let d := g.liftOfSurjective surj ⟨D,hk⟩
  have hd (a) : d (g a) = D a := g.liftOfSurjective_comp_apply ..
  have w (x) : (d (g x)).snd = δ x := congrArg TrivSqZeroExt.snd (hd x)
  refine ⟨fun b => (d b).snd,?_,fun a => (w a).symm⟩
  constructor
  · intro x y
    rw [map_add,TrivSqZeroExt.snd_add]
  · intro x y
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    rw [← map_mul,w,w,w]
    exact rule.mul _ _

open KaehlerDifferential

theorem descend_forms [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [Algebra R C] (surj : Function.Surjective (algebraMap R S))
    (s : Set R) (hs : Ideal.span s = RingHom.ker (algebraMap R S))
    (v : Module.Dual C (Forms k R C)) (φ : C →+* K) (θ : S →+* K)
    (sq : ∀ x : R, φ (algebraMap R C x) = θ (algebraMap R S x))
    (zero : ∀ a ∈ s, φ (v (df k C a)) = 0) :
    ∃ w : S → K, (∀ a, φ (v (df k C a)) = w (algebraMap R S a)) ∧
      ∀ {l : ℕ} (x : S) (b c : Fin l → S), D k S x = ∑ i, c i • D k S (b i) →
        w x = ∑ i, θ (c i) * w (b i) := by
  have h := Spread.read_rule k v
  let δ := fun x => φ (Spread.read k v x)
  have rule : Spread.Rule (θ.comp (algebraMap R S)) δ := by
    constructor
    · intro x y
      simp only [δ,h.add,map_add]
    · intro x y
      simp only [δ,h.mul,map_add,map_mul,sq,RingHom.comp_apply]
  obtain ⟨w,r,e⟩ := descend_rule _ θ surj s hs δ rule zero
  have cst (x : k) : w (algebraMap k S x) = 0 := by
    rw [IsScalarTower.algebraMap_apply k R S,← e]
    exact (congrArg φ (Spread.read_const k v x)).trans (map_zero _)
  refine ⟨w,e,?_⟩
  let := θ.toAlgebra
  obtain ⟨d,hd⟩ := Spread.rule_read k w r cst
  rw [← hd]
  intro l x b c eq
  exact Cotangent.tensor_expansion eq d

#print axioms descend_rule
#print axioms descend_forms
end H4.Stacks433.Plane
end
