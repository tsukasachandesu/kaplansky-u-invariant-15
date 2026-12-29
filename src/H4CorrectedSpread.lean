import H4GenericDimension
import H4ResolvedSource

/-!
# 補正 Chow 群の次数別の延長

周囲の Chow 群の中で、補正順像とその v 倍、v² 倍の張る部分加群を取る。
積についての閉性は使わない。次数 d には余次元 d, d+3, d+6 の生成元が寄与する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM
open Generic

variable {k K : Type} [Field k] [Field K] {X P V : Scheme.{0}}
variable {A B : Type*} [AddCommGroup A] [Module (ZMod 8) A]
  [AddCommGroup B] [Module (ZMod 8) B]

/-- 生成元の像は f_*(Tdₜ(T_f))。周囲の群の上の v 倍だけを指定する。 -/
structure Corrected (p : P ⟶ Spec (.of k)) (A : Type*) [AddCommGroup A] [Module (ZMod 8) A] where
  gen : Source p → A
  v : Module.End (ZMod 8) A
  cube : v ^ 3 = 0

namespace Corrected
variable {p : P ⟶ Spec (.of k)} {q : V ⟶ Spec (.of K)}

def codim [IsIntegral P] (a : Source p) : ℤ :=
  ((Order.height (genericPoint P)).toNat : ℤ) - a.dim

/-- Mᵈ は係数環の次数 0 の部分 ℤ/8 上の部分加群。 -/
def M [IsIntegral P] (C : Corrected p A) (d : ℤ) : Submodule (ZMod 8) A :=
  Submodule.span (ZMod 8) {x | ∃ (a : Source p) (i : ℕ),
    i < 3 ∧ codim a = d + 3 * i ∧ x = (C.v ^ i) (C.gen a)}

theorem v_mem [IsIntegral P] (C : Corrected p A) (d : ℤ)
    {x : A} (hx : x ∈ C.M (d + 3)) : C.v x ∈ C.M d := by
  suffices C.M (d + 3) ≤ (C.M d).comap C.v from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨a, i, hi, he, rfl⟩
  change C.v ((C.v ^ i) (C.gen a)) ∈ C.M d
  rw [← Module.End.mul_apply, ← pow_succ']
  by_cases h : i + 1 = 3
  · rw [h, C.cube]
    exact (C.M d).zero_mem
  exact Submodule.subset_span ⟨a, i+1, by omega, by omega, rfl⟩

/-- 制限と v 倍の可換性、引き戻し正方形上の補正順像の両立。 -/
structure Compatible (C : Corrected p A) (D : Corrected q B) (j : V ⟶ P)
    (ρ : A →ₗ[ZMod 8] B) : Prop where
  mul_v : ∀ x, ρ (C.v x) = D.v (ρ x)
  baseChange : ∀ (a : Source q) (c : Source p) (u : a.Y ⟶ c.Y),
    IsPullback u a.f c.f j → ρ (C.gen c) = D.gen a

variable [IsIntegral X] [IsIntegral P] [IsIntegral V]

set_option backward.isDefEq.respectTransparency false in
theorem codim_eq (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (g : P ⟶ X) [LocallyOfFiniteType (g ≫ s)]
    (b : V ⟶ Spec X.functionField) [LocallyOfFiniteType b] (j : V ⟶ P)
    (hj : IsPullback j b g (eta X)) (a : Source b) (c : Source (g ≫ s))
    (u : a.Y ⟶ c.Y) (hu : IsPullback u a.f c.f j) : codim c = codim a := by
  have : Flat (eta X) := flatStalk X (genericPoint X)
  have : Flat j := by rw [← hj.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion j := by rw [← hj.isoPullback_hom_fst]; infer_instance
  have : Flat u := by rw [← hu.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion u := by rw [← hu.isoPullback_hom_fst]; infer_instance
  have hp := generic_dimension s (g ≫ s) b j (hj.w_assoc s)
  have hy := generic_dimension s (c.f ≫ g ≫ s) (a.f ≫ b) u
    (by rw [hu.w_assoc, hj.w_assoc, Category.assoc])
  unfold codim Source.dim
  omega

/-- 命題 9 C。一般ファイバー上の Mᵈ の全ての元を同次数に延長する。 -/
theorem spread [CharZero k]
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
    (step : BlowupPreservesQP k) (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (g : P ⟶ X) [LocallyOfFiniteType (g ≫ s)] [QuasiCompact (g ≫ s)]
    (ambient : ProjectiveAmbient (g ≫ s))
    (b : V ⟶ Spec X.functionField) [LocallyOfFiniteType b]
    (j : V ⟶ P) (hj : IsPullback j b g (eta X))
    (C : Corrected (g ≫ s) A) (D : Corrected b B) (ρ : A →ₗ[ZMod 8] B)
    (hρ : Compatible C D j ρ) (d : ℤ) (γ : D.M d) :
    ∃ α : C.M d, ρ α = γ := by
  have h : D.M d ≤ (C.M d).map ρ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, i, hi, he, rfl⟩
    obtain ⟨c, u, hu⟩ := spreadResolved res step s g ambient b j hj a
    refine Submodule.mem_map.mpr ⟨(C.v ^ i) (C.gen c),
      Submodule.subset_span ⟨c, i, hi, (codim_eq s g b j hj a c u hu).trans he, rfl⟩, ?_⟩
    clear hi he
    induction i with
    | zero => simpa using hρ.baseChange a c u hu
    | succ i ih => rw [pow_succ', pow_succ' D.v, Module.End.mul_apply, hρ.mul_v, ih]; rfl
  obtain ⟨α, hα, e⟩ := Submodule.mem_map.mp (h γ.property)
  exact ⟨⟨α, hα⟩, e⟩

open Generic.Cycles

set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral V] in
/-- 積 X × V とその一般ファイバー V_{k(X)} に対する延長。 -/
theorem spreadProduct [CharZero k]
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
    (step : BlowupPreservesQP k) (s : X ⟶ Spec (.of k))
    (v : V ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    [LocallyOfFiniteType v] [QuasiCompact v] [IsIntegral (total s v)] [IsIntegral (fiber s v)]
    (ambient : ProjectiveAmbient (pullback.fst s v ≫ s))
    (C : Corrected (pullback.fst s v ≫ s) A)
    (D : Corrected (pullback.fst (eta X ≫ s) v) B)
    (ρ : A →ₗ[ZMod 8] B) (hρ : Compatible C D (incl s v) ρ) (d : ℤ) (γ : D.M d) :
    ∃ α : C.M d, ρ α = γ :=
  spread res step s _ ambient _ _ (productSquare s v) C D ρ hρ d γ

#print axioms v_mem
#print axioms codim_eq
#print axioms spread
#print axioms spreadProduct
end Corrected
end H4.LM
end
