import H4TowerOddKeep
import ThreeFlags

/-! # 指数を保つ奇数次元の二次曲面の列

各段で残る斜体は初めの九次元形式の偶 Clifford 代数をその体へ移したもの。
等方部分空間を順に引き戻すので、最後に Witt 消去を仮定する必要がない。
-/
noncomputable section
namespace H4.Tower.Compare
open Kap15 Kap15.Index Kap15.Nine Module CliffordAlgebra
open PfTenKNEvenCliffordBaseChange
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {K : Type} [Field K] {n m d : ℕ}

def NullSpace (q : Fin m → K) (d : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
    (f : V →ₗ[K] (Fin m → K)), finrank K V = d ∧ Function.Injective f ∧
    ∀ v, Diag q (f v) = 0

theorem NullSpace.zero (q : Fin m → K) : NullSpace q 0 := by
  refine ⟨Fin 0 → K, inferInstance, inferInstance, inferInstance, 0, ?_, ?_, ?_⟩
  · simp
  · exact Function.injective_of_subsingleton _
  · simp

theorem NullSpace.add {q : Fin (m+3) → K} {c : Fin (m+1) → K} (s : SplitsOne q c)
    (h : NullSpace c d) : NullSpace q (d+1) := by
  obtain ⟨e⟩ := s
  obtain ⟨V, _, _, _, f, hd, hi, hz⟩ := h
  let g : V × K →ₗ[K] (Fin (m+1) → K) × K × K := (f.comp (LinearMap.fst K V K)).prod
    ((LinearMap.snd K V K).prod 0)
  have hg : Function.Injective g :=
    fun x y he => Prod.ext (hi (congrArg Prod.fst he)) (congrArg (fun p => p.2.1) he)
  refine ⟨V × K, inferInstance, inferInstance, inferInstance, e.symm.toLinearEquiv.toLinearMap.comp g,
    by rw [Module.finrank_prod,hd,Module.finrank_self], e.symm.injective.comp hg, ?_⟩
  intro v
  change Diag q (e.symm (g v)) = 0
  rw [e.symm.map_app]
  change Diag c (f v.1) + v.2*0 = 0
  rw [hz, mul_zero, add_zero]

def oddStages : ℕ → List ℕ
  | 0 => []
  | n+1 => (2*n+3) :: oddStages n

theorem Small.path [NeZero (2 : K)] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (NineAlg a))
    {q : Fin (2*n+1) → K} (hq : ∀ i, q i ≠ 0) (h : Small (n := n) q) :
    ∃ (L : Type) (_ : Field L) (p : K →+* L), ChartPath K L p (oddStages n) ∧
      KeepsDivision a p ∧ NullSpace (fun i => p (q i)) n := by
  induction n generalizing K with
  | zero =>
    exact ⟨K, inferInstance, RingHom.id K, ChartPath.nil K, hd, NullSpace.zero _⟩
  | succ n ih =>
    let := chart_field (m := 2*n) q hq
    let E := Chart (m := 2*n) q
    let j := algebraMap K E
    have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) j.injective
    obtain ⟨c,hc,s⟩ := chart_residual (m := 2*n) q hq
    have hd' := Small.keeps_nine (n := n) hq h ha hd
    have hr := Small.residual (n := n) h hc s
    obtain ⟨L, inst, p, path, div, space⟩ :=
      ih (K := E) (a := fun i => j (a i)) (fun i => (map_ne_zero j).mpr (ha i)) hd' hc hr
    exact ⟨L, inst, p.comp j, ChartPath.cons (m := 2*n) q hq path, div,
      NullSpace.add (s.map p) space⟩

#print axioms NullSpace.add
#print axioms Small.path
end H4.Tower.Compare
end
