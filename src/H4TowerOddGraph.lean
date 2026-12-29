import H4TowerOddJoin
import H4TowerOddPath

/-! # 九次元の等方部分空間は等長埋め込みのグラフになる
-/
noncomputable section
namespace H4.Tower.Compare
open Kap15 Kap15.Index Kap15.Nine Module CliffordAlgebra
open PfTenKNEvenCliffordBaseChange
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open QuadraticMap
variable {K L : Type} [Field K] [Field L]
variable {a : Fin 9 → K} {b : Fin 10 → K}

theorem small_difference [NeZero (2 : K)] (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (f : even (Diag b) →ₐ[K] NineAlg a) : Small (n := 9) (difference a b) := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨hf, hr, _⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  have fr := join (D := NineAlg a) (ha 0)
    ((frame_iff (ha 0)).mp ⟨AlgHom.id _ _⟩) ((frame_iff (hb 0)).mp ⟨f⟩)
  refine ⟨NineAlg a × NineAlg a, inferInstance, inferInstance, inferInstance, ?_,
    (frame_iff (difference_ne ha hb 0)).mpr fr⟩
  rw [Module.finrank_prod,hr]
  decide

theorem aniso_after [NeZero (2 : K)] (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (f : even (Diag b) →ₐ[K] NineAlg a) (p : K →+* L) (hd : KeepsDivision a p) :
    Aniso (fun i => p (b i)) := by
  let : Algebra K L := p.toAlgebra
  have : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) p.injective
  let : Invertible (2 : L) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨_, hr, _⟩ := cliffordEven_finrank_and_center (n := 4)
    (fun i => p (a i)) (fun i => (map_ne_zero p).mpr (ha i))
  have : Nontrivial (NineAlg (fun i => p (a i))) :=
    Module.nontrivial_of_finrank_pos (R := L) (by rw [hr]; decide)
  have : NoZeroDivisors (NineAlg (fun i => p (a i))) := hd
  let g := (cliffordEvenBaseChange (E := L) a).symm.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id L L) f).comp
      (cliffordEvenBaseChange (E := L) b).toAlgHom)
  exact aniso_of_even_map (m := 7) (fun i => (map_ne_zero p).mpr (hb i)) g

theorem difference_map (p : K →+* L) :
    (fun i => p (difference a b i)) =
      difference (fun i => p (a i)) (fun i => p (b i)) := by
  funext i
  cases i using Fin.addCases (m := 10) (n := 9) <;> simp [difference]

theorem graph (hb : Aniso b) (h : NullSpace (difference a b) 9) :
    Nonempty ((Diag a).Isometry (Diag b)) := by
  obtain ⟨V, _, _, _, f, hd, hi, hz⟩ := h
  let p : V →ₗ[K] (Fin 10 → K) := LinearMap.pi fun i =>
    (LinearMap.proj (i.castAdd 9)).comp f
  let q : V →ₗ[K] (Fin 9 → K) := LinearMap.pi fun i =>
    (LinearMap.proj (Fin.natAdd 10 i)).comp f
  have heq (x : V) : Diag b (p x) = Diag a (q x) := by
    have z := hz x
    simp only [Diag, weightedSumSquares_apply, difference, smul_eq_mul] at z ⊢
    rw [Fin.sum_univ_add (a := 10) (b := 9)] at z
    simp only [Fin.append_left,Fin.append_right,Pi.neg_apply,neg_mul,
      Finset.sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at z
    exact z
  have inj : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hp : p x = 0 := by
      apply hb
      have eq := heq x
      rw [hx,map_zero] at eq
      simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,_root_.sq] using eq
    apply hi
    rw [map_zero]
    funext i
    cases i using Fin.addCases (m := 10) (n := 9) with
    | left i => exact congrFun hp i
    | right i => exact congrFun hx i
  let e := LinearEquiv.ofInjectiveOfFinrankEq q inj
    (by rw [Module.finrank_pi,Fintype.card_fin]; exact hd)
  refine ⟨p.comp e.symm.toLinearMap, ?_⟩
  intro x
  change Diag b (p (e.symm x)) = _
  exact (heq _).trans (congrArg (Diag a) (e.apply_symm_apply x))

#print axioms small_difference
#print axioms aniso_after
#print axioms graph
end H4.Tower.Compare
end
