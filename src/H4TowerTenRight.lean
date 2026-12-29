import H4TowerTenJoin
import H4TowerActualRing

/-! # 残り五係数の正確な符号

T を四作用の積、p をその二乗とすると、T, T gᵢ の二乗は
p, -p wᵢ となる。同じ係数 s = -p / b₀ を左右の作用に使う。
-/
noncomputable section
open Kap15 Kap15.Index Kap15.Nine CliffordAlgebra Module
open QuadraticMap PfTenKNCliffordVolume
namespace H4.Tower.Ten
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 575000

variable {F : Type} [Field F]
variable {D : Type} [Ring D] [Algebra F D]
open Kap15.H4Coordinates.Cuts.Pencil Cone

abbrev indices : List (Fin 4) := [0,1,2,3]
abbrev scaleFive (b : Fin 5 → F) : F := scale b * (indices.map (rest b)).prod

theorem scaleFive_ne {b : Fin 5 → F} (hb : ∀ i, b i ≠ 0) : scaleFive b ≠ 0 := by
  have hs : scale b ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hb 0))
  have hw (i) : rest b i ≠ 0 := mul_ne_zero hs (hb _)
  exact mul_ne_zero hs (mul_ne_zero (hw _) (mul_ne_zero (hw _)
    (mul_ne_zero (hw _) (mul_ne_zero (hw _) one_ne_zero))))

theorem right_frame {b : Fin 5 → F} (hb : ∀ i, b i ≠ 0)
    (h : Frame (A:=D) (rest b)) :
    Frame (A:=D) (fun j => -(scaleFive b * b j)) := by
  obtain ⟨g,hs,ht⟩ := h
  let T := (indices.map g).prod
  let p := (indices.map (rest b)).prod
  have sq : T * T = algebraMap F D p := by
    rw [show T = (indices.map g).prod from rfl,
      Volume.volume_sq g (rest b) hs ht indices (by decide),
      show indices.length.choose 2 = 6 by decide,(show Even 6 by decide).neg_one_pow,one_mul]
  have flip (i) : T * g i = -(g i * T) := by
    have cnt : indices.countP (fun j => decide (j ≠ i)) = 3 := by fin_cases i <;> decide
    unfold T
    rw [Volume.move_letter g ht i indices,cnt,(show Odd 3 by decide).neg_one_pow,neg_one_mul]
  have eq (i j) : (T*g i)*(T*g j) = -(algebraMap F D p * (g i * g j)) := by
    rw [←mul_assoc,mul_assoc T (g i) T,show g i * T = -(T*g i) by rw [flip,neg_neg],
      mul_neg,neg_mul,←mul_assoc,sq,mul_assoc]
  have ha (i) : T * (T * g i) = -(T * g i * T) := by
    rw [mul_assoc T (g i),show g i * T = -(T*g i) by rw [flip,neg_neg],mul_neg,neg_neg]
  refine ⟨Fin.cons (α:=fun _ => D) T (fun i => T*g i),?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,sq]
      congr 1
      change p = -(scale b * p * b 0)
      rw [scale]
      have := hb 0
      field_simp
    | succ i =>
      rw [Fin.cons_succ,eq,hs,←map_mul,←map_neg]
      congr 1
      change -(p * (scale b * b i.succ)) = -(scale b * p * b i.succ)
      ring
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · exact ha _
    · rw [Fin.cons_zero,Fin.cons_succ,ha,neg_neg]
    · rw [Fin.cons_succ,Fin.cons_succ,eq,eq,ht _ _ (fun h => ne (congrArg Fin.succ h)),
        mul_neg,neg_neg]

#print axioms right_frame
end H4.Tower.Ten
end
