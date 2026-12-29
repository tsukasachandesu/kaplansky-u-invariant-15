import H4TowerTenRight
import H4TowerProjection
import H4TowerTenIsotropy

/-! # 十変数で必要な斜体と係数だけの保存

平方根があれば初めの五項からも反交換する五元が得られる。
次元を比較すると D は 16 次元。右からの五元と組み合わせると
同じ十変数形式のスカラー倍が分裂 Clifford 代数と平方判別式を持つ。
Pfister の十変数定理によって異方性と矛盾する。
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
open Kap15.H4Coordinates Kap15.H4Coordinates.Cuts Kap15.H4Coordinates.Cuts.Pencil Cone QuadricCycle.Chart
open scoped TensorProduct

theorem frame_five_bound [NeZero (2:F)] [Nontrivial D] [FiniteDimensional F D]
    {a : Fin 5 → F} (ha : ∀ i, a i ≠ 0) (h : Frame (A:=D) a) : 16 ≤ finrank F D := by
  obtain ⟨x,hs,ht⟩ := h
  by_contra! h
  apply no_frame_below_pow (K:=F) (A:=D) (I:=Fin 4) (by decide)
    (by simpa using h) (fun i => a i.succ) (fun i => ha _)
  exact ⟨fun i => x i.succ,fun i => by rw [pow_two]; exact hs _,fun i j ne =>
    ht _ _ (fun e => ne (Fin.succ_injective _ e))⟩

theorem impossible [CharZero F] [FiniteDimensional F D]
    {a : Fin 10 → F} (h : Aniso a) {s : F} (hs : s ≠ 0)
    (dim : finrank F D = 16)
    (hl : Frame (A:=D) (fun i : Fin 5 => s * a (i.castAdd 5)))
    (hr : Frame (A:=D) (fun j : Fin 5 => -(s * a (Fin.natAdd 5 j)))) : False := by
  let : Invertible (2:F) := invertibleOfNonzero (NeZero.ne _)
  let w (i) := s * a i
  have hw (i) : w i ≠ 0 := mul_ne_zero hs (anisotropic_coeff_ne_zero a h i)
  obtain ⟨disc,split⟩ := join_frames dim hw hl hr
  obtain ⟨x,hx,hq⟩ := PfTenKNRankTenIsotropy.rank_ten_isotropic_of_split w hw disc split
  apply hx
  apply h
  apply (mul_eq_zero.mp _).resolve_left hs
  simpa only [w,Finset.mul_sum,mul_assoc] using hq

abbrev first (a : Fin 10 → F) : Fin 4 → F := firstPart (k:=4) (tail a)
abbrev last (a : Fin 10 → F) : Fin 5 → F := lastPart (k:=4) (tail a)

theorem first_eq (a : Fin 10 → F) (s : F) :
    Fin.cons (α:=fun _ => F) (s * a 0) (fun i => s * first a i) =
      (fun i : Fin 5 => s * a (i.castAdd 5)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [Fin.cons_succ]
    rfl

theorem last_eq (a : Fin 10 → F) (i : Fin 5) : last a i = a (Fin.natAdd 5 i) := by
  unfold last lastPart tail
  apply congrArg a
  apply Fin.ext
  simp
  omega

theorem keep_ten [CharZero F] {a : Fin 10 → F} (h : Aniso a) :
    PreservesFrame F (diagonalValue (a 0) (first a)) (rest (last a)) (scaleFive (last a)) := by
  intro D _ _ _ bound top
  refine ⟨(mvPoly_pencil_induction 4 F D (a 0) (first a)).1,?_⟩
  intro x hx
  let s := scaleFive (last a)
  have ha := anisotropic_coeff_ne_zero _ h
  have hb (i) : last a i ≠ 0 := ha _
  have hs : s ≠ 0 := scaleFive_ne hb
  rw [diagonalValue_mul] at hx
  have hf := (mvPoly_pencil_induction 4 F D (s * a 0) (fun i => s * first a i)).2 x hx
  rw [first_eq] at hf
  have eq := le_antisymm bound (frame_five_bound (fun _ => mul_ne_zero hs (ha _)) hf)
  have hr := right_frame hb (top eq)
  apply impossible h hs eq hf
  simpa only [s,last_eq] using hr

#print axioms impossible
#print axioms keep_ten
end H4.Tower.Ten
end
