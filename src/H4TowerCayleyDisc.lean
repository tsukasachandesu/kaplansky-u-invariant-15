import Determinant
import HyperbolicDescent

/-! # 符号付き判別式が平方の偶数次元形式は最後の一段を飛ばす

次元 2n+2 で Witt 指数が n 以下なら、どの等方部分空間の次元も n 未満。
Kap15 の双曲平面の除去と判別式の比較を同じ帰納に使う。
-/
noncomputable section
namespace H4.Tower.Cayley
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

open Kap15 Module
variable [NeZero (2 : F)]

omit [NeZero (2 : F)] in
theorem binary {a : Fin 2 → F} (ha : ∀ i, a i ≠ 0)
    (hd : IsSquare (-(∏ i, a i))) : ¬ Aniso a := by
  rw [Fin.prod_univ_two] at hd
  obtain ⟨u,hu⟩ := hd
  intro h
  let x : Fin 2 → F := ![u,a 0]
  have hq : ∑ i, a i * x i ^ 2 = 0 := by
    rw [Fin.sum_univ_two]
    change a 0 * u ^ 2 + a 1 * a 0 ^ 2 = 0
    rw [pow_two, ← hu]
    ring
  exact ha 0 (congrFun (h x hq) 1)

theorem signed_down {a : Fin (2*n+4) → F} {c : Fin (2*n+2) → F}
    (hd : IsSquare ((-1:F)^(n+2) * ∏ i, a i))
    (e : (Diag a).IsometryEquiv (addPlane (Diag c))) :
    IsSquare ((-1:F)^(n+1) * ∏ i, c i) := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨z,hz⟩ := product_isometry ((pairIso c).trans e.symm)
  rw [pair_product] at hz
  have hc : (∏ i, c i) = -(z*z*∏ i, a i) := neg_eq_iff_eq_neg.mp hz
  rw [hc, show (-1:F)^(n+1) * -(z*z*∏ i, a i) =
    z*z*((-1:F)^(n+2) * ∏ i, a i) by rw [pow_succ _ (n+1)];ring]
  exact (IsSquare.mul_self _).mul hd

theorem skip {a : Fin (2*n+2) → F} (ha : ∀ i, a i ≠ 0)
    (hd : IsSquare ((-1:F)^(n+1) * ∏ i, a i)) (h : WittBound (Diag a) n) :
    n ≠ 0 ∧ WittBound (Diag a) (n-1) := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  induction n with
  | zero =>
    exfalso
    apply binary ha _ h.zero_aniso
    simpa using hd
  | succ n ih =>
    refine ⟨Nat.succ_ne_zero _,?_⟩
    by_cases he : Aniso a
    · intro W _ _ _ f hi hz
      exact (WittBound.of_aniso he W f hi hz).trans (Nat.zero_le _)
    unfold Aniso at he
    push Not at he
    obtain ⟨x,hx,hne⟩ := he
    obtain ⟨c,hc,⟨e⟩⟩ := split_diagonal (m := 2*n+1) ha ⟨x,hne,hx⟩
    have hu := (h.of_isometry e.symm).remove_plane
    obtain ⟨hn,hr⟩ := ih hc (signed_down hd e) hu
    have hk := hr.plane.of_isometry e
    rwa [show n-1+1 = (n+1)-1 by omega] at hk

#print axioms binary
#print axioms signed_down
#print axioms skip
end H4.Tower.Cayley
end
