import H4FlagMomentBundle
import H4FlagFrameCommute

/-! # 試験束の通常の Chern 作用を交点に展開する
基底の二つの O(1) と射影束の商直線の第一作用を用いる。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.LM (projectiveSpace projectiveMap)
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag
open H4.Work.T04 H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
namespace H4.Work.T09.Direct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000

variable {A : Type} [AddCommGroup A]
local notation "Endo" => AddMonoid.End
def applyList (c : ℕ → Endo A) : List ℕ → Endo A
  | [] => 1
  | n :: l => (applyList c l) * c (n+1)

variable (H K D : Endo A)
def mon (z : A) (s t r : ℕ) : A := (D^r) ((H^s) ((K^t) z))
def baseC (n : ℕ) : Endo A :=
  ∑ j ∈ Finset.range (n+1), wt n j • (H^(n-j) * K^j)

/-- 0 → U₇/U₆ → E/U₆ → E/U₇ → 0. -/
def testedC : ℕ → Endo A
  | 0 => 1
  | n+1 => baseC H K (n+1) + D * baseC H K n

variable (hk : Commute H K) (hd : Commute H D) (kd : Commute K D)

include hk hd kd in
theorem multiply_mon (z : A) (s t r u v : ℕ) :
    (H^u * K^v) (mon H K D z s t r) = mon H K D z (s+u) (t+v) r := by
  have move (c f : Endo A) (h : Commute c f) (x : A) : c (f x) = f (c x) :=
    DFunLike.congr_fun h.eq x
  change (H^u) ((K^v) ((D^r) ((H^s) ((K^t) z)))) = _
  rw [move _ _ (kd.pow_pow v r),move _ _ (hd.pow_pow u r),
    move _ _ (hk.symm.pow_pow v s),mon,Nat.add_comm s,Nat.add_comm t,pow_add,pow_add]
  rfl

include hk hd kd in
theorem baseC_mon (z : A) (s t r n : ℕ) :
    baseC H K n (mon H K D z s t r) =
      ∑ i ∈ Finset.range (n+1), wt n i • mon H K D z (s+(n-i)) (t+i) r := by
  unfold baseC
  let ev : Endo A →+ A := AddMonoidHom.mk' (fun f => f (mon H K D z s t r)) (by intros; rfl)
  change ev (∑ j ∈ Finset.range (n+1), wt n j • (H^(n-j) * K^j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (wt n i • ·) (multiply_mon H K D hk hd kd z s t r (n-i) i)

include hk hd kd in
theorem expand_action (z : A) (l : List ℕ) (s t r : ℕ) :
    (D^r) (applyList (testedC H K D) l (mon H K D z s t 0)) =
      expand (mon H K D z) l s t r := by
  induction l generalizing s t r with
  | nil => rw [expand]; rfl
  | cons p l ih =>
    have commuteD (i : ℕ) : Commute (baseC H K i) D := by
      unfold baseC
      apply Commute.sum_left
      intro j _
      exact ((hd.pow_left _).mul_left (kd.pow_left _)).smul_left _
    have comm (w : List ℕ) : Commute (applyList (testedC H K D) w) D := by
      induction w with
      | nil => exact Commute.one_left _
      | cons n l h => exact h.mul_left ((commuteD _).add_left
          ((Commute.refl _).mul_left (commuteD _)))
    rw [applyList,expand]
    change (D^r) (applyList (testedC H K D) l
      (baseC H K (p+1) (mon H K D z s t 0) + D (baseC H K p (mon H K D z s t 0)))) = _
    rw [map_add,map_add,baseC_mon H K D hk hd kd,baseC_mon H K D hk hd kd]
    have move (u : A) : (D^r) (applyList (testedC H K D) l (D u)) =
        (D^(r+1)) (applyList (testedC H K D) l u) := by
      rw [pow_succ]
      exact congrArg (D^r) (DFunLike.congr_fun (comm l).eq u)
    rw [move]
    simp only [map_sum,map_zsmul,ih]

section OnBundle
variable {k : Type} [Field k] [Infinite k] {a b : ℕ}
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    {q : X ⟶ Spec (.of k)} [LocallyOfFiniteType q] (hq : H4.LM.QuasiProjective q)
    (π : X ⟶ prod k a b) [Flat π] [LocallyOfFinitePresentation π] [GeometricallyIntegral π]
    (L : Frames X)

def h₁ := first (((bundle (𝟙 (projectiveSpace k a))).pull (leftP k a b)).pull π) 0 hq
def h₂ := first (((bundle (𝟙 (projectiveSpace k b))).pull (rightP k a b)).pull π) 0 hq
def fiberC := testedC (h₁ hq π) (h₂ hq π) (first L 0 hq)
def start := flatCH π 0 (baseCut k a b 0 0)

theorem mon_cut :
    mon (h₁ hq π) (h₂ hq π) (first L 0 hq) (start π) = cut hq π L := by
  funext s t r
  unfold mon cut baseCut leftH rightH h₁ h₂
  rw [flat_power π _ 0 (prod_qp k a b) hq,flat_power π _ 0 (prod_qp k a b) hq]
  rfl

theorem class_formula (l : List ℕ) (r : ℕ) :
    (first L 0 hq ^ r) (applyList (fiberC hq π L) l (start π)) =
      expand (cut hq π L) l 0 0 r := by
  have hh : Commute (h₁ hq π) (h₂ hq π) := by unfold h₁ h₂; apply frames_commute
  have hd : Commute (h₁ hq π) (first L 0 hq) := by unfold h₁; apply frames_commute
  have kd : Commute (h₂ hq π) (first L 0 hq) := by unfold h₂; apply frames_commute
  have e := expand_action (h₁ hq π) (h₂ hq π) (first L 0 hq) hh hd kd (start π) l 0 0 r
  rw [show mon (h₁ hq π) (h₂ hq π) (first L 0 hq) (start π) 0 0 0 = start π from rfl,
    mon_cut hq π L] at e
  exact e
end OnBundle

#print axioms class_formula
end H4.Work.T09.Direct
end
