import H4EulerLocalBranches

/-! # 切断の指数の積と共通零点の被約サイクル -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Bertini H4.Work.T04.Surface H4.Work.T06
namespace H4.Stacks433.EulerGeometry.LocalCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.Euler
open scoped Classical
open H4.Work.T17 H4.LM.BaseChange H4.Orthogonal.BigCell
variable {ι : Type} {k : Type} [Field k] [Infinite k] {X : Scheme.{0}}
    [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (q : QuasiProjective p)
    (L : ι → Line X) (s : ι → Values X) (hs : ∀ i, (L i).IsSection (s i))

variable {s} {Z : Set X} {d : ι → ℕ} {l : List ι} {x : X}

include hs in
theorem Trail.cycle (h : Trail s Z d l x) (hZ : IsClosed Z) (hd : ∀ i, 0 < d i) (m : ℤ) :
    word q L m l (prime m x) = ((l.map d).prod : ℤ) • cl m (parts Z x) := by
  induction l generalizing x with
  | nil =>
    rw [h.final_parts hZ,cl_single,List.map_nil,List.prod_nil,Nat.cast_one,one_zsmul,one_zsmul]
    rfl
  | cons i l ih =>
    by_cases nonempty : ∃ z ∈ Z, z ≤ x
    · obtain ⟨z,hz,zx⟩ := nonempty
      obtain ⟨reg,a,ha⟩ := h.along z hz zx
      rw [Along] at ha
      have u := (one_step (hd i) zx (hs i) ha.1 ha.2.1).1
      rw [word_cons,(word_commute q L m i l).eq]
      change word q L m l (first (L i) q m (prime m x)) = _
      rw [cap_slice q m (hs i) u,List.map_cons,List.prod_cons,Nat.cast_mul,
        mul_comm (d i : ℤ),mul_smul,← map_zsmul,← h.slice_parts L hZ (hd i) (hs i) u]
      have eq : cl m (slice (hs i) x) =
          ∑ y ∈ (slice (hs i) x).support, slice (hs i) x y • prime m y := by
        conv => lhs; rw [← Finsupp.sum_single (slice (hs i) x)]
        rw [Finsupp.sum,map_sum]
        simp only [cl_single]
      rw [eq,map_sum,map_sum,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      rw [map_zsmul,map_zsmul,ih (h.step L (hd i) (hs i) u (Finsupp.mem_support_iff.mp hy)),
        smul_comm]
    · rw [parts_empty hZ nonempty,map_zero,smul_zero]
      apply empty_at q L s hs
      intro t tx
      by_contra! bad
      exact nonempty ⟨t,(h.zeros t tx).mpr bad,tx⟩

def RegularCuts {s : ι → Values X} (Z : Set X) (d : ι → ℕ) (l : List ι) : Prop :=
  (∀ t : X, t ∈ Z ↔ ∀ i ∈ l, ¬ IsUnit (s i t)) ∧
  ∀ t ∈ Z, IsRegularLocalRing (LocalRing t) ∧ ∃ a, Along s t a d ⊥ l

omit [AlgebraicGeometry.IsNoetherian X] in
theorem RegularCuts.trail (h : RegularCuts (s:=s) Z d l) : Trail s Z d l (genericPoint X) where
  zeros t _ := h.1 t
  above _ _ _ w _ _ := genericPoint_specializes w
  along t ht g := by
    obtain ⟨reg,a,ha⟩ := h.2 t ht
    rw [generic_zero]
    exact ⟨IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot _).symm,a,ha⟩

include hs in
theorem RegularCuts.formula (h : RegularCuts (s:=s) Z d l) (hZ : IsClosed Z)
    (hd : ∀ i, 0 < d i) (m : ℤ) :
    word q L m l (prime m (genericPoint X)) = ((l.map d).prod : ℤ) • cl m (components Z) := by
  rw [h.trail.cycle q L hs hZ hd]
  have e : parts Z (genericPoint X) = components Z := by
    ext z
    rw [parts,Finsupp.filter_apply,if_pos (show z ≤ genericPoint X from genericPoint_specializes z)]
  rw [e]

include hs in
theorem RegularCuts.height (h : RegularCuts (s:=s) Z d l) (hd : ∀ i, 0 < d i)
    (gr : Low.Graded X) {z : X} (hz : maximalIn Z z) :
    Order.coheight z = (l.length : ℕ∞) := by
  rw [h.trail.codim L hs hd gr hz (genericPoint_specializes z),
    Order.coheight_eq_zero.mpr (show IsMax (genericPoint X) from fun _ _ =>
      genericPoint_specializes _),zero_add]

#print axioms RegularCuts.formula
#print axioms RegularCuts.height

end H4.Stacks433.EulerGeometry.LocalCut
end
