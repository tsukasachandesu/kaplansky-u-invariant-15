import H4EulerLocalWord
import H4Work17EndpointCycles

/-!
# 連続切断の全成分に沿った局所計算

共通零点集合の各点で正則なパラメータが得られればよい。
零点集合が既約とは仮定しない。余分な枝には残りの切断を適用する。
-/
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

structure Trail (Z : Set X) (d : ι → ℕ) (l : List ι) (x : X) : Prop where
  zeros (z : X) : z ≤ x → (z ∈ Z ↔ ∀ i ∈ l, ¬ IsUnit (s i z))
  above (z : X) : z ∈ Z → z ≤ x → ∀ w ∈ Z, z ≤ w → w ≤ x
  along (z : X) : z ∈ Z → ∀ g : x ⤳ z, IsRegularLocalRing (LocalRing z ⧸ vanishing g) ∧
    ∃ a, Along s z a d (vanishing g) l

variable {s} {Z : Set X} {d : ι → ℕ} {l : List ι} {i : ι} {x y z : X}

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem Trail.last (h : Trail s Z d [] x) : maximalIn Z x := by
  have hx : x ∈ Z := (h.zeros x le_rfl).mpr (by simp)
  exact ⟨hx,fun y hy e => (Specializes.antisymm e (h.above x hx le_rfl y hy e)).eq⟩

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem Trail.last_eq (h : Trail s Z d [] x) (hz : maximalIn Z z) (zx : z ≤ x) :
    x = z := hz.2 x h.last.1 zx

theorem Trail.step (h : Trail s Z d (i :: l) x) (hd : 0 < d i)
    (sec : (L i).IsSection (s i)) (u : IsUnit (s i x))
    (hy : slice sec x y ≠ 0) : Trail s Z d l y := by
  have adj := slice_supp sec hy
  have bad : ¬ IsUnit (s i y) := fun e => hy ((slice_at sec u y).trans (coefficient_unit e x))
  have mem {z : X} (g : y ⤳ z) : ¬ IsUnit (s i z) := by
    intro e
    exact ((section_mem sec g).mpr bad) (e.map (germ g))
  constructor
  · intro z zy
    rw [h.zeros _ (le_trans zy adj.1.le),List.forall_mem_cons,and_iff_right (mem zy)]
  · intro z hz zy w hw zw
    have zx := le_trans (show z ≤ y from zy) adj.1.le
    obtain ⟨reg,a,ha⟩ := h.along z hz zx
    rw [Along] at ha
    obtain ⟨_,b,k,hk,_,_,_,only⟩ := one_step hd zx sec ha.1 ha.2.1
    have e := only y zy adj bad
    subst b
    have wx := h.above z hz zx w hw zw
    apply (H4.Etale.van_le k zw).mp
    rw [hk]
    exact (test_power hd zx zw wx sec ha.2.1).mp ((h.zeros w wx).mp hw i List.mem_cons_self)
  · intro z hz zy
    have zx := le_trans (show z ≤ y from zy) adj.1.le
    obtain ⟨reg,a,ha⟩ := h.along z hz zx
    rw [Along] at ha
    obtain ⟨_,b,k,hk,_,_,_,only⟩ := one_step hd zx sec ha.1 ha.2.1
    have e := only y zy adj bad
    subst b
    rw [hk]
    exact ⟨ha.1.regular,a,ha.2.2⟩

include hs in
theorem Trail.codim (h : Trail s Z d l x) (hd : ∀ i, 0 < d i)
    (gr : Low.Graded X) (hz : maximalIn Z z) (zx : z ≤ x) :
    Order.coheight z = Order.coheight x + l.length := by
  induction l generalizing x with
  | nil => rw [h.last_eq hz zx,List.length_nil,Nat.cast_zero,add_zero]
  | cons i l ih =>
    obtain ⟨reg,a,ha⟩ := h.along z hz.1 zx
    rw [Along] at ha
    obtain ⟨u,y,k,_,adj,_,val,_⟩ := one_step (hd i) zx (hs i) ha.1 ha.2.1
    have yne : slice (hs i) x y ≠ 0 := val ▸ by exact_mod_cast (hd i).ne'
    rw [ih (h.step L (hd i) (hs i) u yne) k,gr _ _ adj,List.length_cons,Nat.cast_succ,
      add_assoc,add_comm (1:ℕ∞)]

#print axioms Trail.step
#print axioms Trail.codim

def parts (Z : Set X) (x : X) : Cycles.Cycle X :=
  (components Z).filter (fun y => y ≤ x)

omit [IsIntegral X] in
theorem parts_value (hZ : IsClosed Z) (x z : X) :
    parts Z x z = if maximalIn Z z ∧ z ≤ x then 1 else 0 := by
  rw [parts,Finsupp.filter_apply,components_value hZ]
  split_ifs <;> simp_all

omit [IsIntegral X] in
theorem parts_empty (hZ : IsClosed Z) (empty : ¬ ∃ z ∈ Z, z ≤ x) : parts Z x = 0 := by
  ext z
  rw [parts_value hZ,if_neg (fun h => empty ⟨z,h.1.1,h.2⟩)]
  rfl

omit [IsIntegral X] in
theorem Trail.final_parts (h : Trail s Z d [] x) (hZ : IsClosed Z) :
    parts Z x = Finsupp.single x 1 := by
  ext z
  rw [parts_value hZ,Finsupp.single_apply]
  exact if_congr ⟨fun hz => h.last_eq hz.1 hz.2,by rintro rfl; exact ⟨h.last,le_rfl⟩⟩ rfl rfl

theorem Trail.slice_parts (h : Trail s Z d (i :: l) x) (hZ : IsClosed Z) (hd : 0 < d i)
    (sec : (L i).IsSection (s i)) (u : IsUnit (s i x)) :
    ∑ y ∈ (slice sec x).support, slice sec x y • parts Z y = (d i : ℤ) • parts Z x := by
  ext z
  rw [Finsupp.finsetSum_apply,Finsupp.smul_apply,parts_value hZ]
  split
  · rename_i hzx
    obtain ⟨reg,a,ha⟩ := h.along z hzx.1.1 hzx.2
    rw [Along] at ha
    obtain ⟨_,y,k,_,_,_,val,only⟩ := one_step hd hzx.2 sec ha.1 ha.2.1
    have mem : y ∈ (slice sec x).support := by
      rw [Finsupp.mem_support_iff,val]
      exact_mod_cast hd.ne'
    rw [Finset.sum_eq_single_of_mem y mem,Finsupp.smul_apply,parts_value hZ,
      if_pos ⟨hzx.1,k⟩,val]
    intro w hw ne
    have nw := Finsupp.mem_support_iff.mp hw
    have nb : ¬ IsUnit (s i w) := fun e => nw ((slice_at sec u w).trans (coefficient_unit e x))
    rw [Finsupp.smul_apply,parts_value hZ,
      if_neg (fun e => ne (only w e.2 (slice_supp sec nw) nb)),smul_zero]
  · rename_i bad
    rw [smul_zero]
    apply Finset.sum_eq_zero
    intro w hw
    have adj := slice_supp sec (Finsupp.mem_support_iff.mp hw)
    rw [Finsupp.smul_apply,parts_value hZ,
      if_neg (fun e => bad ⟨e.1,le_trans e.2 adj.1.le⟩),smul_zero]

#print axioms Trail.slice_parts

end H4.Stacks433.EulerGeometry.LocalCut
end
