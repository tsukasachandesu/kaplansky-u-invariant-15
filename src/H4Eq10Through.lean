import H4TowerPlaneHeight
import H4EulerLocalComponents

/-! # 所要余次元までの共通零点と一般点ごとの重複度 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open EulerGeometry.LocalCut H4.Stacks433.Euler H4.LM.Bertini H4.Work.T04.Surface
open IsLocalRing
open H4.Work.T17 H4.LM.BaseChange
open scoped Classical
variable {ι : Type} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] (q : QuasiProjective p)
    (L : ι → Line X) (s : ι → Values X) (hs : ∀ i, (L i).IsSection (s i))

structure Through (Z : Set X) (d : ι → ℕ) (l : List ι) (x : X) : Prop where
  cover (z : X) : z ≤ x → Order.coheight z ≤ Order.coheight x + l.length →
    (∀ i ∈ l, ¬ IsUnit (s i z)) → maximalIn Z z
  along (z : X) : maximalIn Z z → ∀ g : x ⤳ z, IsRegularLocalRing (LocalRing z ⧸ vanishing g) ∧
    ∃ a, Along s z a d (vanishing g) l

variable {s} {Z : Set X} {d : ι → ℕ} {l : List ι} {i : ι} {x y z : X}

omit [IsIntegral X] in
theorem Through.final_parts (h : Through s Z d [] x) (hZ : IsClosed Z) :
    parts Z x = Finsupp.single x 1 := by
  have hx := h.cover x le_rfl le_self_add (by simp)
  ext z
  rw [parts_value hZ,Finsupp.single_apply]
  exact if_congr ⟨fun hz => hz.1.2 x hx.1 hz.2,by rintro rfl; exact ⟨hx,le_rfl⟩⟩ rfl rfl

theorem Through.step (h : Through s Z d (i :: l) x) (gr : Low.Graded X)
    (hd : 0 < d i) (sec : (L i).IsSection (s i)) (u : IsUnit (s i x))
    (hy : slice sec x y ≠ 0) : Through s Z d l y := by
  have adj := slice_supp sec hy
  have bad : ¬ IsUnit (s i y) := fun e => hy ((slice_at sec u y).trans (coefficient_unit e x))
  constructor
  · intro z zy ht hz
    apply h.cover z (le_trans zy adj.1.le)
    · rw [List.length_cons,Nat.cast_succ,add_comm (l.length : ℕ∞),← add_assoc,← gr _ _ adj]
      exact ht
    rw [List.forall_mem_cons]
    exact ⟨fun e => ((section_mem sec zy).mpr bad) (e.map (germ zy)),hz⟩
  · intro z hz zy
    have zx := le_trans (show z ≤ y from zy) adj.1.le
    obtain ⟨reg,a,ha⟩ := h.along z hz zx
    rw [LocalCut.Along] at ha
    obtain ⟨_,b,k,hk,_,_,_,only⟩ := one_step hd zx sec ha.1 ha.2.1
    have e := only y zy adj bad
    subst b
    rw [hk]
    exact ⟨ha.1.regular,a,ha.2.2⟩

theorem Through.slice_parts (h : Through s Z d (i :: l) x) (hZ : IsClosed Z) (hd : 0 < d i)
    (sec : (L i).IsSection (s i)) (u : IsUnit (s i x)) :
    ∑ y ∈ (slice sec x).support, slice sec x y • parts Z y = (d i : ℤ) • parts Z x := by
  ext z
  rw [Finsupp.finsetSum_apply,Finsupp.smul_apply,parts_value hZ]
  split
  · rename_i hzx
    obtain ⟨reg,a,ha⟩ := h.along z hzx.1 hzx.2
    rw [LocalCut.Along] at ha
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

include hs in
theorem Through.cycle (h : Through s Z d l x) (gr : Low.Graded X) (hZ : IsClosed Z) (hd : ∀ i, 0 < d i) (m : ℤ) :
    word q L m l (prime m x) = ((l.map d).prod : ℤ) • cl m (parts Z x) := by
  induction l generalizing x with
  | nil =>
    rw [h.final_parts hZ,cl_single,List.map_nil,List.prod_nil,Nat.cast_one,one_zsmul,one_zsmul]
    rfl
  | cons i l ih =>
    by_cases nonempty : ∃ z, maximalIn Z z ∧ z ≤ x
    · obtain ⟨z,hz,zx⟩ := nonempty
      obtain ⟨reg,a,ha⟩ := h.along z hz zx
      rw [LocalCut.Along] at ha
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
      rw [map_zsmul,map_zsmul,ih (h.step L gr (hd i) (hs i) u (Finsupp.mem_support_iff.mp hy)),
        smul_comm]
    · have e : parts Z x = 0 := by
        ext z
        rw [parts_value hZ,if_neg (fun h => nonempty ⟨z,h⟩)]
        rfl
      rw [e,map_zero,smul_zero]
      apply Plane.empty_through q L s hs gr
      intro t tx ht
      by_contra! bad
      exact nonempty ⟨t,h.cover t tx ht bad,tx⟩

#print axioms Through.cycle
end H4.Stacks433.Eq10
end
