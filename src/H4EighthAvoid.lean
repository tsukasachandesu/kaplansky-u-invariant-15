import H4EighthComplex

/-! # 双曲対を一つ消すときの中心の回避

切断の零点集合の既約成分は有限個である。各成分の一般点で
消えないように自然数係数を一つずつ選び、中心の次元を下げる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T10
namespace H4.Stacks433.Eighth.Quadric
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

variable {W : Scheme.{0}} {L : Frames W}

def val (s : L.Section) (x : W) : kappa x := IsLocalRing.residue _ (s.eqn x)

theorem nz (s : L.Section) (x : W) : val s x ≠ 0 ↔ IsUnit (s.eqn x) :=
  IsLocalRing.residue_ne_zero_iff_isUnit _

theorem closed_zero (s : L.Section) : IsClosed {x | val s x = 0} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨U,hU,hn⟩ := (s.data x ((nz s x).mp hx)).avoids
  exact ⟨U,fun y hy => (nz s y).mpr (hn y hy),U.isOpen,hU⟩

theorem zero_of_le (s : L.Section) {x y : W} (h : y ≤ x) (e : val s x = 0) :
    val s y = 0 := by
  change y ∈ {a | val s a = 0}
  exact Specializes.mem_closed h (closed_zero s) e

def plus (s t : L.Section) : L.Section where
  coord i := s.coord i + t.coord i
  change i j z hi hj := by
    rw [map_add,map_add,s.change i j z hi hj,t.change i j z hi hj,mul_add]

def minus (s t : L.Section) : L.Section where
  coord i := s.coord i - t.coord i
  change i j z hi hj := by
    rw [map_sub,map_sub,s.change i j z hi hj,t.change i j z hi hj,mul_sub]

def times (a : ℕ) (s : L.Section) : L.Section where
  coord i := a * s.coord i
  change i j z hi hj := by
    rw [map_mul,map_mul,map_natCast,map_natCast,s.change i j z hi hj]
    ring

def total {n : ℕ} (s : Fin n → L.Section) : L.Section where
  coord j := ∑ i, (s i).coord j
  change i j z hi hj := by
    rw [map_sum,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => (s k).change i j z hi hj)

@[simp] theorem val_plus (s t : L.Section) (x : W) : val (plus s t) x = val s x + val t x := by
  simp [plus,val,Frames.Section.eqn]
@[simp] theorem val_minus (s t : L.Section) (x : W) : val (minus s t) x = val s x - val t x := by
  simp [minus,val,Frames.Section.eqn]
@[simp] theorem val_times (a : ℕ) (s : L.Section) (x : W) : val (times a s) x = a * val s x := by
  simp [times,val,Frames.Section.eqn]
@[simp] theorem val_total {n : ℕ} (s : Fin n → L.Section) (x : W) :
    val (total s) x = ∑ i, val (s i) x := by
  simp [total,val,Frames.Section.eqn]

abbrev dim (x : W) := (Order.height x).toNat
variable {K : Type} [Field K] (p : W ⟶ Spec (.of K)) [LocallyOfFiniteType p]

include p in
theorem dim_step {x y : W} (h : y ⋖ x) : dim y + 1 = dim x := by
  have fin : Order.height y < ⊤ := by rw [ResidueHeight.tr_point p]; simp
  unfold dim
  rw [← height_adjacent p h,ENat.toNat_add fin.ne (by simp)]
  simp

include p in
theorem dim_lt {x y : W} (h : y < x) : dim y < dim x := by
  have fin : Order.height x < ⊤ := by rw [ResidueHeight.tr_point p]; simp
  have a := ENat.toNat_le_toNat (Order.height_add_one_le h) fin.ne
  have small := lt_of_le_of_lt (Order.height_mono h.le) fin
  rw [ENat.toNat_add small.ne (by simp),ENat.toNat_one] at a
  exact a

include p in
omit [LocallyOfFiniteType p] in
theorem residue_char [CharZero K] (x : W) : CharZero (kappa x) :=
  charZero_of_injective_ringHom (Spec.preimage (W.fromSpecResidueField x ≫ p)).hom.injective

def move (s t : L.Section) (a : ℕ) := plus s (times a t)

variable [AlgebraicGeometry.IsNoetherian W] [CharZero K]

include p in
/-- 任意の有限個の係数も同時に除外できる。 -/
theorem choose_one (s t : L.Section) {D : Set W} (hd : IsClosed D)
    (bad : Set ℕ) (hb : bad.Finite) :
    ∃ a : ℕ, a ∉ bad ∧ ∀ x ∈ D, val t x ≠ 0 → val (move s t a) x = 0 →
      ∃ y ∈ D, val t y ≠ 0 ∧ dim x < dim y := by
  have : QuasiSober D := hd.isClosedEmbedding_subtypeVal.quasiSober
  have pts : (genericPoints D).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  let forbidden (y : D) := {a : ℕ | val t y.val ≠ 0 ∧ val (move s t a) y.val = 0}
  have small (y : D) : (forbidden y).Finite := by
    have := residue_char p y.val
    apply Set.Subsingleton.finite
    rintro a ⟨ht,ha⟩ b ⟨_,hb⟩
    simp only [move,val_plus,val_times] at ha hb
    exact Nat.cast_injective (mul_right_cancel₀ ht (add_left_cancel (ha.trans hb.symm)))
  obtain ⟨a,ha⟩ := (hb.union (pts.biUnion (fun y _ => small y))).exists_notMem
  refine ⟨a,fun h => ha (Or.inl h),?_⟩
  intro x hx ht he
  let C : irreducibleComponents D :=
    ⟨_,irreducibleComponent_mem_irreducibleComponents (⟨x,hx⟩ : D)⟩
  let y := genericPoints.ofComponent C
  have rel : y.val ⤳ (⟨x,hx⟩ : D) :=
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  have le : x ≤ y.val.val := rel.map continuous_subtype_val
  have hn : val t y.val.val ≠ 0 :=
    fun e => ht (zero_of_le t le e)
  refine ⟨_,y.val.property,hn,dim_lt p ⟨le,fun back => ?_⟩⟩
  have eq : x = y.val.val := (Specializes.antisymm le back).eq.symm
  rw [eq] at he
  exact ha (Or.inr (Set.mem_iUnion₂.mpr ⟨y.val,y.property,hn,he⟩))

include p in
theorem choose_many {n : ℕ} (s : Fin n → L.Section) (t : L.Section)
    (D : Set W) (hd : IsClosed D) :
    ∃ a : Fin n → ℕ, ∀ x ∈ D, val t x ≠ 0 → (∀ i, val (move (s i) t (a i)) x = 0) →
      ∃ y ∈ D, val t y ≠ 0 ∧ dim x + n ≤ dim y := by
  induction n generalizing D with
  | zero => exact ⟨Fin.elim0,fun x hx ht _ => ⟨x,hx,ht,le_rfl⟩⟩
  | succ n ih =>
    obtain ⟨b,_,lb⟩ := choose_one p (s 0) t hd ∅ Set.finite_empty
    obtain ⟨a,la⟩ := ih (fun i => s i.succ) _ (hd.inter (closed_zero (move (s 0) t b)))
    refine ⟨Fin.cons b a,?_⟩
    intro x hx ht he
    simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] at he
    obtain ⟨y,hy,hu,l⟩ := la x ⟨hx,he.1⟩ ht he.2
    obtain ⟨z,hz,hv,k⟩ := lb y hy.1 hu hy.2
    exact ⟨z,hz,hv,by omega⟩

#print axioms choose_many
end H4.Stacks433.Eighth.Quadric
end
