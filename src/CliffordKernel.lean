import ActionRank
import CliffordSplit

/-!
# A left ideal of quarter dimension from a totally isotropic plane

On the even algebra, the operator x sends w to t w x, with t any fixed
vector of nonzero norm. Its kernel is the right annihilator of x. On the
kernel for the first vector we use the same operation for the second.
-/

namespace Kap15.CliffordKernel
open Module CliffordAlgebra QuadraticMap PfTenKNEvenCliffordBaseChange

variable {K V : Type} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
variable (q : QuadraticForm K V) (t x y : V)

noncomputable def op : End K (even q) where
  toFun w := ⟨ι q t * (w : CliffordAlgebra q) * ι q x, by
    apply (mem_even_iff_involute_eq _ _).mpr
    rw [map_mul, map_mul, involute_ι, involute_ι,
      (mem_even_iff_involute_eq q _).mp w.property, neg_mul, neg_mul_neg]⟩
  map_add' a b := by
    apply Subtype.ext
    change ι q t * ((a : CliffordAlgebra q) + b) * ι q x = _
    rw [mul_add, add_mul]
    rfl
  map_smul' a w := by
    apply Subtype.ext
    change ι q t * (a • (w : CliffordAlgebra q)) * ι q x =
      a • (ι q t * (w : CliffordAlgebra q) * ι q x)
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

theorem op_twice (w : even q) :
    (op q t x (op q t y w) : CliffordAlgebra q) =
      algebraMap K (CliffordAlgebra q) (q t) *
        ((w : CliffordAlgebra q) * (ι q y * ι q x)) := by
  change ι q t * (ι q t * (w : CliffordAlgebra q) * ι q y) * ι q x = _
  rw [← ι_sq_scalar q t]
  simp only [mul_assoc]

theorem op_nil (hx : q x = 0) (w : even q) : op q t x (op q t x w) = 0 := by
  apply Subtype.ext
  rw [op_twice, ι_sq_scalar, hx, map_zero, mul_zero, mul_zero]
  rfl

theorem op_add (w : even q) :
    op q t x (op q t y w) + op q t y (op q t x w) = (q t * polar q x y) • w := by
  apply Subtype.ext
  change (op q t x (op q t y w) : CliffordAlgebra q) +
      (op q t y (op q t x w) : CliffordAlgebra q) =
    (q t * polar q x y) • (w : CliffordAlgebra q)
  rw [op_twice, op_twice, ← mul_add, ← mul_add, add_comm (ι q y * ι q x),
    ι_mul_ι_add_swap, ← Algebra.commutes (polar q x y) w.val, Algebra.smul_def,
    map_mul, mul_assoc]

theorem partner (ht : q t ≠ 0) (hxy : polar q x y ≠ 0) (w : even q) :
    op q t x (((q t * polar q x y)⁻¹ • op q t y) w) +
      ((q t * polar q x y)⁻¹ • op q t y) (op q t x w) = w := by
  simp only [LinearMap.smul_apply, map_smul, ← smul_add, op_add]
  exact inv_smul_smul₀ (mul_ne_zero ht hxy) w

theorem ker_iff (ht : q t ≠ 0) (w : even q) :
    w ∈ LinearMap.ker (op q t x) ↔ (w : CliffordAlgebra q) * ι q x = 0 := by
  rw [LinearMap.mem_ker, ← Subtype.val_inj]
  change ι q t * (w : CliffordAlgebra q) * ι q x = 0 ↔ _
  rw [mul_assoc]
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  have h' := congrArg (fun z => ι q t * z) h
  rw [← mul_assoc, ι_sq_scalar, ← Algebra.smul_def, mul_zero] at h'
  exact (smul_eq_zero.mp h').resolve_left ht

theorem ker_left (ht : q t ≠ 0) (c w : even q) (hw : w ∈ LinearMap.ker (op q t x)) :
    c * w ∈ LinearMap.ker (op q t x) := by
  rw [ker_iff q t x ht] at hw ⊢
  change (c : CliffordAlgebra q) * (w : CliffordAlgebra q) * ι q x = 0
  rw [mul_assoc, hw, mul_zero]

theorem ker_stable (hxy : polar q x y = 0) {w : even q}
    (hw : w ∈ LinearMap.ker (op q t x)) :
    op q t y w ∈ LinearMap.ker (op q t x) := by
  have he := op_add q t x y w
  rw [LinearMap.mem_ker.mp hw, map_zero, add_zero, hxy, mul_zero, zero_smul] at he
  exact he

set_option maxHeartbeats 600000 in
theorem quarter [FiniteDimensional K (even q)] (ht : q t ≠ 0)
    (hx : q x = 0) (hy : q y = 0) (hxy : polar q x y = 0)
    (u v : V) (hu : polar q x u ≠ 0) (hv : polar q y v ≠ 0) (hvx : polar q x v = 0) :
    ∃ W : Submodule K (even q), 4 * finrank K W = finrank K (even q) ∧
      ∀ c, ∀ w ∈ W, c * w ∈ W := by
  let P := LinearMap.ker (op q t x)
  have hp : 2 * finrank K P = finrank K (even q) :=
    ActionRank.half _ _ (op_nil q t x hx) (partner q t x u ht hu)
  let f : End K P := (op q t y).restrict (fun _ hw => ker_stable q t x y hxy hw)
  let g : End K P := (((q t * polar q y v)⁻¹ : K) • op q t v).restrict
    (fun _ hw => P.smul_mem _ (ker_stable q t x v hvx hw))
  have hf (w : P) : f (f w) = 0 := Subtype.ext (op_nil q t y hy w)
  have hg (w : P) : f (g w) + g (f w) = w := Subtype.ext (partner q t y v ht hv w)
  have ht' := ActionRank.half f g hf hg
  refine ⟨(LinearMap.ker f).map P.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    omega
  · intro c z hz
    obtain ⟨w, hw, rfl⟩ := hz
    let cw : P := ⟨c * w.val, ker_left q t x ht c w w.property⟩
    refine ⟨cw, ?_, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    have hyw : w.val ∈ LinearMap.ker (op q t y) := by
      exact LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hw))
    exact LinearMap.mem_ker.mp (ker_left q t y ht c _ hyw)

end Kap15.CliffordKernel
