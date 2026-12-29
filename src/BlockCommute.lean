import SplitEigenspace

/-! Operators on joint Clifford annihilators. -/

namespace Kap15.Block
open Module CliffordAlgebra QuadraticMap CliffordKernel
variable {E V : Type} [Field E] [Invertible (2:E)] [AddCommGroup V] [Module E V]
    {q : QuadraticForm E V} {s : even q} {t x v : V}

theorem op_inj (ht : q t ≠ 0) (hv : q v ≠ 0) : Function.Injective (op q t v) := by
  have h (w : even q) : op q t v (op q t v w) = (q t * q v) • w := by
    apply Subtype.ext
    rw [op_twice,ι_sq_scalar,←Algebra.commutes,←mul_assoc,←map_mul,←Algebra.smul_def]
    rfl
  intro w z he
  exact smul_right_injective _ (mul_ne_zero ht hv) ((h w).symm.trans
    ((congrArg (op q t v) he).trans (h z)))

theorem op_anti (t : V)
    (hs : (s:CliffordAlgebra q) * ι q v = -(ι q v * (s:CliffordAlgebra q))) (w : even q) :
    op q t v w * s = -op q t v (w*s) := by
  apply Subtype.ext
  change (ι q t * (w:CliffordAlgebra q) * ι q v) * (s:CliffordAlgebra q) =
    -(ι q t * ((w:CliffordAlgebra q) * (s:CliffordAlgebra q)) * ι q v)
  simp only [mul_assoc,hs,mul_neg,neg_neg]

theorem ker_right (ht : q t ≠ 0) (hw : ∀ w : even q, w ∈ LinearMap.ker (op q t x) →
    (w:CliffordAlgebra q) * ((s:CliffordAlgebra q) * ι q x) = 0) :
    ∀ w : even q, w ∈ LinearMap.ker (op q t x) → w * s ∈ LinearMap.ker (op q t x) := by
  intro w h
  rw [ker_iff q t x ht]
  change (w:CliffordAlgebra q) * (s:CliffordAlgebra q) * ι q x = 0
  rw [mul_assoc,hw w h]

theorem ortho_span {u : Fin 6 → V} {y : V} (hy : ∀ i, polar q (u i) y = 0)
    (hx : x ∈ Submodule.span E (Set.range u)) : polar q x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem v hv => obtain ⟨i,rfl⟩ := hv;exact hy i
  | zero => simp
  | add a b _ _ ha hb => rw [polar_add_left,ha,hb,zero_add]
  | smul c z _ hz => rw [polar_smul_left,hz,smul_zero]

end Kap15.Block
#print axioms Kap15.Block.op_inj
