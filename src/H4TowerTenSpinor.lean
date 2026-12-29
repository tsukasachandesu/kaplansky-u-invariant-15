import H4TowerTenHyperbolic

/-! # Split spinor representation

Proof by @xdaybreakerx (OpenMathAgents). Extracted from the supplied Q9class.lean,
retaining the original namespaces, for H4 on Lean 4.33.1.
https://github.com/lefttosolve2/open-math-agents/blob/04d677676a74a0d74fabcbf0aeafd8382e3a85bf/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

namespace PfTenKNSplitSpinor

open PfTenKNWittSplitting QuadraticMap CliffordAlgebra
open scoped Matrix

variable {F : Type*} [Field F]

abbrev Spinors (F : Type*) (n : ℕ) := (Fin n → Bool) → F
abbrev Vectors (F : Type*) (n : ℕ) := Fin n → F × F

private def component {n : ℕ} (b : Bool) (s : Spinors F (n + 1)) : Spinors F n :=
  fun s' => s (Fin.cons b s')

/-- Prepending a hyperbolic pair gives the two-by-two block action on
the components of a spinor with first exterior coordinate absent or present. -/
def action : (n : ℕ) → Vectors F n → Spinors F n → Spinors F n
  | 0, _, _ => 0
  | n + 1, v, s => fun t =>
      if t 0 then
        (v 0).2 * component false s (Fin.tail t) -
          action n (Fin.tail v) (component true s) (Fin.tail t)
      else
        action n (Fin.tail v) (component false s) (Fin.tail t) +
          (v 0).1 * component true s (Fin.tail t)

private theorem action_false {n : ℕ} (v : Vectors F (n + 1)) (s : Spinors F (n + 1)) :
    component false (action (n + 1) v s) =
      action n (Fin.tail v) (component false s) + (v 0).1 • component true s := by
  funext t
  simp [action, component, smul_eq_mul]

private theorem action_true {n : ℕ} (v : Vectors F (n + 1)) (s : Spinors F (n + 1)) :
    component true (action (n + 1) v s) =
      (v 0).2 • component false s - action n (Fin.tail v) (component true s) := by
  funext t
  simp [action, component, smul_eq_mul]

omit [Field F] in
private theorem component_ext {n : ℕ} {s t : Spinors F (n + 1)}
    (h₀ : component false s = component false t)
    (h₁ : component true s = component true t) : s = t := by
  funext x
  rw [← Fin.cons_self_tail x]
  cases h : x 0
  · exact congrFun h₀ (Fin.tail x)
  · exact congrFun h₁ (Fin.tail x)

private theorem action_add_spinor (n : ℕ) (v : Vectors F n) (s t : Spinors F n) :
    action n v (s + t) = action n v s + action n v t := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) v (s + t)) =
        component false (action (n + 1) v s) + component false (action (n + 1) v t)
      simp only [action_false]
      change action n (Fin.tail v) (component false s + component false t) +
        (v 0).1 • (component true s + component true t) = _
      rw [ih, smul_add]
      abel
    · change component true (action (n + 1) v (s + t)) =
        component true (action (n + 1) v s) + component true (action (n + 1) v t)
      simp only [action_true]
      change (v 0).2 • (component false s + component false t) -
        action n (Fin.tail v) (component true s + component true t) = _
      rw [ih, smul_add]
      abel

private theorem action_smul_spinor (n : ℕ) (v : Vectors F n) (a : F) (s : Spinors F n) :
    action n v (a • s) = a • action n v s := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) v (a • s)) = a • component false (action (n + 1) v s)
      rw [action_false, action_false]
      change action n (Fin.tail v) (a • component false s) + (v 0).1 • (a • component true s) = _
      rw [ih, smul_add, smul_comm ((v 0).1) a]
    · change component true (action (n + 1) v (a • s)) = a • component true (action (n + 1) v s)
      rw [action_true, action_true]
      change (v 0).2 • (a • component false s) - action n (Fin.tail v) (a • component true s) = _
      rw [ih, smul_sub, smul_comm ((v 0).2) a]

private theorem action_sub_spinor (n : ℕ) (v : Vectors F n) (s t : Spinors F n) :
    action n v (s - t) = action n v s - action n v t := by
  rw [sub_eq_add_neg, action_add_spinor, ← neg_one_smul F t,
    action_smul_spinor, neg_one_smul, sub_eq_add_neg]

private theorem action_add_vector (n : ℕ) (v w : Vectors F n) (s : Spinors F n) :
    action n (v + w) s = action n v s + action n w s := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) (v + w) s) =
        component false (action (n + 1) v s) + component false (action (n + 1) w s)
      simp only [action_false]
      change action n (Fin.tail v + Fin.tail w) (component false s) +
        ((v 0).1 + (w 0).1) • component true s = _
      rw [ih, add_smul]
      abel
    · change component true (action (n + 1) (v + w) s) =
        component true (action (n + 1) v s) + component true (action (n + 1) w s)
      simp only [action_true]
      change ((v 0).2 + (w 0).2) • component false s -
        action n (Fin.tail v + Fin.tail w) (component true s) = _
      rw [ih, add_smul]
      abel

private theorem action_smul_vector (n : ℕ) (a : F) (v : Vectors F n) (s : Spinors F n) :
    action n (a • v) s = a • action n v s := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) (a • v) s) = a • component false (action (n + 1) v s)
      rw [action_false, action_false]
      change action n (a • Fin.tail v) (component false s) +
        (a * (v 0).1) • component true s = _
      rw [ih, smul_add, mul_smul]
    · change component true (action (n + 1) (a • v) s) = a • component true (action (n + 1) v s)
      rw [action_true, action_true]
      change (a * (v 0).2) • component false s -
        action n (a • Fin.tail v) (component true s) = _
      rw [ih, smul_sub, mul_smul]

def vectorAction (n : ℕ) : Vectors F n →ₗ[F] Module.End F (Spinors F n) where
  toFun v :=
    { toFun := action n v
      map_add' := action_add_spinor n v
      map_smul' := action_smul_spinor n v }
  map_add' v w := LinearMap.ext (action_add_vector n v w)
  map_smul' a v := LinearMap.ext (action_smul_vector n a v)

/-- Toggle one exterior coordinate of a basis label. -/
def flipBit : (n : ℕ) → Fin n → (Fin n → Bool) → (Fin n → Bool)
  | 0, i, _ => i.elim0
  | n + 1, i, t => Fin.cases (Fin.cons (!t 0) (Fin.tail t))
      (fun j => Fin.cons (t 0) (flipBit n j (Fin.tail t))) i

/-- The sign from crossing the exterior coordinates before the toggled coordinate. -/
def exteriorSign : (n : ℕ) → Fin n → (Fin n → Bool) → F
  | 0, i, _ => i.elim0
  | n + 1, i, t => Fin.cases (1 : F)
      (fun j => if t 0 then -exteriorSign n j (Fin.tail t) else exteriorSign n j (Fin.tail t)) i

/-- Each coordinate of the action is a sum over the basis labels obtained
by one bit flip. -/
theorem action_apply (n : ℕ) (v : Vectors F n) (s : Spinors F n) (t : Fin n → Bool) :
    action n v s t =
      ∑ i : Fin n, exteriorSign n i t * (if t i then (v i).2 else (v i).1) * s (flipBit n i t) := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases ht : t 0
    · simp only [action, ht, Bool.false_eq_true, ↓reduceIte, ih, exteriorSign, flipBit,
        Fin.cases_zero, Fin.cases_succ, Bool.not_false, one_mul, component, Fin.tail_def]
      exact add_comm _ _
    · simp only [action, ht, ↓reduceIte, ih, exteriorSign, flipBit, Fin.cases_zero,
        Fin.cases_succ, Bool.not_true, one_mul, component, Fin.tail_def, neg_mul]
      rw [Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem hyperbolicSum_succ (n : ℕ) (v : Vectors F (n + 1)) :
    hyperbolicSum F (n + 1) v = (v 0).1 * (v 0).2 + hyperbolicSum F n (Fin.tail v) := by
  simp only [hyperbolicSum, QuadraticMap.pi_apply, hyperbolicPlane_apply]
  exact Fin.sum_univ_succ (fun i => (v i).1 * (v i).2)

theorem action_square (n : ℕ) (v : Vectors F n) (s : Spinors F n) :
    action n v (action n v s) = hyperbolicSum F n v • s := by
  induction n with
  | zero => simp [action, hyperbolicSum, QuadraticMap.pi_apply]
  | succ n ih =>
    apply component_ext
    · change component false (action (n + 1) v (action (n + 1) v s)) =
        hyperbolicSum F (n + 1) v • component false s
      rw [action_false, action_false, action_true, action_add_spinor, action_smul_spinor,
        ih, smul_sub, ← mul_smul, hyperbolicSum_succ, add_smul]
      abel
    · change component true (action (n + 1) v (action (n + 1) v s)) =
        hyperbolicSum F (n + 1) v • component true s
      rw [action_true, action_false, action_true, action_sub_spinor, action_smul_spinor,
        ih, smul_add, ← mul_smul, hyperbolicSum_succ, mul_comm (v 0).1 (v 0).2, add_smul]
      abel

/-- Parity of an exterior basis element indexed by a subset. -/
def parity : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, t => Bool.xor (t 0) (parity n (Fin.tail t))

/-- The grading operator acts by `(-1)^degree` on the exterior basis. -/
def grading (n : ℕ) : Module.End F (Spinors F n) where
  toFun s t := if parity n t then -s t else s t
  map_add' s t := by
    funext x
    cases h : parity n x <;> simp [h, add_comm]
  map_smul' c s := by
    funext x
    cases h : parity n x <;> simp [h, smul_eq_mul]

@[simp] theorem grading_involutive (n : ℕ) (s : Spinors F n) :
    grading n (grading n s) = s := by
  funext x
  change (if parity n x then -(if parity n x then -s x else s x) else
    (if parity n x then -s x else s x)) = s x
  cases parity n x <;> simp

def gradingEquiv (n : ℕ) : Spinors F n ≃ₗ[F] Spinors F n where
  toLinearMap := grading n
  invFun := grading n
  left_inv := grading_involutive n
  right_inv := grading_involutive n

private theorem grading_false {n : ℕ} (s : Spinors F (n + 1)) :
    component false (grading (n + 1) s) = grading n (component false s) := by
  funext t
  cases h : parity n t <;> simp [grading, component, parity, h]

private theorem grading_true {n : ℕ} (s : Spinors F (n + 1)) :
    component true (grading (n + 1) s) = -grading n (component true s) := by
  funext t
  cases h : parity n t <;> simp [grading, component, parity, h]

/-- Every vector swaps the two chiralities. -/
theorem grading_action (n : ℕ) (v : Vectors F n) (s : Spinors F n) :
    grading n (action n v s) = -action n v (grading n s) := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    apply component_ext
    · change component false (grading (n + 1) (action (n + 1) v s)) =
        -component false (action (n + 1) v (grading (n + 1) s))
      rw [grading_false, action_false, action_false, grading_false, grading_true,
        map_add, map_smul, ih, smul_neg]
      abel
    · change component true (grading (n + 1) (action (n + 1) v s)) =
        -component true (action (n + 1) v (grading (n + 1) s))
      rw [grading_true, action_true, action_true, grading_false, grading_true,
        map_sub, map_smul, ih]
      have hn := (vectorAction n (Fin.tail v)).map_neg (grading n (component true s))
      change action n (Fin.tail v) (-grading n (component true s)) =
        -action n (Fin.tail v) (grading n (component true s)) at hn
      rw [hn]

/-- A vector annihilating a nonzero spinor is isotropic. -/
theorem hyperbolicSum_eq_zero_of_action_eq_zero {n : ℕ} {v : Vectors F n} {s : Spinors F n}
    (hs : s ≠ 0) (h : action n v s = 0) : hyperbolicSum F n v = 0 := by
  have hh := action_square n v s
  rw [h] at hh
  change vectorAction n v 0 = hyperbolicSum F n v • s at hh
  rw [map_zero] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_right hs

/-- The Clifford action on functions indexed by the subsets of the hyperbolic pairs. -/
def cliffordAction (n : ℕ) :
    CliffordAlgebra (hyperbolicSum F n) →ₐ[F] Module.End F (Spinors F n) :=
  CliffordAlgebra.lift _ ⟨vectorAction n, fun v => LinearMap.ext (action_square n v)⟩

@[simp] theorem cliffordAction_ι (n : ℕ) (v : Vectors F n) (s : Spinors F n) :
    cliffordAction n (ι (hyperbolicSum F n) v) s = action n v s := by
  rw [cliffordAction, CliffordAlgebra.lift_ι_apply]
  rfl

/-- On split spinors the grade involution of the Clifford algebra is
conjugation by the exterior parity operator. -/
theorem grading_conj_cliffordAction (n : ℕ) :
    ((gradingEquiv (F := F) n).conjAlgEquiv F).toAlgHom.comp (cliffordAction n) =
      (cliffordAction n).comp CliffordAlgebra.involute := by
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro s
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
    CliffordAlgebra.involute_ι, map_neg, LinearMap.neg_apply]
  change grading n (cliffordAction n (ι (hyperbolicSum F n) v) (grading n s)) =
    -cliffordAction n (ι (hyperbolicSum F n) v) s
  rw [cliffordAction_ι, grading_action, grading_involutive, cliffordAction_ι]

/-- An annihilator found after acting by a unit-norm vector pulls back
to an annihilator of the original spinor by Clifford conjugation. -/
theorem exists_annihilator_of_unit_action {n : ℕ} {s : Spinors F n} {w v : Vectors F n}
    (hw : hyperbolicSum F n w = 1) (hv : v ≠ 0) (h : action n v (action n w s) = 0) :
    ∃ u : Vectors F n, u ≠ 0 ∧ action n u s = 0 := by
  let q := hyperbolicSum F n
  let d := polar q w v
  refine ⟨d • w - v, ?_, ?_⟩
  · intro hu
    have he : d • w = v := sub_eq_zero.mp hu
    have hd : d = d * 2 := calc
      d = polar q w (d • w) := by rw [he]
      _ = d * 2 := by rw [polar_smul_right, polar_self, hw]; simp [smul_eq_mul]
    have hd₀ : d = 0 := by linear_combination -hd
    exact hv (by simpa [hd₀] using he.symm)
  · have hc := congrArg (fun x : CliffordAlgebra q => cliffordAction n x s)
      (CliffordAlgebra.ι_mul_ι_mul_ι (Q := q) w v)
    change cliffordAction n (ι q w * ι q v * ι q w) s =
      cliffordAction n (ι q (d • w - q w • v)) s at hc
    have hz : action n w 0 = 0 := (vectorAction n w).map_zero
    change q w = 1 at hw
    simp only [map_mul, Module.End.mul_apply, q, cliffordAction_ι] at hc
    rw [h, hz] at hc
    simpa only [q, hw, one_smul] using hc.symm

/-- The exterior action identifies the split Clifford algebra with the full
endomorphism algebra of the spinor space. -/
noncomputable def cliffordActionEquiv [Invertible (2 : F)] (n : ℕ) :
    CliffordAlgebra (hyperbolicSum F n) ≃ₐ[F] Module.End F (Spinors F n) := by
  classical
  let e := PfTenKNHyperbolicClifford.hyperbolicSumEquiv (F := F) n
  let : FiniteDimensional F (CliffordAlgebra (hyperbolicSum F n)) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  let : IsSimpleRing (CliffordAlgebra (hyperbolicSum F n)) :=
    IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance
  let f := cliffordAction (F := F) n
  have hinj : Function.Injective f := f.toRingHom.injective
  have hrank :
      Module.finrank F (CliffordAlgebra (hyperbolicSum F n)) =
        Module.finrank F (Module.End F (Spinors F n)) := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Module.finrank_self,
      Fintype.card_fin, mul_one]
    change _ = Module.finrank F ((Spinors F n) →ₗ[F] (Spinors F n))
    rw [Module.finrank_linearMap, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  exact AlgEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      hrank).mp hinj⟩

@[simp] theorem cliffordActionEquiv_ι [Invertible (2 : F)] (n : ℕ)
    (v : Vectors F n) (s : Spinors F n) :
    cliffordActionEquiv n (ι (hyperbolicSum F n) v) s = action n v s :=
  cliffordAction_ι n v s

/-- Any full endomorphism model of the split Clifford algebra has the same
vector action after a linear change of spinor coordinates. -/
theorem exists_intertwiner [Invertible (2 : F)] (n : ℕ) {S : Type*}
    [AddCommGroup S] [Module F S]
    (e : CliffordAlgebra (hyperbolicSum F n) ≃ₐ[F] Module.End F S) :
    ∃ T : S ≃ₗ[F] Spinors F n, ∀ v s,
      T (e (ι (hyperbolicSum F n) v) s) = action n v (T s) := by
  let f := e.symm.trans (cliffordActionEquiv n)
  obtain ⟨T, hT⟩ := f.eq_linearEquivConjAlgEquiv
  refine ⟨T, fun v s => ?_⟩
  have h := congrArg (fun g : Module.End F S ≃ₐ[F] Module.End F (Spinors F n) =>
    g (e (ι (hyperbolicSum F n) v)) (T s)) hT
  simpa [f, LinearEquiv.conjAlgEquiv_apply] using h.symm

/-- A nonzero kernel of a finite matrix after extending scalars already
exists over the original field. -/
theorem exists_kernel_vector_of_map {E I J : Type*} [Field E] [Fintype I] [Fintype J]
    (f : F →+* E) (A : Matrix J I F)
    (h : ∃ z : I → E, z ≠ 0 ∧ A.map f *ᵥ z = 0) :
    ∃ z : I → F, z ≠ 0 ∧ A *ᵥ z = 0 := by
  classical
  by_contra! hno
  have hinj : Function.Injective A.toLin' := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr (fun z hz => by
      by_contra hne
      exact hno z hne (by simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using hz))
  obtain ⟨g, hg⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hmat : g.toMatrix' * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  have hmatE : g.toMatrix'.map f * A.map f = 1 := by
    rw [← Matrix.map_mul, hmat, Matrix.map_one f (map_zero f) (map_one f)]
  obtain ⟨z, hz, hn⟩ := h
  apply hz
  calc
    z = (g.toMatrix'.map f * A.map f) *ᵥ z := by rw [hmatE, Matrix.one_mulVec]
    _ = g.toMatrix'.map f *ᵥ (A.map f *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hn, Matrix.mulVec_zero]

end PfTenKNSplitSpinor

#print axioms PfTenKNSplitSpinor.cliffordActionEquiv
