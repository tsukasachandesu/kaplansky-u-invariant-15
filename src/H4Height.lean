import H4Drop
import Corner

/-! Exact heights for the Clifford algebras along chart paths. Matrix factors
do not change the exponent of the division factor. Uniqueness follows by
passing the existing right-ideal rank bound to each matrix corner. -/
noncomputable section
namespace Kap15.H4Index
open Module Index H4.IndexReduction
open scoped TensorProduct

inductive Exact (K : Type) [Field K] (i : ℕ) :
    ∀ (A : Type) [Ring A] [Algebra K A], Prop
  | division {D : Type} [Ring D] [Algebra K D] [Module.Finite K D] [Nontrivial D]
      [NoZeroDivisors D] (dim : finrank K D = 4^i) : Exact K i D
  | matrix {D : Type} [Ring D] [Algebra K D] (prev : Exact K i D) : Exact K i (TwoMat D)
  | equiv {A B : Type} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
      (e : A ≃ₐ[K] B) (prev : Exact K i B) : Exact K i A

variable {K E : Type} [Field K] [Field E] {A : Type} [Ring A] [Algebra K A] {i j m n : ℕ}

theorem Exact.bound (h : Exact K i A) : IndexBound K i A := by
  induction h with
  | division hd => exact .division le_rfl hd
  | matrix _ ih => exact .matrix ih
  | equiv e _ ih => exact .equiv e ih

theorem Exact.upper (h : Exact K i A) (r : RankBound K j A) : j ≤ i := by
  induction h with
  | @division D _ _ _ _ _ hd =>
    have l := r 1 one_ne_zero
    have u : idealRank K (1 : D) ≤ finrank K D := (LinearMap.mulLeft K (1 : D)).finrank_range_le
    have t := l.trans (Nat.pow_le_pow_left u 2)
    rw [hd,sq] at t
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
      (Nat.le_of_mul_le_mul_right t (by positivity))
  | matrix h ih =>
    have := h.bound.finite
    exact ih r.corner
  | equiv e h ih =>
    have := h.bound.finite
    exact ih (r.transport e)

theorem Exact.unique (h : Exact K i A) (g : Exact K j A) : i = j :=
  le_antisymm (g.upper h.bound.ranks) (h.upper g.bound.ranks)

theorem exact_of_bound (h : IndexBound K j A) : ∃ i, j ≤ i ∧ Exact K i A := by
  induction h with
  | division hr hd => exact ⟨_,hr,.division hd⟩
  | matrix _ ih =>
    obtain ⟨i,hi,he⟩ := ih
    exact ⟨i,hi,.matrix he⟩
  | equiv e _ ih =>
    obtain ⟨i,hi,he⟩ := ih
    exact ⟨i,hi,.equiv e he⟩

/-- Either the exponent stays fixed or it drops by exactly one, with a
Clifford homomorphism and the column action in the latter case. -/
def Change (d i j : ℕ) : Prop :=
  j = i ∨ (i = j+1 ∧ Nonempty (Drop d i j))

theorem Change.reduction {d : ℕ} (h : Change d i j) : Reduction d i j :=
  fun ne => (h.resolve_left ne).2

abbrev After (K L : Type) [Field K] [Field L] [Algebra K L]
    (A : Type) [Ring A] [Algebra K A] (j : ℕ) := Exact L j (L ⊗[K] A)

private theorem after_division {L : Type} [Field L] [Algebra K L] [Module.Finite K A]
    (hd : finrank K A = 4^i) (h : StaysDivision K L A) : After K L A i := by
  have he : finrank L (L ⊗[K] A) = 4^i := by rw [Module.finrank_baseChange,hd]
  have : Nontrivial (L ⊗[K] A) := Module.nontrivial_of_finrank_pos (R := L) (by rw [he]; positivity)
  exact .division he

set_option maxHeartbeats 800000 in
theorem Exact.extend [CharZero K] (h : Exact K i A)
    (b : Fin (m+3) → K) (hb : ∀ k, b k ≠ 0)
    [Fact (∀ t : ChartFrac K m, t^2 ≠ radicand b + 0*t)]
    (hc : ScalarCenter (ChartFrac K m) (ChartFrac K m ⊗[K] A)) :
    ∃ j, After K (Chart b) A j ∧ Change (m+3) i j := by
  induction h with
  | division hd =>
    rcases divisionStep b hb hc hd with h | ⟨hi,hw,B,_,_,_,_,_,hB,⟨e⟩⟩
    · exact ⟨i,after_division hd h,.inl rfl⟩
    · exact ⟨i-1,.equiv e (.matrix (.division hB)),.inr ⟨by omega,hw⟩⟩
  | @matrix D _ _ _ ih =>
    obtain ⟨j,he,hj⟩ := ih (hc.transfer (matrixTensorEquiv K (ChartFrac K m) D)).of_matrix
    exact ⟨j,.equiv (matrixTensorEquiv K (Chart b) D) (.matrix he),hj⟩
  | equiv e _ ih =>
    obtain ⟨j,he,hj⟩ := ih (hc.transfer (extendEquiv (ChartFrac K m) e))
    exact ⟨j,.equiv (extendEquiv (Chart b) e) he,hj⟩

theorem oddStep [CharZero K] (a : Fin (2*n+1) → K) (ha : ∀ k, a k ≠ 0)
    (h : Exact K i (OddEven a)) (b : Fin (m+3) → K) (hb : ∀ k, b k ≠ 0)
    [Fact (∀ t : ChartFrac K m, t^2 ≠ radicand b + 0*t)] :
    ∃ j, Exact (Chart b) j (OddEven (fun k => algebraMap K (Chart b) (a k))) ∧
      Change (m+3) i j := by
  obtain ⟨j,hj,step⟩ := h.extend b hb (odd_center a ha _)
  exact ⟨j,.equiv (cliffordEvenBaseChange a) hj,step⟩

/-- The representative in the Brauer group has precisely this division height. -/
theorem evenCSA_height [NeZero (2 : K)] (a : Fin (2*n+1) → K) (ha : ∀ k, a k ≠ 0) :
    Exact K i (H4Brauer.evenCSA a ha) ↔ Exact K i (OddEven a) := Iff.rfl

/-- A height at each actual intermediate field. The head coefficient vector is
transported by the chart map at every step. -/
inductive Run : ∀ {K E : Type} [Field K] [Field E], (K →+* E) → List ℕ →
    (Fin 15 → K) → (ℕ → ℕ) → Prop
  | nil {K : Type} [Field K] {a : Fin 15 → K} {h : ℕ → ℕ}
      (start : Exact K (h 0) (EvenAlg a)) : Run (RingHom.id K) [] a h
  | cons {K E : Type} [Field K] [Field E] {m : ℕ} (b : Fin (m+3) → K)
      (hb : ∀ k, b k ≠ 0) [Fact (∀ t : ChartFrac K m, t^2 ≠ radicand b + 0*t)]
      {p : Chart b →+* E} {ds : List ℕ} {a : Fin 15 → K} {h : ℕ → ℕ}
      (start : Exact K (h 0) (EvenAlg a)) (step : Change (m+3) (h 0) (h 1))
      (tail : Run p ds (fun k => algebraMap K (Chart b) (a k)) (fun r => h (r+1))) :
      Run (p.comp (algebraMap K (Chart b))) ((m+3)::ds) a h

variable {p : K →+* E} {ds : List ℕ} {a : Fin 15 → K} {h : ℕ → ℕ}

theorem run [ch : CharZero K] (path : ChartPath K E p ds) (ha : ∀ k, a k ≠ 0)
    (hi : Exact K i (EvenAlg a)) : ∃ h, h 0 = i ∧ Run p ds a h := by
  revert ch
  induction path generalizing i with
  | nil => intro; exact ⟨fun _ => i,rfl,.nil hi⟩
  | @cons K E _ _ m b hb hn p ds tail ih =>
    intro ch
    have : CharZero (Chart b) :=
      (RingHom.charZero_iff (algebraMap K (Chart b)).injective).mp inferInstance
    obtain ⟨j,hj,hstep⟩ := oddStep (n := 7) a ha hi b hb
    obtain ⟨g,hg,rest⟩ := ih (a := fun k => algebraMap K (Chart b) (a k))
      (fun k => (map_ne_zero _).mpr (ha k)) hj
    exact ⟨fun k => Nat.casesOn k i g,rfl,.cons b hb hi (by change Change _ i (g 0); rw [hg]; exact hstep) rest⟩

theorem Run.path (t : Run p ds a h) : ChartPath K E p ds := by
  induction t with
  | nil => exact .nil _
  | cons b hb _ _ _ ih => exact .cons b hb ih

theorem Run.start (t : Run p ds a h) : Exact K (h 0) (EvenAlg a) := by
  cases t with
  | nil start | cons _ _ start _ _ => exact start

theorem Run.finish (t : Run p ds a h) :
    Exact E (h ds.length) (EvenAlg (fun k => p (a k))) := by
  induction t with
  | nil start => exact start
  | cons _ _ _ _ _ ih => exact ih

theorem Run.change (t : Run p ds a h) (r : ℕ) (hr : r < ds.length) :
    Change ds[r] (h r) (h (r+1)) := by
  induction t generalizing r with
  | nil => simp at hr
  | cons _ _ _ step _ ih =>
    cases r with
    | zero => exact step
    | succ r => exact ih r (by simpa using hr)

#print axioms Exact.unique
#print axioms oddStep
#print axioms run
end Kap15.H4Index
end
