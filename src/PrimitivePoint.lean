import CoordinateBase
import FirstRank

/-! Purify a minimal counterexample to the extra factor of two. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {k : ℕ} {f : Seq}

theorem parity_fixed (hd : TailDeg (k+1) f) (hn : ¬EvenSection k f) :
    ∀ᶠ i in atTop, ¬ (2:ℤ)^(k+1) ∣ value k f i := by
  obtain ⟨N,hN⟩ := hd
  filter_upwards [eventually_ge_atTop N] with i hi
  intro he
  apply hn
  refine eventually_atTop.mpr ⟨i,?_⟩
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact he
  | succ j hj h =>
    apply (dvd_add_right h).mp
    rw [value_sum (hN j (hi.trans hj))]
    exact dvd_mul_right _ _

theorem odd_residue (hd : TailDeg (k+1) f) (hw : WeakSection k f) (hn : ¬EvenSection k f) :
    ∀ᶠ i in atTop, ∃ t : ℤ, value k f i = 2^k * (2*t+1) := by
  filter_upwards [parity_fixed hd hn,hw] with i hi he
  obtain ⟨r,hr⟩ := he
  rcases Int.even_or_odd r with h|⟨t,ht⟩
  · obtain ⟨t,rfl⟩ := h
    apply (hi _).elim
    refine ⟨t,?_⟩
    rw [hr,pow_succ,mul_assoc,two_mul]
  exact ⟨t,by rw [hr,ht]⟩

variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F L]
    {n : ℕ} {a : Fin n → F} {x : Fin n → L}

/-- A point whose coordinates themselves generate the extension. -/
def PrimitivePoint (k : ℕ) (a : Fin n → F) (x : Fin n → L) : Prop :=
  (1 ≤ space F x) ∧ (∑ i,algebraMap F L (a i) * x i ^ 2) = 0 ∧
    Generates (space F x) ∧ (∃ c : ℤ, 0 < c ∧ Lead k (growth (space F x)) c) ∧
      ∀ᶠ i in atTop, ∃ t : ℤ, value k (growth (space F x)) i = 2^k * (2*t+1)

theorem primitive_of_failed (h : GrowthParity k a) (h' : WeakParity (k+1) a)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x))
    (hq : (∑ i,algebraMap F L (a i) * x i ^ 2) = 0)
    (hd : TailDeg (k+2) (growth (space F x)))
    (hn : ¬ EvenSection (k+1) (growth (space F x))) : PrimitivePoint (k+1) a x := by
  have hx : x ≠ 0 := by
    intro e
    have h0 : space F x ≤ ⊥ := span_le.mpr (by rintro _ ⟨i,rfl⟩; simp [e])
    exact one_ne_zero (show (1:L) = 0 from h0 (Submodule.one_le.mp h1))
  have hs : sectionDim (space F x) 1 = growth (space F x) := by ext;rw [sectionDim,mul_one];rfl
  have hw : WeakSection (k+1) (growth (space F x)) := by
    rw [←hs] at hd ⊢
    exact h' L x hx hq 1 finite_one hd
  refine ⟨h1,hq,hg,?_,odd_residue hd hw hn⟩
  obtain ⟨c,hc⟩ := hd.exists_lead
  refine ⟨c,?_,hc⟩
  have he := hd.poly.nonneg (Eventually.of_forall fun i => Int.natCast_nonneg _) (k+1)
  obtain ⟨i,hi,hc'⟩ := (he.and hc).exists
  have h0 : 0 ≤ c := hi.trans_eq hc'
  refine lt_of_le_of_ne h0 ?_
  intro hzero
  rw [←hzero] at hc
  have hb := tail_iff.mpr hc
  apply hn
  apply (EvenSection.next_iff hb).mpr
  rw [←hs] at hb ⊢
  exact h L x hx hq 1 finite_one hb

theorem descend_coordinates [Algebra F E] [Algebra E L] [IsScalarTower F E L]
    {V : Submodule F E} (he : V.map (IsScalarTower.toAlgHom F E L).toLinearMap = space F x)
    (hq : (∑ i,algebraMap F L (a i) * x i ^ 2) = 0) :
    ∃ z : Fin n → E, space F z = V ∧ (∑ i,algebraMap F E (a i) * z i ^ 2) = 0 := by
  let j := IsScalarTower.toAlgHom F E L
  have hit (i) : ∃ t : E, j t = x i := by
    have hm : x i ∈ V.map j.toLinearMap := he.symm ▸ (space_mem x i : x i ∈ space F x)
    obtain ⟨t,_,ht⟩ := hm
    exact ⟨t,ht⟩
  choose z hz using hit
  refine ⟨z,Submodule.map_injective_of_injective (f := j.toLinearMap) j.injective ?_,j.injective ?_⟩
  · rw [he,space,Submodule.map_span,←Set.range_comp]
    exact congrArg (fun y => span F (Set.range y)) (show j.toLinearMap ∘ z = x from funext hz)
  · change j (∑ i,algebraMap F E (a i) * z i ^ 2) = j 0
    simpa only [map_sum,map_mul,map_pow,AlgHom.commutes,hz,map_zero] using hq

end Kap15.Hilbert
end
