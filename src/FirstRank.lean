import RankParity

/-! Characterization of the failure in the first missing dimension by
the odd rank of a family over a single coordinate field. -/
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {k : ℕ} {f g : Seq} {r : ℤ}

theorem EvenSection.subtract (h : EvenSection k f) (h' : EvenSection k g) :
    EvenSection k (f - g) := by
  filter_upwards [h,h'] with i hi hj
  change _ ∣ tau k ((fun n => f (i+n) : Seq) - (fun n => g (i+n)))
  rw [map_sub]
  exact dvd_sub hi hj

theorem EvenSection.scale (h : EvenSection k f) (t : ℤ) : EvenSection k (t • f) := by
  filter_upwards [h] with i hi
  change _ ∣ tau k (t • (fun n => f (i+n) : Seq))
  rw [map_smul,smul_eq_mul]
  exact dvd_mul_of_dvd_right hi _

theorem WeakSection.doubled (h : WeakSection k f) : EvenSection k ((2:ℤ) • f) := by
  filter_upwards [h] with i hi
  change _ ∣ tau k ((2:ℤ) • (fun n => f (i+n) : Seq))
  rw [map_smul,smul_eq_mul,pow_succ']
  exact mul_dvd_mul_left _ hi

theorem WeakSection.rank_iff (h : WeakSection k f) :
    EvenSection k (r • f) ↔ Even r ∨ EvenSection k f := by
  rcases Int.even_or_odd r with hr|hr
  · obtain ⟨t,rfl⟩ := hr
    rw [←two_mul,mul_smul]
    exact iff_of_true (h.doubled.scale t |>.congr (Eventually.of_forall fun i =>
      by simp only [Pi.smul_apply,smul_eq_mul];ring)) (Or.inl (even_two.mul_right _))
  · have hn : ¬Even r := Int.not_even_iff_odd.mpr hr
    rw [or_iff_right hn]
    refine ⟨fun he => ?_,fun he => he.scale _⟩
    obtain ⟨t,rfl⟩ := hr
    have he' := he.subtract (h.doubled.scale t)
    apply he'.congr
    exact Eventually.of_forall fun i => by
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring

variable {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {n : ℕ} {U : Submodule F L} {V : Submodule F E}
    {a : Fin n → F} {x : Fin n → L}

theorem first_rank_iff (h : GrowthParity k a) (h' : WeakParity (k+1) a)
    (hv : V.FG) (h1 : 1 ≤ V) (hg : Generates V) (hu : U.FG)
    (he : V.map (IsScalarTower.toAlgHom F E L).toLinearMap = space F x)
    (hq : (∑ i,algebraMap F L (a i) * x i ^ 2) = 0)
    (hd : TailDeg (k+2) (growth V)) :
    EvenSection (k+1) (sectionDim (space F x) U) ↔
      Even (dim (extend E U)) ∨ EvenSection (k+1) (growth V) := by
  have hp := rank_parity h hv h1 hg hu he hq hd
  have e : sectionDim (space F x) 1 = growth V := by
    ext n
    rw [sectionDim,mul_one,←he,growth,←Submodule.map_pow,dim_map _ (IsScalarTower.toAlgHom F E L).injective]
  have hx : x ≠ 0 := by
    intro e'
    have hs : (1:L) ∈ space F x :=
      he ▸ (show (1:L) ∈ V.map (IsScalarTower.toAlgHom F E L).toLinearMap from
        ⟨1,Submodule.one_le.mp h1,map_one (IsScalarTower.toAlgHom F E L)⟩)
    have ht : space F x ≤ ⊥ := span_le.mpr (by rintro _ ⟨i,rfl⟩; simp [e'])
    exact one_ne_zero (show (1:L) = 0 from ht hs)
  have hs : WeakSection (k+1) (growth V) := by
    rw [←e] at hd ⊢
    exact h' L x hx hq 1 finite_one hd
  rw [←hs.rank_iff]
  exact ⟨fun he => by simpa only [sub_sub_cancel] using he.subtract hp,
    fun he => by simpa only [sub_add_cancel] using hp.add he⟩

#print axioms first_rank_iff
end Kap15.Hilbert
