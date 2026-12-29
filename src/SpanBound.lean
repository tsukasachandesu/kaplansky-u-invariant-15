import StepPoly

/-!
# The leading contribution of one relation ideal

The exact degree bound is needed for one relation only. A second
relation, coprime to the first after the common factor is removed,
can use any fixed amount of additional degree.
-/

noncomputable section
namespace Kap15.Section
open Submodule Filter Hilbert Hilbert.Graded
open scoped Pointwise
variable {F R : Type} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
    {V : Submodule F R} {deg : R → ℕ} {d : ℕ}

omit [IsDomain R] in
theorem gap (hv : LinearGrowth V deg d) (a b : ℕ) :
    Lead d ((fun n => growth V (a+n)) - (fun n => growth V (b+n))) ((a : ℤ)-b) := by
  apply Eventually.of_forall
  intro n
  rw [map_sub,Pi.sub_apply,delta_shift,delta_shift,hv.size,hv.size]
  omega

omit [IsDomain R] in
theorem remove_degree (hv : LinearGrowth V deg d) {h r : R} (hh : h ≠ 0)
    {n : ℕ} (hr : h * r ∈ V^(deg h+n)) : r ∈ V^n := by
  by_cases hz : r = 0
  · rw [hz];exact zero_mem _
  rw [hv.mem,hv.mul hh hz] at hr
  exact hv.mem.mpr (Nat.le_of_add_le_add_left hr)

theorem common_bound (hv : LinearGrowth V deg d) {h : R} (hh : h ≠ 0)
    (U : Submodule F R) {n : ℕ} (hu : U ≤ V^(deg h+n)) (hd : ∀ x ∈ U, h ∣ x) :
    dim U ≤ growth V n := by
  rw [growth,←dim_mul hh (V^n)]
  refine dim_le ?_ ((fg_span_singleton _).mul (hv.fg.pow n))
  intro x hx
  obtain ⟨r,rfl⟩ := hd _ hx
  exact mem_span_singleton_mul.mpr ⟨r,remove_degree hv hh (hu hx),rfl⟩

theorem meet_bound [NormalizedGCDMonoid R] (hv : LinearGrowth V deg d)
    {h p q : R} (hh : h ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : IsRelPrime p q) (n m : ℕ) :
    dim (((F ∙ (h*p)) * V^n) ⊓ ((F ∙ (h*q)) * V^(deg p + m))) ≤ growth V m := by
  rw [growth,←dim_mul (mul_ne_zero (mul_ne_zero hh hq) hp) (V^m)]
  refine dim_le ?_ ((fg_span_singleton _).mul (hv.fg.pow _))
  intro x hx
  obtain ⟨r,_,he⟩ := mem_span_singleton_mul.mp hx.1
  obtain ⟨s,hs,he'⟩ := mem_span_singleton_mul.mp hx.2
  have heq : q*s = p*r := mul_left_cancel₀ hh (by rw [←mul_assoc,←mul_assoc,he,he'])
  have hd : p ∣ s := hr.dvd_of_dvd_mul_left ⟨r,heq⟩
  obtain ⟨t,rfl⟩ := hd
  exact mem_span_singleton_mul.mpr ⟨t,remove_degree hv hp hs,by rw [mul_assoc _ p,he']⟩

theorem both_bound [NormalizedGCDMonoid R] (hv : LinearGrowth V deg d)
    {h p q : R} (hh : h ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : IsRelPrime p q)
    {U : Submodule F R} (hu : U.FG) (n m : ℕ)
    (h1 : (F ∙ (h*p)) * V^n ≤ U) (h2 : (F ∙ (h*q)) * V^(deg p+m) ≤ U) :
    growth V n + growth V (deg p+m) - growth V m ≤ dim U := by
  have he := dim_sup ((F ∙ (h*p)) * V^n) ((F ∙ (h*q)) * V^(deg p+m))
    ((fg_span_singleton _).mul (hv.fg.pow _)) ((fg_span_singleton _).mul (hv.fg.pow _))
  rw [dim_mul (mul_ne_zero hh hp),dim_mul (mul_ne_zero hh hq)] at he
  have hi := meet_bound hv hh hp hq hr n m
  have hl := dim_le (sup_le h1 h2) hu
  unfold growth at *
  omega

theorem increment [NormalizedGCDMonoid R] (hv : LinearGrowth V deg d)
    {h p q : R} (hh : h ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : IsRelPrime p q)
    {U : ℕ → Submodule F R} {w : ℕ}
    (hu : ∀ n, U n ≤ V^(n+w)) (hd : ∀ n x, x ∈ U n → h ∣ x)
    (h1 : ∀ n k, deg h + deg p + k = n+w → (F ∙ (h*p)) * V^k ≤ U n)
    (h2 : ∃ t, ∀ k, (F ∙ (h*q)) * V^k ≤ U (t+k))
    (hg : PolyTail (fun n => growth V (n+w) - dim (U n))) :
    Lead d (fun n => growth V (n+w) - dim (U n)) (deg h) := by
  obtain ⟨t,ht⟩ := h2
  let N := t + (deg p + deg h)
  let f : Seq := fun n => growth V (n+w) - dim (U n)
  have hf : PolyTail (fun n => f (N+n)) := by
    obtain ⟨k,hk⟩ := hg
    exact ((tail_iff.mp hk).shift N).poly
  have hl := gap hv (N+w) (deg p+t+w)
  have hh' := (gap hv (N+w) (t+w)).sub (gap hv (deg p+deg h) (deg h))
  rw [show ((N+w:ℕ) : ℤ) - ((deg p+t+w:ℕ):ℤ) = (deg h : ℤ) by unfold N;omega] at hl
  rw [show ((N+w:ℕ) : ℤ) - ((t+w:ℕ):ℤ) - (((deg p+deg h:ℕ):ℤ) - deg h) = (deg h:ℤ)
    by unfold N;omega] at hh'
  refine Lead.of_shift N (Hilbert.squeeze hl hf hh' (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => ?_))
  · have hu' := hu (N+n)
    rw [show N+n+w = deg h + (deg p+t+w+n) by unfold N;omega] at hu'
    have hle := common_bound hv hh _ hu' (hd _)
    simp only [Pi.sub_apply]
    rw [show N+w+n = N+n+w by omega]
    omega
  · have hu' : (U (N+n)).FG := by
      have := Module.Finite.iff_fg.mpr (hv.fg.pow (N+n+w))
      exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le (hu _))
    have hq' := ht (deg p + (deg h+n))
    rw [show t + (deg p+(deg h+n)) = N+n by unfold N;omega] at hq'
    have hle := both_bound hv hh hp hq hr hu' (t+w+n) (deg h+n)
      (h1 _ _ (by unfold N;omega)) hq'
    simp only [Pi.sub_apply]
    rw [show N+w+n = N+n+w by omega,Nat.add_assoc (deg p) (deg h) n]
    omega

end Kap15.Section
#print axioms Kap15.Section.increment
