import H4SurfaceTerms

/-! # 局所環の極小素イデアルの和をスキームの点の和に移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.LogModel
namespace H4.Work.T04.Surface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open scoped Classical
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {y : X}

def along (b : LocalRing y) (n : ∀ x : X, x ⤳ y → ℤ) (x : X) : ℤ :=
  if e : y ⋖ x ∧ x ⋖ genericPoint X then
    ((colength (genericPoint_specializes x) (germ e.1.1.le b)).toNat : ℤ) * n x e.1.1.le
  else 0

private def index (y : X) (P : Ideal (LocalRing y)) : X :=
  if hp : P.IsPrime then X.fromSpecStalk y (⟨P,hp⟩ : PrimeSpectrum (LocalRing y)) else y

omit [IsIntegral X] [IsLocallyNoetherian X] in
private theorem index_at {x : X} (h : x ⤳ y) : index y (vanishing h) = x := by
  rw [index,dif_pos (vanishing_prime h)]
  exact at_point h

def points (b : LocalRing y) : Finset X :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing (LocalRing y) (Ideal.span {b})).toFinset.image
    (index y)

theorem outside_points (hy : Order.coheight y = 2) {b : LocalRing y} (hb : b ≠ 0)
    (n : ∀ x : X, x ⤳ y → ℤ) {x : X} (out : x ∉ points b) : along b n x = 0 := by
  rw [along]
  split
  · rename_i e
    have h : b ∉ vanishing e.1.1.le := by
      intro h
      have hp := (minimal_iff hb hy e.1.1.le).mpr ⟨h,e⟩
      apply out
      exact Finset.mem_image.mpr ⟨_,by simpa only [Set.Finite.mem_toFinset] using hp,index_at _⟩
    have u : IsUnit (germ e.1.1.le b) := not_not.mp h
    simp [colength,Ideal.span_singleton_eq_top.mpr u]
  · rfl

theorem weighted_points (hy : Order.coheight y = 2) {b : LocalRing y} (hb : b ≠ 0)
    (n : ∀ x : X, x ⤳ y → ℤ) {F : Finset X} (le : points b ⊆ F) :
    weighted b n = ∑ x ∈ F, along b n x := by
  have w := weighted_as_sum b n (fun P => along b n (index y P)) (by
    intro x h hp
    rw [index_at,along,dif_pos ((minimal_iff hb hy h).mp hp).2])
  rw [w,← Finset.sum_subset le (fun x _ hn => outside_points hy hb n hn)]
  unfold points
  symm
  apply Finset.sum_image
  intro P hp Q hq e
  have p : P ∈ (Ideal.span {b}).minimalPrimes := by simpa using hp
  have q : Q ∈ (Ideal.span {b}).minimalPrimes := by simpa using hq
  rw [index,dif_pos p.isPrime,index,dif_pos q.isPrime] at e
  exact congrArg PrimeSpectrum.asIdeal ((X.fromSpecStalk y).isEmbedding.injective e)

theorem ord_difference {a c : LocalRing y} {g : (LocalRing (genericPoint X))ˣ}
    (ha : a ≠ 0) (hc : c ≠ 0) (e : atGeneric y a = g.val * atGeneric y c)
    {x : X} (hx : x ⋖ genericPoint X) (h : x ⤳ y)
    {m : ℤ} (ord : HasOrder hx.1.le g.val m) :
    m = ((colength hx.1.le (germ h a)).toNat : ℤ) - (colength hx.1.le (germ h c)).toNat := by
  have inj : Function.Injective (atGeneric y) :=
    IsFractionRing.injective (LocalRing y) X.functionField
  have unit (r : LocalRing y) (hr : r ≠ 0) : IsUnit (atGeneric x (germ h r)) := by
    rw [generic_germ]
    change IsUnit (atGeneric y r : X.functionField)
    exact isUnit_iff_ne_zero.mpr (fun he => hr (inj (he.trans (map_zero _).symm)))
  have ua := unit a ha
  have uc := unit c hc
  refine order_unique hx.1.le ord ⟨germ h a,germ h c,_,_,ua,uc,?_,?_,?_,rfl⟩
  · change atGeneric x (germ h a) - g.val * atGeneric x (germ h c) ∈ _
    rw [generic_germ,generic_germ,e,sub_self]
    exact Ideal.zero_mem _
  · exact (ENat.coe_toNat (colength_finite hx ua)).symm
  · exact (ENat.coe_toNat (colength_finite hx uc)).symm

#print axioms weighted_points
#print axioms ord_difference
end H4.Work.T04.Surface
end
