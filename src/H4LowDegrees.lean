import H4LowDimension
import H4CorrectedReduction

/-! Identify the grading by dimension difference used for corrected
pushforwards with the grading by codimension of finite cycles. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace H4.Generic.Cycles.Low
open Product H4.LM H4.LM.Corrected
variable {F : Type} [Field F] {T U : Scheme.{0}}

theorem height_open (v : T ⟶ Spec (.of F)) [LocallyOfFiniteType v]
    (j : U ⟶ T) [IsOpenImmersion j] (x : U) : Order.height (j x) = Order.height x := by
  obtain ⟨D,i,hD,hi,hx⟩ := existsIntegralClosure (j x)
  have mem : genericPoint D ∈ Set.range (pullback.fst i j) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨x,hx.symm⟩
  have : Nonempty ↥(pullback i j : Scheme.{0}) := ⟨mem.choose⟩
  have := isIntegral_of_isOpenImmersion (pullback.fst i j)
  have he : pullback.snd i j (genericPoint ↥(pullback i j : Scheme.{0})) = x := by
    apply j.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply,
      genericPoint_eq_of_isOpenImmersion,hx]
  exact (congrArg Order.height hx.symm).trans ((closed_height i _).trans
    ((genericHeightOpen (i ≫ v) (pullback.fst i j)).trans
      ((closed_height (pullback.snd i j) _).symm.trans (congrArg Order.height he))))

theorem height_spec (A : CommRingCat.{0}) (x : Spec A) :
    (Order.height x : WithBot ℕ∞) = ringKrullDim (A ⧸ x.asIdeal) := by
  have : x.asIdeal.IsPrime := x.isPrime
  let B := CommRingCat.of (A ⧸ x.asIdeal)
  have : IsDomain B := inferInstanceAs (IsDomain (A ⧸ x.asIdeal))
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hx : i (genericPoint (Spec B)) = x := by
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk x.asIdeal) ⊥ = x.asIdeal
    rw [← RingHom.ker_eq_comap_bot,Ideal.mk_ker]
  have he := closed_height i (genericPoint (Spec B))
  rw [hx] at he
  rw [he]
  change (Order.height (⊤ : Spec B) : WithBot ℕ∞) = _
  rw [Order.height_top_eq_krullDim, Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum B),
    Order.krullDim_orderDual]
  rfl

variable [IsIntegral T] (v : T ⟶ Spec (.of F)) [LocallyOfFiniteType v]
include v

theorem height_add (x : T) :
    Order.height x + Order.coheight x = Order.height (genericPoint T) := by
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset (U:=⊤) (x:=x) trivial
  have : Nonempty U := ⟨⟨_,hx⟩⟩
  let A := Γ(T,U)
  let e := (Scheme.ΓSpecIso (.of F)).inv
  let : Algebra F A := (e ≫ v.appLE ⊤ U (by simp)).hom.toAlgebra
  have : Algebra.FiniteType F A :=
    (v.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      (RingHom.FiniteType.of_surjective e.hom (ConcreteCategory.bijective_of_isIso e).2)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
  obtain ⟨p,rfl⟩ := (show x ∈ Set.range hU.fromSpec by rwa [hU.range_fromSpec])
  rw [height_open v hU.fromSpec,coheight_eq_of_isOpenImmersion,
    genericHeightOpen v hU.fromSpec,← idealHeight_eq_coheight]
  have : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=p.asIdeal))
  have dim := dimension F (p : PrimeSpectrum A) (p.height_eq_orderHeight.symm.trans hn.symm)
  rw [← hn]
  apply WithBot.coe_injective
  rw [WithBot.coe_add,height_spec]
  change _ = (Order.height (⊤ : Spec A) : WithBot ℕ∞)
  rw [Order.height_top_eq_krullDim, Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum A),
    Order.krullDim_orderDual]
  rw [WithBot.coe_natCast]
  exact dim

theorem codim_iff (x : T) (n : ℕ) : pointCodim x = n ↔ Order.coheight x = n := by
  have hn := (krullDim_trdeg v).1
  rw [← Order.height_top_eq_krullDim] at hn
  have fin : Order.height (genericPoint T) ≠ ⊤ := by
    change Order.height (⊤ : T) ≠ ⊤
    rw [WithBot.coe_injective hn]
    simp
  have h := height_add v x
  have hx : Order.coheight x ≠ ⊤ := fun he => fin (by rw [← h,he,add_top])
  have hy : Order.height x ≠ ⊤ := fun he => fin (by rw [← h,he,top_add])
  rw [pointCodim,← h,ENat.toNat_add hy hx]
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp hx
  rw [← hd,ENat.toNat_natCast]
  rw [Nat.cast_add,add_sub_cancel_left]
  simp

theorem chow_eq (n : ℕ) : chow T n = degree T 8 n := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,single_hom (k:=n) ((codim_iff v x n).mp hx),rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact of_primes _ z fun t ht => AddSubgroup.subset_closure
      ⟨t,(codim_iff v t n).mpr (hz t ht),rfl⟩

#print axioms chow_eq
end H4.Generic.Cycles.Low
end
