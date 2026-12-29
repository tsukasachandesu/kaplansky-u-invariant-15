import H4CodimTwoNull

/-! # 局所化した商の長さを H4 の主因子の重複度に直す -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Tower.CodimTwo
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 660000
open scoped Classical
variable {R : Type} [CommRing R]

theorem mult_local (I : Ideal R) (p : PrimeSpectrum R)
    (S : Type) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S p.asIdeal] :
    mult I p = Order.coheight (I.map (algebraMap R S)) := by
  let A := Localization.AtPrime p.asIdeal
  let e := IsLocalization.algEquiv p.asIdeal.primeCompl A S
  let f : A →+* S := e.toRingEquiv.toRingHom
  have eq : f.comp (algebraMap R A) = algebraMap R S := RingHom.ext e.commutes
  rw [mult_at, ← Order.coheight_orderIso (Ideal.relIsoOfBijective f e.bijective).symm]
  change Order.coheight (Ideal.map f _) = _
  rw [Ideal.map_map,eq]

abbrev loc (x : Spec (.of R)) : R →+* LocalRing x :=
  (StructureSheaf.toStalk R x).hom

abbrev regular (b : R) : Γ(Spec (.of R),⊤) :=
  (StructureSheaf.globalSectionsIso R).hom b

theorem loc_eq (x : Spec (.of R)) (b : R) :
    loc x b = (Spec (.of R)).presheaf.germ ⊤ x trivial (regular b) := rfl

theorem loc_unit (x : Spec (.of R)) {b : R} (hb : b ∉ x.asIdeal) : IsUnit (loc x b) := by
  letI : Algebra R (LocalRing x) := StructureSheaf.stalkAlgebra R x
  haveI : IsLocalization.AtPrime (LocalRing x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  exact IsLocalization.map_units (LocalRing x) (⟨b,hb⟩ : x.asIdeal.primeCompl)

theorem loc_vanishing {x y : Spec (.of R)} (h : x ⤳ y) :
    vanishing h = Ideal.map (loc y) x.asIdeal := by
  letI : Algebra R (LocalRing x) := StructureSheaf.stalkAlgebra R x
  letI : Algebra R (LocalRing y) := StructureSheaf.stalkAlgebra R y
  haveI : IsLocalization.AtPrime (LocalRing x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  haveI : IsLocalization.AtPrime (LocalRing y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  have eq : (germ h).comp (loc y) = loc x := by
    exact congrArg CommRingCat.Hom.hom (StructureSheaf.toStalk_stalkSpecializes h)
  have e : Ideal.under R (vanishing h) = x.asIdeal := by
    change Ideal.comap (loc y) (Ideal.comap (germ h) _) = _
    rw [Ideal.comap_comap,eq]
    exact IsLocalization.AtPrime.under_maximalIdeal (LocalRing x) x.asIdeal
  rw [← e]
  exact (IsLocalization.map_under y.asIdeal.primeCompl (LocalRing y) (vanishing h)).symm

theorem mult_eq_colength {x y : Spec (.of R)} (h : x ⤳ y) (b : R) :
    mult (x.asIdeal ⊔ Ideal.span {b}) y = colength h (loc y b) := by
  letI : Algebra R (LocalRing y) := StructureSheaf.stalkAlgebra R y
  haveI : IsLocalization.AtPrime (LocalRing y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  rw [mult_local _ y (LocalRing y), Ideal.map_sup,Ideal.map_span,Set.image_singleton,
    colength,loc_vanishing]
  rfl

#check mult_eq_colength
#print axioms mult_local
#print axioms loc_unit
#print axioms loc_vanishing
#print axioms mult_eq_colength

/-! ## 二元で切った主因子の台を余次元二に限定する -/

theorem below {x y : Spec (.of R)} : y ≤ x ↔ x.asIdeal ≤ y.asIdeal :=
  (PrimeSpectrum.le_iff_specializes (R:=R) x y).symm

theorem at_two {x y : Spec (.of R)} (hx : Order.coheight x = 1)
    (hy : Order.coheight y = 2) (le : x.asIdeal ≤ y.asIdeal) : y ⋖ x := by
  have h : y < x := lt_of_le_not_ge (below.mpr le : y ≤ x) fun ge => by
    have e : y = x := PrimeSpectrum.ext (le_antisymm (below.mp ge) le)
    rw [e,hx] at hy
    norm_num at hy
  refine ⟨h,fun z h₁ h₂ => ?_⟩
  have k := (add_le_add_left (Order.coheight_add_one_le h₂) 1).trans
    (Order.coheight_add_one_le h₁)
  rw [hx,hy] at k
  norm_num at k

variable [IsDomain R] [IsNoetherianRing R]

theorem height_one {x : Spec (.of R)} {a : R} (ha : a ≠ 0)
    (hx : x.asIdeal = Ideal.span {a}) : Order.coheight x = 1 := by
  rw [← idealHeight_eq_coheight]
  apply le_antisymm
  · have : x.asIdeal.IsPrincipal := ⟨a,hx⟩
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes x.asIdeal x.asIdeal
      ⟨⟨inferInstance,le_rfl⟩,fun _ h _ => h.2⟩
  have lt : (⊥ : Ideal R) < x.asIdeal := by
    rw [hx]
    exact bot_lt_iff_ne_bot.mpr (by simpa using ha)
  simpa only [Ideal.height_bot,zero_add] using Ideal.height_add_one_le_of_lt_of_isPrime lt

omit [IsDomain R] in
theorem cover_height {x y : Spec (.of R)} {a b : R}
    (hx : Order.coheight x = 1) (eq : x.asIdeal = Ideal.span {a})
    (hb : b ∉ x.asIdeal) (hy : y ⋖ x) (by' : b ∈ y.asIdeal) :
    Order.coheight y = 2 := by
  have hmin : y.asIdeal ∈ (Ideal.span {a,b}).minimalPrimes := by
    rw [Ideal.span_insert,← eq]
    refine ⟨⟨inferInstance,sup_le (below.mp hy.1.le)
      ((Ideal.span_singleton_le_iff_mem _).mpr by')⟩,?_⟩
    rintro J ⟨hp,sub⟩ le
    let z : Spec (.of R) := (⟨J,hp⟩ : PrimeSpectrum R)
    obtain ⟨left,right⟩ := sup_le_iff.mp sub
    have zx : z < x := lt_of_le_not_ge (below.mpr left) fun k =>
      hb (below.mp k ((Ideal.span_singleton_le_iff_mem _).mp right))
    have yz : y ≤ z := below.mpr le
    exact below.mp (show z ≤ y from not_not.mp fun hn => hy.2 (lt_of_le_not_ge yz hn) zx)
  refine le_antisymm ?_ ?_
  · rw [← idealHeight_eq_coheight]
    apply (Ideal.height_le_card_of_mem_minimalPrimes_span (by simp) hmin).trans
    have t := Set.ncard_insert_le a {b}
    rw [Set.ncard_singleton] at t
    exact_mod_cast t
  have e := Order.coheight_add_one_le hy.1
  rw [hx] at e
  exact e

#print axioms below
#print axioms at_two
#print axioms height_one
#print axioms cover_height

/-! ## 高さ一の素主イデアル上で第二の方程式の主因子を取る -/

/-- p が素元なら (p,b) のサイクルは V(p) 上の b の主因子そのもの。 -/
theorem prime_pair {p b : R} (hp : Prime p) (hb : ¬ p ∣ b) :
    Null (Ideal.span {p,b}) := by
  let x : Spec (.of R) := (⟨Ideal.span {p},(Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩ :
    PrimeSpectrum R)
  have hx : x.asIdeal = Ideal.span {p} := rfl
  have h1 := height_one hp.ne_zero hx
  have bx : b ∉ x.asIdeal := fun h => hb (Ideal.mem_span_singleton.mp h)
  have hunit : IsUnit ((Spec (.of R)).presheaf.germ ⊤ x trivial (regular b)) :=
    loc_unit x bx
  let A := CutData.globalSection x (regular b) hunit
  let I : Ideal R := x.asIdeal ⊔ Ideal.span {b}
  have at_cover (y : Spec (.of R)) (hy : y ⋖ x) :
      mult I y ≠ ⊤ ∧ A.cycle y = ((mult I y).toNat : ℤ) := by
    rw [show mult I y = colength hy.1.le (loc y b) from mult_eq_colength hy.1.le b]
    exact ⟨colength_finite hy (A.generic y hy),A.atPoint hy⟩
  have outside (y : Spec (.of R)) (h : ¬ I ≤ y.asIdeal) : A.cycle y = 0 := by
    by_cases k : y ⋖ x
    · rw [(at_cover y k).2,mult_away y h]; simp
    exact A.away k
  rw [Ideal.span_insert,← hx]
  change Null I
  constructor
  · intro y hy
    by_cases h : I ≤ y.asIdeal
    · exact (at_cover y (at_two h1 hy (le_sup_left.trans h))).1
    rw [mult_away y h]; simp
  refine ⟨A.cycle,cl_principal _ (CutData.global_principal x (regular b) hunit),?_⟩
  intro y
  by_cases h : I ≤ y.asIdeal
  · have le : x.asIdeal ≤ y.asIdeal := le_sup_left.trans h
    have by' : b ∈ y.asIdeal := (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans h)
    rw [weight]
    split
    · rename_i hy
      exact (at_cover y (at_two h1 hy le)).2
    · rename_i hy
      exact A.away fun r => hy (cover_height h1 hx bx r by')
  rw [outside y h,weight,mult_away y h]
  simp

#check prime_pair
#print axioms prime_pair
end H4.Tower.CodimTwo
end
