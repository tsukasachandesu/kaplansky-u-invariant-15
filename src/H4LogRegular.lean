import H4LogMonomial

/-!
# 素因子の一般点からの単元の延長

局所方程式 f の外で単元なら、分母イデアルの根基に f が入る。
さらに因子の一般点で単元なら f の冪をすべて消せる。逆数にも同じ議論を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
namespace H4.LM.LogModel
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {x y : X}

def UnitAt (y : X) (u : (LocalRing (genericPoint X))ˣ) : Prop :=
  ∃ v : (LocalRing y)ˣ, atGenericUnit y v = u

variable {u v : (LocalRing (genericPoint X))ˣ}

theorem UnitAt.mul (hu : UnitAt y u) (hv : UnitAt y v) : UnitAt y (u*v) := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  exact ⟨a*b,map_mul ..⟩

theorem UnitAt.inv (hu : UnitAt y u) : UnitAt y u⁻¹ := by
  obtain ⟨a,rfl⟩ := hu
  exact ⟨a⁻¹,map_inv ..⟩

theorem UnitAt.pow (hu : UnitAt y u) (n : ℕ) : UnitAt y (u^n) := by
  obtain ⟨a,rfl⟩ := hu
  exact ⟨a^n,map_pow ..⟩

theorem to_generic (h : x ⤳ y) (a : LocalRing y) :
    atGeneric x (germ h a) = atGeneric y a :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (X.presheaf.stalkSpecializes_comp (genericPoint_specializes x) h)) a

private def denominator (y : X) (u : (LocalRing (genericPoint X))ˣ) :
    Ideal (LocalRing y) where
  carrier := {b | ∃ a, atGeneric y a = u.val * atGeneric y b}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x z ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,map_add,ha,hb,mul_add]⟩
  smul_mem' := by
    rintro r x ⟨a,ha⟩
    exact ⟨r*a,by rw [smul_eq_mul,map_mul,map_mul,ha,mul_left_comm]⟩

theorem clear_power (f : LocalRing y)
    (away : ∀ z : X, ∀ h : z ⤳ y, IsUnit (germ h f) → UnitAt z u) :
    ∃ (n : ℕ) (a : LocalRing y), atGeneric y a = u.val * atGeneric y (f^n) := by
  change f ∈ (denominator y u).radical
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro J ⟨hle,hJ⟩
  let q : PrimeSpectrum (LocalRing y) := ⟨J,hJ⟩
  let t := X.fromSpecStalk y
  let z := t q
  have h : z ⤳ y := ((IsLocalRing.specializes_closedPoint q).map t.continuous).trans
    (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
  have eq : J = vanishing h := by
    let b := Spec.map (X.presheaf.stalkSpecializes h) (IsLocalRing.closedPoint (LocalRing z))
    have he : t b = z := by
      unfold t b
      erw [← Scheme.Hom.comp_apply,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        Scheme.fromSpecStalk_closedPoint]
    exact congrArg PrimeSpectrum.asIdeal (t.isEmbedding.injective (show t q = t b from he.symm))
  by_contra hf
  rw [eq] at hf
  obtain ⟨v,hv⟩ := away z h (not_not.mp hf)
  obtain ⟨a,b,_,hb,hab⟩ := local_fraction h v.val v.isUnit
  have mem : b ∈ denominator y u := by
    refine ⟨a,?_⟩
    rw [← to_generic h,hab,map_mul,to_generic,← hv]
    rfl
  have bad : b ∈ vanishing h := by rw [← eq]; exact hle mem
  exact (show ¬IsUnit (germ h b) from bad) hb

private theorem regular_across (h : x ⤳ y) (f : LocalRing y)
    (hf : atGeneric y f ≠ 0) (ker : vanishing h = Ideal.span {f})
    (away : ∀ z : X, ∀ g : z ⤳ y, IsUnit (germ g f) → UnitAt z u)
    (hx : UnitAt x u) : ∃ a, atGeneric y a = u.val := by
  obtain ⟨n,a,ha⟩ := clear_power f away
  obtain ⟨v,hv⟩ := hx
  have inj : Function.Injective (atGeneric x) :=
    IsFractionRing.injective (LocalRing x) X.functionField
  induction n generalizing a with
  | zero => exact ⟨a,by simpa using ha⟩
  | succ n ih =>
    have e : germ h a = v.val * germ h (f^(n+1)) := by
      apply inj
      rw [map_mul,to_generic,to_generic,ha,← hv]
      rfl
    have dvd : f ∣ a := by
      rw [← Ideal.mem_span_singleton,← ker]
      change ¬IsUnit (germ h a)
      rw [e,pow_succ,map_mul,← mul_assoc]
      intro g
      have mem : f ∈ vanishing h := by rw [ker]; exact Ideal.subset_span rfl
      exact (show ¬IsUnit (germ h f) from mem) (isUnit_of_mul_isUnit_right g)
    obtain ⟨b,rfl⟩ := dvd
    refine ih b (mul_right_cancel₀ hf ?_)
    rw [mul_comm f,map_mul,pow_succ,map_mul,← mul_assoc] at ha
    exact ha

theorem unit_across (h : x ⤳ y) (f : LocalRing y)
    (hf : atGeneric y f ≠ 0) (ker : vanishing h = Ideal.span {f})
    (away : ∀ z : X, ∀ g : z ⤳ y, IsUnit (germ g f) → UnitAt z u)
    (hx : UnitAt x u) : UnitAt y u := by
  obtain ⟨a,ha⟩ := regular_across h f hf ker away hx
  obtain ⟨b,hb⟩ := regular_across h f hf ker (fun z g h => (away z g h).inv) hx.inv
  have ab : a * b = 1 := by
    have inj : Function.Injective (atGeneric y) :=
      IsFractionRing.injective (LocalRing y) X.functionField
    apply inj
    rw [map_mul,ha,hb,Units.mul_inv,map_one]
  exact ⟨⟨a,b,ab,(mul_comm _ _).trans ab⟩,Units.ext ha⟩

#print axioms unit_across
end H4.LM.LogModel
end
