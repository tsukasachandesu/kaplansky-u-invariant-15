import H4BertiniFrames
import H4BertiniForms

/-! # 局所切断の分母を有限個の斉次式で消す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Source projectiveMap projectiveSpace)
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

open H4.LM.LogModel H4.LM.Bertini
namespace Clearing
variable [IsIntegral X] {x y : X}
abbrev K (X : Scheme.{0}) [IsIntegral X] := ↥(LocalRing (genericPoint X))

def Defined (x : X) (u : K X) : Prop := ∃ a, atGeneric x a = u

variable {u v : K X}

theorem Defined.mul (h : Defined x u) (g : Defined x v) : Defined x (u*v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a*b,by rw [map_mul,ha,hb]⟩

theorem Defined.near (h : Defined x u) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ z ∈ U, Defined z u := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨U,hx,t,rfl⟩ := X.presheaf.exists_germ_eq a
  refine ⟨U,hx,fun z hz => ⟨X.presheaf.germ U z hz t,?_⟩⟩
  exact (germ_of_section (genericPoint_specializes z) hz t).trans
    ((germ_of_section (genericPoint_specializes x) hx t).symm.trans ha)

omit [IsIntegral X] in
private theorem fraction (h : x ⤳ y) (v : LocalRing x) :
    ∃ a b : LocalRing y, IsUnit (germ h b) ∧ germ h a = v * germ h b := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show v + (1 - v) = 1 by ring) with hv|hv
  · obtain ⟨a,b,_,hb,e⟩ := local_fraction h v hv
    exact ⟨a,b,hb,e⟩
  · obtain ⟨a,b,_,hb,e⟩ := local_fraction h _ hv
    exact ⟨b-a,b,hb,by rw [map_sub,e]; ring⟩

/-- 零点を持つ切断にも使える分母イデアル。 -/
private def denominator (y : X) (u : K X) :
    Ideal (LocalRing y) where
  carrier := {b | ∃ a, atGeneric y a = u * atGeneric y b}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x z ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,map_add,ha,hb,mul_add]⟩
  smul_mem' := by
    rintro r x ⟨a,ha⟩
    exact ⟨r*a,by rw [smul_eq_mul,map_mul,map_mul,ha,mul_left_comm]⟩

private theorem clear_power (f : LocalRing y)
    (away : ∀ z : X, ∀ h : z ⤳ y, IsUnit (germ h f) → Defined z u) :
    ∃ (n : ℕ) (a : LocalRing y), atGeneric y a = u * atGeneric y (f^n) := by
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
  obtain ⟨a,b,hb,hab⟩ := fraction h v
  have mem : b ∈ denominator y u := by
    refine ⟨a,?_⟩
    rw [← to_generic h,hab,map_mul,to_generic,hv]
  have bad : b ∈ vanishing h := by rw [← eq]; exact hle mem
  exact (show ¬IsUnit (germ h b) from bad) hb


abbrev frame (l : Line X) (x : X) : Rat X := l.frame x (genericPoint X)

theorem frame_move (l : Line X) (z y : X) (hz : z ∈ l.chart y) :
    UnitAt z (frame l z / frame l y) :=
  ⟨_,coords l y z hz⟩

variable {ι : Type} (l : Line X) (V : ι → X.Opens) (H : ι → Rat X)
    (ratio : ∀ i j z, z ∈ V j → ∃ f : LocalRing z, atGeneric z f = (H i / H j).val ∧
      (IsUnit f ↔ z ∈ V i))

include ratio in
theorem bound (i j : ι) (y : X) (hy : y ∈ V j)
    (reg : ∀ z ∈ V i, Defined z (u * ((frame l z)⁻¹).val)) :
    ∃ n : ℕ, Defined y (u * ((frame l y)⁻¹).val * ((H i / H j)^n).val) := by
  obtain ⟨f,hf,_⟩ := ratio i j y hy
  have away (z : X) (h : z ⤳ y) (hu : IsUnit (germ h f)) :
      Defined z (u * ((frame l y)⁻¹).val) := by
    obtain ⟨g,hg,eq⟩ := ratio i j z (h.mem_open (V j).isOpen hy)
    have inj : Function.Injective (atGeneric z) :=
      IsFractionRing.injective (LocalRing z) X.functionField
    have eg : germ h f = g := inj ((to_generic h f).trans (hf.trans hg.symm))
    have hx := reg z (eq.mp (eg ▸ hu))
    have ev : Defined z (frame l z / frame l y).val :=
      reg_of_unit (frame_move l z y (h.mem_open (l.chart y).isOpen (l.mem y)))
    have e := hx.mul ev
    rwa [mul_assoc,← Units.val_mul,div_eq_mul_inv,inv_mul_cancel_left] at e
  obtain ⟨n,a,ha⟩ := clear_power f away
  exact ⟨n,a,by rw [ha,map_pow,hf]; rfl⟩

variable (J : X → ι) (mem : ∀ x, x ∈ V (J x))

include ratio mem in
theorem common_power [CompactSpace X] (i : ι)
    (reg : ∀ z ∈ V i, Defined z (u * ((frame l z)⁻¹).val)) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ z, Defined z (u * ((frame l z)⁻¹).val * ((H i / H (J z))^m).val) := by
  classical
  choose n hn using fun y => bound l V H ratio i (J y) y (mem y) reg
  choose O ho he using fun y => (hn y).near
  let W (y : X) := O y ⊓ V (J y) ⊓ l.chart y
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun y => (W y : Set X))
    (fun y => (W y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,⟨ho y,mem y⟩,l.mem y⟩)
  refine ⟨F.sup n,fun m hm z => ?_⟩
  obtain ⟨y,hy,hz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ z))
  have h : n y ≤ m := (Finset.le_sup hy).trans hm
  obtain ⟨f,hf,_⟩ := ratio i (J y) z hz.1.2
  have s : Reg z (H i / H (J y)) := ⟨f,hf⟩
  obtain ⟨g,hg,hu⟩ := ratio (J y) (J z) z (mem z)
  have w : UnitAt z (H (J y) / H (J z)) := ⟨(hu.mpr hz.1.2).unit,Units.ext hg⟩
  have e := (he y z hz.1.1).mul (show Defined z ((H i / H (J y))^(m-n y)).val from s.pow (m - n y))
  rw [mul_assoc,← Units.val_mul,← pow_add,Nat.add_sub_of_le h] at e
  have h' := (w.pow m).mul (frame_move l z y hz.2).inv
  have e' := e.mul (show Defined z ((H (J y) / H (J z))^m * (frame l z / frame l y)⁻¹).val from
    reg_of_unit h')
  rw [mul_assoc,← Units.val_mul,← mul_assoc,← mul_pow,div_mul_div_cancel,
    inv_div,Units.val_mul,← mul_assoc, mul_right_comm _ ((H i / H (J z))^m).val,
    mul_assoc u,← Units.val_mul,div_eq_mul_inv,inv_mul_cancel_left] at e'
  exact e'

end Clearing
#print axioms Clearing.common_power

end H4.Stacks433.Cotangent
end
