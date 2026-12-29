import H4ExcDomain
import H4BertiniFrames
import ResolutionCharZero.Derivations.IdealSheafOrder

/-!
# 局所主イデアルの直線束と、イデアルの元が与える切断

整スキーム上で、各点のアフィン近傍で零でない元が生成するイデアル層から直線束を作る。
枠の比は生成元の比で、関数体で測る。開集合上のイデアルの元は、その開集合上の切断になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.LM H4.LM.Bertini H4.LM.LogModel H4.Generic.Cycles
namespace H4.Stacks433.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {Y : Scheme.{0}}

/-- 同じ茎のイデアルを生成する二つの元は茎の単元倍で移り合う。 -/
theorem ratio_unit [IsIntegral Y] (I : Y.IdealSheafData) {x : Y} (V W : Y.affineOpens)
    (hV : x ∈ V.1) (hW : x ∈ W.1) {a : Γ(Y, V.1)} {b : Γ(Y, W.1)}
    (ha : I.ideal V = Ideal.span {a}) (hb : I.ideal W = Ideal.span {b}) :
    ∃ u : (Y.presheaf.stalk x)ˣ,
      Y.presheaf.germ V.1 x hV a = u.val * Y.presheaf.germ W.1 x hW b := by
  have e1 := Hironaka.stalkIdeal_eq_map_germ I x V hV
  have e2 := Hironaka.stalkIdeal_eq_map_germ I x W hW
  rw [ha, Ideal.map_span, Set.image_singleton] at e1
  rw [hb, Ideal.map_span, Set.image_singleton] at e2
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (e2.symm.trans e1)
  exact ⟨u, by rw [← hu, mul_comm]⟩

/-- 茎のイデアルに入る切断は、生成元で割り切れる。 -/
theorem divides [IsIntegral Y] (I : Y.IdealSheafData) {x : Y} (V W : Y.affineOpens)
    (hV : x ∈ V.1) (hW : x ∈ W.1) {a : Γ(Y, V.1)} {b : Γ(Y, W.1)}
    (ha : a ∈ I.ideal V) (hb : I.ideal W = Ideal.span {b}) :
    ∃ t : Y.presheaf.stalk x,
      Y.presheaf.germ V.1 x hV a = t * Y.presheaf.germ W.1 x hW b := by
  have e1 := Hironaka.stalkIdeal_eq_map_germ I x V hV
  have e2 := Hironaka.stalkIdeal_eq_map_germ I x W hW
  rw [hb, Ideal.map_span, Set.image_singleton] at e2
  have m : Y.presheaf.germ V.1 x hV a ∈ Hironaka.stalkIdeal I x := by
    rw [e1]; exact Ideal.mem_map_of_mem _ ha
  rw [e2, Ideal.mem_span_singleton'] at m
  obtain ⟨t, ht⟩ := m
  exact ⟨t, ht.symm⟩

/-- 各点のアフィン近傍での零でない生成元。 -/
structure Gens (I : Y.IdealSheafData) where
  V : Y → Y.affineOpens
  mem : ∀ x, x ∈ (V x).1
  e : ∀ x, Γ(Y, (V x).1)
  span : ∀ x, I.ideal (V x) = Ideal.span {e x}
  ne : ∀ x, e x ≠ 0

theorem exists_gens [IsIntegral Y] {I : Y.IdealSheafData}
    (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) : Nonempty (Gens I) := by
  choose V f hx hf hs using h
  refine ⟨⟨V, hx, f, hs, fun x => ?_⟩⟩
  have : Nonempty (V x).1 := ⟨⟨x, hx x⟩⟩
  exact nonZeroDivisors.ne_zero (hf x)

variable [IsIntegral Y] {I : Y.IdealSheafData} (G : Gens I)

theorem atGeneric_germ {V : Y.Opens} {x : Y} (hx : x ∈ V) (a : Γ(Y, V)) :
    atGeneric x (Y.presheaf.germ V x hx a) =
      Y.presheaf.germ V (genericPoint Y)
        ((genericPoint_specializes x).mem_open V.isOpen hx) a :=
  germ_of_section (genericPoint_specializes x) hx a

theorem atGeneric_germ_eq {V : Y.Opens} {x z : Y} (hx : x ∈ V) (hz : z ∈ V) (a : Γ(Y, V)) :
    atGeneric x (Y.presheaf.germ V x hx a) = atGeneric z (Y.presheaf.germ V z hz a) := by
  rw [atGeneric_germ, atGeneric_germ]

theorem atGeneric_ne {V : Y.Opens} {x : Y} (hx : x ∈ V) {a : Γ(Y, V)} (ha : a ≠ 0) :
    atGeneric x (Y.presheaf.germ V x hx a) ≠ 0 := by
  rw [atGeneric_germ]
  intro h
  apply ha
  apply germ_injective_of_isIntegral Y (genericPoint Y)
    ((genericPoint_specializes x).mem_open V.isOpen hx)
  rw [map_zero]
  exact h

/-- 生成元の関数体での値。 -/
def gen (x : Y) : Rat Y :=
  Units.mk0 (atGeneric x (Y.presheaf.germ (G.V x).1 x (G.mem x) (G.e x))) (atGeneric_ne _ (G.ne x))

theorem gen_val_at {x z : Y} (hz : z ∈ (G.V x).1) :
    (gen G x).val = atGeneric z (Y.presheaf.germ (G.V x).1 z hz (G.e x)) :=
  atGeneric_germ_eq _ _ _

theorem gen_ratio (x z : Y) (hz : z ∈ (G.V x).1) : UnitAt z (gen G x / gen G z) := by
  obtain ⟨u, hu⟩ := ratio_unit I (G.V x) (G.V z) hz (G.mem z) (G.span x) (G.span z)
  refine ⟨u, Units.ext ?_⟩
  rw [Units.val_div_eq_div_val]
  have h1 := gen_val_at G hz
  rw [hu, map_mul] at h1
  change (atGenericUnit z u).val = _
  rw [h1]
  change (atGeneric z u.val) = _
  have h2 : (gen G z).val = atGeneric z (Y.presheaf.germ (G.V z).1 z (G.mem z) (G.e z)) := rfl
  rw [← h2, mul_div_assoc, div_self (gen G z).ne_zero, mul_one]

open Classical in
/-- 生成元の比としての枠。 -/
def frameAt (x : Y) : LM.Frames Y := fun z =>
  if h : z ∈ (G.V x).1 then
    (id (gen_ratio G x z h : ∃ v : (Y.presheaf.stalk z)ˣ, atGenericUnit z v = _)).choose
  else 1

theorem frameAt_spec {x z : Y} (hz : z ∈ (G.V x).1) :
    atGenericUnit z (frameAt G x z) = gen G x / gen G z := by
  classical
  unfold frameAt
  rw [dif_pos hz]
  exact (id (gen_ratio G x z hz : ∃ v : (Y.presheaf.stalk z)ˣ, atGenericUnit z v = _)).choose_spec

/-- 生成元の比を枠にもつ直線束。座標近傍は生成元の近傍そのもの。 -/
def idealLine : Line Y where
  chart x := (G.V x).1
  mem := G.mem
  frame := frameAt G
  regular := by
    intro x y z hx hy
    refine regular_of_constant _ z ((G.V x).1 ⊓ (G.V y).1) ⟨hx, hy⟩ (gen G x / gen G y) ?_
    intro w hw
    rw [Pi.div_apply, map_div, frameAt_spec G hw.1, frameAt_spec G hw.2,
      div_div_div_cancel_right]

theorem line_frame {x z : Y} (hz : z ∈ (G.V x).1) :
    atGenericUnit z ((idealLine G).frame x z) = gen G x / gen G z :=
  frameAt_spec G hz

theorem line_coords : Coords (idealLine G) (gen G) := by
  intro x z hz
  rw [map_div, line_frame G (G.mem z), line_frame G hz, div_self', one_div_div]

/- ## イデアルの元が与える切断 -/

/-- 開集合 `O` の各点で、イデアルに入るアフィン近傍上の制限をもつ切断。 -/
def InIdeal (O : Y.Opens) (φ : Γ(Y, O)) : Prop :=
  ∀ z ∈ O, ∃ (W : Y.affineOpens) (_ : z ∈ W.1) (hW : W.1 ≤ O),
    Y.presheaf.map (homOfLE hW).op φ ∈ I.ideal W

variable {O : Y.Opens} {φ : Γ(Y, O)}

theorem exists_quot (h : InIdeal (I := I) O φ) (z : Y) (hz : z ∈ O) :
    ∃ t : Y.presheaf.stalk z,
      Y.presheaf.germ O z hz φ = t * Y.presheaf.germ (G.V z).1 z (G.mem z) (G.e z) := by
  obtain ⟨W, hzW, hW, hm⟩ := h z hz
  obtain ⟨t, ht⟩ := divides I W (G.V z) hzW (G.mem z) hm (G.span z)
  refine ⟨t, ?_⟩
  rw [← ht, Y.presheaf.germ_res_apply]

open Classical in
/-- 生成元で割った商。開集合の外では 0。 -/
def quot (h : InIdeal (I := I) O φ) (z : Y) : Y.presheaf.stalk z :=
  if hz : z ∈ O then (exists_quot G h z hz).choose else 0

theorem quot_spec (h : InIdeal (I := I) O φ) {z : Y} (hz : z ∈ O) :
    Y.presheaf.germ O z hz φ = quot G h z * Y.presheaf.germ (G.V z).1 z (G.mem z) (G.e z) := by
  unfold quot
  rw [dif_pos hz]
  exact (exists_quot G h z hz).choose_spec

theorem quot_generic (h : InIdeal (I := I) O φ) {z x : Y} (hz : z ∈ O) (hx : x ∈ O) :
    atGeneric z (quot G h z) = atGeneric x (Y.presheaf.germ O x hx φ) / (gen G z).val := by
  have e := congrArg (atGeneric z) (quot_spec G h hz)
  rw [map_mul, atGeneric_germ_eq hz hx] at e
  have e2 : (gen G z).val = atGeneric z (Y.presheaf.germ (G.V z).1 z (G.mem z) (G.e z)) := rfl
  rw [← e2] at e
  rw [e, mul_div_assoc, div_self (gen G z).ne_zero, mul_one]

/-- 直線束の切断としての値。 -/
def value (h : InIdeal (I := I) O φ) : Values Y :=
  fun z => quot G h z * ((idealLine G).frame z z).val

/-- 開集合 `O` 上で直線束の切断であること。 -/
def IsSectionOn (L : Line Y) (O : Y.Opens) (s : Values Y) : Prop :=
  ∀ x ∈ O, GermAt x (fun z => s z * ((L.frame x z)⁻¹).val)

theorem value_section (h : InIdeal (I := I) O φ) : IsSectionOn (idealLine G) O (value G h) := by
  intro x hx
  refine germAt_of_constant _ x (O ⊓ (G.V x).1) ⟨hx, G.mem x⟩
    (atGeneric x (Y.presheaf.germ O x hx φ) / (gen G x).val) ?_
  intro z hz
  change atGeneric z (quot G h z * ((idealLine G).frame z z).val * (((idealLine G).frame x z)⁻¹).val) = _
  rw [mul_assoc, map_mul, quot_generic G h hz.1 hx]
  have c := line_coords G x z hz.2
  have c' : atGeneric z (((idealLine G).frame z z).val * (((idealLine G).frame x z)⁻¹).val) =
      (gen G z / gen G x).val := by
    rw [← c]; rfl
  rw [c', Units.val_div_eq_div_val, div_mul_div_cancel₀ (gen G z).ne_zero]

theorem germ_gen_ne (z : Y) : Y.presheaf.germ (G.V z).1 z (G.mem z) (G.e z) ≠ 0 := by
  intro h0
  apply atGeneric_ne (G.mem z) (G.ne z)
  rw [h0, map_zero]

theorem value_unit (h : InIdeal (I := I) O φ) {z : Y} (hz : z ∈ O) (W : Y.affineOpens)
    (hzW : z ∈ W.1) (hW : W.1 ≤ O) (hg : I.ideal W = Ideal.span {Y.presheaf.map (homOfLE hW).op φ}) :
    IsUnit (value G h z) := by
  obtain ⟨u, hu⟩ := ratio_unit I W (G.V z) hzW (G.mem z) hg (G.span z)
  have e := quot_spec G h hz
  rw [← Y.presheaf.germ_res_apply (homOfLE hW) z hzW φ] at e
  change Y.presheaf.germ W.1 z hzW (Y.presheaf.map (homOfLE hW).op φ) = _ at e
  rw [hu] at e
  have ne : Y.presheaf.germ (G.V z).1 z (G.mem z) (G.e z) ≠ 0 := by
    intro h0
    apply atGeneric_ne (G.mem z) (G.ne z)
    rw [h0, map_zero]
  have q : quot G h z = u.val := (mul_right_cancel₀ ne e).symm
  unfold value
  rw [q]
  exact (u * (idealLine G).frame z z).isUnit

omit [IsIntegral Y] in
/-- 開集合上の切断を、開集合に入る射で引き戻す。 -/
theorem IsSectionOn.read {T : Scheme.{0}} {L : Line Y} {s : Values Y} (h : IsSectionOn L O s)
    (f : T ⟶ Y) (hf : ∀ t, f t ∈ O) :
    (L.pull f).IsSection (fun x => (f.stalkMap x).hom (s (f x))) := by
  intro x
  have a := (h (f x) (hf x)).pull f
  have e : (fun z : T => f.stalkMap z (s (f z) * ((L.frame (f x) (f z))⁻¹).val)) =
      fun z => (f.stalkMap z).hom (s (f z)) * (((L.pull f).frame x z)⁻¹).val := by
    funext z
    rw [map_mul]
    rfl
  rw [e] at a
  exact a

#print axioms value_section
#print axioms value_unit
end H4.Stacks433.Exceptional
end
