import H4LogRegular
import H4ProjectionNorm
import H4Moving
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# 台を覆う素因子のリストから零・極の重複度を決める

素因子の一般点で局所方程式の冪を取り出す。各点で使う方程式は違うので、
補正後の関数の比が一般化に沿って単元であることを保ちながら帰納する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
namespace H4.LM.LogModel
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {W : Source p}

private theorem UnitAt.div {X : Scheme.{0}} [IsIntegral X] {y : X}
    {u v : (LocalRing (genericPoint X))ˣ} (a : UnitAt y u) (b : UnitAt y v) :
    UnitAt y (u / v) := by
  rw [div_eq_mul_inv]
  exact a.mul b.inv

namespace Prime
variable (d : Prime W)

private abbrev point : W.Y := d.c.i (genericPoint d.c.D.Y)

private theorem away {z y : W.Y} (g : z ⤳ y) (h : y ∉ Set.range d.c.i) :
    z ∉ Set.range d.c.i := by
  have := d.c.closed
  exact fun m => h (g.mem_closed d.c.i.isClosedMap.isClosed_range m)

private theorem at_point {y : W.Y} (hy : y ∈ Set.range d.c.i) :
    d.point ⤳ y := by
  obtain ⟨t,rfl⟩ := hy
  exact (genericPoint_specializes t).map d.c.i.continuous

private theorem ker_eq {y : W.Y} (hy : y ∈ Set.range d.c.i) :
    vanishing (d.at_point hy) = Ideal.span {d.sectionValue y} := by
  obtain ⟨t,rfl⟩ := hy
  change vanishing ((genericPoint_specializes t).map d.c.i.continuous) = _
  rw [vanishing_stalk d.c.i (genericPoint_specializes t),Product.Moving.vanishing_generic,
    ← RingHom.ker_eq_comap_bot]
  exact d.inside _ _ (d.mem _)

private theorem unit_off {y : W.Y} (hy : y ∉ Set.range d.c.i) : UnitAt y (d.coord y) :=
  ⟨(d.outside _ _ (d.mem _) hy).unit,Units.ext (d.generic_eq _ _ (d.mem _))⟩

private theorem avoid {z y : W.Y} (g : z ⤳ y) (hf : IsUnit (germ g (d.sectionValue y))) :
    z ∉ Set.range d.c.i := by
  have hz := g.mem_open (d.chart y).isOpen (d.mem y)
  unfold sectionValue localEq at hf
  rw [germ_of_section] at hf
  exact fun h => (d.support z).mpr h ((d.associated y z hz).isUnit_iff.mp hf)

private theorem split_at_point (a : LocalRing d.point) (ha : IsUnit (atGeneric d.point a)) :
    ∃ (m : ℕ) (v : (LocalRing d.point)ˣ),
      atGeneric d.point a = (d.coord d.point ^ m * atGenericUnit d.point v).val := by
  have := source_noetherian p W
  have ne : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact ha.ne_zero rfl
  have h := (d.support d.point).mpr (Set.mem_range_self _)
  obtain ⟨b,e,hb⟩ := (FiniteMultiplicity.of_not_isUnit h ne).exists_eq_pow_mul_and_not_dvd
  have u : IsUnit b := by
    by_contra bad
    apply hb
    rw [← Ideal.mem_span_singleton]
    have g : RingHom.ker (d.c.i.stalkMap (genericPoint d.c.D.Y)).hom =
        Ideal.span {d.sectionValue d.point} := d.inside _ _ (d.mem _)
    have := d.c.closed
    rw [← g,IsLocalRing.ker_eq_maximalIdeal (K := d.c.D.Y.functionField) _
      (d.c.i.stalkMap_surjective _)]
    exact bad
  refine ⟨multiplicity (d.sectionValue d.point) a,u.unit,?_⟩
  conv_lhs => rw [e]
  rw [map_mul,map_pow,show atGeneric d.point (d.sectionValue d.point) = _ from
    d.generic_eq _ _ (d.mem _),Units.val_mul,Units.val_pow_eq_pow_val]
  rfl

private theorem exponents (u : (LocalRing (genericPoint W.Y))ˣ) :
    ∃ m n : ℕ, UnitAt d.point (u * d.coord d.point ^ n / d.coord d.point ^ m) := by
  obtain ⟨a,b,ha,hb,e⟩ := local_fraction (genericPoint_specializes d.point) u.val u.isUnit
  obtain ⟨m,v,hv⟩ := d.split_at_point a ha
  obtain ⟨n,w,hw⟩ := d.split_at_point b hb
  have eq : d.coord d.point ^ m * atGenericUnit d.point v =
      u * (d.coord d.point ^ n * atGenericUnit d.point w) :=
    Units.ext (hv.symm.trans (e.trans (congrArg (u.val * ·) hw)))
  refine ⟨m,n,v/w,?_⟩
  rw [map_div,div_eq_div_iff_mul_eq_mul,mul_comm,eq,mul_assoc]

end Prime

private theorem copies_prod (d : Prime W) (n : ℕ) (A : List (Prime W)) (y : W.Y) :
    productAt (List.replicate n d ++ A) y = d.coord y ^ n * productAt A y := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,productAt,ih,pow_succ',mul_assoc]

private def CompatibleAt (W : Source p) (u : W.Y → (LocalRing (genericPoint W.Y))ˣ) :=
  ∀ z y : W.Y, z ⤳ y → UnitAt z (u z / u y)

private theorem descend_unit {u : W.Y → (LocalRing (genericPoint W.Y))ˣ}
    (hu : CompatibleAt W u) {z y : W.Y} (g : z ⤳ y) (hz : UnitAt z (u z)) :
    UnitAt z (u y) := by
  simpa using hz.div (hu z y g)

private theorem take_orders (ds : List (Prime W))
    (u : W.Y → (LocalRing (genericPoint W.Y))ˣ) (hu : CompatibleAt W u)
    (away : ∀ y : W.Y, (∀ d ∈ ds, y ∉ Set.range d.c.i) → UnitAt y (u y)) :
    ∃ A B : List (Prime W), ∀ y : W.Y, UnitAt y (u y * productAt B y / productAt A y) := by
  induction ds generalizing u with
  | nil =>
    exact ⟨[],[],fun y => by simpa [productAt] using away y (by simp)⟩
  | cons d ds ih =>
    obtain ⟨m,n,hm⟩ := d.exponents (u d.point)
    let r (y : W.Y) := u y * d.coord y ^ n / d.coord y ^ m
    have hr : CompatibleAt W r := by
      intro z y g
      have hz := g.mem_open (d.chart y).isOpen (d.mem y)
      have hc : UnitAt z (d.coord z / d.coord y) :=
        ⟨_,d.generic_frame y z hz⟩
      unfold r
      rw [div_div_div_comm,← div_mul_div_comm,← div_pow,← div_pow]
      exact ((hu z y g).mul (hc.pow n)).div (hc.pow m)
    have good (y : W.Y) (hs : ∀ c ∈ ds, y ∉ Set.range c.c.i) (hy : y ∉ Set.range d.c.i) :
        UnitAt y (r y) := by
      have h := d.unit_off hy
      have a := away y (by simpa using And.intro hy hs)
      exact (a.mul (h.pow n)).div (h.pow m)
    have step (y : W.Y) (hs : ∀ c ∈ ds, y ∉ Set.range c.c.i) : UnitAt y (r y) := by
      by_cases hy : y ∈ Set.range d.c.i
      · refine unit_across (d.at_point hy) (d.sectionValue y) ?_ (d.ker_eq hy) ?_
          (descend_unit hr (d.at_point hy) hm)
        · rw [show atGeneric y (d.sectionValue y) = _ from d.generic_eq _ _ (d.mem _)]
          exact (d.coord y).isUnit.ne_zero
        · intro z g h
          exact descend_unit hr g (good z (fun c hc => c.away g (hs c hc)) (d.avoid g h))
      · exact good y hs hy
    obtain ⟨A,B,h⟩ := ih r hr step
    refine ⟨List.replicate m d ++ A,List.replicate n d ++ B,fun y => ?_⟩
    rw [copies_prod,copies_prod,← mul_assoc,← div_mul_div_comm,← mul_div_assoc]
    exact h y

/-- 零点・極を覆うリストから、正しい重複度を持つ二つのリストを構成する。 -/
theorem factors_of_support (ds : List (Prime W)) (u : (LocalRing (genericPoint W.Y))ˣ)
    (away : ∀ y : W.Y, (∀ d ∈ ds, y ∉ Set.range d.c.i) → UnitAt y u) :
    ∃ A B : List (Prime W), Factors u A B := by
  have hu : CompatibleAt W (fun _ => u) := fun z _ _ => ⟨1,by simp⟩
  obtain ⟨A,B,h⟩ := take_orders ds _ hu away
  refine ⟨A,B,fun y => ?_⟩
  obtain ⟨v,hv⟩ := h y
  refine ⟨v,?_⟩
  rw [hv,div_mul_div_comm,mul_assoc,mul_comm (productAt B y),mul_div_cancel_right]

#print axioms factors_of_support

end H4.LM.LogModel
end
