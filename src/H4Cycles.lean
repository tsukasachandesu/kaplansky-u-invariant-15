import H4Generic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Topology.NoetherianSpace
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finsupp.Ext
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Norm.Defs
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! ## CycleSpread -/
section
/-!
# §7.1 一般ファイバーのサイクルの閉包

整スキーム X と X → S, V → S について
i : Spec F(X) ×[S] V ⟶ X ×[S] V を扱う。
i 自身が閉埋め込みであることは要求しない。スキームの各点を、
その閉包に被約構造を入れた既約閉部分スキームの一般点としてサイクルを表示する。

有限型の多様体を念頭に、有限和に限った主因子の表示を採用した。
消滅位数は 1 次元局所環での長さの差で与える。関係を満たす有限サイクルの集合から
直接商群を作るので、主因子を全ての有理関数に定義するための有限性は、
制限の全射性には不要である。別の Chow 群の構成との同値は扱わない。

参照 Stacks Project, 02MB（消滅位数）、02RW（有理同値）。
02RX の開部分スキームへの制限に対し、ここでは一般ファイバーへの制限を扱う。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

noncomputable section
namespace H4.Generic.Cycles

universe u
variable {S X V : Scheme.{u}} [IsIntegral X] (s : X ⟶ S) (v : V ⟶ S)

abbrev fiber := pullback (eta X ≫ s) v
abbrev total := pullback s v
abbrev incl : fiber s v ⟶ total s v := slice s v (eta X)

set_option backward.isDefEq.respectTransparency false in
/-- 一般ファイバーの包含は一般点の射の基底変換。 -/
theorem factorization : incl s v =
    (pullbackRightPullbackFstIso s v (eta X)).inv ≫ pullback.snd (eta X) (pullback.fst s v) := by
  apply pullback.hom_ext <;> simp [incl, slice, pullback.map]

instance incl_preimmersion : IsPreimmersion (incl s v) := by
  rw [factorization]
  infer_instance

/-- 一般ファイバー上の既約閉集合を全空間に広げると、逆像は元の集合になる。 -/
theorem close_irreducible {Z : Set (fiber s v)} (hir : IsIrreducible Z) (hc : IsClosed Z) :
    IsIrreducible (closure (incl s v '' Z)) ∧
      IsClosed (closure (incl s v '' Z)) ∧
      (incl s v) ⁻¹' closure (incl s v '' Z) = Z := by
  exact ⟨(hir.image _ (incl s v).continuous.continuousOn).closure, isClosed_closure,
    ((incl s v).isEmbedding.closure_eq_preimage_closure_image Z).symm.trans hc.closure_eq⟩

theorem close_point (y : fiber s v) :
    closure (incl s v '' closure {y}) = closure {incl s v y} :=
  (isGenericPoint_closure.image (incl s v).continuous).def.symm

set_option backward.isDefEq.respectTransparency false in
/-- 底の一般点の上にある点では、局所環のスペクトル全体が一般ファイバーを経由する。 -/
theorem factor_stalk (z : total s v) (hz : pullback.fst s v z = genericPoint X) :
    ∃ b : Spec ((total s v).presheaf.stalk z) ⟶ fiber s v,
      b ≫ incl s v = (total s v).fromSpecStalk z := by
  let p := pullback.fst s v
  let q := pullback.snd s v
  let t := (total s v).fromSpecStalk z
  let a := Spec.map (X.presheaf.stalkSpecializes (specializes_of_eq hz) ≫ p.stalkMap z)
  have ha : a ≫ eta X = t ≫ p := by
    unfold a eta
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hsq : a ≫ eta X ≫ s = (t ≫ q) ≫ v := by
    rw [← Category.assoc, ha, Category.assoc, Category.assoc, pullback.condition]
  let b := pullback.lift a (t ≫ q) hsq
  have hb : b ≫ incl s v = t := by
    apply pullback.hom_ext
    · simp [incl, slice, pullback.map, b, ha, p]
    · simp [incl, slice, pullback.map, b, q]
  exact ⟨b, hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- 全空間の点の底への像が一般点であることと、一般ファイバーに属することは同値。 -/
theorem mem_range_iff (z : total s v) :
    z ∈ Set.range (incl s v) ↔ pullback.fst s v z = genericPoint X := by
  constructor
  · rintro ⟨y, rfl⟩
    have he : incl s v ≫ pullback.fst s v = pullback.fst (eta X ≫ s) v ≫ eta X := by
      simp [incl, slice, pullback.map]
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
    have hr : (eta X) (pullback.fst (eta X ≫ s) v y) ∈ Set.range (X.fromSpecStalk (genericPoint X)) :=
      ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    exact (Specializes.antisymm hr ((genericPoint_spec X).specializes trivial)).eq
  · intro hz
    obtain ⟨b,hb⟩ := factor_stalk s v z hz
    refine ⟨b (IsLocalRing.closedPoint _), ?_⟩
    rw [← Scheme.Hom.comp_apply, hb]
    exact Scheme.fromSpecStalk_closedPoint

/-- 一般ファイバーに入る点の一般化はすべてそのファイバーに入る。 -/
theorem generalizations (y : fiber s v) (z : total s v) (h : z ⤳ incl s v y) :
    z ∈ Set.range (incl s v) := by
  have hy := (mem_range_iff s v _).mp (Set.mem_range_self y)
  have hz := h.map (pullback.fst s v).continuous
  rw [hy] at hz
  exact (mem_range_iff s v _).mpr (hz.antisymm (genericPoint_specializes _)).eq

theorem lt_iff {a b : fiber s v} : incl s v a < incl s v b ↔ a < b := by
  have hi := (incl s v).isEmbedding.toIsInducing
  exact and_congr hi.specializes_iff (not_congr hi.specializes_iff)

/-- 余次元は特殊化の順序に関する coheight。
一般化の鎖がすべて持ち上がるので閉包を取っても変わらない。 -/
theorem codim (y : fiber s v) : Order.coheight (incl s v y) = Order.coheight y := by
  refine (Order.coheight_eq_of_strictMono (incl s v) (fun _ _ h => (lt_iff s v).mpr h) ?_ y).symm
  intro a b hab
  obtain ⟨c, rfl⟩ := generalizations s v a b hab.le
  exact ⟨c, (lt_iff s v).mp hab, rfl⟩

theorem stalk_dim (y : fiber s v) :
    ringKrullDim ((total s v).presheaf.stalk (incl s v y)) =
    ringKrullDim ((fiber s v).presheaf.stalk y) := by
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, codim]

set_option backward.isDefEq.respectTransparency false in
/-- 一般ファイバーへの制限は当該点の局所環を変えない。 -/
theorem stalk_bijective (y : fiber s v) :
    Function.Bijective ((incl s v).stalkMap y).hom := by
  refine ⟨?_, (incl s v).stalkMap_surjective y⟩
  let z := incl s v y
  obtain ⟨b,hb⟩ := factor_stalk s v z ((mem_range_iff s v z).mp ⟨y, rfl⟩)
  have he : b (IsLocalRing.closedPoint _) = y := by
    apply (incl s v).isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hb]
    exact Scheme.fromSpecStalk_closedPoint
  have hbij : IsIso (Scheme.stalkClosedPointTo (b ≫ incl s v)) := by
    rw [hb, Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  rw [Scheme.stalkClosedPointTo_comp] at hbij
  have h := (ConcreteCategory.bijective_of_isIso
    ((incl s v).stalkMap (b (IsLocalRing.closedPoint _)) ≫ Scheme.stalkClosedPointTo b)).1
  rw [← he]
  intro a c e
  exact h (congrArg (Scheme.stalkClosedPointTo b).hom e)

/-- 余次元 1 の特殊化は両方向に保たれる。 -/
theorem covBy_iff {y x : fiber s v} :
    incl s v y ⋖ incl s v x ↔ y ⋖ x := by
  constructor
  · exact fun h => ⟨(lt_iff s v).mp h.1,
      fun _ hab hbc => h.2 ((lt_iff s v).mpr hab) ((lt_iff s v).mpr hbc)⟩
  · intro h
    refine ⟨(lt_iff s v).mpr h.1, ?_⟩
    intro z hyz hzx
    obtain ⟨t, rfl⟩ := generalizations s v y z hyz.le
    exact h.2 ((lt_iff s v).mp hyz) ((lt_iff s v).mp hzx)

/-- 有限個の点に整数係数を付けた全次数のサイクル。 -/
abbrev Cycle (T : Scheme.{u}) := T →₀ ℤ

def embedding : fiber s v ↪ total s v :=
  ⟨incl s v, (incl s v).isEmbedding.injective⟩

def restrict : Cycle (total s v) →+ Cycle (fiber s v) :=
  Finsupp.comapDomain.addMonoidHom (embedding s v).injective

def spread : Cycle (fiber s v) →+ Cycle (total s v) :=
  Finsupp.embDomain.addMonoidHom (embedding s v)

@[simp] theorem restrict_apply (z : Cycle (total s v)) (x : fiber s v) :
    restrict s v z x = z (incl s v x) := rfl

theorem spread_single (x : fiber s v) (m : ℤ) :
    spread s v (Finsupp.single x m) = Finsupp.single (incl s v x) m :=
  Finsupp.embDomain_single (embedding s v) x m

@[simp] theorem restrict_spread (z : Cycle (fiber s v)) : restrict s v (spread s v z) = z := by
  ext x
  exact Finsupp.embDomain_apply_self (embedding s v) z x

/-- 余次元を指定した場合にも同じ閉包が使える。 -/
def Homogeneous {T : Scheme.{u}} (k : ℕ) (z : Cycle T) : Prop :=
  ∀ x : T, z x ≠ 0 → Order.coheight x = k

theorem homogeneous_spread {k : ℕ} {z : Cycle (fiber s v)} (hz : Homogeneous k z) :
    Homogeneous k (spread s v z) := by
  intro x hx
  by_cases he : x ∈ Set.range (embedding s v)
  · obtain ⟨y, rfl⟩ := he
    change Order.coheight (incl s v y) = _
    rw [codim]
    apply hz
    exact fun hy => hx ((Finsupp.embDomain_apply_self (embedding s v) z y).trans hy)
  · exact (hx (Finsupp.embDomain_notin_range (embedding s v) z x he)).elim

theorem ker_restrict_iff (z : Cycle (total s v)) :
    restrict s v z = 0 ↔ ∀ x, pullback.fst s v x = genericPoint X → z x = 0 := by
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := (mem_range_iff s v x).mpr hx
    exact DFunLike.congr_fun h y
  · intro h
    ext x
    exact h _ ((mem_range_iff s v _).mp ⟨x, rfl⟩)

section Multiplicity

variable {T : Scheme.{u}}
abbrev LocalRing {W : Scheme.{u}} (x : W) := W.presheaf.stalk x

/-- x が y の一般化のときの O_{T,y} → O_{T,x}。 -/
abbrev germ {x y : T} (h : x ⤳ y) : LocalRing y →+* LocalRing x :=
  (T.presheaf.stalkSpecializes h).hom

/-- y における被約閉包 {x} の定義イデアル。 -/
def vanishing {x y : T} (h : x ⤳ y) : Ideal (LocalRing y) :=
  Ideal.comap (germ h) (IsLocalRing.maximalIdeal _)

/-- O_{T,y} / (I_{x,y} + (a)) の長さをイデアルの鎖の上限で書く。
I 以上のイデアルが O_{T,y}/I の部分加群に対応する。 -/
def colength {x y : T} (h : x ⤳ y) (a : LocalRing y) :=
  Order.coheight (vanishing h ⊔ Ideal.span {a})

/-- 局所環上の制限写像。 -/
abbrev rho (x : fiber s v) := ((incl s v).stalkMap x).hom

theorem natural {x y : fiber s v} (h : x ⤳ y) (a : LocalRing (incl s v y)) :
    rho s v x (germ (h.map (incl s v).continuous) a) = germ h (rho s v y a) :=
  (incl s v).stalkSpecializes_stalkMap_apply x y h a

theorem vanishing_comap {x y : fiber s v} (h : x ⤳ y) :
    Ideal.comap (rho s v y) (vanishing h) = vanishing (h.map (incl s v).continuous) := by
  ext a
  change (¬ IsUnit (germ h (rho s v y a))) ↔ (¬ IsUnit (germ (h.map (incl s v).continuous) a))
  rw [← natural, isUnit_map_iff]

theorem colength_eq {x y : fiber s v} (h : x ⤳ y) (a : LocalRing (incl s v y)) :
    colength h (rho s v y a) = colength (h.map (incl s v).continuous) a := by
  let e := (Ideal.relIsoOfBijective (rho s v y) (stalk_bijective s v y)).symm
  unfold colength
  rw [← Order.coheight_orderIso e (vanishing (h.map (incl s v).continuous) ⊔ Ideal.span {a})]
  change _ = Order.coheight (Ideal.map (rho s v y) _)
  rw [Ideal.map_sup, ← vanishing_comap, Ideal.map_comap_of_surjective _
    (stalk_bijective s v y).2, Ideal.map_span, Set.image_singleton]

end Multiplicity

section Principal

variable {T : Scheme.{u}}

/-- y が x の直後の特殊化のとき、x の剰余体で u = a/b を満たす表示と
その二つの長さの差を指定する。u は剰余体の非零元を表す局所環の単元。
参照 Stacks Project, 02MB（10.121.2）。 -/
def HasOrder {x y : T} (h : x ⤳ y) (u : LocalRing x) (r : ℤ) : Prop :=
  ∃ (a b : LocalRing y) (m n : ℕ),
    IsUnit (germ h a) ∧ IsUnit (germ h b) ∧
    germ h a - u * germ h b ∈ IsLocalRing.maximalIdeal (LocalRing x) ∧
    colength h a = m ∧ colength h b = n ∧ r = (m : ℤ) - n

/-- x の閉包上の非零有理関数から得る主因子を表す有限サイクル。 -/
def Principal (z : Cycle T) : Prop :=
  ∃ (x : T) (u : LocalRing x), IsUnit u ∧
    (∀ y, z y ≠ 0 → y ⋖ x) ∧
    ∀ (y : T) (h : y ⋖ x), HasOrder h.1.le u (z y)

theorem order_restrict {x y : fiber s v} (h : x ⤳ y)
    (u : LocalRing (incl s v x)) (r : ℤ)
    (hr : HasOrder (h.map (incl s v).continuous) u r) :
    HasOrder h (rho s v x u) r := by
  obtain ⟨a, b, m, n, ha, hb, he, hma, hnb, e⟩ := hr
  refine ⟨rho s v y a, rho s v y b, m, n, ?_, ?_, ?_,
    (colength_eq s v h a).trans hma, (colength_eq s v h b).trans hnb, e⟩
  · rw [← natural]
    exact ha.map (rho s v x)
  · rw [← natural]
    exact hb.map (rho s v x)
  · rw [← natural, ← natural, ← map_mul, ← map_sub]
    change ¬IsUnit (rho s v x _)
    rw [isUnit_map_iff]
    exact he

/-- 主因子を定める既約閉部分集合が一般ファイバーと交わらなければ像は 0。
交われば、その一般点は一般ファイバーに属し、像は主因子になる。 -/
theorem principal_restrict (z : Cycle (total s v)) (hz : Principal z) :
    restrict s v z = 0 ∨ Principal (restrict s v z) := by
  obtain ⟨x, u, hu, hs, he⟩ := hz
  by_cases hx : x ∈ Set.range (incl s v)
  · obtain ⟨x, rfl⟩ := hx
    refine Or.inr ⟨x, rho s v x u, hu.map _, ?_, ?_⟩
    · exact fun y hy => (covBy_iff s v).mp (hs (incl s v y) hy)
    · exact fun y h => order_restrict s v h.1.le u _
        (he (incl s v y) ((covBy_iff s v).mpr h))
  · left
    ext y
    by_contra hy
    exact hx (generalizations s v y x (hs (incl s v y) hy).1.le)

/-- 有理同値を生成する主因子と係数 m の倍数で割る。
m = 0 は整係数、m = 8 は命題 9 の係数。 -/
def relations (T : Scheme.{u}) (m : ℤ) : AddSubgroup (Cycle T) :=
  AddSubgroup.closure {z | Principal z ∨ ∃ w : Cycle T, z = m • w}

abbrev CH (T : Scheme.{u}) (m : ℤ) := (Cycle T) ⧸ relations T m

theorem respect (m : ℤ) :
    relations (total s v) m ≤ (relations (fiber s v) m).comap (restrict s v) := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change restrict s v z ∈ relations (fiber s v) m
  rcases hz with hp | ⟨w, rfl⟩
  · rcases principal_restrict s v z hp with hzero | hdiv
    · rw [hzero]
      exact (relations _ _).zero_mem
    · exact AddSubgroup.subset_closure (Or.inl hdiv)
  · exact AddSubgroup.subset_closure (Or.inr ⟨restrict s v w, map_zsmul _ _ _⟩)

/-- 有理同値を保つことから誘導される制限。 -/
def resCH (m : ℤ) : CH (total s v) m →+ CH (fiber s v) m :=
  QuotientAddGroup.map _ _ (restrict s v) (respect s v m)

theorem resCH_mk (m : ℤ) (z : Cycle (total s v)) :
    resCH s v m (QuotientAddGroup.mk z) = QuotientAddGroup.mk (restrict s v z) :=
  QuotientAddGroup.map_mk _ _ _ _ _

/-- 閉包はサイクル上で取り、商群上での切断の存在は使わない。 -/
theorem resCH_surjective (m : ℤ) : Function.Surjective (resCH s v m) := by
  intro y
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨QuotientAddGroup.mk (spread s v z), by rw [resCH_mk, restrict_spread]⟩

theorem resCH8_surjective : Function.Surjective (resCH s v 8) := resCH_surjective s v 8

end Principal

/-! ## 定義の照合と余次元別の全射性 -/
section Comparison
variable {T : Scheme.{u}}

/-- 商加群の部分加群の鎖で計算した長さとの一致。 -/
theorem colength_quotient {x y : T} (h : x ⤳ y) (a : LocalRing y) :
    (colength h a : WithBot ℕ∞) =
      Order.krullDim (Submodule (LocalRing y)
        ((LocalRing y) ⧸ (vanishing h ⊔ Ideal.span {a}))) := by
  unfold colength
  rw [Order.coheight_eq_krullDim_Ici]
  exact (Order.krullDim_eq_of_orderIso
    (Submodule.comapMkQRelIso (vanishing h ⊔ Ideal.span {a}))).symm

/-- 一般点 x の剰余体は閉包上の有理関数の体。 -/
abbrev kappa (x : T) := IsLocalRing.ResidueField (LocalRing x)

def toField {x y : T} (h : x ⤳ y) : LocalRing y →+* kappa x :=
  (IsLocalRing.residue _).comp (germ h)

theorem ker_field {x y : T} (h : x ⤳ y) :
    RingHom.ker (toField h) = vanishing h := by
  ext a
  rw [RingHom.mem_ker, toField, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
  rfl

/-- 剰余体内で直接分子と分母を指定した消滅位数。 -/
def FieldOrder {x y : T} (h : x ⤳ y) (f : kappa x) (r : ℤ) : Prop :=
  ∃ (a b : LocalRing y) (m n : ℕ),
    toField h a ≠ 0 ∧ toField h b ≠ 0 ∧ toField h a = f * toField h b ∧
    colength h a = m ∧ colength h b = n ∧ r = (m : ℤ) - n

theorem order_iff_field {x y : T} (h : x ⤳ y) (u : LocalRing x) (r : ℤ) :
    HasOrder h u r ↔ FieldOrder h (IsLocalRing.residue _ u) r := by
  simp only [HasOrder, FieldOrder, toField, RingHom.comp_apply,
    IsLocalRing.residue_ne_zero_iff_isUnit, ← IsLocalRing.residue_eq_zero_iff,
    map_sub, map_mul, sub_eq_zero]

/-- 主因子の定義が剰余体の元の持ち上げに依存しないことを確認する。 -/
theorem principal_iff_field (z : Cycle T) :
    Principal z ↔ ∃ (x : T) (f : kappa x), f ≠ 0 ∧
      (∀ y, z y ≠ 0 → y ⋖ x) ∧
      ∀ (y : T) (h : y ⋖ x), FieldOrder h.1.le f (z y) := by
  constructor
  · rintro ⟨x,u,hu,hs,he⟩
    exact ⟨x, IsLocalRing.residue _ u, (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu,
      hs, fun y h => (order_iff_field _ _ _).mp (he y h)⟩
  · rintro ⟨x,f,hf,hs,he⟩
    obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective f
    exact ⟨x, u, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hf,
      hs, fun y h => (order_iff_field _ _ _).mpr (he y h)⟩

/-- 係数の還元。 -/
theorem multiple_zero (m : ℤ) (c : CH T m) : m • c = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr ⟨z,rfl⟩)

/-- 余次元 k のサイクルで表せる類は、同じ余次元のサイクルで持ち上がる。 -/
theorem graded_surjective (m : ℤ) (k : ℕ) (c : CH (fiber s v) m)
    (hc : ∃ z : Cycle (fiber s v), Homogeneous k z ∧ QuotientAddGroup.mk z = c) :
    ∃ w : Cycle (total s v), Homogeneous k w ∧
      resCH s v m (QuotientAddGroup.mk w) = c := by
  obtain ⟨z, hz, rfl⟩ := hc
  exact ⟨spread s v z, homogeneous_spread s v hz, by rw [resCH_mk, restrict_spread]⟩

/-- 一般ファイバー上で 0 のサイクルの台は、底のある真閉集合の上にある。 -/
theorem vanishing_open (z : Cycle (total s v)) :
    restrict s v z = 0 ↔ ∃ U : X.Opens, genericPoint X ∈ U ∧
      ∀ w, pullback.fst s v w ∈ U → z w = 0 := by
  rw [ker_restrict_iff]
  constructor
  · intro h
    let D := ⋃ x ∈ (↑z.support : Set (total s v)), closure {pullback.fst s v x}
    have hD : IsClosed D := z.support.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closure)
    refine ⟨⟨Dᶜ,hD.isOpen_compl⟩, ?_, ?_⟩
    · intro hη
      obtain ⟨x,hx,hs⟩ := Set.mem_iUnion₂.mp hη
      have he := ((specializes_iff_mem_closure.mpr hs).antisymm
        (genericPoint_specializes _)).eq
      exact (Finsupp.mem_support_iff.mp hx) (h x he)
    · intro w hw
      by_contra hne
      exact hw (Set.mem_iUnion₂.mpr ⟨w, Finsupp.mem_support_iff.mpr hne,
        subset_closure (Set.mem_singleton _)⟩)
  · rintro ⟨U,hη,hU⟩ w hw
    exact hU w (by rw [hw]; exact hη)

end Comparison

/-! ## 一般ファイバーと局所化

次の局所化の主張だけに主因子の存在と有限性を用いる。
上の制限写像の構成と全射性には不要である。
-/

/-- 任意の既約閉集合と非零有理関数に対して、対応する主因子が
有限サイクルとして存在するという条件。 -/
def FiniteDivisors (T : Scheme.{u}) : Prop :=
  ∀ (x : T) (u : LocalRing x), IsUnit u → ∃ z : Cycle T,
    (∀ y, z y ≠ 0 → y ⋖ x) ∧ ∀ (y : T) (h : y ⋖ x), HasOrder h.1.le u (z y)

section Finiteness
open TopologicalSpace
variable {T : Scheme.{u}}

/-- x を含む開集合の外にある、x の余次元 1 の特殊化は有限個。 -/
theorem finite_boundary [NoetherianSpace T] (x : T) (U : T.Opens) (hx : x ∈ U) :
    {y : T | y ⋖ x ∧ y ∉ U}.Finite := by
  let D := closure ({x} : Set T) ∩ (U : Set T)ᶜ
  have hc : IsClosed D := isClosed_closure.inter U.isOpen.isClosed_compl
  obtain ⟨L,hL,hcL,hiL,eL⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  refine (hL.dependent_image (fun Z hZ => (hiL Z hZ).genericPoint)).subset ?_
  rintro y ⟨hy, ho⟩
  have hD : y ∈ D := ⟨specializes_iff_mem_closure.mp hy.1.le, ho⟩
  rw [eL] at hD
  obtain ⟨Z,hZ,hyZ⟩ := Set.mem_sUnion.mp hD
  refine ⟨Z,hZ,?_⟩
  let z := (hiL Z hZ).genericPoint
  have hz : IsGenericPoint z Z := (hiL Z hZ).isGenericPoint_genericPoint (hcL Z hZ)
  have hzD : z ∈ D := by rw [eL]; exact Set.mem_sUnion.mpr ⟨Z,hZ,hz.mem⟩
  have hyz : y ≤ z := hz.specializes hyZ
  have hzx : z < x := ⟨specializes_iff_mem_closure.mpr hzD.1,
    fun h => hzD.2 (Specializes.mem_open h U.isOpen hx)⟩
  have hyz' : y ⤳ z := by
    by_contra h
    exact hy.2 (show y < z from ⟨hyz,h⟩) hzx
  exact (Specializes.antisymm hyz hyz').eq

theorem germ_of_section {x y : T} (h : x ⤳ y) {U : T.Opens} (hy : y ∈ U) (a : Γ(T,U)) :
    germ h (T.presheaf.germ U y hy a) = T.presheaf.germ U x (h.mem_open U.isOpen hy) a :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (T.presheaf.germ_stalkSpecializes hy h)) a

/-- 局所環の元は、特殊化した点の局所環の元の分数で表せる。 -/
theorem local_fraction {x y : T} (h : x ⤳ y) (u : LocalRing x) (hu : IsUnit u) :
    ∃ a b : LocalRing y, IsUnit (germ h a) ∧ IsUnit (germ h b) ∧
      germ h a = u * germ h b := by
  obtain ⟨_,⟨U,hU,rfl⟩,hy,_⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have hx := h.mem_open U.isOpen hy
  let p := hU.primeIdealOf ⟨x,hx⟩
  letI : Algebra Γ(T,U) (LocalRing x) := (T.presheaf.germ U x hx).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨x,hx⟩
  obtain ⟨⟨a,b⟩, he⟩ := IsLocalization.surj p.asIdeal.primeCompl u
  have hb : IsUnit (T.presheaf.germ U x hx b.val) :=
    IsLocalization.map_units (T.presheaf.stalk x) b
  have hae : T.presheaf.germ U x hx a = u * T.presheaf.germ U x hx b.val := he.symm
  refine ⟨T.presheaf.germ U y hy a, T.presheaf.germ U y hy b.val, ?_⟩
  rw [germ_of_section, germ_of_section]
  exact ⟨hae.symm ▸ hu.mul hb, hb, hae⟩

theorem order_zero_of_unit {x y : T} (h : x ⤳ y) (a : LocalRing y) (ha : IsUnit a) :
    HasOrder h (germ h a) 0 := by
  refine ⟨a,1,0,0,ha.map _,by simp,by simp,?_,?_,by simp⟩
  · simp [colength, Ideal.span_singleton_eq_top.mpr ha]
  · simp [colength]

/-- 局所的な有限長性のみを入力とする。有理関数が単元となる開近傍では
消滅位数を零と取れるので、台の有限性はネーター性から従う。 -/
theorem finiteDivisors_of_colength [NoetherianSpace T]
    (hfin : ∀ (x y : T) (h : y ⋖ x) (a : LocalRing y), IsUnit (germ h.1.le a) →
      ∃ m : ℕ, colength h.1.le a = m) : FiniteDivisors T := by
  classical
  intro x u hu
  obtain ⟨U,hx,a,ha⟩ := T.presheaf.exists_germ_eq u
  let W := T.basicOpen (U := U) a
  have hxW : x ∈ W := (T.mem_basicOpen a x hx).mpr (ha.symm ▸ hu)
  have data (y : T) : ∃ r : ℤ, (r ≠ 0 → y ⋖ x ∧ y ∉ W) ∧
      (∀ h : y ⋖ x, HasOrder h.1.le u r) := by
    by_cases h : y ⋖ x
    · by_cases hy : y ∈ W
      · refine ⟨0, by simp, fun h' => ?_⟩
        have hyU := T.basicOpen_le a hy
        have he : germ h'.1.le (T.presheaf.germ U y hyU a) = u :=
          (germ_of_section h'.1.le hyU a).trans ha
        rw [← he]
        exact order_zero_of_unit _ _ ((T.mem_basicOpen a y hyU).mp hy)
      · obtain ⟨b,c,hb,hc,he⟩ := local_fraction h.1.le u hu
        obtain ⟨m,hm⟩ := hfin x y h b hb
        obtain ⟨n,hn⟩ := hfin x y h c hc
        exact ⟨(m : ℤ) - n, fun _ => ⟨h,hy⟩,
          fun _ => ⟨b,c,m,n,hb,hc,by rw [he, sub_self]; exact Ideal.zero_mem _,hm,hn,rfl⟩⟩
    · exact ⟨0, by simp, fun h' => (h h').elim⟩
  choose f hf using data
  have fs : (Function.support f).Finite :=
    (finite_boundary x W hxW).subset (fun y hy => (hf y).1 hy)
  exact ⟨Finsupp.ofSupportFinite f fs, fun y hy => ((hf y).1 hy).1, fun y => (hf y).2⟩

end Finiteness

theorem order_lift {x y : fiber s v} (h : x ⤳ y)
    (u : LocalRing (incl s v x)) (r : ℤ)
    (hr : HasOrder h (rho s v x u) r) :
    HasOrder (h.map (incl s v).continuous) u r := by
  obtain ⟨a, b, m, n, ha, hb, he, hma, hnb, e⟩ := hr
  obtain ⟨a, rfl⟩ := (stalk_bijective s v y).2 a
  obtain ⟨b, rfl⟩ := (stalk_bijective s v y).2 b
  refine ⟨a, b, m, n, ?_, ?_, ?_,
    (colength_eq s v h a).symm.trans hma, (colength_eq s v h b).symm.trans hnb, e⟩
  · rw [← isUnit_map_iff (rho s v x), natural]
    exact ha
  · rw [← isUnit_map_iff (rho s v x), natural]
    exact hb
  · change ¬IsUnit _
    rw [← isUnit_map_iff (rho s v x), map_sub, map_mul, natural, natural]
    exact he

theorem spread_outside (z : Cycle (fiber s v)) (x : total s v)
    (hx : x ∉ Set.range (incl s v)) : spread s v z x = 0 :=
  Finsupp.embDomain_notin_range (embedding s v) z x hx

/-- 閉包上の有理関数の主因子をとる。一般ファイバー以外の成分は残してよい。 -/
theorem principal_lift (hfin : FiniteDivisors (total s v))
    (z : Cycle (fiber s v)) (hz : Principal z) :
    ∃ w : Cycle (total s v), Principal w ∧ restrict s v w = z := by
  obtain ⟨x, u, hu, hs, he⟩ := hz
  obtain ⟨a, rfl⟩ := (stalk_bijective s v x).2 u
  have ha := (isUnit_map_iff (rho s v x) a).mp hu
  obtain ⟨w, hws, hwe⟩ := hfin _ _ ha
  let d := spread s v (z - restrict s v w) + w
  have heq : restrict s v d = z := by
    unfold d
    rw [map_add, restrict_spread, sub_add_cancel]
  have h_in (y : fiber s v) : d (incl s v y) = z y := DFunLike.congr_fun heq y
  have h_out (y : total s v) (hy : y ∉ Set.range (incl s v)) : d y = w y := by
    unfold d
    rw [Finsupp.add_apply, spread_outside _ _ _ _ hy, zero_add]
  refine ⟨d, ⟨incl s v x, a, ha, ?_, ?_⟩, heq⟩
  · intro y hy
    by_cases hy' : y ∈ Set.range (incl s v)
    · obtain ⟨y, rfl⟩ := hy'
      rw [h_in] at hy
      exact (covBy_iff s v).mpr (hs y hy)
    · rw [h_out y hy'] at hy
      exact hws y hy
  · intro y hy
    by_cases hy' : y ∈ Set.range (incl s v)
    · obtain ⟨y, rfl⟩ := hy'
      rw [h_in]
      have h := (covBy_iff s v).mp hy
      exact order_lift s v h.1.le a _ (he y h)
    · rw [h_out y hy']
      exact hwe y hy

theorem relations_image (hfin : FiniteDivisors (total s v)) (m : ℤ) :
    (relations (total s v) m).map (restrict s v) = relations (fiber s v) m := by
  apply le_antisymm
  · exact AddSubgroup.map_le_iff_le_comap.mpr (respect s v m)
  · apply (AddSubgroup.closure_le _).mpr
    intro z hz
    rcases hz with hp | ⟨w, rfl⟩
    · obtain ⟨w, hw, h⟩ := principal_lift s v hfin z hp
      exact AddSubgroup.mem_map.mpr ⟨w, AddSubgroup.subset_closure (Or.inl hw), h⟩
    · exact AddSubgroup.mem_map.mpr ⟨m • spread s v w,
        AddSubgroup.subset_closure (Or.inr ⟨spread s v w, rfl⟩),
        by rw [map_zsmul, restrict_spread]⟩

/-- 補題 7 で用いる局所化の形。一般ファイバーで消える類は、底の
真閉集合の上に台を持つサイクルで表せる。 -/
theorem localization (hfin : FiniteDivisors (total s v)) (m : ℤ) (c : CH (total s v) m) :
    resCH s v m c = 0 ↔
      ∃ (z : Cycle (total s v)) (U : X.Opens), QuotientAddGroup.mk z = c ∧
        genericPoint X ∈ U ∧ ∀ w, pullback.fst s v w ∈ U → z w = 0 := by
  constructor
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [resCH_mk, QuotientAddGroup.eq_zero_iff, ← relations_image s v hfin m]
    intro hz
    obtain ⟨w,hw,he⟩ := AddSubgroup.mem_map.mp hz
    obtain ⟨U, hu, hs⟩ := (vanishing_open s v (z-w)).mp (by rw [map_sub, he, sub_self])
    refine ⟨z - w, U, ?_, hu, hs⟩
    rw [QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff w).mpr hw, sub_zero]
  · rintro ⟨z, U, rfl, hu, hs⟩
    rw [resCH_mk, (vanishing_open s v z).mpr ⟨U, hu, hs⟩]
    rfl

/-- 特殊化後の群が上のサイクル表示と両立する場合、全射性は結論になる。
`e`, `e'` は加法的形式群則と Chow 群の比較同型に対応する。 -/
theorem surjective_of_compare {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (g : A →+ B) (e : A ≃+ CH (total s v) 8) (e' : B ≃+ CH (fiber s v) 8)
    (compat : ∀ x, e' (g x) = resCH s v 8 (e x)) :
    Function.Surjective g := by
  intro y
  obtain ⟨z, hz⟩ := resCH8_surjective s v (e' y)
  exact ⟨e.symm z, e'.injective (by rw [compat, AddEquiv.apply_symm_apply, hz])⟩

/-- §7.1 の持ち上げ。Chow 群の全射性は仮定から除かれている。 -/
theorem lift_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (vA : A →+ A) (vB : B →+ B)
    (comm : ∀ x, f (vA x) = vB (f x)) (nil : ∀ y, vB (vB (vB y)) = 0)
    (a : A →+ CH (total s v) 8) (b : B →+ CH (fiber s v) 8)
    (square : ∀ x, b (f x) = resCH s v 8 (a x))
    (onto : Function.Surjective a) (ker : ∀ y, b y = 0 → ∃ z, y = vB z) :
    Function.Surjective f :=
  (Lift.ofChow vA vB comm nil a b (resCH s v 8) square onto (resCH8_surjective s v) ker).surj

end H4.Generic.Cycles
end
end

/-! ## ChowDegree -/
section
/-!
# 余次元を固定した Chow 群と係数の還元

余次元 k の有限サイクルで表される類を、全次数の群の部分群として扱う。
係数を法 m に還元する写像の核は、主因子と m 倍のサイクルが生成する
部分群を直接調べて計算する。
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles

/-- 余次元 k のサイクルで表される類の部分群。 -/
def degree (T : Scheme.{0}) (m : ℤ) (k : ℕ) : AddSubgroup (CH T m) where
  carrier := {c | ∃ z : Cycle T, Homogeneous k z ∧ QuotientAddGroup.mk z = c}
  zero_mem' := ⟨0, fun _ h => (h rfl).elim, QuotientAddGroup.mk_zero _⟩
  add_mem' := by
    rintro _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨z+w, ?_, QuotientAddGroup.mk_add _ _ _⟩
    intro x h
    by_cases h₁ : z x = 0
    · apply hw x
      intro h₂
      exact h (by rw [Finsupp.add_apply, h₁, h₂, zero_add])
    · exact hz x h₁
  neg_mem' := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨-z, ?_, QuotientAddGroup.mk_neg _ _⟩
    intro x h
    exact hz x (fun he => h (by rw [Finsupp.neg_apply, he, neg_zero]))

section Restriction
variable {S X V : Scheme.{0}} [IsIntegral X] (s : X ⟶ S) (v : V ⟶ S)

theorem homogeneous_restrict {k : ℕ} {z : Cycle (total s v)} (hz : Homogeneous k z) :
    Homogeneous k (restrict s v z) := by
  intro x h
  rw [← codim s v x]
  exact hz _ h

/-- 一般ファイバーへの制限を余次元 k の部分群に制限する。 -/
def resDegree (m : ℤ) (k : ℕ) :
    degree (total s v) m k →+ degree (fiber s v) m k :=
  ((resCH s v m).domRestrict (degree (total s v) m k)).codRestrict (degree (fiber s v) m k) (by
    rintro ⟨c,hc⟩
    obtain ⟨z,hz,rfl⟩ := hc
    exact ⟨restrict s v z, homogeneous_restrict s v hz, (resCH_mk s v m z).symm⟩)

@[simp] theorem resDegree_val (m : ℤ) (k : ℕ) (c : degree (total s v) m k) :
    (resDegree s v m k c).val = resCH s v m c.val := rfl

theorem resDegree_surjective (m : ℤ) (k : ℕ) :
    Function.Surjective (resDegree s v m k) := by
  intro c
  obtain ⟨z,hz,h⟩ := graded_surjective s v m k c.val c.property
  exact ⟨⟨QuotientAddGroup.mk z,z,hz,rfl⟩, Subtype.ext h⟩

end Restriction

variable {T : Scheme.{0}}

theorem relations_zero_le (m : ℤ) : relations T 0 ≤ relations T m := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  rcases hz with hp | ⟨w,rfl⟩
  · exact AddSubgroup.subset_closure (Or.inl hp)
  · rw [zero_smul]
    exact (relations T m).zero_mem

/-- 法 m の関係式は整係数の関係式と m 倍のサイクルの和で表せる。 -/
theorem relations_iff (m : ℤ) (z : Cycle T) :
    z ∈ relations T m ↔ ∃ y : Cycle T, z - m • y ∈ relations T 0 := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem z hz =>
      rcases hz with hp | ⟨w,rfl⟩
      · exact ⟨0, by rw [smul_zero,sub_zero]; exact AddSubgroup.subset_closure (Or.inl hp)⟩
      · exact ⟨w, by rw [sub_self]; exact (relations T 0).zero_mem⟩
    | zero => exact ⟨0, by rw [smul_zero,sub_self]; exact (relations T 0).zero_mem⟩
    | add z w _ _ hz hw =>
      obtain ⟨a,ha⟩ := hz
      obtain ⟨b,hb⟩ := hw
      refine ⟨a+b, ?_⟩
      rw [zsmul_add, ← sub_add_sub_comm]
      exact (relations T 0).add_mem ha hb
    | neg z _ hz =>
      obtain ⟨a,ha⟩ := hz
      refine ⟨-a, ?_⟩
      rw [zsmul_neg, neg_sub_neg, ← neg_sub]
      exact (relations T 0).neg_mem ha
  · rintro ⟨y,hy⟩
    have hmy : m • y ∈ relations T m :=
      AddSubgroup.subset_closure (Or.inr ⟨y,rfl⟩)
    simpa only [sub_add_cancel] using
      (relations T m).add_mem (relations_zero_le m hy) hmy

/-- 整係数の類を法 m に還元する。 -/
def reduce (m : ℤ) : CH T 0 →+ CH T m :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (relations_zero_le m)

@[simp] theorem reduce_mk (m : ℤ) (z : Cycle T) :
    reduce m (QuotientAddGroup.mk z) = QuotientAddGroup.mk z := rfl

theorem reduce_surjective (m : ℤ) : Function.Surjective (reduce (T := T) m) := by
  intro c
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective c
  exact ⟨QuotientAddGroup.mk z, rfl⟩

theorem reduce_exact (m : ℤ) (x : CH T 0) :
    reduce m x = 0 ↔ ∃ y, x = m • y := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [reduce_mk, QuotientAddGroup.eq_zero_iff, relations_iff]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨QuotientAddGroup.mk w, ?_⟩
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_iff_sub_mem]
    exact hw
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_iff_sub_mem] at hy
    exact ⟨w,hy⟩

end H4.Generic.Cycles
end
end

/-! ## ChowProduct -/
section
/-! # Products and operations on the cycle quotient
A symmetric table on pairs of generic points needs just one test on
principal divisors. For Tor-independent proper intersections the length
of the quotient by the sum of the two ideals gives the local rule.
We do not impose this rule for improper intersections.
-/
noncomputable section
open AlgebraicGeometry
namespace H4.Generic.Cycles.Product
variable {X Y : Scheme.{0}} {m : ℤ}

def cl (m : ℤ) : Cycle X →+ CH X m := QuotientAddGroup.mk' _
def prime (m : ℤ) (x : X) : CH X m := cl m (Finsupp.single x 1)

theorem cl_single (x : X) (n : ℤ) :
    cl m (Finsupp.single x n) = n • prime m x := by
  unfold prime
  rw [← map_zsmul, Finsupp.smul_single, zsmul_eq_mul, mul_one, Int.cast_id]

theorem cl_surj (m : ℤ) : Function.Surjective (cl (X := X) m) :=
  QuotientAddGroup.mk_surjective

theorem cl_principal (m : ℤ) {z : Cycle X} (hz : Principal z) : cl m z = 0 :=
  (QuotientAddGroup.eq_zero_iff z).2 (AddSubgroup.subset_closure (Or.inl hz))

section Extend
variable {A : Type*} [AddCommGroup A]

def linear (g : X → A) : Cycle X →+ A :=
  Finsupp.liftAddHom fun x =>
    { toFun := fun n : ℤ => n • g x
      map_zero' := zero_smul _ _
      map_add' := fun i j => add_smul i j (g x) }

@[simp] theorem linear_single (g : X → A) (x : X) (n : ℤ) :
    linear g (Finsupp.single x n) = n • g x := by
  unfold linear
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem ext_prime {f g : CH X m →+ A}
    (h : ∀ x : X, f (prime m x) = g (prime m x)) : f = g := by
  have he : f.comp (cl m) = g.comp (cl m) := by
    apply Finsupp.addHom_ext
    intro x n
    simp only [AddMonoidHom.comp_apply, cl_single, map_zsmul, h]
  apply AddMonoidHom.ext
  intro c
  obtain ⟨z,rfl⟩ := cl_surj m c
  exact DFunLike.congr_fun he z

def Kills (g : X → A) : Prop := ∀ z : Cycle X, Principal z → linear g z = 0

def descend (g : X → A) (kill : Kills g) (torsion : ∀ a : A, m • a = 0) :
    CH X m →+ A :=
  QuotientAddGroup.lift (relations X m) (linear g) (by
    apply (AddSubgroup.closure_le _).2
    intro z hz
    change linear g z = 0
    rcases hz with hp | ⟨w,rfl⟩
    · exact kill _ hp
    · rw [map_zsmul, torsion])

@[simp] theorem descend_prime (g : X → A) (kill : Kills g)
    (tor : ∀ a : A, m • a = 0) (x : X) :
    descend g kill tor (prime m x) = g x := by
  change linear g (Finsupp.single x 1) = _
  rw [linear_single, one_smul]

theorem eval_linear {B : Type*} [AddCommGroup B] (l : A →+ B) (g : X → A) (z : Cycle X) :
    l (linear g z) = linear (fun x => l (g x)) z := by
  have he : l.comp (linear g) = linear (fun x => l (g x)) := by
    apply Finsupp.addHom_ext
    intro x n
    simp only [AddMonoidHom.comp_apply, linear_single, map_zsmul]
  exact DFunLike.congr_fun he z
end Extend

def LengthMeet (x y : X) (z : Cycle X) : Prop :=
  (∀ t, z t ≠ 0 → (x ⤳ t) ∧ (y ⤳ t) ∧
    Order.coheight t = Order.coheight x + Order.coheight y) ∧
  ∀ (t : X) (h : x ⤳ t) (k : y ⤳ t), Order.coheight t =
    Order.coheight x + Order.coheight y →
    ∃ n : ℕ, Order.coheight (vanishing h ⊔ vanishing k) = n ∧ z t = (n : ℤ)

theorem LengthMeet.symm {x y : X} {z : Cycle X} (h : LengthMeet x y z) :
    LengthMeet y x z := by
  constructor
  · intro t ht
    obtain ⟨hx,hy,he⟩ := h.1 t ht
    exact ⟨hy,hx,by rw [he,add_comm]⟩
  · intro t hy hx ht
    rw [add_comm] at ht
    obtain ⟨n,hn,hz⟩ := h.2 t hx hy ht
    exact ⟨n,by rw [sup_comm,hn],hz⟩

theorem LengthMeet.unique {x y : X} {z w : Cycle X}
    (h : LengthMeet x y z) (k : LengthMeet x y w) : z = w := by
  ext t
  by_cases hs : (x ⤳ t) ∧ (y ⤳ t) ∧ Order.coheight t = Order.coheight x + Order.coheight y
  · obtain ⟨i,hi,he⟩ := h.2 t hs.1 hs.2.1 hs.2.2
    obtain ⟨j,hj,hf⟩ := k.2 t hs.1 hs.2.1 hs.2.2
    have hij : i = j := by exact_mod_cast (hi.symm.trans hj)
    rw [he,hf,hij]
  · exact (not_not.mp (mt (h.1 t) hs)).trans (not_not.mp (mt (k.1 t) hs)).symm

structure Table (X : Scheme.{0}) (m : ℤ) where
  entry : X → X → CH X m
  swap : ∀ x y, entry x y = entry y x
  principal : ∀ x, Kills (entry x)

namespace Table
variable (t : Table X m)
def row (x : X) : CH X m →+ CH X m :=
  descend (t.entry x) (t.principal x) (multiple_zero m)

@[simp] theorem row_prime (x y : X) : t.row x (prime m y) = t.entry x y :=
  descend_prime _ _ _ _

theorem cols : Kills t.row := by
  intro z hz
  apply ext_prime
  intro x
  let ev : (CH X m →+ CH X m) →+ CH X m :=
    { toFun := fun f => f (prime m x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (linear t.row z) = 0
  rw [eval_linear]
  have he : (fun y => ev (t.row y)) = t.entry x := by
    funext y
    exact (t.row_prime y x).trans (t.swap y x)
  rw [he]
  exact t.principal x z hz

def meet : CH X m →+ CH X m →+ CH X m :=
  descend t.row t.cols (fun f => by
    apply AddMonoidHom.ext
    intro a
    change m • f a = 0
    exact multiple_zero m _)

@[simp] theorem meet_prime (x y : X) :
    t.meet (prime m x) (prime m y) = t.entry x y := by
  unfold meet
  rw [descend_prime, row_prime]

theorem comm (a b : CH X m) : t.meet a b = t.meet b a := by
  have h : t.meet = t.meet.flip := by
    apply ext_prime
    intro x
    apply ext_prime
    intro y
    exact (t.meet_prime x y).trans ((t.swap x y).trans (t.meet_prime y x).symm)
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- In characteristic two the diagonal of a symmetric bilinear map is additive.
On codimension d this is the candidate top operation Sq^d. -/
def square (u : Table X 2) : CH X 2 →+ CH X 2 where
  toFun a := u.meet a a
  map_zero' := by rw [map_zero]
  map_add' a b := by
    simp only [map_add, AddMonoidHom.add_apply]
    have h : u.meet a b + u.meet a b = 0 := by
      simpa only [show (2:ℤ) = ((2:ℕ):ℤ) by decide, natCast_zsmul, two_smul] using
        multiple_zero 2 (u.meet a b)
    rw [u.comm b a, add_assoc, ← add_assoc (u.meet a b), h, zero_add]

theorem square_prime (u : Table X 2) (x : X) : u.square (prime 2 x) = u.entry x x :=
  u.meet_prime x x
end Table
end H4.Generic.Cycles.Product
end
end

/-! ## CurveProduct -/
section
/-!
# Intersection and squares in dimension at most one

On an integral curve the fundamental class is the unit, and the product
of two classes of positive codimension vanishes. These two rules
determine all products. We construct the pairing directly on the
quotient by principal divisors. The square-zero extension below works
on any integral scheme as a formula, but only the dimension ≤ 1 case
is asserted to compute all intersections.
-/
noncomputable section
open AlgebraicGeometry
namespace H4.Generic.Cycles.Product

variable {X : Scheme.{0}} {m : ℤ}

theorem on_primes {P : CH X m → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (n : ℤ) a, P a → P (n • a)) (hp : ∀ x : X, P (prime m x)) (a : CH X m) :
    P a := by
  obtain ⟨z,rfl⟩ := cl_surj m a
  induction z using Finsupp.induction with
  | zero => rwa [map_zero]
  | single_add x n z _ _ ih =>
    rw [map_add,cl_single]
    exact hadd _ _ (hsmul _ _ (hp _)) ih

theorem Table.zsmul_left (t : Table X m) (n : ℤ) (a b : CH X m) :
    t.meet (n • a) b = n • t.meet a b := map_zsmul (t.meet.flip b) n a

theorem Table.assoc_of_primes (t : Table X m)
    (hp : ∀ x y z : X, t.meet (t.entry x y) (prime m z) = t.meet (prime m x) (t.entry y z))
    (a b c : CH X m) : t.meet (t.meet a b) c = t.meet a (t.meet b c) := by
  induction a using on_primes with
  | h0 => simp
  | hadd a b _ _ => simp_all only [map_add, AddMonoidHom.add_apply]
  | hsmul n a ih => rw [t.zsmul_left n a b, t.zsmul_left, t.zsmul_left, ih]
  | hp x =>
    induction b using on_primes with
    | h0 => simp
    | hadd a b _ _ => simp_all only [map_add, AddMonoidHom.add_apply]
    | hsmul n a ih => rw [map_zsmul (t.meet (prime m x)), t.zsmul_left, t.zsmul_left, map_zsmul, ih]
    | hp y =>
      induction c using on_primes with
      | h0 => simp
      | hadd a b _ _ => simp_all only [map_add]
      | hsmul n a _ => simp_all only [map_zsmul]
      | hp z => rw [t.meet_prime,t.meet_prime, hp]

namespace Curve
open scoped Classical
variable [IsIntegral X]

theorem principal_generic {z : Cycle X} (hz : Principal z) : z (genericPoint X) = 0 := by
  obtain ⟨x,_,_,hs,_⟩ := hz
  by_contra he
  exact (hs _ he).1.not_ge (genericPoint_specializes _)

theorem generic_height : Order.coheight (genericPoint X) = 0 := by
  apply Order.coheight_eq_zero.mpr
  exact fun _ _ => genericPoint_specializes _

def basic (m : ℤ) (x y : X) : CH X m :=
  if x = genericPoint X then prime m y else
  if y = genericPoint X then prime m x else 0

theorem basic_swap (m : ℤ) (x y : X) : basic m x y = basic m y x := by
  by_cases h : x = genericPoint X <;> by_cases e : y = genericPoint X <;> simp [basic,h,e]

/-- The dimension bound prevents using a truncated formula as the whole
product on a higher dimensional scheme. -/
def table (X : Scheme.{0}) [IsIntegral X] (_hd : Order.krullDim X ≤ 1) (m : ℤ) :
    Table X m where
  entry := basic m
  swap := basic_swap m
  principal x z hz := by
    by_cases hx : x = genericPoint X
    · have h : linear (basic m x) = cl m := by
        apply Finsupp.addHom_ext
        intro y n
        simp only [linear_single, cl_single, basic, if_pos hx]
      rw [h,cl_principal _ hz]
    · have h : ∀ w : Cycle X, linear (basic m x) w = w (genericPoint X) • prime m x := by
        intro w
        induction w using Finsupp.induction with
        | zero => simp
        | single_add y n w _ _ ih =>
          rw [map_add, linear_single, ih, Finsupp.add_apply,add_zsmul]
          by_cases hy : y = genericPoint X <;> simp [basic,hx,hy]
      rw [h,principal_generic hz,zero_zsmul]

variable (hd : Order.krullDim X ≤ 1)

theorem unital (a : CH X m) :
    (table X hd m).meet (prime m (genericPoint X)) a = a := by
  have e : (table X hd m).meet (prime m (genericPoint X)) = AddMonoidHom.id _ := by
    apply ext_prime
    intro x
    rw [Table.meet_prime]
    exact if_pos rfl
  rw [e]
  rfl

theorem assoc (a b c : CH X m) :
    (table X hd m).meet ((table X hd m).meet a b) c =
      (table X hd m).meet a ((table X hd m).meet b c) := by
  apply Table.assoc_of_primes
  intro x y z
  by_cases hx : x = genericPoint X <;> by_cases hy : y = genericPoint X <;>
    by_cases hz : z = genericPoint X <;>
    simp [table,basic,hx,hy,hz,Table.meet_prime]

theorem point_product (x y : X) (hx : x ≠ genericPoint X) (hy : y ≠ genericPoint X) :
    (table X hd m).meet (prime m x) (prime m y) = 0 := by
  rw [Table.meet_prime]
  simp [table,basic,hx,hy]

/-- Positive codimension classes on a curve have square zero, even
before reducing coefficients. -/
theorem positive_product {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : degree X m i) (b : degree X m j) :
    (table X hd m).meet a.val b.val = 0 := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  obtain ⟨z,hz,rfl⟩ := ha
  obtain ⟨w,hw,rfl⟩ := hb
  change (table X hd m).meet (cl m z) (cl m w) = 0
  have aux {k : ℕ} (hk : 0 < k) {u : Cycle X} (hu : Homogeneous k u) (x : X)
      (hx : x ∈ u.support) : x ≠ genericPoint X := by
    rintro rfl
    have he := hu _ (Finsupp.mem_support_iff.mp hx)
    rw [generic_height] at he
    exact hk.ne (by exact_mod_cast he)
  have sum_cl (u : Cycle X) : cl m u = ∑ x ∈ u.support, u x • prime m x := by
    conv_lhs => rw [← Finsupp.sum_single u]
    simp only [Finsupp.sum, map_sum, cl_single]
  rw [sum_cl z,sum_cl w,map_sum]
  apply Finset.sum_eq_zero
  intro y hy
  rw [map_zsmul, Table.comm, map_sum]
  suffices (∑ x ∈ z.support, (table X hd m).meet (prime m y) (z x • prime m x)) = 0 by
    rw [this,smul_zero]
  apply Finset.sum_eq_zero
  intro x hx
  rw [map_zsmul, point_product hd y x (aux hj hw y hy) (aux hi hz x hx),smul_zero]

/-- All positive squares vanish on smooth curves by degree and instability. -/
def sq (X : Scheme.{0}) [IsIntegral X] (_hd : Order.krullDim X ≤ 1) (i : ℕ) :
    CH X 2 →+ CH X 2 := if i = 0 then AddMonoidHom.id _ else 0

theorem cartan (n : ℕ) (a b : CH X 2) :
    sq X hd n ((table X hd 2).meet a b) =
    ∑ i ∈ Finset.range (n+1), (table X hd 2).meet (sq X hd i a) (sq X hd (n-i) b) := by
  cases n with
  | zero => simp [sq]
  | succ n =>
    rw [sq, if_neg (Nat.succ_ne_zero _), AddMonoidHom.zero_apply]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i = 0 <;> simp [sq,h]

theorem top_one (a : degree X 2 1) :
    sq X hd 1 a.val = (table X hd 2).square a.val := by
  exact (positive_product hd (by decide) (by decide) a a).symm

end Curve
end H4.Generic.Cycles.Product
end
end

/-! ## ChowGrading -/
section
/-! # Projection to a fixed codimension
For finite type schemes over a field with equidimensional components
one expects a saturated specialization to raise codimension by one.
Only equality of these codimensions over a fixed point is used here.
-/
open AlgebraicGeometry
noncomputable section
namespace H4.Generic.Cycles
open scoped Classical
variable {X : Scheme.{0}}

/-- Equicodimensionality of branches of a prime divisor. -/
def UniformCovers (X : Scheme.{0}) : Prop :=
  ∀ x y z : X, y ⋖ x → z ⋖ x → Order.coheight y = Order.coheight z

theorem uniform_of_dimension_formula
    (h : ∀ x y : X, y ⋖ x → Order.coheight y = Order.coheight x + 1) :
    UniformCovers X := by
  intro x y z a b
  rw [h x y a, h x z b]

def part (k : ℕ) : Cycle X →+ Cycle X :=
  Finsupp.filterAddHom (fun x => Order.coheight x = k)

theorem part_apply (k : ℕ) (z : Cycle X) (x : X) :
    part k z x = if Order.coheight x = k then z x else 0 := rfl

theorem part_homogeneous (k : ℕ) (z : Cycle X) : Homogeneous k (part k z) := by
  intro x hx
  by_contra hn
  exact hx (by rw [part_apply,if_neg hn])

theorem part_fix {k : ℕ} {z : Cycle X} (h : Homogeneous k z) : part k z = z := by
  ext x
  rw [part_apply]
  by_cases e : z x = 0
  · simp [e]
  · exact if_pos (h x e)

theorem part_principal (h : UniformCovers X) (k : ℕ) (z : Cycle X) (hz : Principal z) :
    part k z = 0 ∨ part k z = z := by
  obtain ⟨x,_,_,hs,_⟩ := hz
  by_cases hy : ∃ y, y ⋖ x ∧ Order.coheight y = k
  · obtain ⟨y,hy,e⟩ := hy
    exact Or.inr (part_fix (fun t ht => (h x t y (hs t ht) hy).trans e))
  · left
    ext t
    rw [part_apply,Finsupp.zero_apply]
    split
    · rename_i he
      exact not_not.mp (fun ht => hy ⟨t,hs t ht,he⟩)
    · rfl

def projectCH (h : UniformCovers X) (m : ℤ) (k : ℕ) : CH X m →+ CH X m :=
  QuotientAddGroup.map _ _ (part k) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change part k z ∈ relations X m
    rcases hz with hp | ⟨w,rfl⟩
    · rcases part_principal h k z hp with he|he
      · rw [he]; exact (relations X m).zero_mem
      · rw [he]; exact AddSubgroup.subset_closure (Or.inl hp)
    · exact AddSubgroup.subset_closure (Or.inr ⟨part k w,map_zsmul _ _ _⟩))

theorem projectCH_mk (h : UniformCovers X) (m : ℤ) (k : ℕ) (z : Cycle X) :
    projectCH h m k (QuotientAddGroup.mk z) = QuotientAddGroup.mk (part k z) := rfl

theorem projectCH_mem (h : UniformCovers X) (m : ℤ) (k : ℕ) (a : CH X m) :
    projectCH h m k a ∈ degree X m k := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective a
  exact ⟨part k z,part_homogeneous k z,rfl⟩

theorem projectCH_fix (h : UniformCovers X) {m : ℤ} {k : ℕ}
    {a : CH X m} (ha : a ∈ degree X m k) : projectCH h m k a = a := by
  obtain ⟨z,hz,rfl⟩ := ha
  rw [projectCH_mk,part_fix hz]

theorem reduce_exact_degree (h : UniformCovers X) (m : ℤ) {k : ℕ}
    (a : CH X 0) (ha : a ∈ degree X 0 k) :
    reduce m a = 0 ↔ ∃ b : CH X 0, b ∈ degree X 0 k ∧ a = m • b := by
  rw [reduce_exact]
  constructor
  · rintro ⟨b,e⟩
    exact ⟨projectCH h 0 k b, projectCH_mem h 0 k b,
      by rw [← map_zsmul, ← e, projectCH_fix h ha]⟩
  · rintro ⟨b,_,e⟩
    exact ⟨b,e⟩

theorem half_in_degree (h : UniformCovers X) {k : ℕ} {a : CH X 0}
    (ha : a ∈ degree X 0 k) (he : ∃ b, a = b + b) :
    ∃ b : degree X 0 k, a = b.val + b.val := by
  obtain ⟨b,hb⟩ := he
  exact ⟨⟨projectCH h 0 k b, projectCH_mem h 0 k b⟩,
    by change a = projectCH h 0 k b + projectCH h 0 k b
       rw [← map_add, ← hb,projectCH_fix h ha]⟩

end H4.Generic.Cycles
end
end

/-! ## ProperPush -/
section
/-!
# 剰余体の拡大次数によるサイクルの固有押し出し

スキームの点 x はその被約閉包を表す。有限和のサイクルに対し
[κ(x) : κ(f(x))] を係数とし、無限次拡大では 0 を用いる。
体上有限型の場合の次元落ちに対応する規約である。
点ごとの式と合成則は任意の射について成立する。固有射では
点の閉包の像がその像の閉包に一致することも確認する。

Chow 群への降下は、主因子が有理同値で 0 に移るかどうかに帰着する。
この条件を任意の固有射に対して証明したとはしていない。
Stacks Project, Tags 02R3, 0AZJ.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles

universe u

section FieldDegree
variable {K L M : Type u} [Field K] [Field L] [Field M]

/-- 体準同型を明示して拡大次数をとる。 -/
def fieldDegree (i : K →+* L) : ℕ :=
  letI := i.toAlgebra
  Module.finrank K L

theorem fieldDegree_comp (i : K →+* L) (j : L →+* M) :
    fieldDegree (j.comp i) = fieldDegree i * fieldDegree j := by
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := (j.comp i).toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  exact (Module.finrank_mul_finrank K L M).symm

theorem fieldDegree_one_of_surjective (i : K →+* L) (h : Function.Surjective i) :
    fieldDegree i = 1 := by
  letI := i.toAlgebra
  exact Module.finrank_of_bijective_algebraMap (R := K) (S := L) ⟨i.injective,h⟩

theorem fieldDegree_pos_iff (i : K →+* L) :
    0 < fieldDegree i ↔ i.Finite := by
  letI := i.toAlgebra
  change 0 < Module.finrank K L ↔ Module.Finite K L
  exact ⟨Module.finite_of_finrank_pos, fun h => (Module.finrank_pos_iff_of_free K L).mpr inferInstance⟩

end FieldDegree

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- 被約閉包の一般点における剰余体の次数。 -/
def residueDegree (x : X) : ℕ :=
  fieldDegree (f.residueFieldMap x).hom

theorem residueDegree_comp (x : X) :
    residueDegree (f ≫ g) x = residueDegree g (f x) * residueDegree f x := by
  unfold residueDegree
  rw [Scheme.residueFieldMap_comp]
  exact fieldDegree_comp (g.residueFieldMap (f x)).hom (f.residueFieldMap x).hom

@[simp] theorem residueDegree_id (x : X) : residueDegree (𝟙 X) x = 1 := by
  unfold residueDegree
  rw [Scheme.residueFieldMap_id]
  exact fieldDegree_one_of_surjective _ (fun a => ⟨a,rfl⟩)

theorem residueDegree_zero_iff (x : X) :
    residueDegree f x = 0 ↔ ¬ (f.residueFieldMap x).hom.Finite := by
  rw [← fieldDegree_pos_iff, Nat.not_lt, Nat.le_zero]
  rfl

/-- 茎上の全射から剰余体の全射を導く。 -/
theorem residueDegree_one [SurjectiveOnStalks f] (x : X) :
    residueDegree f x = 1 := by
  apply fieldDegree_one_of_surjective
  intro u
  obtain ⟨a,rfl⟩ := X.residue_surjective x u
  obtain ⟨b,rfl⟩ := f.stalkMap_surjective x a
  exact ⟨Y.residue (f x) b,rfl⟩

/-- 固有射では右辺が実際に閉集合の像となる。 -/
theorem proper_image_closure [IsProper f] (x : X) :
    f '' closure ({x} : Set X) = closure {f x} := by
  have he : closure {f x} = closure (f '' closure ({x} : Set X)) :=
    (isGenericPoint_closure.image f.continuous).def
  exact ((f.isClosedMap _ isClosed_closure).closure_eq).symm.trans he.symm

/-- 剰余体の次数を掛けてから、像の一致する成分を足す。 -/
def pushCycle : Cycle X →+ Cycle Y :=
  Finsupp.liftAddHom fun x =>
    (Finsupp.singleAddHom (f x)).comp (AddMonoidHom.mulLeft (residueDegree f x : ℤ))

@[simp] theorem pushCycle_single (x : X) (n : ℤ) :
    pushCycle f (Finsupp.single x n) = Finsupp.single (f x) ((residueDegree f x : ℤ) * n) := by
  unfold pushCycle
  rw [Finsupp.liftAddHom_apply_single]
  rfl

/-- 一つの点の上にある全成分を、剰余体の次数を重みとして足す。 -/
theorem pushCycle_coeff (z : Cycle X) (y : Y) [DecidableEq Y] :
    pushCycle f z y = ∑ x ∈ z.support,
      if f x = y then (residueDegree f x : ℤ) * z x else 0 := by
  rw [pushCycle, Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro x _
  change Finsupp.single (f x) ((residueDegree f x : ℤ) * z x) y = _
  rw [Finsupp.single_apply]

theorem pushCycle_infinite (x : X) (h : ¬ (f.residueFieldMap x).hom.Finite) (n : ℤ) :
    pushCycle f (Finsupp.single x n) = 0 := by
  rw [pushCycle_single, (residueDegree_zero_iff f x).mpr h]
  simp

theorem pushCycle_id : pushCycle (𝟙 X) = AddMonoidHom.id (Cycle X) := by
  apply Finsupp.addHom_ext
  intro x n
  rw [pushCycle_single, residueDegree_id, Nat.cast_one, one_mul]
  rfl

theorem pushCycle_comp : pushCycle (f ≫ g) = (pushCycle g).comp (pushCycle f) := by
  apply Finsupp.addHom_ext
  intro x n
  rw [AddMonoidHom.comp_apply, pushCycle_single, pushCycle_single, pushCycle_single,
    residueDegree_comp, Nat.cast_mul, mul_assoc]
  rfl

theorem pushCycle_closed_hom [IsClosedImmersion f] :
    pushCycle f = Finsupp.mapDomain.addMonoidHom f := by
  apply Finsupp.addHom_ext
  intro x n
  rw [pushCycle_single, residueDegree_one, Nat.cast_one, one_mul]
  exact Finsupp.mapDomain_single.symm

theorem pushCycle_closed [IsClosedImmersion f] (z : Cycle X) :
    pushCycle f z = Finsupp.mapDomain f z :=
  DFunLike.congr_fun (pushCycle_closed_hom f) z

/-- 射影に切断があれば、切断に沿って押した任意のサイクルが元に戻る。 -/
theorem pushCycle_section (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (z : Cycle Y) :
    pushCycle f (pushCycle s z) = z := by
  rw [← AddMonoidHom.comp_apply, ← pushCycle_comp, hs, pushCycle_id]
  rfl

/-- 原稿 §4 の T の一般点での議論。κ(y) 値の点の存在だけでよく、
y の閉包全体に切断を延長する必要はない。 -/
theorem lift_residue_degree_one (y : Y) (t : Spec (Y.residueField y) ⟶ X)
    (ht : t ≫ f = Y.fromSpecResidueField y) :
    ∃ x : X, f x = y ∧ residueDegree f x = 1 := by
  let p : Spec (Y.residueField y) := default
  refine ⟨t p, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ht, Scheme.fromSpecResidueField_apply]
  · apply Nat.eq_one_of_dvd_one
    refine ⟨residueDegree t p, ?_⟩
    rw [← residueDegree_comp, ht, residueDegree_one]

/-- T の一般点を持ち上げた点の被約閉包 J に対し f_*[J] = [T]。 -/
theorem pushCycle_of_residue_point [IsProper f] (y : Y)
    (t : Spec (Y.residueField y) ⟶ X) (ht : t ≫ f = Y.fromSpecResidueField y) :
    ∃ x : X, f '' closure ({x} : Set X) = closure {y} ∧
      ∀ n : ℤ, pushCycle f (Finsupp.single x n) = Finsupp.single y n := by
  obtain ⟨x, hx, hd⟩ := lift_residue_degree_one f y t ht
  refine ⟨x, ?_, ?_⟩
  · rw [proper_image_closure, hx]
  · intro n
    rw [pushCycle_single, hd, Nat.cast_one, one_mul, hx]

/-- 有理同値で零になることを主因子だけで検査する条件。 -/
def DivisorCriterion : Prop :=
  ∀ z : Cycle X, Principal z → pushCycle f z ∈ relations Y 0

/-- x の被約閉包上の有理関数 u が定める主因子。 -/
def DivisorAt (x : X) (u : kappa x) (z : Cycle X) : Prop :=
  u ≠ 0 ∧ (∀ y, z y ≠ 0 → y ⋖ x) ∧
    ∀ (y : X) (h : y ⋖ x), FieldOrder h.1.le u (z y)

/-- 剰余体写像に沿った体ノルム。下記のノルム公式では有限次拡大にのみ適用する。 -/
def residueNorm (x : X) (u : kappa x) : kappa (f x) :=
  letI := (f.residueFieldMap x).hom.toAlgebra
  Algebra.norm (Y.residueField (f x)) (S := X.residueField x) u

/-- ノルム公式と次元落ちの場合の消滅を入力に一般の降下を行う。
参照 Stacks Project, Tags 02RS, 02S2。 -/
theorem divisorCriterion_of_norm
    (finiteCase : ∀ (x : X) (u : kappa x) (z : Cycle X), DivisorAt x u z →
      (f.residueFieldMap x).hom.Finite →
      DivisorAt (f x) (residueNorm f x u) (pushCycle f z))
    (dropCase : ∀ (x : X) (u : kappa x) (z : Cycle X), DivisorAt x u z →
      ¬ (f.residueFieldMap x).hom.Finite → pushCycle f z = 0) :
    DivisorCriterion f := by
  intro z hz
  obtain ⟨x,u,hu⟩ := (principal_iff_field z).mp hz
  by_cases h : (f.residueFieldMap x).hom.Finite
  · exact AddSubgroup.subset_closure (Or.inl ((principal_iff_field _).mpr
      ⟨f x, residueNorm f x u, finiteCase x u z hu h⟩))
  · rw [dropCase x u z hu h]
    exact (relations Y 0).zero_mem

/-- 真の特殊化がないスキームには零以外の主因子がない。
この場合、任意の射について降下の条件が成立する。 -/
theorem divisorCriterion_noSpecialization (h : ∀ x y : X, ¬ y ⋖ x) :
    DivisorCriterion f := by
  rintro z ⟨x, u, hu, hs, _⟩
  have e : z = 0 := by
    ext y
    exact not_ne_iff.mp (fun hy => h x y (hs y hy))
  rw [e, map_zero]
  exact (relations Y 0).zero_mem

theorem DivisorCriterion.respect (h : DivisorCriterion f) (m : ℤ) :
    relations X m ≤ (relations Y m).comap (pushCycle f) := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change pushCycle f z ∈ relations Y m
  rcases hz with hp | ⟨w,rfl⟩
  · have le : relations Y 0 ≤ relations Y m := by
      apply (AddSubgroup.closure_le _).mpr
      intro w hw
      rcases hw with hdiv | ⟨a,rfl⟩
      · exact AddSubgroup.subset_closure (Or.inl hdiv)
      · rw [zero_smul]
        exact (relations Y m).zero_mem
    exact le (h z hp)
  · exact AddSubgroup.subset_closure (Or.inr ⟨pushCycle f w, map_zsmul _ _ _⟩)

theorem DivisorCriterion.comp (hf : DivisorCriterion f) (hg : DivisorCriterion g) :
    DivisorCriterion (f ≫ g) := by
  intro z hz
  rw [pushCycle_comp, AddMonoidHom.comp_apply]
  exact hg.respect g 0 (hf z hz)

theorem divisorCriterion_id : DivisorCriterion (𝟙 X) := by
  intro z hz
  rw [pushCycle_id, AddMonoidHom.id_apply]
  exact AddSubgroup.subset_closure (Or.inl hz)

/-- 固有射への適用。整係数の主因子に対する条件で全ての係数を同時に扱う。 -/
def properPush [IsProper f] (hf : DivisorCriterion f) (m : ℤ) : CH X m →+ CH Y m :=
  QuotientAddGroup.map _ _ (pushCycle f) (hf.respect f m)

theorem properPush_mk [IsProper f] (hf : DivisorCriterion f) (m : ℤ) (z : Cycle X) :
    properPush f hf m (QuotientAddGroup.mk z) = QuotientAddGroup.mk (pushCycle f z) :=
  QuotientAddGroup.map_mk _ _ _ _ _

/-- 主因子の検査は整係数の押し出しの存在の必要十分条件である。 -/
theorem divisorCriterion_iff [IsProper f] :
    DivisorCriterion f ↔ ∃ p : CH X 0 →+ CH Y 0, ∀ z : Cycle X,
      p (QuotientAddGroup.mk z) = QuotientAddGroup.mk (pushCycle f z) := by
  constructor
  · exact fun h => ⟨properPush f h 0, properPush_mk f h 0⟩
  · rintro ⟨p,hp⟩ z hz
    have e : (QuotientAddGroup.mk z : CH X 0) = 0 :=
      (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.subset_closure (Or.inl hz))
    rw [← QuotientAddGroup.eq_zero_iff, ← hp, e, map_zero]

theorem properPush_single [IsProper f] (hf : DivisorCriterion f) (m : ℤ) (x : X) :
    properPush f hf m (QuotientAddGroup.mk (Finsupp.single x 1)) =
      (residueDegree f x : ℤ) • (QuotientAddGroup.mk (Finsupp.single (f x) 1) : CH Y m) := by
  rw [properPush_mk, pushCycle_single, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single,
    zsmul_eq_mul, Int.cast_id]

theorem properPush_of_residue_point [IsProper f] (hf : DivisorCriterion f) (y : Y)
    (t : Spec (Y.residueField y) ⟶ X) (ht : t ≫ f = Y.fromSpecResidueField y) :
    ∃ x : X, f x = y ∧ ∀ m : ℤ,
      properPush f hf m (QuotientAddGroup.mk (Finsupp.single x 1)) =
      QuotientAddGroup.mk (Finsupp.single y 1) := by
  obtain ⟨x, hx, hd⟩ := lift_residue_degree_one f y t ht
  refine ⟨x, hx, fun m => ?_⟩
  rw [properPush_mk, pushCycle_single, hd, Nat.cast_one, one_mul, hx]

theorem properPush_comp [IsProper f] [IsProper g] (hf : DivisorCriterion f)
    (hg : DivisorCriterion g) (m : ℤ) :
    properPush (f ≫ g) (hf.comp f g hg) m =
      (properPush g hg m).comp (properPush f hf m) := by
  apply AddMonoidHom.ext
  intro c
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [AddMonoidHom.comp_apply, properPush_mk, properPush_mk, properPush_mk, pushCycle_comp]
  rfl

theorem properPush_id (m : ℤ) : properPush (𝟙 X) divisorCriterion_id m =
    AddMonoidHom.id (CH X m) := by
  apply AddMonoidHom.ext
  intro c
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [properPush_mk, pushCycle_id]
  rfl

theorem properPush_section [IsProper f] (hf : DivisorCriterion f)
    (s : Y ⟶ X) [IsProper s] (hs : DivisorCriterion s) (e : s ≫ f = 𝟙 Y)
    (m : ℤ) (c : CH Y m) :
    properPush f hf m (properPush s hs m c) = c := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [properPush_mk, properPush_mk, pushCycle_section f s e]

/-- 係数を還元してから押しても、押してから還元しても等しい。 -/
theorem properPush_reduce {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    (hf : DivisorCriterion f) (m : ℤ) (c : CH X 0) :
    properPush f hf m (reduce m c) = reduce m (properPush f hf 0 c) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [reduce_mk, properPush_mk, properPush_mk, reduce_mk]

end H4.Generic.Cycles
end
end

/-! ## PointDegree -/
section
/-!
# 体のスペクトルの Chow 群と次数

整係数の CH(Spec K) ≃ ℤ を構成する。固有射の押し出しで定まる次数は
点上では剰余体の拡大次数、有限体拡大 L/K のスペクトルの間では [L:K] 倍である。
後者には主因子に関する仮定が不要である。参照 Stacks Project, Tag 0AZ0.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles

universe u
variable (K : Type u) [Field K]

abbrev fieldSpec := Spec (CommRingCat.of K)

theorem fieldSpec_relations : relations (fieldSpec K) 0 = ⊥ := by
  apply le_bot_iff.mp
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change z = 0
  rcases hz with ⟨x,u,_,hs,_⟩ | ⟨w,rfl⟩
  · apply Finsupp.ext
    intro y
    exact not_ne_iff.mp (fun hy => (hs y hy).1.ne (Subsingleton.elim _ _))
  · exact zero_smul _ _

def fieldSpecEval : CH (fieldSpec K) 0 →+ ℤ :=
  QuotientAddGroup.lift (relations (fieldSpec K) 0)
    (Finsupp.applyAddHom default) (by rw [fieldSpec_relations]; exact bot_le)

/-- 一点のスペクトルではその点の係数だけを読む。 -/
def fieldSpecEquiv : CH (fieldSpec K) 0 ≃+ ℤ where
  toFun := fieldSpecEval K
  invFun n := QuotientAddGroup.mk (Finsupp.single default n)
  left_inv c := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective c
    change QuotientAddGroup.mk (Finsupp.single default (z default)) = _
    apply congrArg QuotientAddGroup.mk
    apply Finsupp.ext
    intro x
    rw [Subsingleton.elim x default, Finsupp.single_eq_same]
  right_inv n := by
    change Finsupp.single (default : fieldSpec K) n default = n
    rw [Finsupp.single_eq_same]
  map_add' := map_add (fieldSpecEval K)

@[simp] theorem fieldSpecEquiv_mk (z : Cycle (fieldSpec K)) :
    fieldSpecEquiv K (QuotientAddGroup.mk z) = z default := rfl

variable {K} {L : Type u} [Field L] {X : Scheme.{u}}

/-- 固有スキームの閉点がちょうど正の次数の点である。 -/
theorem residueDegree_pos_iff_closed (f : X ⟶ fieldSpec K) [IsProper f] (x : X) :
    0 < residueDegree f x ↔ IsClosed ({x} : Set X) := by
  haveI : IsClosedImmersion ((fieldSpec K).fromSpecResidueField (f x)) :=
    isClosed_singleton_iff_isClosedImmersion.mp isClosed_singleton
  rw [residueDegree, fieldDegree_pos_iff, ← IsFinite.SpecMap_iff (f.residueFieldMap x),
    ← IsFinite.comp_iff (g := (fieldSpec K).fromSpecResidueField (f x)),
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    IsFinite.iff_isProper_and_isAffineHom, and_iff_left (by infer_instance), IsProper.comp_iff]
  constructor
  · intro h
    rw [← Scheme.range_fromSpecResidueField]
    exact (X.fromSpecResidueField x).isClosedMap.isClosed_range
  · intro h
    haveI := isClosed_singleton_iff_isClosedImmersion.mp h
    infer_instance

/-- スペクトルへの固有押し出しとしての次数。
正次元の成分は剰余体の拡大が無限次であれば消える。 -/
def cycleDegree (f : X ⟶ fieldSpec K) [IsProper f] (hf : DivisorCriterion f) :
    CH X 0 →+ ℤ :=
  (fieldSpecEquiv K).toAddMonoidHom.comp (properPush f hf 0)

theorem cycleDegree_single (f : X ⟶ fieldSpec K) [IsProper f] (hf : DivisorCriterion f)
    (x : X) (n : ℤ) :
    cycleDegree f hf (QuotientAddGroup.mk (Finsupp.single x n)) =
      (residueDegree f x : ℤ) * n := by
  change fieldSpecEquiv K (properPush f hf 0 _) = _
  rw [properPush_mk, pushCycle_single, fieldSpecEquiv_mk, Subsingleton.elim (f x) default,
    Finsupp.single_eq_same]

theorem cycleDegree_sum (f : X ⟶ fieldSpec K) [IsProper f] (hf : DivisorCriterion f)
    (z : Cycle X) :
    cycleDegree f hf (QuotientAddGroup.mk z) =
      ∑ x ∈ z.support, (residueDegree f x : ℤ) * z x := by
  change fieldSpecEquiv K (properPush f hf 0 _) = _
  rw [properPush_mk, fieldSpecEquiv_mk, pushCycle, Finsupp.liftAddHom_apply, Finsupp.sum,
    Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro x _
  change Finsupp.single (f x) ((residueDegree f x : ℤ) * z x) default = _
  rw [Subsingleton.elim (f x) default, Finsupp.single_eq_same]

/-- 整除性を閉点の剰余体の次数からサイクルの次数へ移す。 -/
theorem cycleDegree_dvd (f : X ⟶ fieldSpec K) [IsProper f] (hf : DivisorCriterion f)
    (d : ℤ) (hd : ∀ x : X, IsClosed ({x} : Set X) →
      d ∣ (residueDegree f x : ℤ)) (c : CH X 0) : d ∣ cycleDegree f hf c := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [cycleDegree_sum]
  apply Finset.dvd_sum
  intro x _
  apply dvd_mul_of_dvd_left
  by_cases h : 0 < residueDegree f x
  · exact hd x ((residueDegree_pos_iff_closed f x).mp h)
  · rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero]
    exact dvd_zero d

section Modulus
variable {k : Type} [Field k] {T : Scheme.{0}} (p : T ⟶ fieldSpec k) [IsProper p]
    (hp : DivisorCriterion p) (m : ℤ)

/-- 法 m の押し出しの消滅を整係数の次数の整除性で判定する。 -/
theorem properPush_reduce_eq_zero_iff (c : CH T 0) :
    properPush p hp m (reduce m c) = 0 ↔ m ∣ cycleDegree p hp c := by
  rw [properPush_reduce, reduce_exact]
  change _ ↔ m ∣ fieldSpecEquiv k (properPush p hp 0 c)
  constructor
  · rintro ⟨y,e⟩
    refine ⟨fieldSpecEquiv k y,?_⟩
    rw [e, map_zsmul, zsmul_eq_mul, Int.cast_id]
  · rintro ⟨n,e⟩
    refine ⟨(fieldSpecEquiv k).symm n, (fieldSpecEquiv k).injective ?_⟩
    rw [map_zsmul, AddEquiv.apply_symm_apply, zsmul_eq_mul, Int.cast_id, e]

/-- とくに m = 2 の場合、閉点の次数がすべて偶数であることが
法 2 の Chow 群の押し出しが零写像であるための必要十分条件である。 -/
theorem properPush_zero_iff_closed_degree :
    properPush p hp m = 0 ↔ ∀ x : T, IsClosed ({x} : Set T) → m ∣ (residueDegree p x : ℤ) := by
  constructor
  · intro h x _
    have hd := (properPush_reduce_eq_zero_iff p hp m
      (QuotientAddGroup.mk (Finsupp.single x 1))).mp (by rw [h]; rfl)
    rwa [cycleDegree_single, mul_one] at hd
  · intro h
    apply AddMonoidHom.ext
    intro c
    obtain ⟨a,rfl⟩ := reduce_surjective m c
    exact (properPush_reduce_eq_zero_iff p hp m a).mpr (cycleDegree_dvd p hp m h a)
end Modulus

/-- Spec K の剰余体への標準写像。 -/
def specEval (x : fieldSpec K) : K →+* (fieldSpec K).residueField x :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (fieldSpec K).Γevaluation x).hom

theorem specEval_surjective (x : fieldSpec K) : Function.Surjective (specEval x) := by
  obtain rfl : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  unfold specEval Scheme.Γevaluation Scheme.evaluation fieldSpec
  rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
  exact ((Spec (.of K)).residue_surjective _).comp
    (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (.of K)).inv).2

theorem residueDegree_specMap (i : K →+* L) (x : fieldSpec L) :
    residueDegree (Spec.map (CommRingCat.ofHom i)) x = fieldDegree i := by
  let f := Spec.map (CommRingCat.ofHom i)
  have h : (f.residueFieldMap x).hom.comp (specEval (f x)) = (specEval x).comp i := by
    unfold specEval
    rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Γevaluation_naturality,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, CommRingCat.hom_comp]
    rfl
  have e := congrArg fieldDegree h
  rw [fieldDegree_comp, fieldDegree_comp,
    fieldDegree_one_of_surjective _ (specEval_surjective (f x)),
    fieldDegree_one_of_surjective _ (specEval_surjective x), one_mul, mul_one] at e
  exact e

theorem fieldSpec_criterion (f : fieldSpec K ⟶ X) : DivisorCriterion f :=
  divisorCriterion_noSpecialization f (fun x y h => h.1.ne (Subsingleton.elim y x))

/-- 有限拡大に対応する固有射については、主因子の条件も有限性からの固有性も内部で処理する。 -/
def extensionPush (i : K →+* L) (hi : i.Finite) :
    CH (fieldSpec L) 0 →+ CH (fieldSpec K) 0 :=
  let f := Spec.map (CommRingCat.ofHom i)
  letI : AlgebraicGeometry.IsFinite f := (IsFinite.SpecMap_iff _).mpr hi
  properPush f (fieldSpec_criterion f) 0

theorem extensionPush_formula (i : K →+* L) (hi : i.Finite) (c : CH (fieldSpec L) 0) :
    fieldSpecEquiv K (extensionPush i hi c) =
      (fieldDegree i : ℤ) * fieldSpecEquiv L c := by
  let f := Spec.map (CommRingCat.ofHom i)
  letI : AlgebraicGeometry.IsFinite f := (IsFinite.SpecMap_iff _).mpr hi
  obtain ⟨n, rfl⟩ := (fieldSpecEquiv L).symm.surjective c
  rw [AddEquiv.apply_symm_apply]
  change cycleDegree f (fieldSpec_criterion f)
    (QuotientAddGroup.mk (Finsupp.single default n)) = _
  rw [cycleDegree_single, residueDegree_specMap]

end H4.Generic.Cycles
end
end

/-! ## ClosedPush -/
section
/-!
# 閉埋め込みの固有押し出し

スキームの閉埋め込みに対して、有限サイクルの押し出しが各主因子を
主因子に写すことを示す。被約閉包の局所環における長さを比較するため、
茎の全射によるイデアルの対応を使う。体のノルム公式や、一般の固有射が
有理同値を保つという命題は用いない。係数 m = 0 は整係数を表す。

参照 Stacks Project, Tags 02R3, 02RS, 02RW.
-/

open CategoryTheory AlgebraicGeometry Topology

noncomputable section
namespace H4.Generic.Cycles

universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]

/-- 全射によるイデアルの逆像で、上のイデアルの鎖の長さは変わらない。 -/
theorem closed_coheight_comap {R S : Type*} [CommRing R] [CommRing S]
    (p : R →+* S) (hp : Function.Surjective p) (J : Ideal S) :
    Order.coheight (Ideal.comap p J) = Order.coheight J := by
  let e := Ideal.orderEmbeddingOfSurjective p hp
  refine (Order.coheight_eq_of_strictMono e e.strictMono ?_ J).symm
  intro A B h
  have he : Ideal.comap p (Ideal.map p B) = B := by
    rw [Ideal.comap_map_of_surjective p hp, sup_eq_left]
    exact (Ideal.comap_mono bot_le).trans h.le
  refine ⟨Ideal.map p B, e.lt_iff_lt.mp ?_, he⟩
  change Ideal.comap p A < Ideal.comap p (Ideal.map p B)
  rw [he]
  exact h

/-- 閉埋め込みの像は特殊化で閉じている。 -/
theorem closed_specializations {x : X} {z : Y} (h : f x ⤳ z) :
    z ∈ Set.range f :=
  h.mem_closed f.isClosedEmbedding.isClosed_range (Set.mem_range_self x)

theorem closed_lt_iff {x y : X} : f x < f y ↔ x < y := by
  have hi := f.isEmbedding.toIsInducing
  exact and_congr hi.specializes_iff (not_congr hi.specializes_iff)

/-- 既約閉集合の次元は保存される。 -/
theorem closed_height (x : X) : Order.height (f x) = Order.height x := by
  refine (Order.height_eq_of_strictMono f (fun _ _ h => (closed_lt_iff f).mpr h) ?_ x).symm
  intro a b h
  obtain ⟨c, rfl⟩ := closed_specializations f h.le
  exact ⟨c, (closed_lt_iff f).mp h, rfl⟩

/-- 余次元 1 の特殊化は保存され、反映される。 -/
theorem closed_covBy_iff {y x : X} : f y ⋖ f x ↔ y ⋖ x := by
  constructor
  · exact fun h => ⟨(closed_lt_iff f).mp h.1,
      fun _ hab hbc => h.2 ((closed_lt_iff f).mpr hab) ((closed_lt_iff f).mpr hbc)⟩
  · intro h
    refine ⟨(closed_lt_iff f).mpr h.1, ?_⟩
    intro z hyz hzx
    obtain ⟨t, rfl⟩ := closed_specializations f hzx.le
    exact h.2 ((closed_lt_iff f).mp hyz) ((closed_lt_iff f).mp hzx)

abbrev closedStalk (x : X) := (f.stalkMap x).hom

omit [IsClosedImmersion f] in
theorem closed_natural {x y : X} (h : x ⤳ y) (a : LocalRing (f y)) :
    closedStalk f x (germ (h.map f.continuous) a) = germ h (closedStalk f y a) :=
  f.stalkSpecializes_stalkMap_apply x y h a

omit [IsClosedImmersion f] in
theorem closed_vanishing {x y : X} (h : x ⤳ y) :
    Ideal.comap (closedStalk f y) (vanishing h) = vanishing (h.map f.continuous) := by
  ext a
  change (¬ IsUnit (germ h (closedStalk f y a))) ↔
    (¬ IsUnit (germ (h.map f.continuous) a))
  rw [← closed_natural, isUnit_map_iff]

/-- 被約閉包での局所交叉数の計算は、閉埋め込みの前後で一致する。 -/
theorem closed_colength {x y : X} (h : x ⤳ y) (a : LocalRing (f y)) :
    colength h (closedStalk f y a) = colength (h.map f.continuous) a := by
  let p := closedStalk f y
  have hp : Function.Surjective p := f.stalkMap_surjective y
  unfold colength
  rw [← closed_vanishing f h, ← closed_coheight_comap p hp]
  have hc := Ideal.comap_map_of_surjective p hp
    (Ideal.comap p (vanishing h) ⊔ Ideal.span {a})
  rw [Ideal.map_sup, Ideal.map_comap_of_surjective _ hp, Ideal.map_span, Set.image_singleton,
    sup_eq_left.mpr (le_trans (Ideal.comap_mono bot_le) le_sup_left :
      Ideal.comap p ⊥ ≤ Ideal.comap p (vanishing h) ⊔ Ideal.span {a})] at hc
  exact congrArg Order.coheight hc

/-- 分子と分母を茎の全射で持ち上げ、消滅位数が一致することを示す。 -/
theorem closed_order {x y : X} (h : x ⤳ y) (u : LocalRing (f x)) (r : ℤ)
    (hr : HasOrder h (closedStalk f x u) r) : HasOrder (h.map f.continuous) u r := by
  obtain ⟨a, b, m, n, ha, hb, he, hma, hnb, e⟩ := hr
  obtain ⟨a, rfl⟩ := (show Function.Surjective (closedStalk f y) from f.stalkMap_surjective y) a
  obtain ⟨b, rfl⟩ := (show Function.Surjective (closedStalk f y) from f.stalkMap_surjective y) b
  refine ⟨a, b, m, n, ?_, ?_, ?_,
    (closed_colength f h a).symm.trans hma, (closed_colength f h b).symm.trans hnb, e⟩
  · rw [← isUnit_map_iff (closedStalk f x), closed_natural]
    exact ha
  · rw [← isUnit_map_iff (closedStalk f x), closed_natural]
    exact hb
  · change ¬IsUnit _
    rw [← isUnit_map_iff (closedStalk f x), map_sub, map_mul, closed_natural, closed_natural]
    exact he

/-- 閉埋め込みでのサイクルの押し出し。 -/
def closedCycle : Cycle X →+ Cycle Y := Finsupp.mapDomain.addMonoidHom f

@[simp] theorem closedCycle_apply (z : Cycle X) (x : X) :
    closedCycle f z (f x) = z x :=
  Finsupp.mapDomain_apply f.isEmbedding.injective z x

omit [IsClosedImmersion f] in
theorem closedCycle_outside (z : Cycle X) (y : Y) (hy : y ∉ Set.range f) :
    closedCycle f z y = 0 :=
  Finsupp.mapDomain_notin_range z y hy

omit [IsClosedImmersion f] in
theorem closedCycle_single (x : X) (n : ℤ) :
    closedCycle f (Finsupp.single x n) = Finsupp.single (f x) n :=
  Finsupp.mapDomain_single

/-- 閉埋め込みによる主因子の押し出しは主因子である。 -/
theorem principal_closedCycle (z : Cycle X) (hz : Principal z) :
    Principal (closedCycle f z) := by
  obtain ⟨x, u, hu, hs, he⟩ := hz
  obtain ⟨a, rfl⟩ := (show Function.Surjective (closedStalk f x) from f.stalkMap_surjective x) u
  refine ⟨f x, a, (isUnit_map_iff (closedStalk f x) a).mp hu, ?_, ?_⟩
  · intro y hy
    by_cases hy' : y ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hy'
      rw [closedCycle_apply] at hy
      exact (closed_covBy_iff f).mpr (hs y hy)
    · exact (hy (closedCycle_outside f z y hy')).elim
  · intro y hy
    obtain ⟨y, rfl⟩ := closed_specializations f hy.1.le
    rw [closedCycle_apply]
    have h := (closed_covBy_iff f).mp hy
    exact closed_order f h.1.le a _ (he y h)

theorem closed_respect (m : ℤ) :
    relations X m ≤ (relations Y m).comap (closedCycle f) := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  change closedCycle f z ∈ relations Y m
  rcases hz with hp | ⟨w, rfl⟩
  · exact AddSubgroup.subset_closure (Or.inl (principal_closedCycle f z hp))
  · exact AddSubgroup.subset_closure (Or.inr ⟨closedCycle f w, map_zsmul _ _ _⟩)

/-- 有理同値で割った群に誘導される閉埋め込みの押し出し。 -/
def closedPush (m : ℤ) : CH X m →+ CH Y m :=
  QuotientAddGroup.map _ _ (closedCycle f) (closed_respect f m)

theorem closedPush_mk (m : ℤ) (z : Cycle X) :
    closedPush f m (QuotientAddGroup.mk z) = QuotientAddGroup.mk (closedCycle f z) :=
  QuotientAddGroup.map_mk _ _ _ _ _

theorem closedPush_single (m : ℤ) (x : X) (n : ℤ) :
    closedPush f m (QuotientAddGroup.mk (Finsupp.single x n)) =
      QuotientAddGroup.mk (Finsupp.single (f x) n) := by
  rw [closedPush_mk, closedCycle_single]

@[simp] theorem closedPush_id (m : ℤ) (c : CH X m) : closedPush (𝟙 X) m c = c := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [closedPush_mk]
  exact congrArg QuotientAddGroup.mk (Finsupp.mapDomain_id (v := z))

theorem closedPush_comp (g : Y ⟶ Z) [IsClosedImmersion g] (m : ℤ) (c : CH X m) :
    closedPush (f ≫ g) m c = closedPush g m (closedPush f m c) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [closedPush_mk, closedPush_mk, closedPush_mk]
  exact congrArg QuotientAddGroup.mk (Finsupp.mapDomain_comp (f := f) (g := g) (v := z))

theorem closedPush_reduce {T U : Scheme.{0}} (i : T ⟶ U) [IsClosedImmersion i]
    (m : ℤ) (c : CH T 0) :
    closedPush i m (reduce m c) = reduce m (closedPush i 0 c) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [reduce_mk, closedPush_mk, closedPush_mk, reduce_mk]

/-- 押し出しの像は、像に台をもつ代表元のある類からなる。 -/
theorem closedPush_range (m : ℤ) (c : CH Y m) :
    c ∈ (closedPush f m).range ↔
      ∃ z : Cycle Y, QuotientAddGroup.mk z = c ∧ ∀ y, z y ≠ 0 → y ∈ Set.range f := by
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨closedCycle f z, (closedPush_mk f m z).symm, ?_⟩
    intro y hy
    by_contra h
    exact hy (closedCycle_outside f z y h)
  · rintro ⟨z, rfl, hz⟩
    let w := Finsupp.comapDomain.addMonoidHom f.isEmbedding.injective z
    refine ⟨QuotientAddGroup.mk w, ?_⟩
    rw [closedPush_mk]
    suffices h : closedCycle f w = z by rw [h]
    ext y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hy
      rw [closedCycle_apply]
      rfl
    · rw [closedCycle_outside f _ _ hy]
      exact (not_ne_iff.mp (fun hn => hy (hz y hn))).symm

end H4.Generic.Cycles
end
end

/-! ## ClosedComparison -/
section
/-!
# 閉埋め込みにおける二つの押し出しの一致

茎上の全射性から剰余体の拡大次数は 1 になる。
したがって主因子を保存することが直接証明された閉埋め込みの押し出しは
剰余体の次数で定義した固有押し出しの特別な場合である。
-/

open AlgebraicGeometry CategoryTheory Topology
noncomputable section
namespace H4.Generic.Cycles

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]

theorem divisorCriterion_closed : DivisorCriterion f := by
  intro z hz
  rw [pushCycle_closed_hom]
  exact AddSubgroup.subset_closure (Or.inl (principal_closedCycle f z hz))

theorem properPush_eq_closedPush (m : ℤ) :
    properPush f (divisorCriterion_closed f) m = closedPush f m := by
  apply AddMonoidHom.ext
  intro c
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [properPush_mk, closedPush_mk, pushCycle_closed_hom]
  rfl

/-- 閉埋め込みでは剰余体の元のノルムは、その一意な逆像に等しい。 -/
theorem residueNorm_closed (x : X) (a : LocalRing (f x)) :
    residueNorm f x (IsLocalRing.residue _ (closedStalk f x a)) = IsLocalRing.residue _ a := by
  letI := (f.residueFieldMap x).hom.toAlgebra
  let b : Y.residueField (f x) := IsLocalRing.residue _ a
  have e : Module.finrank (Y.residueField (f x)) (X.residueField x) = 1 :=
    residueDegree_one f x
  change Algebra.norm (Y.residueField (f x))
    (algebraMap (Y.residueField (f x)) (X.residueField x) b) = b
  rw [Algebra.norm_algebraMap, e, pow_one]

/-- 閉埋め込みでのノルム公式。主因子であることに加え、像の主因子を
定める有理関数が実際に元の有理関数のノルムになることも証明する。 -/
theorem norm_formula_closed (x : X) (u : kappa x) (z : Cycle X) (h : DivisorAt x u z) :
    DivisorAt (f x) (residueNorm f x u) (pushCycle f z) := by
  obtain ⟨b,rfl⟩ := IsLocalRing.residue_surjective u
  obtain ⟨a,rfl⟩ := (show Function.Surjective (closedStalk f x) from f.stalkMap_surjective x) b
  rw [residueNorm_closed, pushCycle_closed_hom]
  change DivisorAt (f x) (IsLocalRing.residue _ a) (closedCycle f z)
  refine ⟨?_, ?_, ?_⟩
  · rw [IsLocalRing.residue_ne_zero_iff_isUnit, ← isUnit_map_iff (closedStalk f x)]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h.1
  · intro y hy
    by_cases hm : y ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hm
      rw [closedCycle_apply] at hy
      exact (closed_covBy_iff f).mpr (h.2.1 y hy)
    · exact (hy (closedCycle_outside f z y hm)).elim
  · intro y hy
    obtain ⟨y,rfl⟩ := closed_specializations f hy.1.le
    rw [closedCycle_apply, ← order_iff_field]
    have hh := (closed_covBy_iff f).mp hy
    exact closed_order f hh.1.le a _ ((order_iff_field _ _ _).mpr (h.2.2 y hh))

/-- 閉埋め込み s が f の切断なら、Chow 群上でも f_* s_* = id。 -/
theorem properPush_closed_section (g : Y ⟶ X) [IsProper g] (hg : DivisorCriterion g)
    (e : f ≫ g = 𝟙 X) (m : ℤ) (c : CH X m) :
    properPush g hg m (closedPush f m c) = c := by
  rw [← properPush_eq_closedPush]
  exact properPush_section g hg f (divisorCriterion_closed f) e m c

/-- 固有射が切断を持つとき、押し出しは全射である。
切断が閉埋め込みであることは固有射の分離性から従う。 -/
theorem properPush_surjective_of_section {Z : Scheme.{u}} (g : Y ⟶ Z) [IsProper g]
    (hg : DivisorCriterion g) (s : Z ⟶ Y) (e : s ≫ g = 𝟙 Z) (m : ℤ) :
    Function.Surjective (properPush g hg m) := by
  haveI : IsClosedImmersion (s ≫ g) := by rw [e]; infer_instance
  haveI : IsClosedImmersion s := IsClosedImmersion.of_comp s g
  exact fun c => ⟨closedPush s m c, properPush_closed_section s g hg e m c⟩

/-- 閉埋め込みに沿って主因子をもとの閉部分スキーム上で読む向き。 -/
theorem closed_order_restrict {x y : X} (h : x ⤳ y) (u : LocalRing (f x)) (r : ℤ)
    (hr : HasOrder (h.map f.continuous) u r) : HasOrder h (closedStalk f x u) r := by
  obtain ⟨a,b,m,n,ha,hb,he,hm,hn,er⟩ := hr
  refine ⟨closedStalk f y a, closedStalk f y b,m,n,?_,?_,?_,
    (closed_colength f h a).trans hm, (closed_colength f h b).trans hn,er⟩
  · rw [← closed_natural]
    exact ha.map _
  · rw [← closed_natural]
    exact hb.map _
  · rw [← closed_natural, ← closed_natural, ← map_mul, ← map_sub]
    change ¬ IsUnit _
    rw [isUnit_map_iff]
    exact he

/-- 主因子を定めた点 f(x) が像に入っていれば、その主因子自体が
閉部分スキーム上の主因子の押し出しになる。 -/
theorem closed_principal_lift (x : X) (u : LocalRing (f x)) (hu : IsUnit u)
    (z : Cycle Y) (hs : ∀ y, z y ≠ 0 → y ⋖ f x)
    (he : ∀ (y : Y) (h : y ⋖ f x), HasOrder h.1.le u (z y)) :
    ∃ w : Cycle X, Principal w ∧ pushCycle f w = z := by
  let w := Finsupp.comapDomain.addMonoidHom f.isEmbedding.injective z
  refine ⟨w, ⟨x,closedStalk f x u,hu.map _,?_,?_⟩,?_⟩
  · intro y hy
    exact (closed_covBy_iff f).mp (hs (f y) hy)
  · intro y h
    exact closed_order_restrict f h.1.le u _ (he (f y) ((closed_covBy_iff f).mpr h))
  · rw [pushCycle_closed_hom]
    change closedCycle f w = z
    ext y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hy
      exact closedCycle_apply f w y
    · rw [closedCycle_outside f _ _ hy]
      exact (not_ne_iff.mp (fun hn => hy (closed_specializations f (hs y hn).1.le))).symm

/-- 降下条件は始域の閉部分スキームによる被覆ごとに確認できる。
各主因子を定めた既約閉集合の一般点を含む一つの成分だけでよい。 -/
theorem divisorCriterion_of_closed_cover {Z : Scheme.{u}} (g : Y ⟶ Z)
    (h : ∀ y : Y, ∃ (W : Scheme.{u}) (i : W ⟶ Y), IsClosedImmersion i ∧
      y ∈ Set.range i ∧ DivisorCriterion (i ≫ g)) : DivisorCriterion g := by
  rintro z ⟨y, u, hu, hs, he⟩
  obtain ⟨W,i,hi,⟨x,rfl⟩,hg⟩ := h y
  obtain ⟨w,hw,e⟩ := closed_principal_lift i x u hu z hs he
  rw [← e, ← AddMonoidHom.comp_apply, ← pushCycle_comp]
  exact hg w hw

/-- 各点の被約閉包に制限された射についての条件と同値。 -/
theorem divisorCriterion_iff_closures {Z : Scheme.{u}} (g : Y ⟶ Z) :
    DivisorCriterion g ↔ ∀ y : Y,
      DivisorCriterion ((Scheme.IdealSheafData.vanishingIdeal
        (X := Y) ⟨closure {y}, isClosed_closure⟩).subschemeι ≫ g) := by
  constructor
  · intro hg y
    exact DivisorCriterion.comp _ g (divisorCriterion_closed _) hg
  · intro h
    apply divisorCriterion_of_closed_cover g
    intro y
    let I := Scheme.IdealSheafData.vanishingIdeal (X := Y) ⟨closure {y},isClosed_closure⟩
    refine ⟨I.subscheme,I.subschemeι,inferInstance,?_,h y⟩
    rw [I.range_subschemeι]
    exact subset_closure (Set.mem_singleton y)

end H4.Generic.Cycles
end
end

/-! ## DivisorCut -/
section
/-!
# 余次元一の交叉数と切断の零点サイクル

ネーター・スキームの点 x の被約閉包と、x で消えない局所方程式の交叉を扱う。
係数を x の余次元一の特殊化 y における局所環の長さで定義する。
有理同値は `CycleSpread` の主因子によるもの。余次元一の長さの有限性を
ネーター性から導くため、`FiniteDivisors` は仮定として不要になる。

参照 Stacks Project, Tags 02MD, 02RW, 02SN, 01WQ, Chow Homology and Chern Classes.
-/

open AlgebraicGeometry CategoryTheory Topology
noncomputable section
namespace H4.Generic.Cycles

universe u
variable {T : Scheme.{u}} {x y : T}

section Order

/-- 全射によるイデアルの逆像はイデアルの余高さを保つ。 -/
theorem coheight_comap_surj {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (I : Ideal S) :
    Order.coheight I = Order.coheight (Ideal.comap f I) := by
  let e := Ideal.orderEmbeddingOfSurjective f hf
  refine Order.coheight_eq_of_strictMono e e.strictMono ?_ I
  intro J K h
  have hk : Ideal.comap f ⊥ ≤ K := (Ideal.comap_mono (bot_le : ⊥ ≤ J)).trans h.le
  have he : e (Ideal.map f K) = K :=
    (Ideal.comap_map_of_surjective f hf K).trans (sup_eq_left.mpr hk)
  exact ⟨Ideal.map f K, e.lt_iff_lt.mp (h.trans_eq he.symm), he⟩

/-- y の局所環における x の閉包のイデアルは素イデアル。 -/
instance vanishing_prime (h : x ⤳ y) : (vanishing h).IsPrime :=
  Ideal.comap_isPrime _ _

/-- 被約閉包上の消滅位数との比較。 -/
theorem colength_ord (h : x ⤳ y) (a : LocalRing y) :
    colength h a =
      Ring.ord (LocalRing y ⧸ vanishing h) (Ideal.Quotient.mk (vanishing h) a) := by
  let f := Ideal.Quotient.mk (vanishing h)
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : Ideal.comap f ⊥ = vanishing h :=
    (RingHom.ker_eq_comap_bot f).symm.trans Ideal.mk_ker
  unfold colength Ring.ord
  rw [Module.length_quotient, coheight_comap_surj f hf]
  change _ = Order.coheight (Ideal.comap f (Ideal.span {f a}))
  rw [← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective f hf,
    hker, sup_comm]

/-- 余次元一の特殊化の間に別の点は存在しない。
従って、x の被約閉包の y における局所環の零でない素イデアルは極大。 -/
theorem branch_dim (h : y ⋖ x) :
    Ring.KrullDimLE 1 (LocalRing y ⧸ vanishing h.1.le) := by
  let p := vanishing h.1.le
  let f := Ideal.Quotient.mk p
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hp : Ideal.comap f ⊥ = p := (RingHom.ker_eq_comap_bot f).symm.trans Ideal.mk_ker
  apply Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr
  intro I hI hpr
  let q : PrimeSpectrum (LocalRing y) := ⟨Ideal.comap f I, Ideal.comap_isPrime f I⟩
  let t := T.fromSpecStalk y
  let a := Spec.map (T.presheaf.stalkSpecializes h.1.le) (IsLocalRing.closedPoint (LocalRing x))
  have ha : t a = x := by
    unfold t a
    erw [← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.fromSpecStalk_closedPoint]
  have h₁ : t q ≤ x := by
    have hle : p ≤ q.asIdeal := hp ▸ Ideal.comap_mono (bot_le : ⊥ ≤ I)
    have hs : a ⤳ q := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    exact (specializes_of_eq ha.symm).trans (hs.map t.continuous)
  have h₂ : t q < x := by
    refine ⟨h₁,?_⟩
    intro hr
    have e : t q = x := (Specializes.antisymm hr h₁).eq
    have he : q.asIdeal = p := congrArg PrimeSpectrum.asIdeal
      (t.isEmbedding.injective (e.trans ha.symm))
    exact hI (Ideal.comap_injective_of_surjective f hf (he.trans hp.symm))
  have h₃ : y ≤ t q := by
    exact ((IsLocalRing.specializes_closedPoint q).map t.continuous).trans
      (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
  have h₄ : t q ≤ y := by
    by_contra hn
    exact h.2 (show y < t q from ⟨h₃,hn⟩) h₂
  have he : t q = y := (Specializes.antisymm h₃ h₄).eq
  have hem : q.asIdeal = IsLocalRing.maximalIdeal (LocalRing y) :=
    congrArg PrimeSpectrum.asIdeal
      (t.isEmbedding.injective (he.trans Scheme.fromSpecStalk_closedPoint.symm))
  have hm : (Ideal.comap f I).IsMaximal := by
    change q.asIdeal.IsMaximal
    rw [hem]
    infer_instance
  have hmap := Ideal.map_eq_top_or_isMaximal_of_surjective f hf hm
  rw [Ideal.map_comap_of_surjective f hf I] at hmap
  exact hmap.resolve_left hpr.ne_top

theorem regular_on_branch (h : x ⤳ y) {a : LocalRing y} (ha : IsUnit (germ h a)) :
    Ideal.Quotient.mk (vanishing h) a ∈ nonZeroDivisors (LocalRing y ⧸ vanishing h) := by
  rw [mem_nonZeroDivisors_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact fun h => h ha

/-- ネーター性と余次元一より交叉重複度は有限。 -/
theorem colength_finite [IsLocallyNoetherian T] (h : y ⋖ x) {a : LocalRing y}
    (ha : IsUnit (germ h.1.le a)) : colength h.1.le a ≠ ⊤ := by
  letI := branch_dim h
  rw [colength_ord]
  exact Ring.ord_ne_top (regular_on_branch h.1.le ha)

/-- `CycleSpread` で用いた有限性の仮定をネーター・スキーム上で解消する。 -/
theorem finiteDivisors_of_noetherian (T : Scheme.{u}) [AlgebraicGeometry.IsNoetherian T] :
    FiniteDivisors T :=
  finiteDivisors_of_colength fun _ _ h _ ha => ⟨_, (ENat.coe_toNat (colength_finite h ha)).symm⟩

theorem colength_mul (h : x ⤳ y) (a b : LocalRing y) (hb : IsUnit (germ h b)) :
    colength h (a * b) = colength h a + colength h b := by
  simp only [colength_ord, map_mul, Ring.ord_mul _ (regular_on_branch h hb)]

/-- 消滅位数は分子・分母の選択に依存しない。 -/
theorem fieldOrder_unique (h : x ⤳ y) {u : kappa x} {r s : ℤ}
    (h₁ : FieldOrder h u r) (h₂ : FieldOrder h u s) : r = s := by
  obtain ⟨a,b,m,n,ha,hb,he,hm,hn,rfl⟩ := h₁
  obtain ⟨c,d,k,l,hc,hd,hf,hk,hl,rfl⟩ := h₂
  have hmem : a*d - c*b ∈ vanishing h := by
    rw [← ker_field, RingHom.mem_ker, map_sub, map_mul, map_mul, he, hf, mul_right_comm,
      sub_self]
  have hq := Ideal.Quotient.eq.mpr hmem
  have ht : colength h (a*d) = colength h (c*b) := by
    rw [colength_ord,colength_ord,hq]
  have hu : IsUnit (germ h b) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hb
  have hv : IsUnit (germ h d) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hd
  rw [colength_mul h _ _ hv, colength_mul h _ _ hu, hm, hn, hk, hl, ← Nat.cast_add,
    ← Nat.cast_add, Nat.cast_inj] at ht
  omega

theorem order_unique (h : x ⤳ y) {u : LocalRing x} {r s : ℤ}
    (h₁ : HasOrder h u r) (h₂ : HasOrder h u s) : r = s :=
  fieldOrder_unique h ((order_iff_field _ _ _).mp h₁) ((order_iff_field _ _ _).mp h₂)

end Order

section Cut
variable [AlgebraicGeometry.IsNoetherian T]
variable (x : T) (a : ∀ y : T, LocalRing y)
  (ha : ∀ y : T, ∀ h : y ⋖ x, IsUnit (germ h.1.le (a y)))
  (hs : ∃ U : T.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnit (a y))

open Classical in
/-- x の被約閉包を局所方程式 a で切る。ha は成分全体を含まないという条件。
hs は x の開近傍で切断が消えないという条件。 -/
def cut : Cycle T := by
  have _ := ha
  let v : T → ℤ := fun y => if h : y ⋖ x then (colength h.1.le (a y)).toNat else 0
  have hfin : (Function.support v).Finite := by
    obtain ⟨U,hx,hu⟩ := hs
    refine (finite_boundary x U hx).subset ?_
    intro y hy
    change v y ≠ 0 at hy
    by_cases h : y ⋖ x
    · refine ⟨h, fun he => hy ?_⟩
      simp [v,h,colength,Ideal.span_singleton_eq_top.mpr (hu y he)]
    · exact (hy (by simp [v,h])).elim
  exact Finsupp.ofSupportFinite v hfin

theorem cut_at {y : T} (h : y ⋖ x) :
    cut x a ha hs y = ((colength h.1.le (a y)).toNat : ℤ) := by
  classical
  simp [cut,Finsupp.ofSupportFinite_coe,h]

theorem cut_support (y : T) : cut x a ha hs y ≠ 0 → y ⋖ x := by
  classical
  intro h
  by_contra he
  exact h (by simp [cut,Finsupp.ofSupportFinite_coe,he])

end Cut

/-- 交叉で使う局所方程式。各点の表示を独立に選び、単元倍の自由度を残す。 -/
@[ext] structure CutData (x : T) where
  eqn : ∀ y : T, LocalRing y
  generic : ∀ y : T, ∀ h : y ⋖ x, IsUnit (germ h.1.le (eqn y))
  avoids : ∃ U : T.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnit (eqn y)

namespace CutData
variable [AlgebraicGeometry.IsNoetherian T] (A B : CutData x)

def cycle : Cycle T := cut x A.eqn A.generic A.avoids

theorem atPoint (h : y ⋖ x) : A.cycle y = ((colength h.1.le (A.eqn y)).toNat : ℤ) :=
  cut_at x _ _ _ h

theorem away (h : ¬y ⋖ x) : A.cycle y = 0 :=
  Classical.byContradiction fun hn => h (cut_support x _ A.generic A.avoids y hn)

theorem effective (y : T) : 0 ≤ A.cycle y := by
  by_cases h : y ⋖ x
  · rw [A.atPoint h]; exact Int.natCast_nonneg _
  · rw [A.away h]

theorem change_equation (h : ∀ y, Associated (A.eqn y) (B.eqn y)) :
    A.cycle = B.cycle := by
  ext y
  by_cases hy : y ⋖ x
  · rw [A.atPoint hy, B.atPoint hy]
    obtain ⟨u,hu⟩ := h y
    unfold colength
    rw [← hu, Ideal.span_singleton_mul_right_unit u.isUnit]
  · rw [A.away hy, B.away hy]

/-- 和因子は局所方程式の積に対応する。 -/
def product : CutData x where
  eqn y := A.eqn y * B.eqn y
  generic y h := by rw [map_mul]; exact (A.generic _ h).mul (B.generic _ h)
  avoids := by
    obtain ⟨U,hU,hu⟩ := A.avoids
    obtain ⟨V,hV,hv⟩ := B.avoids
    exact ⟨U ⊓ V, ⟨hU,hV⟩, fun y hy => (hu y hy.1).mul (hv y hy.2)⟩

theorem product_cycle : (A.product B).cycle = A.cycle + B.cycle := by
  ext y
  rw [Finsupp.add_apply]
  by_cases h : y ⋖ x
  · rw [(A.product B).atPoint h, A.atPoint h, B.atPoint h]
    simp only [product, colength_mul h.1.le _ _ (B.generic y h),
      ENat.toNat_add (colength_finite h (A.generic y h)) (colength_finite h (B.generic y h)),
      Int.natCast_add]
  · rw [(A.product B).away h, A.away h, B.away h, zero_add]

/-- 比が x の剰余体で同じ有理関数なら、切断の差は主因子。 -/
theorem principal_difference (f : kappa x) (hf : f ≠ 0)
    (he : ∀ y : T, ∀ h : y ⋖ x, toField h.1.le (A.eqn y) = f * toField h.1.le (B.eqn y)) :
    Principal (A.cycle - B.cycle) := by
  refine (principal_iff_field _).mpr ⟨x, f, hf, ?_, ?_⟩
  · intro y hy
    by_contra h
    exact hy (by rw [Finsupp.sub_apply, A.away h, B.away h, sub_zero])
  · intro y h
    refine ⟨A.eqn y, B.eqn y, _, _, ?_, ?_, he y h,
      (ENat.coe_toNat (colength_finite h (A.generic y h))).symm,
      (ENat.coe_toNat (colength_finite h (B.generic y h))).symm, ?_⟩
    · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (A.generic y h)
    · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (B.generic y h)
    · rw [Finsupp.sub_apply, A.atPoint h, B.atPoint h]

def classOf (m : ℤ) : CH T m := QuotientAddGroup.mk A.cycle

theorem product_class (m : ℤ) : (A.product B).classOf m = A.classOf m + B.classOf m := by
  unfold classOf
  rw [product_cycle, QuotientAddGroup.mk_add]

theorem class_eq (m : ℤ) (f : kappa x) (hf : f ≠ 0)
    (he : ∀ y : T, ∀ h : y ⋖ x, toField h.1.le (A.eqn y) = f * toField h.1.le (B.eqn y)) :
    A.classOf m = B.classOf m := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.subset_closure (Or.inl (A.principal_difference B f hf he))

/-- 正則関数による主因子との交叉。 -/
def globalSection (x : T) (s : Γ(T,⊤)) (hx : IsUnit (T.presheaf.germ ⊤ x trivial s)) : CutData x where
  eqn y := T.presheaf.germ ⊤ y trivial s
  generic y h := by erw [germ_of_section]; exact hx
  avoids := ⟨T.basicOpen s, (T.mem_basicOpen s x trivial).mpr hx,
    fun y hy => (T.mem_basicOpen s y trivial).mp hy⟩

theorem global_principal (x : T) (s : Γ(T,⊤)) (hx : IsUnit (T.presheaf.germ ⊤ x trivial s)) :
    Principal (globalSection x s hx).cycle := by
  let G := globalSection x s hx
  refine ⟨x, G.eqn x, hx, fun y => cut_support x G.eqn G.generic G.avoids y, ?_⟩
  intro y h
  refine ⟨G.eqn y, 1, _, 0, G.generic y h, by simp, ?_,
    (ENat.coe_toNat (colength_finite h (G.generic y h))).symm, by simp [colength], ?_⟩
  · have he : germ h.1.le (G.eqn y) = G.eqn x :=
      germ_of_section h.1.le (U := ⊤) trivial s
    rw [he, map_one, mul_one, sub_self]
    exact Ideal.zero_mem _
  · rw [G.atPoint h, Nat.cast_zero, sub_zero]

theorem global_class (m : ℤ) (x : T) (s : Γ(T,⊤)) (hx : IsUnit (T.presheaf.germ ⊤ x trivial s)) :
    (globalSection x s hx).classOf m = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure (Or.inl (global_principal x s hx))

end CutData

/-! ## 直線束の自明化のデータから得る第一 Chern 類と素サイクルの交叉

点 i を含む開集合 Uᵢ で自明化を一つ固定する。重なり上の遷移関数 gᵢⱼ は
正則関数環の単元であり、コサイクル条件と切断の変換則は各点の茎で課す。
従って、任意の二つの大域切断の局所表示の比は x の剰余体で一致する。
-/

/-- 点付き開被覆による直線束の自明化。 -/
structure Frames (T : Scheme.{u}) where
  U : T → T.Opens
  mem : ∀ i : T, i ∈ U i
  transition : ∀ i j : T, Γ(T, U i ⊓ U j)ˣ
  cocycle : ∀ i j k z : T, ∀ hi : z ∈ U i, ∀ hj : z ∈ U j, ∀ hk : z ∈ U k,
    T.presheaf.germ (U i ⊓ U j) z ⟨hi,hj⟩ (transition i j).val *
    T.presheaf.germ (U j ⊓ U k) z ⟨hj,hk⟩ (transition j k).val =
    T.presheaf.germ (U i ⊓ U k) z ⟨hi,hk⟩ (transition i k).val

namespace Frames
variable (L : Frames T)

/-- 各自明化上の正則関数で表した大域切断。 -/
structure Section where
  coord : ∀ i : T, Γ(T,L.U i)
  change : ∀ i j z : T, ∀ hi : z ∈ L.U i, ∀ hj : z ∈ L.U j,
    T.presheaf.germ (L.U i) z hi (coord i) =
      T.presheaf.germ (L.U i ⊓ L.U j) z ⟨hi,hj⟩ (L.transition i j).val *
      T.presheaf.germ (L.U j) z hj (coord j)

namespace Section
variable {L} (s t : L.Section)

/-- 各点で一つずつ選んだ局所方程式。 -/
def eqn (y : T) : LocalRing y := T.presheaf.germ (L.U y) y (L.mem y) (s.coord y)

theorem at_generic (h : x ⤳ y) :
    germ h (s.eqn y) =
      T.presheaf.germ (L.U y ⊓ L.U x) x
        ⟨h.mem_open (L.U y).isOpen (L.mem y), L.mem x⟩ (L.transition y x).val *
      s.eqn x := by
  unfold eqn
  rw [germ_of_section]
  exact s.change y x x _ _

/-- 切断の非消滅から、交叉重複度に必要な有限性の条件を導く。 -/
def data (x : T) (hx : IsUnit (s.eqn x)) : CutData x where
  eqn := s.eqn
  generic y h := by
    rw [s.at_generic h.1.le]
    exact ((L.transition y x).isUnit.map (T.presheaf.germ (L.U y ⊓ L.U x) x
      ⟨h.1.le.mem_open (L.U y).isOpen (L.mem y), L.mem x⟩).hom).mul hx
  avoids := by
    refine ⟨T.basicOpen (s.coord x), (T.mem_basicOpen _ x (L.mem x)).mpr hx, ?_⟩
    intro y hy
    have hyx := T.basicOpen_le (s.coord x) hy
    have hu := (T.mem_basicOpen (s.coord x) y hyx).mp hy
    unfold eqn
    rw [s.change y x y (L.mem y) hyx]
    exact ((L.transition y x).isUnit.map (T.presheaf.germ (L.U y ⊓ L.U x) y ⟨L.mem y, hyx⟩).hom).mul hu

theorem ratio (x : T) (hs : IsUnit (s.eqn x)) (ht : IsUnit (t.eqn x)) :
    ∃ f : kappa x, f ≠ 0 ∧ ∀ y : T, ∀ h : y ⋖ x,
      toField h.1.le (s.eqn y) = f * toField h.1.le (t.eqn y) := by
  let r := IsLocalRing.residue (LocalRing x)
  have hs' : r (s.eqn x) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hs
  have ht' : r (t.eqn x) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ht
  refine ⟨r (s.eqn x) / r (t.eqn x), div_ne_zero hs' ht', ?_⟩
  intro y h
  change r (germ h.1.le (s.eqn y)) = _ * r (germ h.1.le (t.eqn y))
  rw [s.at_generic, t.at_generic, map_mul, map_mul, mul_left_comm (_ / _),
    div_mul_cancel₀ _ ht']

variable [AlgebraicGeometry.IsNoetherian T]

/-- 同じ直線束の二つの切断で得た交叉サイクルの差は主因子。 -/
theorem principal (x : T) (hs : IsUnit (s.eqn x)) (ht : IsUnit (t.eqn x)) :
    Principal ((s.data x hs).cycle - (t.data x ht).cycle) := by
  obtain ⟨f,hf,he⟩ := s.ratio t x hs ht
  exact (s.data x hs).principal_difference (t.data x ht) f hf he

theorem independent (x : T) (hs : IsUnit (s.eqn x)) (ht : IsUnit (t.eqn x)) (m : ℤ) :
    (s.data x hs).classOf m = (t.data x ht).classOf m := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.subset_closure (Or.inl (s.principal t x hs ht))

end Section

/-- 大域切断で生成されること。 -/
def Generated : Prop := ∀ x : T, ∃ s : L.Section, IsUnit (s.eqn x)

variable [AlgebraicGeometry.IsNoetherian T]

/-- 大域切断で生成される直線束の第一 Chern 類と素サイクルの交叉。 -/
def capPrime (gen : L.Generated) (m : ℤ) (x : T) : CH T m :=
  ((gen x).choose.data x (gen x).choose_spec).classOf m

/-- x で消えない任意の切断を使って交叉類を計算できる。 -/
theorem capPrime_eq (gen : L.Generated) (m : ℤ) (x : T) (s : L.Section)
    (hs : IsUnit (s.eqn x)) : L.capPrime gen m x = (s.data x hs).classOf m :=
  (gen x).choose.independent s x (gen x).choose_spec hs m

section Tensor

variable (M : Frames T)

private def restrictFn {U V : T.Opens} (h : V ≤ U) : Γ(T,U) →+* Γ(T,V) :=
  (T.presheaf.map (homOfLE h).op).hom

omit [AlgebraicGeometry.IsNoetherian T] in
private theorem germ_prod {U V W : T.Opens} (hU : W ≤ U) (hV : W ≤ V)
    (x : T) (hx : x ∈ W) (s : Γ(T,U)) (t : Γ(T,V)) :
    T.presheaf.germ W x hx (restrictFn hU s * restrictFn hV t) =
      T.presheaf.germ U x (hU hx) s * T.presheaf.germ V x (hV hx) t := by
  change (T.presheaf.germ W x hx).hom _ = _
  rw [map_mul]
  exact congrArg₂ (· * ·) (T.presheaf.germ_res_apply (homOfLE hU) x hx s)
    (T.presheaf.germ_res_apply (homOfLE hV) x hx t)

private def prodUnit {U V W : T.Opens} (hU : W ≤ U) (hV : W ≤ V)
    (g : Γ(T,U)ˣ) (f : Γ(T,V)ˣ) : Γ(T,W)ˣ :=
  Units.map (restrictFn hU).toMonoidHom g * Units.map (restrictFn hV).toMonoidHom f

omit [AlgebraicGeometry.IsNoetherian T] in
private theorem prodUnit_germ {U V W : T.Opens} (hU : W ≤ U) (hV : W ≤ V)
    (x : T) (hx : x ∈ W) (g : Γ(T,U)ˣ) (f : Γ(T,V)ˣ) :
    T.presheaf.germ W x hx (prodUnit hU hV g f).val =
      T.presheaf.germ U x (hU hx) g.val * T.presheaf.germ V x (hV hx) f.val :=
  germ_prod hU hV x hx g.val f.val

/-- 共通細分の上で直線束のテンソル積を作る。 -/
def tensor : Frames T where
  U i := L.U i ⊓ M.U i
  mem i := ⟨L.mem i, M.mem i⟩
  transition i j := prodUnit (inf_le_inf inf_le_left inf_le_left)
    (inf_le_inf inf_le_right inf_le_right) (L.transition i j) (M.transition i j)
  cocycle i j k z hi hj hk := by
    erw [prodUnit_germ, prodUnit_germ, prodUnit_germ, mul_mul_mul_comm,
      L.cocycle i j k z hi.1 hj.1 hk.1, M.cocycle i j k z hi.2 hj.2 hk.2]

variable {L M} (s : L.Section) (t : M.Section)

/-- テンソル積の切断。 -/
def Section.tensor : (L.tensor M).Section where
  coord i := restrictFn (V := L.U i ⊓ M.U i) inf_le_left (s.coord i) *
    restrictFn inf_le_right (t.coord i)
  change i j z hi hj := by
    simp only [Frames.tensor]
    erw [germ_prod (W := L.U i ⊓ M.U i) inf_le_left inf_le_right z hi (s.coord i) (t.coord i),
      germ_prod (W := L.U j ⊓ M.U j) inf_le_left inf_le_right z hj (s.coord j) (t.coord j),
      prodUnit_germ (W := (L.U i ⊓ M.U i) ⊓ (L.U j ⊓ M.U j))
        (inf_le_inf inf_le_left inf_le_left) (inf_le_inf inf_le_right inf_le_right)
        z ⟨hi,hj⟩ (L.transition i j) (M.transition i j)]
    erw [s.change i j z hi.1 hj.1, t.change i j z hi.2 hj.2, mul_mul_mul_comm]

omit [AlgebraicGeometry.IsNoetherian T] in
theorem Section.tensor_eqn (x : T) : (s.tensor t).eqn x = s.eqn x * t.eqn x :=
  germ_prod (W := L.U x ⊓ M.U x) inf_le_left inf_le_right x ⟨L.mem x, M.mem x⟩
    (s.coord x) (t.coord x)

omit [AlgebraicGeometry.IsNoetherian T] in
theorem Generated.tensor (g : L.Generated) (f : M.Generated) : (L.tensor M).Generated := by
  intro x
  obtain ⟨s,hs⟩ := g x
  obtain ⟨t,ht⟩ := f x
  exact ⟨s.tensor t, by rw [s.tensor_eqn]; exact hs.mul ht⟩

theorem capPrime_tensor (g : L.Generated) (f : M.Generated) (m : ℤ) (x : T) :
    (L.tensor M).capPrime (g.tensor f) m x = L.capPrime g m x + M.capPrime f m x := by
  obtain ⟨s,hs⟩ := g x
  obtain ⟨t,ht⟩ := f x
  have h : IsUnit ((s.tensor t).eqn x) := by rw [s.tensor_eqn]; exact hs.mul ht
  rw [capPrime_eq _ _ m _ _ h, L.capPrime_eq g m x s hs, M.capPrime_eq f m x t ht,
    ← CutData.product_class]
  apply congrArg (fun A : CutData x => A.classOf m)
  have he : (s.tensor t).eqn = fun y => s.eqn y * t.eqn y := funext (s.tensor_eqn t)
  exact CutData.ext he

end Tensor
end Frames

/-! ## 整スキーム上の CH⁰ → CH¹ -/

namespace Frames
variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

omit [AlgebraicGeometry.IsNoetherian X] in
theorem codim_one_of_cover {y : X} (hy : y ⋖ (⊤ : X)) : Order.coheight y = (1 : ℕ) := by
  apply le_antisymm
  · apply Order.coheight_le_coe_iff.mpr
    intro z hz
    have ht : (⊤ : X) ≤ z := by
      by_contra hn
      exact hy.2 hz (show z < ⊤ from ⟨genericPoint_specializes z,hn⟩)
    have he : z = (⊤ : X) := (Specializes.antisymm ht (genericPoint_specializes z)).eq
    rw [he, Order.coheight_top]
    simp
  · simpa using Order.coheight_add_one_le hy.1

/-- 余次元 0 の成分の係数を取り、指定した類のその整数倍を返す。
主因子の台に一般点は含まれず、法 m の場合にも商に降りる。 -/
def fromTop (m : ℤ) (c : CH X m) : CH X m →+ CH X m := by
  let f : Cycle X →+ CH X m := AddMonoidHom.mk' (fun z : Cycle X => z ⊤ • c)
    (by intro z w; rw [Finsupp.add_apply, add_zsmul])
  refine QuotientAddGroup.lift _ f ((AddSubgroup.closure_le _).mpr ?_)
  intro z hz
  change z ⊤ • c = 0
  rcases hz with ⟨x, _, _, hh, _⟩ | ⟨w,rfl⟩
  · have hv : z ⊤ = 0 := Classical.byContradiction fun hn => not_top_lt (hh ⊤ hn).1
    rw [hv, zero_zsmul]
  · rw [Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id, mul_comm, mul_zsmul,
      multiple_zero, smul_zero]

omit [AlgebraicGeometry.IsNoetherian X] in
theorem fromTop_mk (m : ℤ) (c : CH X m) (z : Cycle X) :
    fromTop m c (QuotientAddGroup.mk z) = z ⊤ • c := rfl

variable (L : Frames X) (gen : L.Generated) (m : ℤ)

theorem capPrime_mem : L.capPrime gen m ⊤ ∈ degree X m 1 := by
  obtain ⟨s,h⟩ := gen ⊤
  rw [L.capPrime_eq gen m ⊤ s h]
  refine ⟨(s.data ⊤ h).cycle, fun y hy => codim_one_of_cover ?_, rfl⟩
  exact cut_support _ _ (s.data ⊤ h).generic (s.data ⊤ h).avoids y hy

/-- 第一 Chern 類との交叉。整係数、法 2、法 8 を含む。 -/
def capZero : degree X m 0 →+ degree X m 1 :=
  ((fromTop m (L.capPrime gen m ⊤)).domRestrict (degree X m 0)).codRestrict _ (by
    rintro ⟨z,hz⟩
    obtain ⟨w,_,rfl⟩ := hz
    exact (degree X m 1).zsmul_mem (L.capPrime_mem gen m) (w ⊤))

theorem capZero_tensor (M : Frames X) (f : M.Generated) :
    (L.tensor M).capZero (gen.tensor f) m = L.capZero gen m + M.capZero f m := by
  apply AddMonoidHom.ext
  rintro ⟨z,hz⟩
  obtain ⟨w,_,rfl⟩ := hz
  apply Subtype.ext
  change w ⊤ • (L.tensor M).capPrime (gen.tensor f) m ⊤ =
    w ⊤ • L.capPrime gen m ⊤ + w ⊤ • M.capPrime f m ⊤
  rw [capPrime_tensor gen f, zsmul_add]

end Frames


/-! ## 大域切断で生成されない直線束も含めた有理切断による構成 -/

section Rational
variable [AlgebraicGeometry.IsNoetherian T]

theorem order_exists (h : y ⋖ x) {u : LocalRing x} (hu : IsUnit u) :
    ∃ n : ℤ, HasOrder h.1.le u n := by
  obtain ⟨z,_,hz⟩ := finiteDivisors_of_noetherian T x u hu
  exact ⟨z y, hz y h⟩

def ordAt (h : y ⋖ x) {u : LocalRing x} (hu : IsUnit u) : ℤ :=
  (order_exists h hu).choose

theorem ordAt_spec (h : y ⋖ x) {u : LocalRing x} (hu : IsUnit u) :
    HasOrder h.1.le u (ordAt h hu) :=
  (order_exists h hu).choose_spec

theorem ordAt_mul (h : y ⋖ x) {u v : LocalRing x} (hu : IsUnit u) (hv : IsUnit v) :
    ordAt h (hu.mul hv) = ordAt h hu + ordAt h hv := by
  apply order_unique h.1.le (ordAt_spec h (hu.mul hv))
  obtain ⟨a,b,m,n,ha,hb,he,hm,hn,hr⟩ :=
    (order_iff_field _ _ _).mp (ordAt_spec h hu)
  obtain ⟨c,d,k,l,hc,hd,hf,hk,hl,hs⟩ :=
    (order_iff_field _ _ _).mp (ordAt_spec h hv)
  have hc' : IsUnit (germ h.1.le c) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hc
  have hd' : IsUnit (germ h.1.le d) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hd
  apply (order_iff_field _ _ _).mpr
  refine ⟨a*c,b*d,m+k,n+l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero ha hc
  · rw [map_mul]; exact mul_ne_zero hb hd
  · rw [map_mul, map_mul, map_mul, he, hf, mul_mul_mul_comm]
  · rw [colength_mul _ _ _ hc', hm,hk,Nat.cast_add]
  · rw [colength_mul _ _ _ hd', hn,hl,Nat.cast_add]
  · omega

theorem ordAt_zero (h : y ⋖ x) {u : LocalRing x} (hu : IsUnit u)
    (a : LocalRing y) (ha : IsUnit a) (he : germ h.1.le a = u) :
    ordAt h hu = 0 :=
  order_unique h.1.le (ordAt_spec h hu) (he ▸ order_zero_of_unit h.1.le a ha)

theorem ordAt_congr (h : y ⋖ x) {u v : LocalRing x} (hu : IsUnit u) (hv : IsUnit v)
    (he : u = v) : ordAt h hu = ordAt h hv := by
  subst v
  rfl

namespace Frames
variable (L : Frames T)

def ratioGerm (h : x ⤳ y) : LocalRing x :=
  T.presheaf.germ (L.U y ⊓ L.U x) x
    ⟨h.mem_open (L.U y).isOpen (L.mem y),L.mem x⟩ (L.transition y x).val

omit [AlgebraicGeometry.IsNoetherian T] in
theorem ratioUnit (h : x ⤳ y) : IsUnit (L.ratioGerm h) :=
  (L.transition y x).isUnit.map (T.presheaf.germ (L.U y ⊓ L.U x) x
    ⟨h.mem_open (L.U y).isOpen (L.mem y),L.mem x⟩).hom

theorem transition_order_zero (h : y ⋖ x) (hy : y ∈ L.U x) :
    ordAt h (L.ratioUnit h.1.le) = 0 := by
  let a := T.presheaf.germ (L.U y ⊓ L.U x) y ⟨L.mem y,hy⟩
  exact ordAt_zero h _ (a (L.transition y x).val) ((L.transition y x).isUnit.map a.hom)
    (germ_of_section h.1.le (U := L.U y ⊓ L.U x) ⟨L.mem y,hy⟩ _)

open Classical in
/-- 自明化 Uₓ 上の有理切断 1 の因子を閉包上で計算。 -/
def frameCycle (x : T) : Cycle T := by
  let v : T → ℤ := fun y => if h : y ⋖ x then ordAt h (L.ratioUnit h.1.le) else 0
  have hfin : (Function.support v).Finite := by
    refine (finite_boundary x (L.U x) (L.mem x)).subset ?_
    intro y hy
    change v y ≠ 0 at hy
    by_cases h : y ⋖ x
    · exact ⟨h,fun he => hy (by simp only [v,dif_pos h,L.transition_order_zero h he])⟩
    · exact (hy (by simp [v,h])).elim
  exact Finsupp.ofSupportFinite v hfin

theorem frameAt (h : y ⋖ x) :
    L.frameCycle x y = ordAt h (L.ratioUnit h.1.le) := by
  classical
  simp [frameCycle,Finsupp.ofSupportFinite_coe,h]

theorem frameAway (h : ¬ y ⋖ x) : L.frameCycle x y = 0 := by
  classical
  simp [frameCycle,Finsupp.ofSupportFinite_coe,h]

/-- 直線束の有理切断と大域切断を、主因子による差まで比較する。 -/
theorem section_sub_frame (s : L.Section) (hs : IsUnit (s.eqn x)) :
    Principal ((s.data x hs).cycle - L.frameCycle x) := by
  let A := s.data x hs
  refine ⟨x, s.eqn x, hs, ?_, ?_⟩
  · intro y hy
    by_contra h
    exact hy (by rw [Finsupp.sub_apply,A.away h,L.frameAway h,sub_zero])
  · intro y h
    have hg := A.generic y h
    have ha : HasOrder h.1.le (germ h.1.le (A.eqn y)) (A.cycle y) := by
      refine ⟨A.eqn y, 1, _, 0, hg, by simp, by simp,
        (ENat.coe_toNat (colength_finite h hg)).symm, by simp [colength], ?_⟩
      rw [A.atPoint h, Nat.cast_zero, sub_zero]
    have e : germ h.1.le (A.eqn y) = L.ratioGerm h.1.le * s.eqn x := s.at_generic h.1.le
    rw [e] at ha
    have he := order_unique _ ha (ordAt_spec h ((L.ratioUnit h.1.le).mul hs))
    rw [ordAt_mul h (L.ratioUnit h.1.le) hs] at he
    rw [Finsupp.sub_apply, L.frameAt h, he, add_sub_cancel_left]
    exact ordAt_spec h hs

/-- 任意の直線束に対する第一 Chern 類と素サイクルの交叉。 -/
def firstPrime (m : ℤ) (x : T) : CH T m := QuotientAddGroup.mk (L.frameCycle x)

theorem firstPrime_eq (m : ℤ) (s : L.Section) (hs : IsUnit (s.eqn x)) :
    (s.data x hs).classOf m = L.firstPrime m x := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.subset_closure (Or.inl (L.section_sub_frame s hs))

theorem capPrime_eq_firstPrime (gen : L.Generated) (m : ℤ) (x : T) :
    L.capPrime gen m x = L.firstPrime m x :=
  L.firstPrime_eq m _ (gen x).choose_spec

omit [AlgebraicGeometry.IsNoetherian T] in
theorem tensor_ratio (M : Frames T) (h : x ⤳ y) :
    (L.tensor M).ratioGerm h = L.ratioGerm h * M.ratioGerm h := by
  exact prodUnit_germ (W := (L.U y ⊓ M.U y) ⊓ (L.U x ⊓ M.U x))
    (inf_le_inf inf_le_left inf_le_left) (inf_le_inf inf_le_right inf_le_right) x
    ⟨⟨h.mem_open (L.U y).isOpen (L.mem y), h.mem_open (M.U y).isOpen (M.mem y)⟩,
      L.mem x, M.mem x⟩ (L.transition y x) (M.transition y x)

theorem frameCycle_tensor (M : Frames T) (x : T) :
    (L.tensor M).frameCycle x = L.frameCycle x + M.frameCycle x := by
  ext y
  rw [Finsupp.add_apply]
  by_cases h : y ⋖ x
  · rw [frameAt _ h, frameAt _ h, frameAt _ h, ← ordAt_mul]
    exact ordAt_congr h _ _ (L.tensor_ratio M h.1.le)
  · rw [frameAway _ h, frameAway _ h, frameAway _ h, zero_add]

theorem firstPrime_tensor (M : Frames T) (m : ℤ) (x : T) :
    (L.tensor M).firstPrime m x = L.firstPrime m x + M.firstPrime m x := by
  unfold firstPrime
  rw [frameCycle_tensor, QuotientAddGroup.mk_add]

/-- 直線束の自明化の変更を表す単元の族。必要な変換則は
各特殊化の始点における等式だけでよい。 -/
structure FrameChange (L M : Frames T) where
  scale : ∀ y : T, (LocalRing y)ˣ
  law : ∀ {x y : T} (h : x ⤳ y),
    L.ratioGerm h * (scale x).val = M.ratioGerm h * germ h (scale y).val

theorem frame_difference {M : Frames T} (e : FrameChange L M) (x : T) :
    Principal (M.frameCycle x - L.frameCycle x) := by
  refine ⟨x, (e.scale x).val, (e.scale x).isUnit, ?_, ?_⟩
  · intro y hy
    by_contra hn
    exact hy (by rw [Finsupp.sub_apply, M.frameAway hn, L.frameAway hn, sub_zero])
  · intro y h
    let u := (e.scale x).isUnit
    let v := (e.scale y).isUnit.map (germ h.1.le)
    have H := ordAt_congr h ((L.ratioUnit h.1.le).mul u) ((M.ratioUnit h.1.le).mul v)
      (e.law h.1.le)
    rw [ordAt_mul h (L.ratioUnit h.1.le) u,ordAt_mul h (M.ratioUnit h.1.le) v,
      ordAt_zero h v _ (e.scale y).isUnit rfl, add_zero] at H
    rw [Finsupp.sub_apply, frameAt _ h, frameAt _ h, ← H, add_sub_cancel_left]
    exact ordAt_spec h u

theorem firstPrime_invariant {M : Frames T} (e : FrameChange L M) (m : ℤ) (x : T) :
    M.firstPrime m x = L.firstPrime m x := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.subset_closure (Or.inl (L.frame_difference e x))

end Frames
end Rational

namespace Frames
variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
  (L : Frames X) (m : ℤ)

theorem firstPrime_mem : L.firstPrime m ⊤ ∈ degree X m 1 := by
  refine ⟨L.frameCycle ⊤, fun y hy => codim_one_of_cover ?_, rfl⟩
  exact Classical.byContradiction fun he => hy (L.frameAway he)

/-- 第一 Chern 類の余次元零への作用。大域切断による生成は不要。 -/
def firstChern : degree X m 0 →+ degree X m 1 :=
  ((fromTop m (L.firstPrime m ⊤)).domRestrict (degree X m 0)).codRestrict _ (by
    rintro ⟨z,hz⟩
    obtain ⟨w,_,rfl⟩ := hz
    exact (degree X m 1).zsmul_mem (L.firstPrime_mem m) (w ⊤))

theorem firstChern_tensor (M : Frames X) :
    (L.tensor M).firstChern m = L.firstChern m + M.firstChern m := by
  apply AddMonoidHom.ext
  rintro ⟨z,hz⟩
  obtain ⟨w,_,rfl⟩ := hz
  apply Subtype.ext
  change w ⊤ • (L.tensor M).firstPrime m ⊤ =
    w ⊤ • L.firstPrime m ⊤ + w ⊤ • M.firstPrime m ⊤
  rw [firstPrime_tensor, zsmul_add]

theorem firstChern_eq_capZero (gen : L.Generated) : L.firstChern m = L.capZero gen m := by
  apply AddMonoidHom.ext
  rintro ⟨z,hz⟩
  obtain ⟨w,_,rfl⟩ := hz
  apply Subtype.ext
  change w ⊤ • L.firstPrime m ⊤ = w ⊤ • L.capPrime gen m ⊤
  rw [capPrime_eq_firstPrime]

theorem firstChern_invariant {M : Frames X} (e : FrameChange L M) :
    M.firstChern m = L.firstChern m := by
  apply AddMonoidHom.ext
  rintro ⟨z,hz⟩
  obtain ⟨w,_,rfl⟩ := hz
  apply Subtype.ext
  change w ⊤ • M.firstPrime m ⊤ = w ⊤ • L.firstPrime m ⊤
  rw [L.firstPrime_invariant e]

end Frames

end H4.Generic.Cycles
end
end

/-! ## ClosedCut -/
section
/-!
# 閉埋め込みと因子の固有交叉に対する射影公式

i : X ⟶ Y を閉埋め込み、W を X の整閉部分スキームとする。
i(W) を含まない因子 D の局所方程式を用いて
i_*((i^*D)・[W]) = D・[i(W)] をサイクル上で、従って整係数および法 m の商群上で示す。
局所方程式は i(W) の一般点の近傍で単元とし、余次元 1 の各特殊化で
W の関数体への像が非零であるとする。局所方程式を直接使う計算には自己交叉の場合は含まない。

次に、任意の直線束の有理切断を用いて、一般の有限サイクルと第一 Chern 類の
交叉の射影公式を示す。次元 1 以下では交叉の入力も商群上で扱う。

参照 Stacks Project, Tags 02R3, 02SU (Lemma 42.26.4), 02U4.
-/

open CategoryTheory AlgebraicGeometry Topology
noncomputable section
namespace H4.Generic.Cycles

universe u
section Powers

variable {T : Scheme.{u}} [AlgebraicGeometry.IsNoetherian T]
  (w : T) (b : ∀ y : T, LocalRing y)
  (hb : ∀ y : T, ∀ h : y ⋖ w, IsUnit (germ h.1.le (b y)))
  (ht : ∃ U : T.Opens, w ∈ U ∧ ∀ y ∈ U, IsUnit (b y))

/-- 局所方程式の n 乗で定まる交叉サイクル。 -/
def cutPower (n : ℕ) : Cycle T :=
  cut w (fun y => (b y) ^ n)
    (by intro y h; rw [map_pow]; exact (hb y h).pow n)
    (by obtain ⟨U, hw, hU⟩ := ht; exact ⟨U, hw, fun y hy => (hU y hy).pow n⟩)

theorem cutPower_succ (n : ℕ) :
    cutPower w b hb ht (n+1) = cutPower w b hb ht n + cut w b hb ht := by
  ext y
  unfold cutPower
  rw [Finsupp.add_apply]
  by_cases h : y ⋖ w
  · rw [cut_at _ _ _ _ h, cut_at _ _ _ _ h, cut_at _ _ _ _ h, pow_succ,
      colength_mul _ _ _ (hb y h),
      ENat.toNat_add (colength_finite h (a := b y ^ n) (by rw [map_pow]; exact (hb y h).pow n))
        (colength_finite h (hb y h)), Nat.cast_add]
  · have hz (c : ∀ t : T, LocalRing t) (hc hs) : cut w c hc hs y = 0 :=
      not_ne_iff.mp (mt (cut_support w c hc hs y) h)
    rw [hz, hz, hz, zero_add]

theorem cutPower_eq (n : ℕ) :
    cutPower w b hb ht n = n • cut w b hb ht := by
  induction n with
  | zero =>
    rw [zero_smul]
    ext y
    unfold cutPower
    by_cases h : y ⋖ w
    · simp [cut_at _ _ _ _ h, colength]
    · exact not_ne_iff.mp (mt (cut_support w _ _ _ y) h)
  | succ n ih => rw [cutPower_succ, ih, succ_nsmul]

end Powers

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (x : X) (a : ∀ y : Y, LocalRing y)

/-- 局所方程式を茎の全射で引き戻す。 -/
def pullEquation (y : X) : LocalRing y := closedStalk f y (a (f y))

theorem pullEquation_regular (ha : ∀ y : Y, ∀ h : y ⋖ f x, IsUnit (germ h.1.le (a y))) :
    ∀ y : X, ∀ h : y ⋖ x, IsUnit (germ h.1.le (pullEquation f a y)) := by
  intro y h
  unfold pullEquation
  rw [← closed_natural]
  exact (ha _ ((closed_covBy_iff f).mpr h)).map _

omit [IsClosedImmersion f] in
theorem pullEquation_open (hs : ∃ U : Y.Opens, f x ∈ U ∧ ∀ y ∈ U, IsUnit (a y)) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnit (pullEquation f a y) := by
  obtain ⟨U, hx, hu⟩ := hs
  exact ⟨f ⁻¹ᵁ U, hx, fun y hy => (hu (f y) hy).map _⟩

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (ha : ∀ y : Y, ∀ h : y ⋖ f x, IsUnit (germ h.1.le (a y)))
    (hs : ∃ U : Y.Opens, f x ∈ U ∧ ∀ y ∈ U, IsUnit (a y))

/-- 各余次元 1 の点で重複度が一致するので、サイクルの等式が成り立つ。 -/
theorem closedCycle_cut :
    closedCycle f (cut x (pullEquation f a)
      (pullEquation_regular f x a ha) (pullEquation_open f x a hs)) =
    cut (f x) a ha hs := by
  ext y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hy
    rw [closedCycle_apply]
    by_cases h : y ⋖ x
    · rw [cut_at _ _ _ _ h, cut_at _ _ _ _ ((closed_covBy_iff f).mpr h),
        pullEquation, closed_colength]
    · have h' := (closed_covBy_iff f).not.mpr h
      rw [not_ne_iff.mp (mt (cut_support x _ _ _ y) h),
        not_ne_iff.mp (mt (cut_support (f x) a ha hs (f y)) h')]
  · rw [closedCycle_outside f _ _ hy]
    symm
    by_contra h
    exact hy (closed_specializations f (cut_support (f x) a ha hs y h).1.le)

/-- 射影公式。交叉サイクルの類の等式であり、商群上の一般の交叉積は用いない。 -/
theorem closedPush_cut (m : ℤ) :
    closedPush f m (QuotientAddGroup.mk (cut x (pullEquation f a)
      (pullEquation_regular f x a ha) (pullEquation_open f x a hs))) =
    QuotientAddGroup.mk (cut (f x) a ha hs) := by
  rw [closedPush_mk, closedCycle_cut]

/-- 局所方程式を制限してから n 乗し、像へ押し出す。 -/
theorem closedPush_cutPower (m : ℤ) (n : ℕ) :
    closedPush f m (QuotientAddGroup.mk (cutPower x (pullEquation f a)
      (pullEquation_regular f x a ha) (pullEquation_open f x a hs) n)) =
    n • (QuotientAddGroup.mk (cut (f x) a ha hs) : CH Y m) := by
  rw [closedPush_mk, cutPower_eq, map_nsmul, closedCycle_cut]
  exact map_nsmul (QuotientAddGroup.mk' (relations Y m)) _ _

/-- 原稿 §4 の OGr の計算に現れる行列式の指数 n+1, n の差。
二つの行列式の因子を同じ切断の冪で表したとき、Wu 公式の右辺を
交叉サイクルの類として計算する。接束の同定と Wu 公式自体はここでは扱わない。 -/
theorem closedPush_det_difference (m : ℤ) (n : ℕ) :
    closedPush f m
      ((QuotientAddGroup.mk (cutPower x (pullEquation f a)
        (pullEquation_regular f x a ha) (pullEquation_open f x a hs) (n+1)) : CH X m) -
       QuotientAddGroup.mk (cutPower x (pullEquation f a)
        (pullEquation_regular f x a ha) (pullEquation_open f x a hs) n)) =
    QuotientAddGroup.mk (cut (f x) a ha hs) := by
  rw [map_sub, closedPush_cutPower f x a ha hs, closedPush_cutPower f x a ha hs, succ_nsmul, add_sub_cancel_left]

/-- 二次超曲面中の線形空間に関する法束の行列式に対応する指数 j+3, 2。
法 2 では 2 乗の切断に由来する項が消える。 -/
theorem closedPush_det_quadric (j : ℕ) :
    closedPush f 2
      ((QuotientAddGroup.mk (cutPower x (pullEquation f a)
        (pullEquation_regular f x a ha) (pullEquation_open f x a hs) (j+3)) : CH X 2) -
       QuotientAddGroup.mk (cutPower x (pullEquation f a)
        (pullEquation_regular f x a ha) (pullEquation_open f x a hs) 2)) =
    (j+3) • (QuotientAddGroup.mk (cut (f x) a ha hs) : CH Y 2) := by
  have h2 (v : CH Y 2) : (2 : ℕ) • v = 0 := by
    rw [← natCast_zsmul]
    exact multiple_zero 2 v
  rw [map_sub, closedPush_cutPower f x a ha hs, closedPush_cutPower f x a ha hs, h2, sub_zero]

namespace Frames

variable {T U : Scheme.{u}} (L : Frames U) (i : T ⟶ U)

private theorem pull_germ (W : U.Opens) (t : T) (ht : i t ∈ W) (b : Γ(U,W)) :
    (i.stalkMap t).hom (U.presheaf.germ W (i t) ht b) =
      T.presheaf.germ (i ⁻¹ᵁ W) t ht (i.app W b) :=
  i.germ_stalkMap_apply W t ht b

/-- 自明化と変換関数による直線束の引き戻し。 -/
def pull : Frames T where
  U t := i ⁻¹ᵁ L.U (i t)
  mem t := L.mem (i t)
  transition t t' := Units.map (i.app (L.U (i t) ⊓ L.U (i t'))).hom.toMonoidHom
    (L.transition (i t) (i t'))
  cocycle t t' t'' z h h' h'' := by
    have E := congrArg (i.stalkMap z).hom (L.cocycle (i t) (i t') (i t'') (i z) h h' h'')
    erw [map_mul, pull_germ, pull_germ, pull_germ] at E
    exact E

variable {L}

/-- 直線束の大域切断を引き戻す。 -/
def Section.pull (s : L.Section) : (L.pull i).Section where
  coord t := i.app (L.U (i t)) (s.coord (i t))
  change t t' z h h' := by
    have E := congrArg (i.stalkMap z).hom (s.change (i t) (i t') (i z) h h')
    erw [map_mul, pull_germ, pull_germ, pull_germ] at E
    exact E

theorem Section.pull_eqn (s : L.Section) (t : T) :
    (s.pull i).eqn t = (i.stalkMap t).hom (s.eqn (i t)) :=
  (pull_germ i _ t (L.mem (i t)) (s.coord (i t))).symm

theorem Section.pull_unit (s : L.Section) (t : T) (hs : IsUnit (s.eqn (i t))) :
    IsUnit ((s.pull i).eqn t) := by
  rw [s.pull_eqn]
  exact hs.map _

theorem Generated.pull (gen : L.Generated) : (L.pull i).Generated := by
  intro t
  obtain ⟨s,hs⟩ := gen (i t)
  exact ⟨s.pull i, s.pull_unit i t hs⟩

variable [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian U]
  [IsClosedImmersion i]

variable (L)

omit [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian U] [IsClosedImmersion i] in
/-- 変換関数の一般点での芽は、茎上の写像と可換。 -/
theorem pull_ratio {x y : T} (h : x ⤳ y) :
    (L.pull i).ratioGerm h = closedStalk i x (L.ratioGerm (h.map i.continuous)) :=
  (pull_germ i (L.U (i y) ⊓ L.U (i x)) x
    ⟨(h.map i.continuous).mem_open (L.U (i y)).isOpen (L.mem (i y)), L.mem (i x)⟩
    (L.transition (i y) (i x)).val).symm

/-- 任意の直線束に対して、自明化から定める有理切断を使うと、
閉埋め込みの前後で同じ交叉サイクルが得られる。 -/
theorem closedCycle_frameCycle (t : T) :
    closedCycle i ((L.pull i).frameCycle t) = L.frameCycle (i t) := by
  ext y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hy
    rw [closedCycle_apply]
    by_cases h : y ⋖ t
    · have hi := (closed_covBy_iff i).mpr h
      rw [frameAt _ h, frameAt _ hi]
      refine order_unique hi.1.le ?_ (ordAt_spec hi _)
      apply closed_order i h.1.le
      rw [← pull_ratio]
      exact ordAt_spec h _
    · rw [frameAway _ h, frameAway _ ((closed_covBy_iff i).not.mpr h)]
  · rw [closedCycle_outside i _ _ hy, frameAway _ (fun h => hy (closed_specializations i h.1.le))]

/-- 素サイクルでの第一 Chern 類の射影公式。 -/
theorem closedPush_firstPrime (m : ℤ) (t : T) :
    closedPush i m ((L.pull i).firstPrime m t) = L.firstPrime m (i t) := by
  rw [firstPrime, firstPrime, closedPush_mk, closedCycle_frameCycle]

variable {L} in
theorem closedPush_capPrime (gen : L.Generated) (m : ℤ) (t : T) :
    closedPush i m ((L.pull i).capPrime (gen.pull i) m t) = L.capPrime gen m (i t) := by
  rw [capPrime_eq_firstPrime, capPrime_eq_firstPrime, closedPush_firstPrime]

/-- 交叉を任意の有限サイクルへ加法的に延長する。 -/
def capCycle (m : ℤ) : Cycle U →+ CH U m :=
  Finsupp.liftAddHom fun u => zmultiplesHom _ (L.firstPrime m u)

theorem capCycle_single (m : ℤ) (u : U) (n : ℤ) :
    L.capCycle m (Finsupp.single u n) = n • L.firstPrime m u := by
  unfold capCycle
  rw [Finsupp.liftAddHom_apply_single]
  rfl

/-- 交叉の入力はサイクル、等式の値は Chow 群。 -/
theorem closedPush_capCycle (m : ℤ) (z : Cycle T) :
    closedPush i m ((L.pull i).capCycle m z) = L.capCycle m (closedCycle i z) := by
  suffices h : (closedPush i m).comp ((L.pull i).capCycle m) =
      (L.capCycle m).comp (closedCycle i) from DFunLike.congr_fun h z
  apply Finsupp.addHom_ext
  intro t n
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, closedCycle_single,
    capCycle_single, capCycle_single, map_zsmul, closedPush_firstPrime]

theorem firstPrime_at_min (m : ℤ) (u : U) (hu : IsMin u) :
    L.firstPrime m u = 0 := by
  have h : L.frameCycle u = 0 := by
    ext y
    exact L.frameAway (fun h => h.1.not_ge (hu h.1.le))
  rw [firstPrime, h, QuotientAddGroup.mk_zero]

/-- 次元 1 以下では主因子の成分は閉点なので、再度の交叉は消える。 -/
theorem capCycle_principal (m : ℤ) (dimU : Order.krullDim U ≤ 1)
    (z : Cycle U) (hp : Principal z) : L.capCycle m z = 0 := by
  obtain ⟨x, _, _, hs, _⟩ := hp
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro y hy
  have h := (hs y (Finsupp.mem_support_iff.mp hy)).1
  have hmin : IsMin y := (Order.krullDim_le_one_iff.mp dimU y).resolve_right
    (fun hmax => h.not_ge (hmax h.le))
  rw [capCycle_single, firstPrime_at_min L m y hmin, smul_zero]

/-- 次元 1 以下のネーター・スキームでは交叉を商群上の準同型として定義できる。 -/
def capCurve (m : ℤ) (dimU : Order.krullDim U ≤ 1) : CH U m →+ CH U m :=
  QuotientAddGroup.lift _ (L.capCycle m) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change L.capCycle m z = 0
    rcases hz with hp | ⟨w, rfl⟩
    · exact capCycle_principal L m dimU z hp
    · rw [map_zsmul, multiple_zero])

theorem capCurve_mk (m : ℤ) (dimU : Order.krullDim U ≤ 1) (z : Cycle U) :
    L.capCurve m dimU (QuotientAddGroup.mk z) = L.capCycle m z := rfl

omit [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian U] in
include i in
theorem closed_dim_le : Order.krullDim T ≤ Order.krullDim U :=
  Order.krullDim_le_of_strictMono i (fun _ _ h => (closed_lt_iff i).mpr h)

/-- 次元 1 以下では、任意の Chow 類を入力とする閉埋め込みの射影公式。 -/
theorem closedPush_capCurve (m : ℤ) (dimU : Order.krullDim U ≤ 1)
    (c : CH T m) :
    closedPush i m ((L.pull i).capCurve m ((closed_dim_le i).trans dimU) c) =
      L.capCurve m dimU (closedPush i m c) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [capCurve_mk, closedPush_mk, capCurve_mk, closedPush_capCycle]

variable {L}
variable (L) in
/-- 直線束のテンソル冪を変換関数の冪で表す。 -/
def power (n : ℕ) : Frames U where
  U := L.U
  mem := L.mem
  transition x y := L.transition x y ^ n
  cocycle x y z w hx hy hz := by
    have h (W : U.Opens) (hw : w ∈ W) (u : Γ(U,W)ˣ) :
        U.presheaf.germ W w hw ((u ^ n).val) = (U.presheaf.germ W w hw u.val)^n := by
      rw [Units.val_pow_eq_pow_val]
      exact map_pow (U.presheaf.germ W w hw).hom _ _
    erw [h, h, h, ← mul_pow, L.cocycle x y z w hx hy hz]

variable (L)

omit [AlgebraicGeometry.IsNoetherian U] in
/-- 変換関数の冪の芽。 -/
theorem power_ratio {x y : U} (h : x ⤳ y) (n : ℕ) :
    (L.power n).ratioGerm h = (L.ratioGerm h)^n := by
  let hx : x ∈ L.U y ⊓ L.U x := ⟨h.mem_open (L.U y).isOpen (L.mem y), L.mem x⟩
  change U.presheaf.germ (L.U y ⊓ L.U x) x hx ((L.transition y x ^ n).val) = _
  rw [Units.val_pow_eq_pow_val]
  exact map_pow (U.presheaf.germ (L.U y ⊓ L.U x) x hx).hom _ _

/-- 行列式の指数を 1 増やす効果を、局所環における消滅位数で計算する。 -/
theorem frameCycle_power_succ (n : ℕ) (u : U) :
    (L.power (n+1)).frameCycle u = (L.power n).frameCycle u + L.frameCycle u := by
  ext y
  rw [Finsupp.add_apply]
  by_cases h : y ⋖ u
  · rw [frameAt _ h, frameAt _ h, frameAt _ h, ← ordAt_mul]
    exact ordAt_congr h _ _ (by rw [power_ratio, pow_succ, ← power_ratio L h.1.le n])
  · rw [frameAway _ h, frameAway _ h, frameAway _ h, zero_add]

theorem firstPrime_power_succ (m : ℤ) (n : ℕ) (u : U) :
    (L.power (n+1)).firstPrime m u = (L.power n).firstPrime m u + L.firstPrime m u := by
  unfold firstPrime
  rw [frameCycle_power_succ, QuotientAddGroup.mk_add]

/-- Wu 公式の右辺で使う行列式の差。指数の差が 1 の場合。
原稿 §4 の特殊類 e₅ では n=4。接束の同定と Wu 公式自体は別途必要。 -/
theorem closedPush_cap_det (m : ℤ) (n : ℕ) (t : T) :
    closedPush i m
      (((L.pull i).power (n+1)).firstPrime m t -
       ((L.pull i).power n).firstPrime m t) =
    L.firstPrime m (i t) := by
  rw [firstPrime_power_succ, add_sub_cancel_left, closedPush_firstPrime]

end Frames

section Localization
open CategoryTheory.Limits

variable {S B V : Scheme.{u}} [IsIntegral B] (s : B ⟶ S) (v : V ⟶ S)

/-- 底の開集合 U の補集合の逆像に、被約な閉部分スキーム構造を入れる。 -/
def boundaryIdeal (U : B.Opens) : (total s v).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨((pullback.fst s v ⁻¹ᵁ U : (total s v).Opens) : Set (total s v))ᶜ,
      (pullback.fst s v ⁻¹ᵁ U).isOpen.isClosed_compl⟩

omit [IsIntegral B] in
theorem mem_boundary (U : B.Opens) (z : total s v) :
    z ∈ Set.range (boundaryIdeal s v U).subschemeι ↔ pullback.fst s v z ∉ U := by
  rw [Scheme.IdealSheafData.range_subschemeι, boundaryIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- 一般ファイバーへの制限の核は、底の真閉集合の上にある閉部分スキーム
からの押し出しの像の合併。主因子の有限性はネーター性から従う。 -/
theorem closedPush_localization [AlgebraicGeometry.IsNoetherian (total s v)]
    (m : ℤ) (c : CH (total s v) m) :
    resCH s v m c = 0 ↔ ∃ U : B.Opens, genericPoint B ∈ U ∧
      c ∈ (closedPush (boundaryIdeal s v U).subschemeι m).range := by
  rw [localization s v (finiteDivisors_of_noetherian _) m c]
  constructor
  · rintro ⟨z, U, he, hg, hz⟩
    refine ⟨U, hg, (closedPush_range _ _ _).mpr ⟨z, he, ?_⟩⟩
    intro y hy
    exact (mem_boundary s v U y).mpr (fun hu => hy (hz y hu))
  · rintro ⟨U, hg, hc⟩
    obtain ⟨z, he, hz⟩ := (closedPush_range _ _ _).mp hc
    refine ⟨z, U, he, hg, ?_⟩
    intro y hy
    by_contra h
    exact (mem_boundary s v U y).mp (hz y h) hy

end Localization

end H4.Generic.Cycles
end
end

/-! ## SteenrodTransfer -/
section
/-!
# Homological to cohomological squares on the cycle quotient

The geometric inputs are isolated on prime cycles. In particular the
cohomological pushforward formula is *not* one of the hypotheses.
See EKM 60.5, 61.8, 61.10, 61.15. All capping operators act on the
actual quotient, and all pushforwards use residue degrees.
-/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles.Squares
open Product
variable {X Y Z : Scheme.{0}}

abbrev Ch (X : Scheme.{0}) := CH X 2
abbrev Series (X : Scheme.{0}) := ℕ → Ch X
abbrev Capping (X : Scheme.{0}) := ℕ → Ch X →+ Ch X

/-- Values on prime cycles, with a check only on individual principal divisors.
The data are intended to come from a geometric construction of homological squares.
No degree or instability statement follows from these two fields alone. -/
structure Values (X : Scheme.{0}) where
  atPrime : ℕ → X → Ch X
  principal : ∀ i, Kills (atPrime i)

def Values.op (s : Values X) (n : ℕ) : Ch X →+ Ch X :=
  descend (s.atPrime n) (s.principal n) (multiple_zero 2)

@[simp] theorem Values.on_prime (s : Values X) (n : ℕ) (x : X) :
    s.op n (prime 2 x) = s.atPrime n x := descend_prime _ _ _ _

def act (c : Capping X) (a : Series X) : Series X :=
  fun n => ∑ i ∈ Finset.range (n+1), c (n-i) (a i)

def cohom (c : Capping X) (s : Values X) (a : Ch X) : Series X :=
  act c (fun i => s.op i a)

theorem cohom_add (c : Capping X) (s : Values X) (a b : Ch X) (n : ℕ) :
    cohom c s (a+b) n = cohom c s a n + cohom c s b n := by
  simp only [cohom, act, map_add, Finset.sum_add_distrib]

def component (c : Capping X) (s : Values X) (n : ℕ) : Ch X →+ Ch X where
  toFun a := cohom c s a n
  map_zero' := by simp [cohom,act]
  map_add' a b := cohom_add c s a b n

theorem cohom_zero (c : Capping X) (s : Values X)
    (hc : ∀ a, c 0 a = a) (hs : ∀ x : X, s.atPrime 0 x = prime 2 x) (a : Ch X) :
    cohom c s a 0 = a := by
  have he : s.op 0 = AddMonoidHom.id _ := ext_prime fun x => (s.on_prime 0 x).trans (hs x)
  simp [cohom,act,hc,he]

theorem push_prime (f : X ⟶ Y) [IsProper f] (h : DivisorCriterion f) (x : X) :
    properPush f h 2 (prime 2 x) = (residueDegree f x : ℤ) • prime 2 (f x) :=
  properPush_single f h 2 x

/-- The only transfer test on homological values. At contracted subvarieties
this is a vanishing requirement, not a degree-one identity. -/
def Transfers (p : Ch X →+ Ch Y) (s : Values X) (t : Values Y) : Prop :=
  ∀ i x, p (s.atPrime i x) = t.op i (p (prime 2 x))

theorem transfer_iff (f : X ⟶ Y) [IsProper f] (h : DivisorCriterion f)
    (s : Values X) (t : Values Y) :
    Transfers (properPush f h 2) s t ↔
      ∀ i x, properPush f h 2 (s.atPrime i x) =
        (residueDegree f x : ℤ) • t.atPrime i (f x) := by
  simp only [Transfers,push_prime,map_zsmul,Values.on_prime]

theorem Transfers.all {s : Values X} {t : Values Y} {p : Ch X →+ Ch Y}
    (h : Transfers p s t) (i : ℕ) (a : Ch X) :
    p (s.op i a) = t.op i (p a) := by
  have he : p.comp (s.op i) = (t.op i).comp p := by
    apply ext_prime
    intro x
    simp only [AddMonoidHom.comp_apply,Values.on_prime,h i x]
  exact DFunLike.congr_fun he a

theorem Transfers.comp {s : Values X} {t : Values Y} {u : Values Z}
    {p : Ch X →+ Ch Y} {q : Ch Y →+ Ch Z} (hp : Transfers p s t)
    (hq : Transfers q t u) : Transfers (q.comp p) s u := by
  intro i x
  rw [AddMonoidHom.comp_apply, hp i x, hq.all]
  rfl

/-- Projection formula for the coefficients, reduced to prime cycles. -/
def Projects (p : Ch X →+ Ch Y) (pull : Capping X) (cY : Capping Y) : Prop :=
  ∀ i x, p (pull i (prime 2 x)) = cY i (p (prime 2 x))

theorem Projects.all {p : Ch X →+ Ch Y} {b : Capping X} {c : Capping Y}
    (h : Projects p b c) (i : ℕ) (a : Ch X) : p (b i a) = c i (p a) := by
  have he : p.comp (b i) = (c i).comp p := ext_prime (h i)
  exact DFunLike.congr_fun he a

/-- Relative Whitney formula in operator form.
For a smooth projection, b = f* c(TY) and r = c(-Tf).
For a regular immersion, r = c(N). -/
def Whitney (b r cX : Capping X) : Prop :=
  ∀ a : Series X, act b a = act r (act cX a)

theorem corrected {p : Ch X →+ Ch Y} {s : Values X} {t : Values Y}
    {b r cX : Capping X} {cY : Capping Y} (tr : Transfers p s t)
    (proj : Projects p b cY) (seq : Whitney b r cX) (a : Ch X) (n : ℕ) :
    cohom cY t (p a) n =
      ∑ i ∈ Finset.range (n+1), p (r (n-i) (cohom cX s a i)) := by
  calc
    _ = p (act b (fun i => s.op i a) n) := by
      simp only [cohom,act,map_sum,proj.all,tr.all]
    _ = _ := by rw [seq _]; unfold cohom; rw [act,map_sum]

theorem proper_formula (f : X ⟶ Y) [IsProper f] (h : DivisorCriterion f)
    (s : Values X) (t : Values Y) (b r cX : Capping X) (cY : Capping Y)
    (tr : ∀ i x, properPush f h 2 (s.atPrime i x) =
        (residueDegree f x : ℤ) • t.atPrime i (f x))
    (proj : Projects (properPush f h 2) b cY) (seq : Whitney b r cX)
    (a : Ch X) (n : ℕ) :
    cohom cY t (properPush f h 2 a) n =
      ∑ i ∈ Finset.range (n+1), properPush f h 2 (r (n-i) (cohom cX s a i)) :=
  corrected ((transfer_iff f h s t).2 tr) proj seq a n

/-- For an integral smooth source the fundamental-class normalization is
c(TX) cap Sq_*([X]) = [X]. The other coefficients vanish. -/
def Normalized [IsIntegral X] (s : Values X) (cX : Capping X) : Prop :=
  ∀ i, cohom cX s (prime 2 (genericPoint X)) i =
    if i = 0 then prime 2 (genericPoint X) else 0

theorem wu (j : X ⟶ Y) [IsClosedImmersion j] [IsIntegral X]
    (s : Values X) (t : Values Y) (b normal cX : Capping X) (cY : Capping Y)
    (tr : Transfers (closedPush j 2) s t)
    (proj : Projects (closedPush j 2) b cY) (seq : Whitney b normal cX)
    (unit : Normalized s cX) (n : ℕ) :
    cohom cY t (prime 2 (j (genericPoint X))) n =
      closedPush j 2 (normal n (prime 2 (genericPoint X))) := by
  have he : closedPush j 2 (prime 2 (genericPoint X)) = prime 2 (j (genericPoint X)) :=
    closedPush_single j 2 _ 1
  rw [← he, corrected tr proj seq, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [unit 0]
  · intro i _ hi
    rw [unit i, if_neg hi, map_zero, map_zero]

/-- Cartan from the exterior square and the diagonal, EKM 61.15. -/
theorem cartan (s : Values X) (ss : Values Z) (c : Capping X) (cc : Capping Z)
    (T : Table X 2) (cross : Ch X →+ Ch X →+ Ch Z) (diag : Ch Z →+ Ch X)
    (meet : ∀ a b, diag (cross a b) = T.meet a b)
    (natural : ∀ n x, cohom c s (diag x) n = diag (cohom cc ss x n))
    (external : ∀ n a b, cohom cc ss (cross a b) n =
      ∑ i ∈ Finset.range (n+1), cross (cohom c s a i) (cohom c s b (n-i)))
    (n : ℕ) (a b : Ch X) :
    cohom c s (T.meet a b) n =
      ∑ i ∈ Finset.range (n+1), T.meet (cohom c s a i) (cohom c s b (n-i)) := by
  rw [← meet,natural,external,map_sum]
  simp only [meet]

end H4.Generic.Cycles.Squares
end
end

/-! ## SmoothGenerators -/
section
/-! # A presentation criterion for homological operations

Work over a fixed base. In characteristic zero one can aim to take
the sources to be smooth integral varieties and the values to be
c(-T) on their fundamental classes. There are two separate obligations:
finding representatives and proving that all relations lift. Neither
of these is asserted for arbitrary schemes. Covariance follows from
composition, without adding another transfer axiom.
-/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles.Squares
open Product
variable {S X Y : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}

/-- The fixed collection of allowed sources is independent of the target.
In applications the sources are smooth, and segre i is the i-th
inverse tangent Chern class capped with their fundamental class. -/
structure Sources (S : Scheme.{0}) where
  I : Type 1
  space : I → Scheme.{0}
  [integral : ∀ i, IsIntegral (space i)]
  base : ∀ i, space i ⟶ S
  segre : ∀ i, Series (space i)
  constant : ∀ i, segre i 0 = prime 2 (genericPoint (space i))

attribute [instance] Sources.integral

structure SymbolOver (A : Sources S) (p : X ⟶ S) where
  i : A.I
  f : A.space i ⟶ X
  [proper : IsProper f]
  criterion : DivisorCriterion f
  base_eq : f ≫ p = A.base i
attribute [instance] SymbolOver.proper
variable {A : Sources S}

def SymbolOver.value (a : SymbolOver A p) (n : ℕ) : Ch X :=
  properPush a.f a.criterion 2 (A.segre a.i n)

theorem SymbolOver.birational (a : SymbolOver A p) (x : X)
    (image : a.f (genericPoint (A.space a.i)) = x)
    (bir : residueDegree a.f (genericPoint (A.space a.i)) = 1) :
    a.value 0 = prime 2 x := by
  rw [SymbolOver.value,A.constant,push_prime,bir,image,Nat.cast_one,one_smul]

def SymbolOver.post (a : SymbolOver A p) (g : X ⟶ Y) [IsProper g]
    (hg : DivisorCriterion g) (e : g ≫ q = p) : SymbolOver A q where
  i := a.i
  f := a.f ≫ g
  criterion := a.criterion.comp a.f g hg
  base_eq := by rw [Category.assoc,e,a.base_eq]

theorem SymbolOver.post_value (a : SymbolOver A p) (g : X ⟶ Y) [IsProper g]
    (hg : DivisorCriterion g) (e : g ≫ q = p) (n : ℕ) :
    (a.post g hg e).value n = properPush g hg 2 (a.value n) := by
  exact DFunLike.congr_fun (properPush_comp a.f g a.criterion hg 2) (A.segre a.i n)

abbrev Words (A : Sources S) (p : X ⟶ S) := SymbolOver A p →₀ ℤ

def evaluate (A : Sources S) (p : X ⟶ S) (n : ℕ) : Words A p →+ Ch X :=
  Finsupp.liftAddHom fun a =>
    { toFun := fun k : ℤ => k • a.value n
      map_zero' := zero_zsmul (a.value n)
      map_add' := fun _ _ => add_zsmul _ _ _ }

@[simp] theorem evaluate_one (a : SymbolOver A p) (n : ℕ) :
    evaluate A p n (Finsupp.single a 1) = a.value n := by
  unfold evaluate
  rw [Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

structure Presentation (A : Sources S) (p : X ⟶ S) where
  model : X → SymbolOver A p
  realizes : ∀ x, (model x).value 0 = prime 2 x
  relations : ∀ n w, evaluate A p 0 w = 0 → evaluate A p n w = 0

namespace Presentation
variable (P : Presentation A p)

def liftWord : Cycle X →+ Words A p := linear fun x => Finsupp.single (P.model x) 1

theorem lift_zero (z : Cycle X) : evaluate A p 0 (P.liftWord z) = cl 2 z := by
  have he : (evaluate A p 0).comp P.liftWord = cl 2 := by
    apply Finsupp.addHom_ext
    intro x k
    simp only [liftWord,AddMonoidHom.comp_apply,linear_single,map_zsmul,evaluate_one,
      P.realizes,cl_single]
  exact DFunLike.congr_fun he z

def values : Values X where
  atPrime n x := (P.model x).value n
  principal n z hz := by
    have h := P.relations n (P.liftWord z) ((P.lift_zero z).trans (cl_principal 2 hz))
    unfold liftWord at h
    rw [eval_linear] at h
    simp only [evaluate_one] at h
    exact h

theorem op_cl (n : ℕ) (z : Cycle X) :
    P.values.op n (cl 2 z) = evaluate A p n (P.liftWord z) := by
  unfold liftWord
  rw [eval_linear]
  simp only [evaluate_one]
  rfl

/-- Independence from the chosen model, even for a contracted symbol. -/
theorem value (a : SymbolOver A p) (n : ℕ) :
    P.values.op n (a.value 0) = a.value n := by
  obtain ⟨z,hz⟩ := cl_surj 2 (a.value 0)
  have h := P.relations n (P.liftWord z - Finsupp.single a 1) (by
    rw [map_sub,P.lift_zero,hz,evaluate_one,sub_self])
  rw [map_sub,evaluate_one,sub_eq_zero] at h
  rw [← hz,P.op_cl,h]

/-- The proper map may lower dimension. This uses no smoothness of g. -/
theorem transfers (Q : Presentation A q) (g : X ⟶ Y) [IsProper g]
    (hg : DivisorCriterion g) (e : g ≫ q = p) :
    Transfers (properPush g hg 2) P.values Q.values := by
  intro n x
  change properPush g hg 2 ((P.model x).value n) = _
  have he := Q.value ((P.model x).post g hg e) n
  rw [SymbolOver.post_value,P.realizes,SymbolOver.post_value] at he
  exact he.symm

theorem independent (Q : Presentation A p) (n : ℕ) :
    P.values.op n = Q.values.op n := by
  apply ext_prime
  intro x
  have h := P.value (Q.model x) n
  rw [Q.realizes] at h
  exact h.trans (Q.values.on_prime n x).symm

end Presentation
end H4.Generic.Cycles.Squares
end
end

/-! ## SectionSeven -/
section
/-!
# Two applications to the 9/10-variable pair in §4

Both statements use the same CH as the generic restriction. The first
uses the divisor cut of a line bundle, the second
uses the projection from the seven-dimensional linear section times V.
-/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles.Squares
open Product
variable {X Y : Scheme.{0}}

section Determinant
variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

/-- Degree-one Wu formula evaluated by the actual two cut cycles for
det(TY)|X = L^5|X and det(TX) = L^4|X. Geometric identification of
these determinants on the incidence locus remains an input. -/
theorem incidence_first (j : X ⟶ Y) [IsClosedImmersion j]
    (L : Frames Y)
    (s : Values X) (t : Values Y) (b normal cX : Capping X) (cY : Capping Y)
    (tr : Transfers (closedPush j 2) s t)
    (proj : Projects (closedPush j 2) b cY) (seq : Whitney b normal cX)
    (unit : Normalized s cX)
    (det : normal 1 (prime 2 (genericPoint X)) =
      ((L.pull j).power 5).firstPrime 2 (genericPoint X) -
      ((L.pull j).power 4).firstPrime 2 (genericPoint X)) :
    cohom cY t (prime 2 (j (genericPoint X))) 1 =
      L.firstPrime 2 (j (genericPoint X)) := by
  rw [wu j s t b normal cX cY tr proj seq unit, det]
  exact Frames.closedPush_cap_det L j 2 4 _

end Determinant

section Model
/-- The degree-one operation in terms of the determinant of the ambient
tangent bundle. Its action on prime cycles is computed by rational sections. -/
def first [AlgebraicGeometry.IsNoetherian Y] (s : Values Y) (D : Frames Y)
    (h : Kills (D.firstPrime 2)) : Ch Y →+ Ch Y :=
  s.op 1 + descend (D.firstPrime 2) h (multiple_zero 2)

theorem first_eq [AlgebraicGeometry.IsNoetherian Y] (s : Values Y) (D : Frames Y)
    (h : Kills (D.firstPrime 2)) (c : Capping Y) (id₀ : ∀ a, c 0 a = a)
    (id₁ : ∀ x, c 1 (prime 2 x) = D.firstPrime 2 x)
    (idS : ∀ x, s.atPrime 0 x = prime 2 x) :
    first s D h = component c s 1 := by
  apply ext_prime
  intro x
  change s.op 1 (prime 2 x) + descend _ h _ (prime 2 x) = cohom c s (prime 2 x) 1
  rw [descend_prime]
  simp [cohom,act,Finset.sum_range_succ,id₀,id₁,idS,add_comm]

/-- A second proof of the incidence formula using a common presentation.
There is no input of Wu, a projection formula or a Whitney identity here.
The Segre class in degree one and the ambient determinant are specified
as the 4th and 5th powers that occur in the manuscript. -/
theorem incidence_generator {S : Scheme.{0}} {A : Sources S} {q : Y ⟶ S}
    (P : Presentation A q) (i : A.I) [AlgebraicGeometry.IsNoetherian (A.space i)]
    [AlgebraicGeometry.IsNoetherian Y] (j : A.space i ⟶ Y) [IsClosedImmersion j]
    (base : j ≫ q = A.base i) (L : Frames Y)
    (h : Kills ((L.power 5).firstPrime 2))
    (source : A.segre i 1 = -((L.power 4).pull j).firstPrime 2 (genericPoint (A.space i))) :
    first P.values (L.power 5) h (prime 2 (j (genericPoint (A.space i)))) =
      L.firstPrime 2 (j (genericPoint (A.space i))) := by
  let a : SymbolOver A q := { i := i, f := j, criterion := divisorCriterion_closed j, base_eq := base }
  let x := genericPoint (A.space i)
  have h₀ : a.value 0 = prime 2 (j x) := a.birational _ rfl (residueDegree_one j x)
  have he := P.value a 1
  rw [h₀] at he
  change P.values.op 1 (prime 2 (j x)) = properPush j (divisorCriterion_closed j) 2 (A.segre i 1) at he
  rw [source, properPush_eq_closedPush, map_neg] at he
  change P.values.op 1 (prime 2 (j x)) +
    descend _ h _ (prime 2 (j x)) = _
  rw [he, descend_prime, add_comm, ← sub_eq_add_neg]
  change (L.power 5).firstPrime 2 (j x) -
    closedPush j 2 (((L.power 4).pull j).firstPrime 2 x) = _
  rw [Frames.closedPush_firstPrime,show 5 = (4:ℕ)+1 from rfl,
    Frames.firstPrime_power_succ, add_sub_cancel_left]

end Model

section Section
/-- Pushforward of integral lifts from P × V. A power of H from the
linear section is already absorbed into its fundamental class. -/
def B (f : X ⟶ Y) [IsProper f] (h : DivisorCriterion f)
    (H : CH X 0 →+ CH X 0) (a : ℕ → CH X 0) : CH Y 0 :=
  ∑ i ∈ Finset.range 6, properPush f h 0 (H^[8-i] (a i))

/-- For c(-T_P) modulo two we use the inverse of 1+H. The eighth
power H^8 vanishes on P of dimension 7. -/
def invLine (H : Ch X →+ Ch X) : Capping X := fun n =>
  { toFun := H^[n]
    map_zero' := iterate_map_zero H n
    map_add' := iterate_map_add H n }

theorem invLine_apply (H : Ch X →+ Ch X) (n : ℕ) (a : Ch X) :
    invLine H n a = H^[n] a := rfl

/-- Inverse total Chern operator, one coefficient at a time. -/
theorem invLine_succ (H : Ch X →+ Ch X) (u : Series X) (n : ℕ) :
    act (invLine H) u (n+1) = H (act (invLine H) u n) + u (n+1) := by
  unfold act
  rw [Finset.sum_range_succ, map_sum, Nat.sub_self, invLine_apply, Function.iterate_zero_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [invLine_apply,invLine_apply,show n+1-i = (n-i)+1 by omega, Function.iterate_succ_apply']

/-- Given c(TX)=(1+H) b, derive b=c(-T_f)c(TX) on all series.
This reduces the inverse-series hypothesis to coefficient identities on primes. -/
theorem whitney_line (H : Ch X →+ Ch X) (b c : Capping X)
    (e₀ : ∀ x, c 0 (prime 2 x) = b 0 (prime 2 x))
    (e : ∀ n x, c (n+1) (prime 2 x) = b (n+1) (prime 2 x) + H (b n (prime 2 x))) :
    Whitney b (invLine H) c := by
  have h₀ : c 0 = b 0 := ext_prime e₀
  have h (n : ℕ) : c (n+1) = b (n+1) + H.comp (b n) := ext_prime (e n)
  have recurrence (u : Series X) (n : ℕ) :
      act c u (n+1) = act b u (n+1) + H (act b u n) := by
    unfold act
    rw [Finset.sum_range_succ,Finset.sum_range_succ (fun i => b (n+1-i) (u i)),
      Nat.sub_self,h₀,map_sum,add_right_comm _ (b 0 (u (n+1))),← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hle := Finset.mem_range.mp hi
    rw [show n+1-i = n-i+1 by omega, h, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
  intro u
  funext n
  induction n with
  | zero => simp [act,h₀,invLine_apply]
  | succ n ih =>
    rw [invLine_succ,← ih,recurrence,add_left_comm]
    have two (x : Ch X) : x + x = 0 := by
      simpa only [show (2:ℤ) = ((2:ℕ):ℤ) by decide,natCast_zsmul,two_smul] using
        multiple_zero 2 x
    rw [two,add_zero]

theorem reduce_iterate (H : CH X 0 →+ CH X 0) (h : Ch X →+ Ch X)
    (comm : ∀ x, h (reduce 2 x) = reduce 2 (H x)) (n : ℕ) (x : CH X 0) :
    h^[n] (reduce 2 x) = reduce 2 (H^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, comm]

/-- Corrected proper pushforward, at operation index eight.
Vanishing of the pushforward of the input is sufficient, since all
components are additive. The lifts above degree five are chosen zero. -/
theorem even_B (f : X ⟶ Y) [IsProper f] (h : DivisorCriterion f)
    (H : CH X 0 →+ CH X 0) (H₂ : Ch X →+ Ch X)
    (comm : ∀ x, H₂ (reduce 2 x) = reduce 2 (H x))
    (s : Values X) (t : Values Y) (b cX : Capping X) (cY : Capping Y)
    (tr : Transfers (properPush f h 2) s t) (proj : Projects (properPush f h 2) b cY)
    (seq : Whitney b (invLine H₂) cX)
    (α : Ch X) (zero : properPush f h 2 α = 0)
    (a : ℕ → CH X 0) (lift : ∀ i, i ≤ 5 → cohom cX s α i = reduce 2 (a i))
    (instability : ∀ i, 5 < i → i ≤ 8 → cohom cX s α i = 0) :
    ∃ β : CH Y 0, B f h H a = β + β := by
  have w := corrected tr proj seq α 8
  rw [zero, show cohom cY t 0 8 = 0 from map_zero (component cY t 8)] at w
  have e : reduce 2 (B f h H a) = 0 := by
    rw [B, map_sum, w]
    have hsub : Finset.range 6 ⊆ Finset.range (8+1) := Finset.range_mono (by decide)
    refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [lift i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), invLine_apply,
        reduce_iterate H H₂ comm, properPush_reduce]
    · intro i hi hn
      have hg : 5 < i := Nat.le_of_not_lt (mt Finset.mem_range.mpr hn)
      rw [instability i hg (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), map_zero, map_zero]
  obtain ⟨β,hβ⟩ := (reduce_exact 2 _).mp e
  refine ⟨β, ?_⟩
  simpa only [show (2:ℤ) = ((2:ℕ):ℤ) by decide, natCast_zsmul,two_smul] using hβ

/-- The dimension-six conclusion in §4.1 with no independent Steenrod
transfer axiom. The principal-divisor test for the proper projection and
the geometric inputs to the presentations are explicit arguments. -/
theorem half_six {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}
    {A : Sources S} (P : Presentation A p) (Q : Presentation A q)
    (f : X ⟶ Y) [IsProper f] (h : DivisorCriterion f) (base : f ≫ q = p)
    (H : CH X 0 →+ CH X 0) (H₂ : Ch X →+ Ch X)
    (comm : ∀ x, H₂ (reduce 2 x) = reduce 2 (H x))
    (b cX : Capping X) (cY : Capping Y)
    (proj : Projects (properPush f h 2) b cY)
    (e₀ : ∀ x, cX 0 (prime 2 x) = b 0 (prime 2 x))
    (e : ∀ n x, cX (n+1) (prime 2 x) = b (n+1) (prime 2 x) + H₂ (b n (prime 2 x)))
    (α : Ch X) (zero : properPush f h 2 α = 0)
    (a : ℕ → CH X 0) (lift : ∀ i, i ≤ 5 → cohom cX P.values α i = reduce 2 (a i))
    (instability : ∀ i, 5 < i → i ≤ 8 → cohom cX P.values α i = 0)
    (dim : UniformCovers Y) (graded : B f h H a ∈ degree Y 0 6) :
    ∃ β : degree Y 0 6, B f h H a = β.val + β.val :=
  half_in_degree dim graded
    (even_B f h H H₂ comm P.values Q.values b cX cY
      (P.transfers Q f h base) proj (whitney_line H₂ b cX e₀ e) α zero a lift instability)

end Section
end H4.Generic.Cycles.Squares
end
end

/-! ## CurveRiemann -/
section
/-!
# 次元 1 以下の場合の交叉と Steenrod 演算の正規化

直線束 L の第一 Chern 類との交叉を、局所的な消滅位数による構成と
交叉積による構成の両方から計算する。次元 1 以下では二つの第一 Chern 類の
積が消える。この事実から、c(T) = 1 + c₁(L) による補正の逆演算を計算する。
滑らかな曲線に適用するとき L は接束の行列式を表す自明化のデータとする。
本ファイルは接束の構成を仮定せず、任意の L について計算を行う。
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles.Product.Curve
open H4.Generic.Cycles.Squares

variable {X : Scheme.{0}} [IsIntegral X] (hd : Order.krullDim X ≤ 1)

include hd in
theorem closed_min (x : X) (hx : x ≠ genericPoint X) : IsMin x := by
  apply (Order.krullDim_le_one_iff.mp hd x).resolve_right
  intro h
  have hle : x ≤ genericPoint X := genericPoint_specializes x
  exact hx (Specializes.antisymm (h hle) hle).eq

include hd in
theorem point_mem (m : ℤ) (x : X) (hx : x ≠ genericPoint X) :
    prime m x ∈ degree X m 1 := by
  refine ⟨Finsupp.single x 1, ?_, rfl⟩
  intro y hy
  have e : x = y := Classical.byContradiction fun h => hy (Finsupp.single_eq_of_ne' h)
  subst y
  apply Frames.codim_one_of_cover
  have hle : x ≤ genericPoint X := genericPoint_specializes x
  refine ⟨⟨hle, fun h => hx (Specializes.antisymm h hle).eq⟩, ?_⟩
  intro z hz hzt
  exact hz.not_ge (closed_min hd z (fun he => hzt.ne he) hz.le)

omit [IsIntegral X] in
include hd in
theorem above_one {k : ℕ} (hk : 1 < k) {a : CH X 2} (ha : a ∈ degree X 2 k) : a = 0 := by
  obtain ⟨z,hz,rfl⟩ := ha
  have h : z = 0 := by
    ext x
    change z x = 0
    by_contra hn
    have hu := (Order.coheight_le_krullDim x).trans hd
    rw [hz x hn] at hu
    exact hk.not_ge (by exact_mod_cast hu)
  rw [h, QuotientAddGroup.mk_zero]

variable [AlgebraicGeometry.IsNoetherian X] (L : Frames X)

omit [IsIntegral X] in
theorem cap_prime (m : ℤ) (x : X) :
    L.capCurve m hd (prime m x) = L.firstPrime m x := by
  change L.capCycle m (Finsupp.single x 1) = _
  rw [Frames.capCycle_single, one_zsmul]

/-- 素サイクルの交叉重複度から定めた作用は、第一 Chern 類による乗法に等しい。 -/
theorem cap_meet (m : ℤ) :
    L.capCurve m hd = (table X hd m).meet (L.firstPrime m (genericPoint X)) := by
  apply ext_prime
  intro x
  rw [cap_prime]
  by_cases hx : x = genericPoint X
  · rw [hx, Table.comm, unital]
  · rw [L.firstPrime_at_min m x (closed_min hd x hx)]
    exact (positive_product hd (by decide : 0 < 1) (by decide : 0 < 1)
      ⟨L.firstPrime m (genericPoint X), L.firstPrime_mem m⟩ ⟨_,point_mem hd m x hx⟩).symm

theorem cap_twice (M : Frames X) (m : ℤ) (a : CH X m) :
    L.capCurve m hd (M.capCurve m hd a) = 0 := by
  rw [cap_meet hd L m, cap_meet hd M m, ← assoc]
  have h : (table X hd m).meet (L.firstPrime m (genericPoint X))
      (M.firstPrime m (genericPoint X)) = 0 :=
    positive_product hd (by decide : 0 < 1) (by decide : 0 < 1)
      ⟨_,L.firstPrime_mem m⟩ ⟨_,M.firstPrime_mem m⟩
  rw [h,map_zero]
  rfl

/-- c(T) による作用。 -/
def tangent : Capping X
  | 0 => AddMonoidHom.id _
  | 1 => L.capCurve 2 hd
  | _ + 2 => 0

/-- c(-T) による作用。 -/
def inverseTangent : Capping X
  | 0 => AddMonoidHom.id _
  | 1 => -(L.capCurve 2 hd)
  | _ + 2 => 0

/-- 直線束の作用からホモロジー的演算の素サイクル上の値を構成する。 -/
def homValues : Values X where
  atPrime i x := inverseTangent hd L i (prime 2 x)
  principal i z hz := by
    have e : linear (prime (X := X) 2) = cl 2 := by
      apply Finsupp.addHom_ext
      intro x n
      rw [linear_single,cl_single]
    rw [← eval_linear (inverseTangent hd L i) (prime 2), e, cl_principal _ hz, map_zero]

omit [IsIntegral X] in
theorem hom_op (i : ℕ) : (homValues hd L).op i = inverseTangent hd L i := by
  apply ext_prime
  intro x
  rw [Values.on_prime]
  rfl

omit [IsIntegral X] in
theorem hom_first (x : X) :
    (homValues hd L).op 1 (prime 2 x) = -L.firstPrime 2 x := by
  rw [hom_op]
  change -(L.capCurve 2 hd (prime 2 x)) = _
  rw [cap_prime]

omit [IsIntegral X] in
/-- c(T) による補正の第 n+1 成分。 -/
theorem tangent_succ (a : Series X) (n : ℕ) :
    act (tangent hd L) a (n+1) = L.capCurve 2 hd (a n) + a (n+1) := by
  rw [act, Finset.sum_range_succ, Finset.sum_range_succ]
  have h : (∑ i ∈ Finset.range n, tangent hd L (n + 1 - i) (a i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n + 1 - i = (n - i - 1) + 2 by omega]
    rfl
  rw [h, zero_add, Nat.add_sub_cancel_left, Nat.sub_self]
  rfl

theorem normalized_sq (a : Ch X) (n : ℕ) :
    cohom (tangent hd L) (homValues hd L) a n = sq X hd n a := by
  unfold cohom
  cases n with
  | zero => simp [act, hom_op, tangent, inverseTangent, sq]
  | succ n =>
    rw [tangent_succ, hom_op, hom_op, sq, if_neg (Nat.succ_ne_zero n)]
    match n with
    | 0 => exact add_neg_cancel _
    | 1 =>
      change L.capCurve 2 hd (-(L.capCurve 2 hd a)) + 0 = 0
      rw [map_neg, cap_twice,neg_zero,zero_add]
    | k + 2 =>
      change L.capCurve 2 hd 0 + 0 = 0
      rw [map_zero,zero_add]

theorem hom_normalized : Normalized (homValues hd L) (tangent hd L) := by
  intro i
  rw [normalized_sq]
  by_cases hi : i = 0 <;> simp [sq,hi]

/-- 基本類上の正規化、零次成分、余次元の上昇だけで全ての成分が決まる。 -/
theorem rigidity (s : Values X) (unit : Normalized s (tangent hd L))
    (id₀ : ∀ a, cohom (tangent hd L) s a 0 = a)
    (graded : ∀ (j k : ℕ) (a : CH X 2), a ∈ degree X 2 j →
      cohom (tangent hd L) s a k ∈ degree X 2 (j+k)) (n : ℕ) :
    component (tangent hd L) s n = sq X hd n := by
  apply ext_prime
  intro x
  change cohom (tangent hd L) s (prime 2 x) n = _
  by_cases hn : n = 0
  · subst n
    rw [id₀]
    rfl
  · rw [sq, if_neg hn, AddMonoidHom.zero_apply]
    by_cases hx : x = genericPoint X
    · rw [hx, unit n, if_neg hn]
    · exact above_one hd (show 1 < 1+n by omega) (graded 1 n _ (point_mem hd 2 x hx))

omit [IsIntegral X] in
/-- 同じ補正を施して一致する二つの演算は補正前から一致する。 -/
theorem tangent_injective {s t : Values X}
    (he : ∀ n a, cohom (tangent hd L) s a n = cohom (tangent hd L) t a n)
    (n : ℕ) : s.op n = t.op n := by
  induction n with
  | zero =>
    apply AddMonoidHom.ext
    intro a
    simpa [cohom, act, tangent] using he 0 a
  | succ n ih =>
    apply AddMonoidHom.ext
    intro a
    have e := he (n+1) a
    unfold cohom at e
    rw [tangent_succ, tangent_succ, ih] at e
    exact add_left_cancel e

/-- 正規化条件から、ホモロジー的演算の全ての値も一意に決まる。 -/
theorem hom_rigidity (s : Values X) (unit : Normalized s (tangent hd L))
    (id₀ : ∀ a, cohom (tangent hd L) s a 0 = a)
    (graded : ∀ (j k : ℕ) (a : CH X 2), a ∈ degree X 2 j →
      cohom (tangent hd L) s a k ∈ degree X 2 (j+k)) (n : ℕ) :
    s.op n = inverseTangent hd L n := by
  rw [← hom_op]
  apply tangent_injective hd L
  intro i a
  rw [normalized_sq]
  exact DFunLike.congr_fun (rigidity hd L s unit id₀ graded i) a

theorem normalized_graded (j k : ℕ) (a : Ch X) (ha : a ∈ degree X 2 j) :
    cohom (tangent hd L) (homValues hd L) a k ∈ degree X 2 (j+k) := by
  rw [normalized_sq]
  cases k with
  | zero => exact ha
  | succ k =>
    rw [sq, if_neg (Nat.succ_ne_zero _), AddMonoidHom.zero_apply]
    exact (degree X 2 _).zero_mem

theorem normalized_cartan (n : ℕ) (a b : Ch X) :
    cohom (tangent hd L) (homValues hd L) ((table X hd 2).meet a b) n =
      ∑ i ∈ Finset.range (n+1), (table X hd 2).meet
        (cohom (tangent hd L) (homValues hd L) a i)
        (cohom (tangent hd L) (homValues hd L) b (n-i)) := by
  simp only [normalized_sq]
  exact Curve.cartan hd n a b

omit [IsIntegral X] in
/-- 全ての次数に対する移送条件を第一 Chern 類の作用の可換性に帰着する。 -/
theorem transfers_iff_cap {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y]
    (he : Order.krullDim Y ≤ 1) (M : Frames Y) (p : Ch X →+ Ch Y) :
    Transfers p (homValues hd L) (homValues he M) ↔
      ∀ a, p (L.capCurve 2 hd a) = M.capCurve 2 he (p a) := by
  constructor
  · intro h a
    have h₁ := h.all 1 a
    rw [hom_op, hom_op] at h₁
    change p (-(L.capCurve 2 hd a)) = -(M.capCurve 2 he (p a)) at h₁
    rwa [map_neg, neg_inj] at h₁
  · intro h n x
    rw [← Values.on_prime, hom_op, hom_op]
    match n with
    | 0 => rfl
    | 1 =>
      change p (-(L.capCurve 2 hd (prime 2 x))) = -(M.capCurve 2 he (p (prime 2 x)))
      rw [map_neg, h]
    | _ + 2 => exact map_zero p

omit [IsIntegral X] in
/-- 閉埋め込みに対し、同一の直線束とその引き戻しを用いた演算は移送と可換。 -/
theorem transfers_closed {Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] :
    Transfers (closedPush i 2) (homValues ((Frames.closed_dim_le i).trans hd) (L.pull i))
      (homValues hd L) := by
  apply (transfers_iff_cap _ _ _ _ _).mpr
  exact L.closedPush_capCurve i 2 hd

omit [IsIntegral X] in
theorem projects_closed {Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] :
    Projects (closedPush i 2) (tangent ((Frames.closed_dim_le i).trans hd) (L.pull i))
      (tangent hd L) := by
  intro n x
  match n with
  | 0 => rfl
  | 1 => exact L.closedPush_capCurve i 2 hd (prime 2 x)
  | _ + 2 => exact map_zero (closedPush i 2)

end H4.Generic.Cycles.Product.Curve
end
end

/-! ## CapDescent -/
section
/-!
# 第一 Chern 類による交叉の降下と反復

任意の直線束について有理切断から計算した `firstPrime` を使う。
次元が 1 を超える場合、主因子を零に写すことが降下の入力である。
この入力は整係数の場合だけ確認すれば十分であり、射影公式は閉埋め込みに
対して追加の条件を要しない。参照 Stacks Project, Tags 02SU, 02U4.
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace H4.Generic.Cycles.Frames
open Product

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y]
    (L : Frames X) (m : ℤ) (h : Kills (L.firstPrime m))

/-- 第一 Chern 類が誘導する Chow 群の加法的自己準同型。 -/
def cap : CH X m →+ CH X m :=
  descend (L.firstPrime m) h (multiple_zero m)

@[simp] theorem cap_prime (x : X) : L.cap m h (prime m x) = L.firstPrime m x :=
  descend_prime _ _ _ _

theorem cap_cl (z : Cycle X) : L.cap m h (cl m z) = L.capCycle m z := by
  have e : (L.cap m h).comp (cl m) = L.capCycle m := by
    apply Finsupp.addHom_ext
    intro x n
    rw [AddMonoidHom.comp_apply, cl_single, map_zsmul, cap_prime, capCycle_single]
  exact DFunLike.congr_fun e z

/-- 有理同値に関する整係数の条件だけで、法 m の場合も従う。 -/
theorem kills_reduce (h0 : Kills (L.firstPrime 0)) : Kills (L.firstPrime m) := by
  intro z hz
  have e := congrArg (reduce m) (h0 z hz)
  rw [eval_linear, map_zero] at e
  exact e

theorem cap_reduce (h0 : Kills (L.firstPrime 0)) (z : CH X 0) :
    L.cap m (L.kills_reduce m h0) (reduce m z) = reduce m (L.cap 0 h0 z) := by
  have e : (L.cap m (L.kills_reduce m h0)).comp (reduce m) =
      (reduce m).comp (L.cap 0 h0) := by
    apply ext_prime
    intro x
    change L.cap m (L.kills_reduce m h0) (prime m x) = reduce m (L.cap 0 h0 (prime 0 x))
    rw [cap_prime, cap_prime]
    rfl
  exact DFunLike.congr_fun e z

theorem closedPush_cap (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : Kills ((L.pull i).firstPrime m)) (z : CH Y m) :
    closedPush i m ((L.pull i).cap m hi z) = L.cap m h (closedPush i m z) := by
  obtain ⟨w, rfl⟩ := cl_surj m z
  rw [cap_cl, L.closedPush_capCycle i]
  change _ = L.cap m h (cl m (closedCycle i w))
  exact (L.cap_cl m h _).symm

theorem cap_mem
    (dim : ∀ x y : X, y ⋖ x → Order.coheight y = Order.coheight x + 1)
    {k : ℕ} {z : CH X m} (hz : z ∈ degree X m k) :
    L.cap m h z ∈ degree X m (k+1) := by
  obtain ⟨w, hw, rfl⟩ := hz
  change L.cap m h (cl m w) ∈ _
  rw [← Finsupp.sum_single w, Finsupp.sum, map_sum, map_sum]
  apply AddSubgroup.sum_mem
  intro x hx
  rw [cl_single, map_zsmul, cap_prime]
  apply AddSubgroup.zsmul_mem
  refine ⟨L.frameCycle x, ?_, rfl⟩
  intro y hy
  have hxy : y ⋖ x := Classical.byContradiction fun hn => hy (L.frameAway hn)
  rw [dim x y hxy, hw x (Finsupp.mem_support_iff.mp hx), Nat.cast_add, Nat.cast_one]

/-- 次元 1 以下では降下条件も証明できる。 -/
theorem kills_curve (hd : Order.krullDim X ≤ 1) : Kills (L.firstPrime m) := by
  intro z hz
  have e : linear (L.firstPrime m) = L.capCycle m := by
    apply Finsupp.addHom_ext
    intro x n
    rw [linear_single, capCycle_single]
  rw [e]
  exact L.capCycle_principal m hd z hz

theorem cap_eq_curve (hd : Order.krullDim X ≤ 1) :
    L.cap m (L.kills_curve m hd) = L.capCurve m hd := by
  apply AddMonoidHom.ext
  intro c
  obtain ⟨z,rfl⟩ := cl_surj m c
  rw [cap_cl]
  rfl

/-- 超平面類などの冪の作用を合成で定める。 -/
def capPow : ℕ → (CH X m →+ CH X m)
  | 0 => AddMonoidHom.id _
  | n+1 => (L.cap m h).comp (capPow n)

@[simp] theorem capPow_zero (z : CH X m) : L.capPow m h 0 z = z := rfl

theorem capPow_succ (n : ℕ) (z : CH X m) :
    L.capPow m h (n+1) z = L.cap m h (L.capPow m h n z) := rfl

theorem capPow_add (r n : ℕ) (z : CH X m) :
    L.capPow m h (r+n) z = L.capPow m h n (L.capPow m h r z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, capPow_succ, capPow_succ, ih]

theorem capPow_mem
    (dim : ∀ x y : X, y ⋖ x → Order.coheight y = Order.coheight x + 1)
    (n : ℕ) {k : ℕ} {z : CH X m} (hz : z ∈ degree X m k) :
    L.capPow m h n z ∈ degree X m (k+n) := by
  induction n with
  | zero => exact hz
  | succ n ih => exact L.cap_mem m h dim ih

theorem capPow_reduce (h0 : Kills (L.firstPrime 0)) (n : ℕ) (z : CH X 0) :
    L.capPow m (L.kills_reduce m h0) n (reduce m z) = reduce m (L.capPow 0 h0 n z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [capPow_succ, ih, cap_reduce, capPow_succ]

theorem closedPush_capPow (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : Kills ((L.pull i).firstPrime m)) (n : ℕ) (z : CH Y m) :
    closedPush i m ((L.pull i).capPow m hi n z) = L.capPow m h n (closedPush i m z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [capPow_succ, L.closedPush_cap m h i hi, ih, capPow_succ]

include h in
theorem kills_tensor (M : Frames X) (hM : Kills (M.firstPrime m)) :
    Kills ((L.tensor M).firstPrime m) := by
  have e : linear ((L.tensor M).firstPrime m) = linear (L.firstPrime m) + linear (M.firstPrime m) := by
    apply Finsupp.addHom_ext
    intro x n
    rw [AddMonoidHom.add_apply, linear_single, linear_single, linear_single,
      firstPrime_tensor, zsmul_add]
  intro z hz
  rw [e, AddMonoidHom.add_apply, h z hz, hM z hz, zero_add]

theorem cap_tensor (M : Frames X) (hM : Kills (M.firstPrime m)) :
    (L.tensor M).cap m (L.kills_tensor m h M hM) = L.cap m h + M.cap m hM := by
  apply ext_prime
  intro x
  rw [AddMonoidHom.add_apply, cap_prime, cap_prime, cap_prime, firstPrime_tensor]

end H4.Generic.Cycles.Frames
end
end

/-! ## PushGrading -/
section
/-!
# 固有押し出しと余次元

押し出しの係数が非零となる点だけで相対次元の等式を用いる。
同じ点の上にいくつもの成分がある場合、それらの次数は加算される。
係数の相殺を考慮し、台については一方向の包含だけを証明すればよい。
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles

variable {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {d e k : ℕ}

/-- 剰余体の拡大が有限である点での余次元の関係。 -/
def PushDimension (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ x : X, residueDegree f x ≠ 0 → Order.coheight x = Order.coheight (f x) + (d : ℕ∞)

theorem PushDimension.comp (h : PushDimension f d) (h' : PushDimension g e) :
    PushDimension (f ≫ g) (d+e) := by
  intro x hn
  rw [residueDegree_comp] at hn
  have h₁ : residueDegree f x ≠ 0 := fun u => hn (by rw [u,mul_zero])
  have h₂ : residueDegree g (f x) ≠ 0 := fun u => hn (by rw [u,zero_mul])
  rw [h x h₁, h' (f x) h₂, Scheme.Hom.comp_apply, Nat.cast_add, add_assoc, add_comm (e : ℕ∞)]

/-- 像のサイクルの非零成分には、剰余体の拡大次数が非零の原像成分がある。 -/
theorem pushCycle_support {z : Cycle X} {y : Y} (hy : pushCycle f z y ≠ 0) :
    ∃ x : X, f x = y ∧ z x ≠ 0 ∧ residueDegree f x ≠ 0 := by
  classical
  rw [pushCycle_coeff] at hy
  obtain ⟨x,hx,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  by_cases he : f x = y
  · refine ⟨x,he,Finsupp.mem_support_iff.mp hx,?_⟩
    intro hn
    exact h (by rw [if_pos he,hn,Nat.cast_zero,zero_mul])
  · exact (h (if_neg he)).elim

theorem PushDimension.coheight (hd : PushDimension f d)
    {z : Cycle X} (hz : Homogeneous k z) {y : Y} (hy : pushCycle f z y ≠ 0) :
    Order.coheight y + (d : ℕ∞) = k := by
  obtain ⟨x,rfl,hx,hdeg⟩ := pushCycle_support hy
  exact (hd x hdeg).symm.trans (hz x hx)

theorem pushCycle_degree_zero (hd : PushDimension f d) (hlt : k < d)
    {z : Cycle X} (hz : Homogeneous k z) : pushCycle f z = 0 := by
  apply Finsupp.ext
  intro y
  change pushCycle f z y = 0
  by_contra hy
  have h : (d : ℕ∞) ≤ k := by
    rw [← hd.coheight hz hy]
    exact le_add_left le_rfl
  exact (ENat.coe_lt_coe.mpr hlt).not_ge h

theorem pushCycle_degree (hd : PushDimension f d) {z : Cycle X}
    (hz : Homogeneous (k+d) z) : Homogeneous k (pushCycle f z) := by
  intro y hy
  apply ENat.add_left_injective_of_ne_top (ENat.coe_ne_top d)
  exact (hd.coheight hz hy).trans (Nat.cast_add k d)

theorem push_degree_zero [IsProper f] (hf : DivisorCriterion f) (hd : PushDimension f d)
    (hlt : k < d) {m : ℤ} {a : CH X m} (ha : a ∈ degree X m k) :
    properPush f hf m a = 0 := by
  obtain ⟨z,hz,rfl⟩ := ha
  rw [properPush_mk,pushCycle_degree_zero hd hlt hz]
  rfl

theorem push_degree [IsProper f] (hf : DivisorCriterion f) (hd : PushDimension f d)
    {m : ℤ} {a : CH X m} (ha : a ∈ degree X m (k+d)) :
    properPush f hf m a ∈ degree Y m k := by
  obtain ⟨z,hz,rfl⟩ := ha
  exact ⟨pushCycle f z, pushCycle_degree hd hz, (properPush_mk f hf m z).symm⟩

/-- 余次元 k+d の部分群から余次元 k の部分群への押し出し。 -/
def properPushDegree [IsProper f] (hf : DivisorCriterion f) (hd : PushDimension f d)
    (m : ℤ) (k : ℕ) : degree X m (k+d) →+ degree Y m k :=
  ((properPush f hf m).domRestrict (degree X m (k+d))).codRestrict (degree Y m k)
    (fun a => push_degree hf hd a.property)

@[simp] theorem properPushDegree_val [IsProper f] (hf : DivisorCriterion f)
    (hd : PushDimension f d) (m : ℤ) (k : ℕ) (a : degree X m (k+d)) :
    (properPushDegree hf hd m k a).val = properPush f hf m a.val := rfl

/-- 閉埋め込みでは逆向きの次元公式で余次元が増える。 -/
theorem closedPush_degree [IsClosedImmersion f]
    (shift : ∀ x : X, Order.coheight (f x) = Order.coheight x + (d : ℕ∞))
    {m : ℤ} {a : CH X m} (ha : a ∈ degree X m k) :
    closedPush f m a ∈ degree Y m (k+d) := by
  obtain ⟨z,hz,rfl⟩ := ha
  refine ⟨closedCycle f z,?_,(closedPush_mk f m z).symm⟩
  intro y hy
  by_cases he : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := he
    rw [closedCycle_apply] at hy
    rw [shift x, hz x hy, Nat.cast_add]
  · exact (hy (closedCycle_outside f z y he)).elim

end H4.Generic.Cycles
end
end

/-! ## Hyperplane -/
section
/-!
# Cutting representatives by the section defining a closed immersion

The intersection at a properly meeting component uses lengths in its
local rings. No Gysin pullback on the quotient is presumed.
-/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles.Frames
open Product
open scoped Classical
variable {X W : Scheme.{0}} [AlgebraicGeometry.IsNoetherian W]
variable {L : Frames W} (s : L.Section) (j : X ⟶ W) [IsClosedImmersion j]

/-- Each component in the support meets the section properly or is disjoint. -/
def Section.ProperOn (z : Cycle W) : Prop := ∀ x, z x ≠ 0 → IsUnit (s.eqn x)

/-- The image contains the zero locus. Equality is sufficient. -/
def Section.SupportedBy : Prop := ∀ y, ¬ IsUnit (s.eqn y) → y ∈ Set.range j

/-- The length cycle on the section, for a component not contained in it. -/
def Section.onPrime (x : W) (hx : IsUnit (s.eqn x)) : Cycle X :=
  Finsupp.comapDomain.addMonoidHom j.isEmbedding.injective (s.data x hx).cycle

theorem Section.closed_onPrime (hs : s.SupportedBy j) (x : W) (hx : IsUnit (s.eqn x)) :
    closedCycle j (s.onPrime j x hx) = (s.data x hx).cycle := by
  ext y
  by_cases hy : y ∈ Set.range j
  · obtain ⟨t,rfl⟩ := hy
    rw [closedCycle_apply]
    rfl
  rw [closedCycle_outside j _ _ hy]
  by_cases h : y ⋖ x
  · have hu : IsUnit ((s.data x hx).eqn y) := not_not.mp (mt (hs y) hy)
    rw [CutData.atPoint _ h]
    simp [colength,Ideal.span_singleton_eq_top.mpr hu]
  · exact ((s.data x hx).away h).symm

/-- This operation is only applied to a representative meeting the section properly. -/
def Section.slice (z : Cycle W) (hz : s.ProperOn z) : Cycle X :=
  ∑ x ∈ z.support.attach, z x.val • s.onPrime j x.val (hz _ (Finsupp.mem_support_iff.mp x.property))

theorem Section.push_slice (hs : s.SupportedBy j) (m : ℤ) (z : Cycle W) (hz : s.ProperOn z) :
    closedPush j m (cl m (s.slice j z hz)) = L.capCycle m z := by
  have e : L.capCycle m z =
      ∑ x ∈ z.support.attach, z x.val • L.firstPrime m x.val := by
    rw [Finset.sum_attach z.support (fun x => z x • L.firstPrime m x)]
    conv_lhs => rw [← Finsupp.sum_single z]
    simp only [Finsupp.sum,map_sum,capCycle_single]
  rw [e,Section.slice,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_zsmul,map_zsmul]
  congr 1
  change cl m (closedCycle j (s.onPrime j x.val _)) = _
  rw [s.closed_onPrime j hs]
  exact L.firstPrime_eq m s _

theorem Section.degree_slice
    (dim : ∀ x y : W, y ⋖ x → Order.coheight y = Order.coheight x + 1)
    (shift : ∀ x : X, Order.coheight (j x) = Order.coheight x + 1)
    (m : ℤ) {k : ℕ} {z : Cycle W} (hz : s.ProperOn z) (hg : Homogeneous k z) :
    cl m (s.slice j z hz) ∈ degree X m k := by
  rw [Section.slice,map_sum]
  apply AddSubgroup.sum_mem
  intro x _
  rw [map_zsmul]
  apply AddSubgroup.zsmul_mem
  refine ⟨s.onPrime j x.val _,?_,rfl⟩
  intro t ht
  have he : j t ⋖ x.val := by
    by_contra hn
    exact ht ((s.data x.val (hz x.val (Finsupp.mem_support_iff.mp x.property))).away hn)
  apply ENat.add_left_injective_of_ne_top (ENat.coe_ne_top 1)
  change Order.coheight t + (1 : ℕ) = (k : ℕ∞) + (1 : ℕ)
  rw [Nat.cast_one, ← shift, dim x.val _ he, hg _ (Finsupp.mem_support_iff.mp x.property)]

variable [AlgebraicGeometry.IsNoetherian X]

/-- The extra power of H in the manuscript comes from the section itself. -/
theorem Section.push_powers (hs : s.SupportedBy j) (m : ℤ)
    (h : Kills (L.firstPrime m)) (hj : Kills ((L.pull j).firstPrime m))
    (n : ℕ) (z : Cycle W) (hz : s.ProperOn z) :
    closedPush j m ((L.pull j).capPow m hj n (cl m (s.slice j z hz))) =
      L.capPow m h (n+1) (cl m z) := by
  rw [L.closedPush_capPow m h j hj,s.push_slice j hs,← L.cap_cl m h,
    Nat.add_comm n 1, L.capPow_add m h 1 n]
  rfl

end H4.Generic.Cycles.Frames
end
end

/-! ## Generators -/
section
/-!
# Nilpotence from a finite system of sections

At a generic point, choose any section which does not vanish.  The
components of its divisor are covered by the remaining sections.  This
works over finite fields and does not require a moving argument.
-/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles.Frames
open Product
variable {X : Scheme.{0}} {L : Frames X}

theorem Section.generizes (s : L.Section) {x y : X} (h : x ⤳ y)
    (hy : IsUnit (s.eqn y)) : IsUnit (s.eqn x) := by
  have hu := hy.map (germ h)
  rw [s.at_generic h] at hu
  exact isUnit_of_mul_isUnit_right hu

variable [AlgebraicGeometry.IsNoetherian X]

theorem Section.support {x y : X} (s : L.Section) (hx : IsUnit (s.eqn x))
    (hy : (s.data x hx).cycle y ≠ 0) : y ⋖ x ∧ ¬ IsUnit (s.eqn y) := by
  have he : y ⋖ x := not_not.mp fun hn => hy ((s.data x hx).away hn)
  refine ⟨he, fun hu => hy ?_⟩
  rw [CutData.atPoint _ he]
  change ((colength he.1.le (s.eqn y)).toNat : ℤ) = 0
  simp [colength,Ideal.span_singleton_eq_top.mpr hu]

variable (L : Frames X) (m : ℤ) (h : Kills (L.firstPrime m))

theorem capPow_zero_on_prime {I : Type*} (s : I → L.Section) (n : ℕ) (t : Finset I)
    (hc : t.card = n) (x : X)
    (gen : ∀ y : X, y ≤ x → ∃ i ∈ t, IsUnit ((s i).eqn y)) :
    L.capPow m h n (prime m x) = 0 := by
  classical
  induction n generalizing x t with
  | zero =>
    obtain ⟨i,hi,_⟩ := gen x le_rfl
    rw [Finset.card_eq_zero.mp hc] at hi
    exact (Finset.notMem_empty i hi).elim
  | succ n ih =>
    obtain ⟨i,hi,hu⟩ := gen x le_rfl
    rw [Nat.add_comm n 1,capPow_add]
    change L.capPow m h n (L.cap m h (prime m x)) = _
    rw [cap_prime, ← L.firstPrime_eq m (s i) hu]
    let z := ((s i).data x hu).cycle
    change L.capPow m h n (cl m z) = 0
    rw [← Finsupp.sum_single z,Finsupp.sum,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨he,hn⟩ := (s i).support hu (Finsupp.mem_support_iff.mp hy)
    have hr : (t.erase i).card = n := by rw [Finset.card_erase_of_mem hi,hc,Nat.add_sub_cancel]
    have hg : ∀ w : X, w ≤ y → ∃ k ∈ t.erase i, IsUnit ((s k).eqn w) := by
      intro w hw
      obtain ⟨k,hk,hkw⟩ := gen w (hw.trans he.1.le)
      refine ⟨k,Finset.mem_erase.mpr ⟨?_,hk⟩,hkw⟩
      rintro rfl
      exact hn ((s _).generizes hw hkw)
    rw [cl_single,map_zsmul,ih _ hr y hg,smul_zero]

theorem capPow_vanish {n : ℕ} (s : Fin n → L.Section)
    (gen : ∀ x : X, ∃ i, IsUnit ((s i).eqn x)) (a : CH X m) :
    L.capPow m h n a = 0 := by
  have e : L.capPow m h n = 0 := by
    apply ext_prime
    intro x
    refine L.capPow_zero_on_prime m h s n Finset.univ (by simp) x ?_
    intro y _
    obtain ⟨i,hi⟩ := gen y
    exact ⟨i,Finset.mem_univ _,hi⟩
  rw [e,AddMonoidHom.zero_apply]

end H4.Generic.Cycles.Frames
end
end

/-! ## QuadricChern -/
section
/-!
# Tangent correction for a seven-dimensional quadric

Given the Chern identity coming from the Euler and normal sequences,
derive the reduction to one line.  Eight sections with no common zero
suffice, without assuming nilpotence of H on the product.
-/
open AlgebraicGeometry
noncomputable section
namespace H4.Generic.Cycles.Squares
open Product
variable {X : Scheme.{0}}

theorem add_self_mod_two (a : Ch X) : a + a = 0 := by
  simpa only [show (2:ℤ) = ((2:ℕ):ℤ) by decide,natCast_zsmul,two_smul] using
    multiple_zero 2 a

def shiftLine (H : Ch X →+ Ch X) : Series X →+ Series X where
  toFun u
    | 0 => 0
    | n+1 => H (u n)
  map_zero' := by funext n; cases n <;> simp
  map_add' := by intro a b; funext n; cases n <;> simp

def plusLine (H : Ch X →+ Ch X) (u : Series X) := u + shiftLine H u

theorem plusLine_eight (H : Ch X →+ Ch X) (u : Series X) :
    (plusLine H)^[8] u = u + (shiftLine H)^[8] u := by
  have step (k : ℕ) (e : ∀ v, (plusLine H)^[k] v = v + (shiftLine H)^[k] v) :
      ∀ v, (plusLine H)^[k+k] v = v + (shiftLine H)^[k+k] v := by
    intro v
    rw [Function.iterate_add_apply,e,e,iterate_map_add,Function.iterate_add_apply,add_assoc,
      ← add_assoc ((shiftLine H)^[k] v)]
    have zero (w : Series X) : w + w = 0 := by funext n; exact add_self_mod_two _
    rw [zero,zero_add]
  exact step 4 (step 2 (step 1 (fun _ => rfl))) u

theorem shiftLine_apply (H : Ch X →+ Ch X) (u : Series X) (n k : ℕ) :
    (shiftLine H)^[n] u k = if n ≤ k then H^[n] (u (k-n)) else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero => rw [if_neg (by omega)]; rfl
    | succ k =>
      change H ((shiftLine H)^[n] u k) = _
      rw [ih, Function.iterate_succ_apply']
      simp only [Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub, apply_ite H, map_zero]

variable [AlgebraicGeometry.IsNoetherian X] (D : Frames X) (h : Kills (D.firstPrime 2))

theorem plusLine_nine (s : Fin 8 → D.Section)
    (gen : ∀ x, ∃ i, IsUnit ((s i).eqn x)) (u : Series X) :
    (plusLine (D.cap 2 h))^[9] u = plusLine (D.cap 2 h) u := by
  have he (a : Ch X) (n : ℕ) : (D.cap 2 h)^[n] a = D.capPow 2 h n a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,Frames.capPow_succ]
  have e : (shiftLine (D.cap 2 h))^[8] u = 0 := by
    funext k
    rw [shiftLine_apply,he,D.capPow_vanish 2 h s gen]
    simp
  rw [show 9 = Nat.succ 8 from rfl, Function.iterate_succ_apply', plusLine_eight,e,add_zero]

theorem plusLine_double (u : Series X) :
    plusLine ((D.tensor D).cap 2 (D.kills_tensor 2 h D h)) u = u := by
  rw [D.cap_tensor 2 h D h]
  have he : D.cap 2 h + D.cap 2 h = 0 := by
    apply AddMonoidHom.ext
    intro a
    exact add_self_mod_two _
  rw [he]
  funext n
  cases n <;> simp [plusLine,shiftLine]

/-- (1+2H)c(TX)=(1+H)^9 f*c(TY) on the prime cycles. -/
def QuadricIdentity (b cX : Capping X) : Prop :=
  ∀ x : X, plusLine ((D.tensor D).cap 2 (D.kills_tensor 2 h D h))
      (fun i => cX i (prime 2 x)) =
    (plusLine (D.cap 2 h))^[9] (fun i => b i (prime 2 x))

theorem quadric_line (s : Fin 8 → D.Section)
    (gen : ∀ x, ∃ i, IsUnit ((s i).eqn x)) (b cX : Capping X) (id : QuadricIdentity D h b cX) :
    (∀ x, cX 0 (prime 2 x) = b 0 (prime 2 x)) ∧
    ∀ n x, cX (n+1) (prime 2 x) = b (n+1) (prime 2 x) + D.cap 2 h (b n (prime 2 x)) := by
  have eq (x : X) := id x
  simp only [plusLine_double D h,plusLine_nine D h s gen] at eq
  constructor
  · intro x
    simpa [plusLine,shiftLine] using congrFun (eq x) 0
  · intro n x
    exact congrFun (eq x) (n+1)

theorem quadric_whitney (s : Fin 8 → D.Section)
    (gen : ∀ x, ∃ i, IsUnit ((s i).eqn x)) (b cX : Capping X) (id : QuadricIdentity D h b cX) :
    Whitney b (invLine (D.cap 2 h)) cX :=
  whitney_line _ _ _ (quadric_line D h s gen b cX id).1 (quadric_line D h s gen b cX id).2

end H4.Generic.Cycles.Squares
end
end

/-! ## Ambient -/
section
/-!
# The sum on the ambient product, §4.1 for n=4

W is intended to be Q × V, X the hyperplane section P × V, Y the variety V.
All operations are additive maps of the cycle quotients of these schemes.
-/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace H4.Generic.Cycles.Squares
open Product
variable {X W Y S : Scheme.{0}} [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian X] (j : X ⟶ W) [IsClosedImmersion j]
    (f : W ⟶ Y) [IsProper f] (hf : DivisorCriterion f)
    (L : Frames W) (h : Kills (L.firstPrime 0)) (hj : Kills ((L.pull j).firstPrime 0))

def ambientB (a : ℕ → CH W 0) : CH Y 0 :=
  ∑ i ∈ Finset.range 6, properPush f hf 0 (L.capPow 0 h (9-i) (a i))

/-- The zero-th term vanishes when nine sections of the ambient
hyperplane bundle have no common zero. -/
theorem ambient_positive (a : ℕ → CH W 0) (s : Fin 9 → L.Section)
    (gen : ∀ x, ∃ i, IsUnit ((s i).eqn x)) :
    ambientB f hf L h a =
     ∑ i ∈ Finset.range 5, properPush f hf 0 (L.capPow 0 h (9-(i+1)) (a (i+1))) := by
  unfold ambientB
  rw [show 6 = 5+1 by decide, Finset.sum_range_succ', Nat.sub_zero, L.capPow_vanish 0 h s gen,
    map_zero, add_zero]

theorem ambient_grade
    (dim : ∀ x y : W, y ⋖ x → Order.coheight y = Order.coheight x + 1)
    (hd : PushDimension f 8) (a : ℕ → CH W 0) (ha : ∀ i, i ≤ 5 → a i ∈ degree W 0 (5+i)) :
    ambientB f hf L h a ∈ degree Y 0 6 := by
  apply AddSubgroup.sum_mem
  intro i hi
  have he : i ≤ 5 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply push_degree hf hd
  have hi' := L.capPow_mem 0 h dim (9-i) (ha i he)
  rwa [show 5+i+(9-i) = 6+8 by omega] at hi'

omit [AlgebraicGeometry.IsNoetherian W] [AlgebraicGeometry.IsNoetherian X]
  [IsClosedImmersion j] [IsProper f] in
theorem section_dimension (hd : PushDimension f 8)
    (shift : ∀ x : X, Order.coheight (j x) = Order.coheight x + 1) :
    PushDimension (j ≫ f) 7 := by
  intro x hx
  rw [residueDegree_comp] at hx
  have hn : residueDegree f (j x) ≠ 0 := fun he => hx (by rw [he,zero_mul])
  have e := hd (j x) hn
  rw [shift x, show (8 : ℕ) = 7+1 by decide, Nat.cast_add, Nat.cast_one, ← add_assoc] at e
  exact ENat.add_left_injective_of_ne_top (by exact ENat.one_ne_top) e

theorem cap_iterate (n : ℕ) (a : CH W 0) :
    (L.cap 0 h)^[n] a = L.capPow 0 h n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,Frames.capPow_succ]

include hf in
abbrev sectionCriterion : DivisorCriterion (j ≫ f) :=
  (divisorCriterion_closed j).comp j f hf

/-- Integral equality before reduction. The term H^(8-i) on the slice
becomes H^(9-i) upstairs by the local length computation. -/
theorem ambient_eq (s : L.Section) (hs : s.SupportedBy j) (z : ℕ → Cycle W)
    (hz : ∀ i, s.ProperOn (z i)) :
    ambientB f hf L h (fun i => cl 0 (z i)) =
    B (j ≫ f) (sectionCriterion j f hf) ((L.pull j).cap 0 hj)
      (fun i => cl 0 (s.slice j (z i) (hz i))) := by
  apply Finset.sum_congr rfl
  intro i hi
  have he : i < 6 := Finset.mem_range.mp hi
  unfold sectionCriterion
  rw [properPush_comp j f (divisorCriterion_closed j) hf,AddMonoidHom.comp_apply,properPush_eq_closedPush j,cap_iterate,
    s.push_powers j hs 0 h hj,show 8-i+1 = 9-i by omega]

/-- Divisibility in CH^6(Y) for the ambient expression on page 7.
The lift hypothesis is only about actual slice representatives modulo two.
No input that the sum is graded, even, or that the push of α vanishes. -/
theorem half_nine {p : X ⟶ S} {q : Y ⟶ S} {A : Sources S}
    (P : Presentation A p) (Q : Presentation A q) (base : (j ≫ f) ≫ q = p)
    (dim : ∀ x y : W, y ⋖ x → Order.coheight y = Order.coheight x + 1)
    (dimY : UniformCovers Y) (hd : PushDimension f 8)
    (shift : ∀ x : X, Order.coheight (j x) = Order.coheight x + 1)
    (s : L.Section) (hs : s.SupportedBy j) (z : ℕ → Cycle W) (hz : ∀ i, s.ProperOn (z i))
    (hg : ∀ i, i ≤ 5 → Homogeneous (5+i) (z i))
    (b cX : Capping X) (cY : Capping Y)
    (proj : Projects (properPush (j ≫ f) (sectionCriterion j f hf) 2) b cY)
    (u : Fin 8 → (L.pull j).Section) (gen : ∀ x, ∃ i, IsUnit ((u i).eqn x))
    (chern : QuadricIdentity (L.pull j) ((L.pull j).kills_reduce 2 hj) b cX)
    (lift : ∀ i, i ≤ 5 →
      cohom cX P.values (cl 2 (s.slice j (z 0) (hz 0))) i = cl 2 (s.slice j (z i) (hz i)))
    (instability : ∀ i, 5 < i → i ≤ 8 →
      cohom cX P.values (cl 2 (s.slice j (z 0) (hz 0))) i = 0) :
    ∃ β : degree Y 0 6, ambientB f hf L h (fun i => cl 0 (z i)) = β.val + β.val := by
  obtain ⟨e₀,e⟩ := quadric_line _ _ u gen b cX chern
  have g := ambient_grade f hf L h dim hd (fun i => cl 0 (z i))
    (fun i hi => ⟨z i,hg i hi,rfl⟩)
  have zero := push_degree_zero (sectionCriterion j f hf) (section_dimension j f hd shift)
    (show 5 < 7 by decide) (s.degree_slice j dim shift 2 (hz 0) (hg 0 (by decide)))
  rw [ambient_eq j f hf L h hj s hs z hz] at g ⊢
  exact half_six P Q (j ≫ f) (sectionCriterion j f hf) base _ _ ((L.pull j).cap_reduce 2 hj)
    b cX cY proj e₀ e _ zero (fun i => cl 0 (s.slice j (z i) (hz i))) lift instability dimY g

end H4.Generic.Cycles.Squares
end
end

/-! ## ChowCartan -/
section
/-!
# Cartan on powers of an actual hyperplane class, and changing integral lifts

The product on the quotient is given by a table. We only identify one row:
intersection with H is computed by the frame cycles of L. No ring instance
on the additive group of all Chow classes is required.
-/
open AlgebraicGeometry
noncomputable section
namespace H4.Generic.Cycles
open Product Squares
variable {X : Scheme.{0}}

private theorem four_expansion {A : Type*} [AddCommGroup A] (b d a : A) :
    (4 : ℤ) • d + (2 : ℤ) • b + ((2 : ℤ) • b + a) = (4 : ℤ) • (b+d) + a := by
  rw [zsmul_add,add_comm ((4:ℤ) • b), ← add_assoc, add_assoc ((4:ℤ) • d),
    ← add_zsmul,show (2:ℤ)+2 = 4 by decide]

theorem Product.Table.square_mod_four (T : Table X 0) {a b : CH X 0}
    (e : reduce 2 a = reduce 2 b) :
    reduce 4 (T.meet a a) = reduce 4 (T.meet b b) := by
  obtain ⟨v,hv⟩ := (reduce_exact 2 (a-b)).mp (by rw [map_sub,e,sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (reduce_exact 4 _).mpr
  refine ⟨T.meet b v + T.meet v v,?_⟩
  rw [sub_eq_iff_eq_add.mp hv]
  simp only [map_add,AddMonoidHom.add_apply,map_zsmul]
  change (2:ℤ) • ((2:ℤ) • T.meet v v + T.meet b v) + ((2:ℤ) • T.meet v b + T.meet b b) - T.meet b b = _
  rw [T.comm v b, sub_eq_iff_eq_add, zsmul_add, ← mul_zsmul,  show (2:ℤ)*2 = 4 by decide]
  exact four_expansion (T.meet b v) (T.meet v v) (T.meet b b)

namespace Frames
variable [AlgebraicGeometry.IsNoetherian X] (L : Frames X) (T : Table X 2) (H : Ch X)

def Row : Prop := ∀ x : X, T.meet H (prime 2 x) = L.firstPrime 2 x

theorem row_kills (hr : Row L T H) : Kills (L.firstPrime 2) := by
  have e : linear (L.firstPrime 2) = (T.meet H).comp (cl 2) := by
    apply Finsupp.addHom_ext
    intro x n
    rw [linear_single,AddMonoidHom.comp_apply,cl_single,map_zsmul,hr]
  intro z hz
  rw [e,AddMonoidHom.comp_apply,cl_principal 2 hz,map_zero]

theorem row_cap (hr : Row L T H) : T.meet H = L.cap 2 (L.row_kills T H hr) := by
  apply ext_prime
  intro x
  rw [hr,cap_prime]

variable (s : Values X) (c : Capping X)

def LineCartan : Prop := ∀ (n : ℕ) (a : Ch X),
  cohom c s (T.meet H a) n =
    ∑ r ∈ Finset.range (n+1), T.meet (cohom c s H r) (cohom c s a (n-r))

theorem cartan_step (hr : Row L T H) (hc : LineCartan T H s c)
    (id : cohom c s H 0 = H) (top : cohom c s H 1 = T.square H)
    (unstable : ∀ k, 1 < k → cohom c s H k = 0)
    (assoc : ∀ a, T.meet (T.meet H H) a = T.meet H (T.meet H a))
    (n : ℕ) (a : Ch X) :
    cohom c s (L.cap 2 (L.row_kills T H hr) a) (n+1) =
      L.cap 2 (L.row_kills T H hr) (cohom c s a (n+1)) +
      L.cap 2 (L.row_kills T H hr) (L.cap 2 (L.row_kills T H hr) (cohom c s a n)) := by
  rw [← L.row_cap T H hr,hc,Finset.sum_range_succ',Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [id, Nat.sub_zero,Nat.zero_add,top,Nat.add_sub_cancel]
    change T.meet (T.meet H H) _ + _ = _
    rw [assoc,add_comm]
  · intro i _ hi
    rw [unstable (i+1) (by omega),map_zero,AddMonoidHom.zero_apply]

/-- Sq^r(H^i) = binom(i,r) H^(i+r) for the line operation on the quotient. -/
theorem cartan_powers (hr : Row L T H) (hc : LineCartan T H s c)
    (id : ∀ a, cohom c s a 0 = a) (top : cohom c s H 1 = T.square H)
    (unstable : ∀ k, 1 < k → cohom c s H k = 0)
    (assoc : ∀ a, T.meet (T.meet H H) a = T.meet H (T.meet H a))
    (u : Ch X) (unit : ∀ k, 0 < k → cohom c s u k = 0) (i r : ℕ) :
    cohom c s (L.capPow 2 (L.row_kills T H hr) i u) r =
      i.choose r • L.capPow 2 (L.row_kills T H hr) (i+r) u := by
  induction i generalizing r with
  | zero =>
    cases r with
    | zero => simp [id]
    | succ r => simp [unit _ (by omega : 0 < r+1),Nat.choose_zero_succ]
  | succ i ih =>
    cases r with
    | zero => simp [id]
    | succ r =>
      rw [capPow_succ, L.cartan_step T H s c hr hc (id H) top unstable assoc, ih, ih,
        map_nsmul,map_nsmul,map_nsmul,← capPow_succ,← capPow_succ,← capPow_succ]
      rw [show i+1+(r+1) = i+r+1+1 by omega, show i+(r+1)+1 = i+r+1+1 by omega,
        Nat.choose_succ_succ,add_smul,add_comm]

end Frames
end H4.Generic.Cycles
end
end
