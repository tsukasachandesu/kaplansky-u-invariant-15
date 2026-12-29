import H4LM
/-! ## ProperCycles -/
section
set_option maxHeartbeats 600000
/-!
# 固有射によるサイクルの押し出し

積の公式では、体の拡大次数を `Module.finrank` で測る。次数が有限という
追加仮定を置かずに、塔の公式と像の次元の単調性を組み合わせる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles
namespace H4.LM
variable {X Y T : Scheme.{0}}

/-- 固有射の各点の閉包の次元は、押し出しによって増加しない。 -/
theorem height_proper_le (f : X ⟶ Y) [IsProper f] (x : X) :
    Order.height (f x) ≤ Order.height x := by
  refine Order.height_le_iff'.mpr fun q hq => ?_
  induction q using RelSeries.inductionOn' generalizing x with
  | singleton y => simp
  | snoc q z hz ih =>
    rw [RelSeries.last_snoc] at hq
    subst z
    have h : q.last < f x := hz
    obtain ⟨w, hw, he⟩ := f.isClosedMap.specializingMap h.le
    have hwx : w < x := ⟨hw, fun hx => h.not_ge (by rw [← he]; exact Specializes.map hx f.continuous)⟩
    rw [RelSeries.snoc_length, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (ih w he.symm) le_rfl).trans (Order.height_add_one_le hwx)

theorem height_closed (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
    Order.height x = Order.height (f x) := by
  have lt : ∀ a b : X, f a < f b ↔ a < b := by
    intro a b
    have hi := f.isEmbedding.toIsInducing
    exact and_congr hi.specializes_iff (not_congr hi.specializes_iff)
  refine Order.height_eq_of_strictMono f (fun a b h => (lt a b).mpr h) ?_ _
  intro a b h
  obtain ⟨z, _, rfl⟩ := f.isClosedMap.specializingMap h.le
  exact ⟨z, (lt z a).mp h, rfl⟩

theorem residueDegree_closed (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
    f.residueDegree x = 1 := by
  let _ := (f.residueFieldMap x).hom.toAlgebra
  apply Module.finrank_of_bijective_algebraMap
  change Function.Bijective (f.residueFieldMap x).hom
  refine ⟨(f.residueFieldMap _).hom.injective, ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := X.residue_surjective _ y
  obtain ⟨a, rfl⟩ := f.stalkMap_surjective _ z
  exact ⟨Y.residue _ a, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.residue_residueFieldMap f x)) a⟩

theorem residueDegree_comp (f : X ⟶ Y) (g : Y ⟶ T) (x : X) :
    (f ≫ g).residueDegree x = f.residueDegree x * g.residueDegree (f x) := by
  let _ := (f.residueFieldMap x).hom.toAlgebra
  let _ := (g.residueFieldMap (f x)).hom.toAlgebra
  letI : Algebra (T.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  letI : IsScalarTower (T.residueField (g (f x))) (Y.residueField (f x)) (X.residueField x) := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x)) z
  rw [mul_comm]
  exact (Module.finrank_mul_finrank (T.residueField (g (f x)))
    (Y.residueField (f x)) (X.residueField x)).symm

theorem directImage_single (f : X ⟶ Y) (x : X) (m : ℤ) :
    directImage f (Finsupp.single x m) = Finsupp.single (f x)
      (m * if Order.height x = Order.height (f x) then (f.residueDegree x : ℤ) else 0) := by
  erw [directImage, extendPoints_single, Finsupp.smul_single, zsmul_eq_mul, Int.cast_id]

theorem directImage_closed (f : X ⟶ Y) [IsClosedImmersion f] (x : X) (m : ℤ) :
    directImage f (Finsupp.single x m) = Finsupp.single (f x) m := by
  rw [directImage_single, if_pos (height_closed f x), residueDegree_closed, Nat.cast_one, mul_one]

@[simp] theorem directImage_id (X : Scheme.{0}) :
    directImage (𝟙 X) = AddMonoidHom.id (Z X) := by
  apply AddMonoidHom.ext
  intro z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | single x m => rw [directImage_closed]; rfl

theorem directImage_comp (f : X ⟶ Y) (g : Y ⟶ T) [IsProper f] [IsProper g] :
    directImage (f ≫ g) = (directImage g).comp (directImage f) := by
  apply AddMonoidHom.ext
  intro z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | single x m =>
    rw [AddMonoidHom.comp_apply, directImage_single, directImage_single, directImage_single,
      residueDegree_comp, Scheme.Hom.comp_apply]
    by_cases h : Order.height x = Order.height (f x)
    · rw [if_pos h, h]
      split <;> simp [mul_assoc]
    · have ne : Order.height x ≠ Order.height (g (f x)) := by
        intro e
        exact h (le_antisymm (e.le.trans (height_proper_le g (f x))) (height_proper_le f x))
      rw [if_neg h, if_neg ne, mul_zero, zero_mul]

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

theorem directImage_fundamental (Y : Source p) :
    directImage Y.f (Finsupp.single (genericPoint Y.Y) 1) = (images p).push Y := by
  erw [directImage, extendPoints_single, one_smul]
  rfl

theorem Component.directImage_single {Y : Source p} (c : Component p Y) :
    directImage Y.f (Finsupp.single (c.i (genericPoint c.D.Y)) 1) =
      (images p).push c.D := by
  letI := c.closed
  rw [← directImage_closed c.i, ← AddMonoidHom.comp_apply, ← directImage_comp, c.overBase,
    directImage_fundamental]

end H4.LM
end
end

/-! ## CutDivisor -/
section
/-!
# 滑らかな切断の因子と第一 Chern 類

零スキームの各既約成分の一般点で局所方程式が生成する極大イデアルの
余長は 1 である。局所枠から選ばれた有理切断と与えられた切断との比を使い、
それぞれの因子の差を主因子として明示する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles
namespace H4.LM
set_option maxHeartbeats 700000

theorem colength_of_maximal {T : Scheme.{0}} {x y : T} (h : x ⤳ y)
    (a : LocalRing y) (ha : (Ideal.span {a}).IsMaximal) : colength h a = 1 := by
  have hv : (vanishing h).IsPrime := Ideal.comap_isPrime _ _
  have hle : vanishing h ≤ Ideal.span {a} := by
    rw [IsLocalRing.eq_maximalIdeal ha]
    exact IsLocalRing.le_maximalIdeal hv.ne_top
  rw [colength, sup_eq_right.mpr hle]
  have hc := Ideal.isMaximal_def.mp ha
  refine le_antisymm ?_ ?_
  · apply Order.coheight_le_coe_iff (n := 1) |>.mpr
    intro I hi
    rw [hc.2 I hi, Order.coheight_top]
    simp
  · simpa only [Order.coheight_top, zero_add] using
      Order.coheight_add_one_le (lt_top_iff_ne_top.mpr hc.1)

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}
  {Y : Source p}

namespace Component

/-- 閉埋め込みによる一般点の像は余次元一の点である。 -/
theorem covers (c : Component p Y) : c.i (genericPoint c.D.Y) ⋖ genericPoint Y.Y := by
  let d := c.i (genericPoint c.D.Y)
  let η := genericPoint Y.Y
  have hd : Order.height (genericPoint c.D.Y) = Order.height d := by
    haveI := c.closed
    exact height_closed c.i _
  have hd' : (Order.height d).toNat + 1 = (Order.height η).toNat := by
    rw [← hd]
    exact c.codim
  have hy : Order.height η ≠ ⊤ := by
    intro he
    rw [he, ENat.toNat_top] at hd'
    omega
  have le : d ≤ η := (genericPoint_spec Y.Y).specializes trivial
  have fd := lt_of_le_of_lt (Order.height_mono le) (lt_top_iff_ne_top.mpr hy)
  refine ⟨⟨le, fun e => ?_⟩, ?_⟩
  · have he := le_antisymm (Order.height_mono le) (Order.height_mono e)
    rw [he] at hd'
    omega
  · intro z hz hη
    have hlt := Order.height_strictMono hz fd
    have he : Order.height η = ((Order.height d).toNat : ℕ∞) + 1 := by
      rw [← Nat.cast_add_one, hd', ENat.coe_toNat hy]
    have hle := (Order.height_eq_coe_add_one_iff.mp he).2.2 z hη
    exact hlt.not_ge (hle.trans (ENat.coe_toNat_le_self _))

theorem eq_of_range (c : Component p Y) {y : Y.Y} (h : y ⋖ genericPoint Y.Y)
    (hy : y ∈ Set.range c.i) : c.i (genericPoint c.D.Y) = y := by
  obtain ⟨z, rfl⟩ := hy
  have le : c.i z ≤ c.i (genericPoint c.D.Y) :=
    ((genericPoint_spec c.D.Y).specializes (Set.mem_univ z)).map c.i.continuous
  refine (Specializes.antisymm le ?_).eq
  by_contra hn
  exact h.2 (show c.i z < c.i (genericPoint c.D.Y) from ⟨le,hn⟩) c.covers.1

theorem maximal (c : Component p Y) :
    (RingHom.ker (c.i.stalkMap (genericPoint c.D.Y)).hom).IsMaximal := by
  haveI := c.closed
  letI : Field (LocalRing (genericPoint c.D.Y)) :=
    inferInstanceAs (Field c.D.Y.functionField)
  exact RingHom.ker_isMaximal_of_surjective (c.i.stalkMap _).hom (c.i.stalkMap_surjective _)

open scoped Classical in
theorem coefficient (cs : List (Component p Y))
    (hp : cs.Pairwise (fun a b => Disjoint (Set.range a.i) (Set.range b.i)))
    (y : Y.Y) :
    (cs.map fun c => Finsupp.single (c.i (genericPoint c.D.Y)) (1 : ℤ)).sum y =
      if ∃ c ∈ cs, c.i (genericPoint c.D.Y) = y then 1 else 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hd, hcs⟩ := List.pairwise_cons.mp hp
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih hcs]
    have e : (∃ b ∈ c :: cs, b.i (genericPoint b.D.Y) = y) ↔
        c.i (genericPoint c.D.Y) = y ∨ ∃ b ∈ cs, b.i (genericPoint b.D.Y) = y := by
      simp
    by_cases he : c.i (genericPoint c.D.Y) = y
    · have hn : ¬∃ b ∈ cs, b.i (genericPoint b.D.Y) = y := by
        rintro ⟨b,hb,he'⟩
        exact Set.disjoint_left.mp (hd b hb) ⟨_,he⟩ ⟨_,he'⟩
      rw [if_pos he, if_neg hn, if_pos (e.mpr (Or.inl he)), add_zero]
    · simp only [e, he, false_or, if_false, zero_add]

end Component

namespace Cut
variable {l : Line Y.Y} {ds : Pieces p Y}

/-- 余次元一での切断の局所方程式の消滅位数は、成分の一般点なら 1、
その他の点なら 0 である。 -/
theorem sectionOrder (s : ∀ z : Y.Y, Y.Y.presheaf.stalk z)
    (cs : List (Component p Y)) (hs : l.IsSection s)
    (hu : IsUnit (s (genericPoint Y.Y)))
    (hp : cs.Pairwise (fun a b => Disjoint (Set.range a.i) (Set.range b.i)))
    (hz : ∀ z : Y.Y, ¬IsUnit (s z) ↔ ∃ c ∈ cs, z ∈ Set.range c.i)
    (hk : ∀ c ∈ cs, ∀ x : c.D.Y, RingHom.ker (c.i.stalkMap x).hom = Ideal.span {s (c.i x)})
    {y : Y.Y} (h : y ⋖ genericPoint Y.Y) :
    HasOrder h.1.le (hu.unit / l.frame y (genericPoint Y.Y)).val
      ((cs.map fun c => Finsupp.single (c.i (genericPoint c.D.Y)) (1 : ℤ)).sum y) := by
  classical
  let a := s y * ((l.frame y y)⁻¹).val
  have eq : germ h.1.le a = (hu.unit / l.frame y (genericPoint Y.Y)).val := by
    obtain ⟨V, hy, t, ht⟩ := hs y
    have he := germ_of_section h.1.le hy t
    rw [ht, ht] at he
    exact he
  rw [Component.coefficient cs hp, ← eq]
  by_cases hy : IsUnit (s y)
  · have hn : ¬∃ c ∈ cs, c.i (genericPoint c.D.Y) = y := by
      rintro ⟨c,hc,he⟩
      exact (hz y).mpr ⟨c,hc,_,he⟩ hy
    rw [if_neg hn]
    exact order_zero_of_unit _ _ (hy.mul (Units.isUnit _))
  · obtain ⟨c,hc,hcy⟩ := (hz y).mp hy
    have he := c.eq_of_range h hcy
    rw [if_pos ⟨c,hc,he⟩]
    have hm : (Ideal.span {s y}).IsMaximal := by
      rw [← he, ← hk c hc (genericPoint c.D.Y)]
      exact c.maximal
    have hm' : (Ideal.span {a}).IsMaximal := by
      unfold a
      rw [Ideal.span_singleton_mul_right_unit (Units.isUnit _)]
      exact hm
    refine ⟨a,1,1,0,?_,by simp,by simp,?_,by simp [colength],by simp⟩
    · rw [eq]
      exact Units.isUnit _
    · simpa only [Nat.cast_one] using colength_of_maximal h.1.le a hm'

/-- 零スキームの指定された成分に対する主因子の公式。 -/
theorem principal_components (s : ∀ z : Y.Y, Y.Y.presheaf.stalk z)
    (cs : List (Component p Y)) (hs : l.IsSection s)
    (hu : IsUnit (s (genericPoint Y.Y)))
    (hp : cs.Pairwise (fun a b => Disjoint (Set.range a.i) (Set.range b.i)))
    (hz : ∀ z : Y.Y, ¬IsUnit (s z) ↔ ∃ c ∈ cs, z ∈ Set.range c.i)
    (hk : ∀ c ∈ cs, ∀ x : c.D.Y, RingHom.ker (c.i.stalkMap x).hom = Ideal.span {s (c.i x)})
    (D : Divisors p) :
    Principal (D.div Y l (genericPoint Y.Y) -
      (cs.map fun c => Finsupp.single (c.i (genericPoint c.D.Y)) (1 : ℤ)).sum) := by
  classical
  let η := genericPoint Y.Y
  let u := l.frame η η / hu.unit
  refine ⟨η,u.val,u.isUnit,?_,?_⟩
  · intro y hy
    by_contra hn
    have none : ¬∃ c ∈ cs, c.i (genericPoint c.D.Y) = y := by
      rintro ⟨c,hc,rfl⟩
      exact hn c.covers
    apply hy
    rw [Finsupp.sub_apply, not_ne_iff.mp (mt ((D.order Y l η).1 y) hn),
      Component.coefficient cs hp, if_neg none, sub_zero]
  · intro y h
    have eq : ((l.frame η / l.frame y) η) * (hu.unit / l.frame y η)⁻¹ = u := by
      rw [Pi.div_apply, inv_div, div_mul_div_cancel]
    have ord := order_mul h.1.le ((D.order Y l η).2 y h)
      (order_inv h.1.le _ (sectionOrder s cs hs hu hp hz hk h))
    rw [Finsupp.sub_apply, sub_eq_add_neg, ← eq]
    exact ord

/-- 滑らかな切断の基本サイクルと、直線束から構成した因子の差は主因子である。 -/
theorem principal (h : Cut p Y l ds) (D : Divisors p) :
    ∃ cs : List (Component p Y), ds = cs.map (fun c => ⟨c.D,Line.pull c.i⟩) ∧
      Principal (D.div Y l (genericPoint Y.Y) -
        (cs.map fun c => Finsupp.single (c.i (genericPoint c.D.Y)) (1 : ℤ)).sum) := by
  obtain ⟨s,cs,hs,hu,hp,hz,hk,rfl⟩ := h
  exact ⟨cs,rfl,principal_components s cs hs hu hp hz hk D⟩

/-- 切断の公式。閉埋め込みによる成分の押し出しを Chow 群の中で足す。 -/
theorem chow (h : Cut p Y l ds) (D : Divisors p) :
    ∃ cs : List (Component p Y), ds = cs.map (fun c => ⟨c.D,Line.pull c.i⟩) ∧
      (QuotientAddGroup.mk (D.div Y l (genericPoint Y.Y)) : CH Y.Y 0) =
        QuotientAddGroup.mk (cs.map fun c =>
          directImage c.i (Finsupp.single (genericPoint c.D.Y) 1)).sum := by
  obtain ⟨cs, hds, hz⟩ := h.principal D
  refine ⟨cs, hds, ?_⟩
  have he : (fun c : Component p Y =>
      directImage c.i (Finsupp.single (genericPoint c.D.Y) 1)) =
      (fun c => Finsupp.single (c.i (genericPoint c.D.Y)) (1 : ℤ)) := by
    funext c
    haveI := c.closed
    exact directImage_closed c.i _ _
  rw [he, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl hz)

end Cut

namespace Divisors

variable (D : Divisors p) (Y : Source p) {T : Scheme.{0}} (π : Y.Y ⟶ T)

/-- 引き戻した直線束では、因子の台の点の像は真の特殊化となる。 -/
theorem pull_drop (l : Line T) (x y : Y.Y)
    (hy : D.div Y (Line.pull π l) x y ≠ 0) : π y < π x := by
  have h := D.order Y (Line.pull π l) x
  have hxy := h.1 y hy
  have le : π x ⤳ π y := hxy.1.le.map π.continuous
  refine ⟨le, fun h' => ?_⟩
  have e : π x = π y := (Specializes.antisymm le h').eq
  have hv := h.2 y hxy
  have hu := order_zero_of_unit hxy.1.le 1 isUnit_one
  rw [map_one] at hu
  have he : (Line.pull π l).frame x = (Line.pull π l).frame y := by
    change framePull π (l.frame (π x)) = framePull π (l.frame (π y))
    rw [e]
  rw [he, div_self', Pi.one_apply, Units.val_one] at hv
  exact hy (order_unique hxy.1.le hv hu)

/-- 底の次元を超える個数の束の引き戻しを作用させるとサイクルの段階で消える。
この証明には射の滑らかさを要しない。 -/
theorem action_above_base (ls : List (Line T)) (t : List (Line Y.Y)) (x : Y.Y)
    (h : Order.height (π x) < (ls.length : ℕ∞)) :
    D.action Y (ls.map (Line.pull π) ++ t) (Finsupp.single x 1) = 0 := by
  induction ls generalizing x with
  | nil => simp at h
  | cons l ls ih =>
    rw [List.map_cons, List.cons_append, action, AddMonoidHom.comp_apply,
      first, extendPoints_single, one_smul]
    have drop (y : Y.Y) (hy : π y < π x) : Order.height (π y) < (ls.length : ℕ∞) := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one] at h
      exact lt_of_not_ge fun ge =>
        h.not_ge ((add_le_add ge (le_refl 1)).trans (Order.height_add_one_le hy))
    have aux (z : Z Y.Y) (hz : ∀ y, z y ≠ 0 → π y < π x) :
        D.action Y (ls.map (Line.pull π) ++ t) z = 0 := by
      induction z using Finsupp.induction with
      | zero => exact map_zero _
      | @single_add y r z hy hr hz' =>
        have cov : π y < π x := hz y (by simp [Finsupp.notMem_support_iff.mp hy, hr])
        have rest : ∀ w, z w ≠ 0 → π w < π x := by
          intro w hw
          by_cases e : y = w
          · exact e ▸ cov
          · exact hz w (by simpa [Finsupp.single_eq_of_ne' e] using hw)
        have he : Finsupp.single y r = r • (Finsupp.single y (1 : ℤ) : Z Y.Y) := by
          rw [Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]
        rw [map_add, hz' rest, add_zero, he, map_zsmul, ih y (drop y cov), smul_zero]
    exact aux _ (D.pull_drop Y π l x)

/-- 次元関係のうち、低次元の滑らかな底から束を引き戻す場合。 -/
theorem value_excess {Y : Source p} {t : List (Line Y.Y)} (h : Excess p Y t) :
    D.value ⟨Y,t⟩ = 0 := by
  obtain ⟨T,q,π,ls,ts,_,_,_,_,hb,rfl⟩ := h
  change QuotientAddGroup.mk (directImage Y.f (D.action Y _ (Finsupp.single (genericPoint Y.Y) 1))) =
    (0 : CH X 0)
  rw [D.action_above_base Y π ls ts _ (hb _), map_zero]
  rfl

end Divisors
end H4.LM
end
end

/-! ## LogResolution -/
section
/-!
# 主因子の表示を対数的特異点解消と双有理押し出しに帰着する

滑らかなモデル上で、零点と極を持つ関数を滑らかな成分の局所方程式で
分解する。各成分の局所方程式から直線束と切断を構成し、関数の分解から
零点側と極側のテンソル積の同型と、因子の重複度の公式を示す。
-/

set_option maxHeartbeats 700000
noncomputable section
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace H4.Generic.Cycles
namespace H4.LM
namespace LogModel
section Integral
variable {T : Scheme.{0}} [IsIntegral T]

/-- 整スキームの茎を関数体に埋め込む。 -/
abbrev atGeneric (z : T) : LocalRing z →+* LocalRing (genericPoint T) :=
  germ ((genericPoint_spec T).specializes (Set.mem_univ z))

abbrev atGenericUnit (z : T) : (LocalRing z)ˣ →* (LocalRing (genericPoint T))ˣ :=
  Units.map (atGeneric z)

theorem germAt_of_constant (f : ∀ z : T, LocalRing z) (y : T) (U : T.Opens) (hy : y ∈ U)
    (u : LocalRing (genericPoint T)) (hu : ∀ z ∈ U, atGeneric z (f z) = u) :
    GermAt y f := by
  obtain ⟨V,hv,s,hs⟩ := T.presheaf.exists_germ_eq (f y)
  let i : U ⊓ V ⟶ V := homOfLE inf_le_right
  refine ⟨U ⊓ V,⟨hy,hv⟩,T.presheaf.map i.op s,?_⟩
  intro z hz
  rw [T.presheaf.germ_res_apply i z hz s]
  have inj : Function.Injective (atGeneric z) :=
    IsFractionRing.injective (T.presheaf.stalk z) T.functionField
  apply inj
  rw [hu z hz.1, ← hu y hy, ← hs]
  exact (germ_of_section ((genericPoint_spec T).specializes (Set.mem_univ z)) hz.2 s).trans
    (germ_of_section ((genericPoint_spec T).specializes (Set.mem_univ y)) hv s).symm

theorem regular_of_constant (f : Frames T) (y : T) (U : T.Opens) (hy : y ∈ U)
    (u : (LocalRing (genericPoint T))ˣ) (hu : ∀ z ∈ U, atGenericUnit z (f z) = u) :
    RegularUnit y f := by
  constructor
  · exact germAt_of_constant _ y U hy u.val fun z hz => congrArg Units.val (hu z hz)
  · refine germAt_of_constant _ y U hy (u⁻¹).val fun z hz => ?_
    exact congrArg Units.val (show atGenericUnit z (f z)⁻¹ = u⁻¹ by rw [map_inv,hu z hz])

end Integral

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}
    {W : Source p}

/-- 滑らかな余次元一の成分と、それを切り出す局所方程式。 -/
structure Prime (W : Source p) where
  c : Component p W
  chart : W.Y → W.Y.Opens
  mem : ∀ x, x ∈ chart x
  eqn : ∀ x, Γ(W.Y,chart x)
  outside : ∀ (x z : W.Y) (hz : z ∈ chart x), z ∉ Set.range c.i →
    IsUnit (W.Y.presheaf.germ (chart x) z hz (eqn x))
  inside : ∀ (x : W.Y) (t : c.D.Y) (ht : c.i t ∈ chart x),
    RingHom.ker (c.i.stalkMap t).hom =
      Ideal.span {W.Y.presheaf.germ (chart x) (c.i t) ht (eqn x)}

namespace Prime
variable (d : Prime W)

def localEq (x z : W.Y) (hz : z ∈ d.chart x) : LocalRing z :=
  W.Y.presheaf.germ (d.chart x) z hz (d.eqn x)

def sectionValue (z : W.Y) : LocalRing z := d.localEq z z (d.mem z)

theorem support (z : W.Y) : ¬IsUnit (d.sectionValue z) ↔ z ∈ Set.range d.c.i := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h (d.outside z z (d.mem z) hn)
  · rintro ⟨t,rfl⟩ h
    have he : (d.c.i.stalkMap t).hom (d.sectionValue (d.c.i t)) = 0 := by
      rw [← RingHom.mem_ker, d.inside _ _ (d.mem (d.c.i t))]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact (h.map (d.c.i.stalkMap t).hom).ne_zero he

theorem generic_away : genericPoint W.Y ∉ Set.range d.c.i := by
  rintro ⟨t,ht⟩
  have le : d.c.i t ≤ d.c.i (genericPoint d.c.D.Y) :=
    ((genericPoint_spec d.c.D.Y).specializes (Set.mem_univ t)).map d.c.i.continuous
  rw [ht] at le
  exact d.c.covers.1.not_ge le

theorem nonzero : IsUnit (d.sectionValue (genericPoint W.Y)) :=
  d.outside _ _ (d.mem _) d.generic_away

theorem memGeneric (x : W.Y) : genericPoint W.Y ∈ d.chart x :=
  ((genericPoint_spec W.Y).specializes (Set.mem_univ x)).mem_open (d.chart x).isOpen (d.mem x)

def coord (x : W.Y) : (LocalRing (genericPoint W.Y))ˣ :=
  (d.outside x _ (d.memGeneric x) d.generic_away).unit

theorem associated (x z : W.Y) (hz : z ∈ d.chart x) :
    Associated (d.localEq x z hz) (d.sectionValue z) := by
  apply Ideal.span_singleton_eq_span_singleton.mp
  by_cases hx : z ∈ Set.range d.c.i
  · obtain ⟨t,rfl⟩ := hx
    exact (d.inside x t hz).symm.trans (d.inside _ t (d.mem _))
  · exact (Ideal.span_singleton_eq_top.mpr (d.outside x z hz hx)).trans
      (Ideal.span_singleton_eq_top.mpr (d.outside z z (d.mem z) hx)).symm

open scoped Classical in
def frame (x : W.Y) : Frames W.Y := fun z =>
  if hz : z ∈ d.chart x then Classical.choose (d.associated x z hz) else 1

theorem frame_spec (x z : W.Y) (hz : z ∈ d.chart x) :
    d.localEq x z hz * (d.frame x z).val = d.sectionValue z := by
  rw [frame, dif_pos hz]
  exact Classical.choose_spec (d.associated x z hz)

theorem generic_eq (x z : W.Y) (hz : z ∈ d.chart x) :
    atGeneric z (d.localEq x z hz) = (d.coord x).val :=
  germ_of_section _ hz (d.eqn x)

theorem generic_frame (x z : W.Y) (hz : z ∈ d.chart x) :
    atGenericUnit z (d.frame x z) = d.coord z / d.coord x := by
  rw [eq_div_iff_mul_eq',mul_comm]
  apply Units.ext
  change (d.coord x).val * atGeneric z (d.frame x z).val = (d.coord z).val
  rw [← d.generic_eq x z hz, ← map_mul, d.frame_spec]
  exact d.generic_eq z z (d.mem z)

/-- 局所方程式を張り合わせて有効 Cartier 因子の直線束を得る。 -/
def line : Line W.Y where
  chart := d.chart
  mem := d.mem
  frame := d.frame
  regular x y z hx hy := by
    refine regular_of_constant _ z (d.chart x ⊓ d.chart y) ⟨hx,hy⟩
      (d.coord y / d.coord x) ?_
    intro w hw
    rw [Pi.div_apply,map_div,d.generic_frame x w hw.1,d.generic_frame y w hw.2,
      div_div_div_comm,div_self',one_div,inv_div]

theorem isSection : d.line.IsSection d.sectionValue := by
  intro x
  refine ⟨d.chart x,d.mem x,d.eqn x,?_⟩
  intro z hz
  change d.localEq x z hz = d.sectionValue z * ((d.frame x z)⁻¹).val
  rw [← d.frame_spec x z hz,mul_assoc,Units.mul_inv, mul_one]

theorem cut : Cut p W d.line [⟨d.c.D,Line.pull d.c.i⟩] := by
  refine ⟨d.sectionValue,[d.c],d.isSection,d.nonzero,by simp,?_,?_,rfl⟩
  · intro z
    simpa using d.support z
  · intro c hc x
    obtain rfl := List.mem_singleton.mp hc
    exact d.inside _ x (d.mem _)

def cycle : Z W.Y := Finsupp.single (d.c.i (genericPoint d.c.D.Y)) 1

theorem coord_eq (x : W.Y) :
    d.coord x = d.nonzero.unit / d.line.frame x (genericPoint W.Y) := by
  rw [eq_div_iff_mul_eq']
  apply Units.ext
  exact d.frame_spec x _ (d.memGeneric x)

theorem coord_order {y : W.Y} (h : y ⋖ genericPoint W.Y) :
    HasOrder h.1.le (d.coord y).val (d.cycle y) := by
  rw [d.coord_eq]
  have e := Cut.sectionOrder d.sectionValue [d.c] d.isSection d.nonzero (by simp)
    (fun z => by simpa using d.support z)
    (by intro c hc x; obtain rfl := List.mem_singleton.mp hc; exact d.inside _ x (d.mem _)) h
  simpa only [cycle,List.map_singleton,List.sum_singleton] using e
end Prime

def bundleOf : List (Prime W) → Line W.Y
  | [] => Line.trivial W.Y
  | d :: ds => d.line.tensor (bundleOf ds)

def productAt : List (Prime W) → W.Y → (LocalRing (genericPoint W.Y))ˣ
  | [], _ => 1
  | d :: ds, x => d.coord x * productAt ds x

def cycleOf : List (Prime W) → Z W.Y
  | [] => 0
  | d :: ds => d.cycle + cycleOf ds

theorem product_frame (ds : List (Prime W)) (x z : W.Y)
    (hz : z ∈ (bundleOf ds).chart x) :
    atGenericUnit z ((bundleOf ds).frame x z) = productAt ds z / productAt ds x := by
  induction ds with
  | nil =>
    change atGenericUnit z 1 = 1 / 1
    rw [map_one,div_self']
  | cons d ds ih =>
    change atGenericUnit z (d.frame x z * (bundleOf ds).frame x z) =
      (d.coord z * productAt ds z) / (d.coord x * productAt ds x)
    rw [map_mul,d.generic_frame x z hz.1, ih hz.2, mul_div_mul_comm]

theorem product_order (ds : List (Prime W)) {y : W.Y} (h : y ⋖ genericPoint W.Y) :
    HasOrder h.1.le (productAt ds y).val (cycleOf ds y) := by
  induction ds with
  | nil =>
    have h0 := order_zero_of_unit h.1.le 1 isUnit_one
    rw [map_one] at h0
    exact h0
  | cons d ds ih =>
    rw [productAt,cycleOf,Finsupp.add_apply]
    exact order_mul h.1.le (d.coord_order h) ih

theorem cycle_support (ds : List (Prime W)) (y : W.Y) (h : cycleOf ds y ≠ 0) :
    y ⋖ genericPoint W.Y := by
  induction ds with
  | nil => exact False.elim (h rfl)
  | cons d ds ih =>
    by_cases e : y = d.c.i (genericPoint d.c.D.Y)
    · rw [e]
      exact d.c.covers
    · rw [cycleOf, Finsupp.add_apply, Prime.cycle, Finsupp.single_eq_of_ne e,zero_add] at h
      exact ih h

theorem cycle_divisor (ds : List (Prime W)) :
    (images p).Divisor W (bundleOf ds) (directImage W.f (cycleOf ds)) := by
  induction ds with
  | nil =>
    rw [cycleOf,map_zero]
    exact .empty (cut_empty W _ (fun _ => rfl))
  | cons d ds ih =>
    rw [cycleOf,map_add,Prime.cycle,d.c.directImage_single]
    have cutd : (images p).Divisor W d.line ((images p).push d.c.D) :=
      System.Images.Divisor.component (I := images p) (W := W) (a := d.line)
        (d := ⟨d.c.D,Line.pull d.c.i⟩) d.cut
    exact .add cutd ih

/-- 同一成分の反復で重複度を表す。分子と分母のいずれも空積を許す。 -/
def Factors (u : (LocalRing (genericPoint W.Y))ˣ) (A B : List (Prime W)) : Prop :=
  ∀ y : W.Y, ∃ v : (LocalRing y)ˣ,
    u = atGenericUnit y v * (productAt A y / productAt B y)

theorem Factors.equiv {u : (LocalRing (genericPoint W.Y))ˣ} {A B : List (Prime W)}
    (h : Factors u A B) : (bundleOf A).Equiv (bundleOf B) := by
  choose v hv using h
  refine ⟨v,?_⟩
  intro y
  refine regular_of_constant _ y ((bundleOf A).chart y ⊓ (bundleOf B).chart y)
    ⟨(bundleOf A).mem y,(bundleOf B).mem y⟩ (u / (productAt A y / productAt B y)) ?_
  intro z hz
  rw [Pi.mul_apply, Pi.div_apply, map_mul, map_div,product_frame A y z hz.1,
    product_frame B y z hz.2, div_div_div_comm, ← mul_div_assoc, ← hv z]

/-- サイクルが点 x の閉包上で有理関数 u の因子である。 -/
def DivOf {T : Scheme.{0}} (x : T) (u : (LocalRing x)ˣ) (z : Z T) : Prop :=
  (∀ y, z y ≠ 0 → y ⋖ x) ∧ ∀ y (h : y ⋖ x), HasOrder h.1.le u.val (z y)

theorem Factors.divOf {u : (LocalRing (genericPoint W.Y))ˣ} {A B : List (Prime W)}
    (h : Factors u A B) :
    DivOf (genericPoint W.Y) u (cycleOf A - cycleOf B) := by
  constructor
  · intro y hy
    by_contra hn
    exact hy (by rw [Finsupp.sub_apply,not_ne_iff.mp (mt (cycle_support A y) hn),
      not_ne_iff.mp (mt (cycle_support B y) hn),sub_zero])
  · intro y hy
    obtain ⟨v,hv⟩ := h y
    have hu := order_zero_of_unit hy.1.le _ v.isUnit
    have ho := order_mul hy.1.le hu (order_mul hy.1.le (product_order A hy)
      (order_inv hy.1.le _ (product_order B hy)))
    rw [zero_add] at ho
    rw [hv,Finsupp.sub_apply,sub_eq_add_neg]
    exact ho

theorem same_single {a b : Line W.Y} (e : a.Equiv b) : Same p ⟨W,[a]⟩ ⟨W,[b]⟩ := by
  refine ⟨Iso.refl W.Y,Category.id_comp W.f,List.Forall₂.cons ?_ .nil⟩
  have h : b.Equiv (Line.pull (𝟙 W.Y) b) := by
    refine ⟨1,?_⟩
    intro x
    have he : (Line.pull (𝟙 W.Y) b).frame x = b.frame x := by
      funext z
      apply Units.ext
      change (𝟙 W.Y : W.Y ⟶ W.Y).stalkMap z (b.frame x z).val = (b.frame x z).val
      rw [Scheme.Hom.stalkMap_id]
      rfl
    rw [he, div_self',one_mul]
    exact RegularUnit.one _
  exact e.trans h


theorem DivOf.unique {T : Scheme.{0}} {x : T} {u : (LocalRing x)ˣ} {z t : Z T}
    (hz : DivOf x u z) (ht : DivOf x u t) : z = t := by
  ext y
  by_cases h : y ⋖ x
  · exact order_unique h.1.le (hz.2 y h) (ht.2 y h)
  · exact (not_ne_iff.mp (mt (hz.1 y) h)).trans (not_ne_iff.mp (mt (ht.1 y) h)).symm

def birational (W : Source p) : Prop :=
  Order.height (genericPoint W.Y) = Order.height W.image ∧
    Function.Bijective (W.f.residueFieldMap (genericPoint W.Y)).hom

def pullFunction (W : Source p) : (LocalRing W.image)ˣ →* (LocalRing (genericPoint W.Y))ˣ :=
  Units.map (W.f.stalkMap (genericPoint W.Y)).hom.toMonoidHom
end LogModel

open LogModel
variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}

/-- 対数的特異点解消のうち、各関数について必要な部分。
成分の横断性は不要。単元 u は剰余体の非零元の持ち上げである。 -/
def LogResolution (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ (x : X) (u : (LocalRing x)ˣ), ∃ (W : Source p) (e : W.image = x),
    birational W ∧ ∃ A B : List (LogModel.Prime W),
      Factors (pullFunction W (e.symm ▸ u)) A B

/-- 固有双有理射による主因子の押し出し公式。
任意の非零有理関数を像の一般点の局所環の単元で表す。 -/
def BirationalPush (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ W : Source p, birational W →
    ∀ (u : (LocalRing W.image)ˣ) (t : Z W.Y), DivOf (genericPoint W.Y) (pullFunction W u) t →
      DivOf W.image u (directImage W.f t)

/-- 定数関数 1 に対するモデルを各点で一つ選ぶ。 -/
def LogResolution.resolve (r : LogResolution p) : Resolution p := by
  choose W e h using fun x => r x 1
  exact ⟨W,e,fun x => (h x).1.1,fun x => (h x).1.2⟩

/-- 局所方程式の分解から同一の直線束の二つの有効因子を作る。 -/
theorem LogResolution.graph (r : LogResolution p) (b : BirationalPush p) :
    (images p).GraphInput := by
  intro z hz
  obtain ⟨x,u,hu,hs,ho⟩ := hz
  obtain ⟨W,e,hW,A,B,hAB⟩ := r x hu.unit
  subst x
  have hd : DivOf W.image hu.unit z := ⟨hs,ho⟩
  have ht := b W hW hu.unit _ hAB.divOf
  have eq := hd.unique ht
  rw [map_sub] at eq
  exact ⟨W,bundleOf A,directImage W.f (cycleOf A),directImage W.f (cycleOf B),cycle_divisor A,
    .change (same_single (W := W) hAB.equiv.symm) (cycle_divisor B),eq⟩

end H4.LM
end
end

