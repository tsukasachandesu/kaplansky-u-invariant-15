import H4LogDivisor
/-! ## ClosedProjection -/
section
/-!
# 閉埋め込みに沿う主因子と第一 Chern 類

閉埋め込みの茎が全射であることを使って、点の閉包の局所環で計算する長さと
消滅位数の不変性を示す。その結果、局所枠から構成した因子の射影公式が
サイクルの等式として成り立つ。
-/

set_option maxHeartbeats 600000
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
namespace H4.Generic.Cycles

/-- 全射の逆像でイデアルの上方の鎖の長さは変わらない。 -/
theorem coheight_comap_surjective {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (I : Ideal B) :
    Order.coheight (I.comap f) = Order.coheight I := by
  have h : StrictMono (Ideal.comap f) := (Ideal.orderEmbeddingOfSurjective f hf).strictMono
  symm
  apply Order.coheight_eq_of_strictMono (Ideal.comap f) h
  intro J K hK
  have eq : (K.map f).comap f = K := by
    rw [Ideal.comap_map_of_surjective f hf, sup_eq_left.mpr]
    exact (Ideal.comap_mono bot_le).trans hK.le
  refine ⟨K.map f, ?_, eq⟩
  apply (Ideal.orderEmbeddingOfSurjective f hf).lt_iff_lt.mp
  change J.comap f < (K.map f).comap f
  rwa [eq]

theorem coheight_comap_sup_singleton {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (I : Ideal B) (a : A) :
    Order.coheight (I.comap f ⊔ Ideal.span {a}) =
      Order.coheight (I ⊔ Ideal.span {f a}) := by
  let J := I.comap f ⊔ Ideal.span {a}
  have eq : (J.map f).comap f = J := by
    rw [Ideal.comap_map_of_surjective f hf, sup_eq_left.mpr]
    exact (Ideal.comap_mono bot_le).trans le_sup_left
  have mapJ : J.map f = I ⊔ Ideal.span {f a} := by
    unfold J
    rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_span, Set.image_singleton]
  rw [← mapJ, ← coheight_comap_surjective f hf, eq]

variable {D Y : Scheme.{0}} (i : D ⟶ Y) {x y : D} (h : x ⤳ y)

theorem germ_stalk (a : LocalRing (i y)) :
    (i.stalkMap x).hom (germ (h.map i.continuous) a) =
      germ h ((i.stalkMap y).hom a) :=
  i.stalkSpecializes_stalkMap_apply x y h a

theorem vanishing_stalk :
    vanishing (h.map i.continuous) = (vanishing h).comap (i.stalkMap y).hom := by
  ext a
  change (¬IsUnit (germ (h.map i.continuous) a)) ↔
    ¬IsUnit (germ h ((i.stalkMap y).hom a))
  rw [← germ_stalk, isUnit_map_iff (i.stalkMap x).hom]

theorem colength_stalk [SurjectiveOnStalks i] (a : LocalRing (i y)) :
    colength (h.map i.continuous) a = colength h ((i.stalkMap y).hom a) := by
  rw [colength, colength, vanishing_stalk]
  exact coheight_comap_sup_singleton (i.stalkMap y).hom (i.stalkMap_surjective y) _ _

/-- 全射な茎の写像による消滅位数の不変性。 -/
theorem hasOrder_stalk_iff [SurjectiveOnStalks i] (u : LocalRing (i x)) (r : ℤ) :
    HasOrder (h.map i.continuous) u r ↔ HasOrder h ((i.stalkMap x).hom u) r := by
  have unit (a : LocalRing (i y)) : IsUnit (germ h ((i.stalkMap y).hom a)) ↔
      IsUnit (germ (h.map i.continuous) a) := by rw [← germ_stalk, isUnit_map_iff (i.stalkMap x).hom]
  have mem (a b : LocalRing (i y)) :
      germ h ((i.stalkMap y).hom a) - (i.stalkMap x).hom u * germ h ((i.stalkMap y).hom b)
        ∈ IsLocalRing.maximalIdeal (LocalRing x) ↔
      germ (h.map i.continuous) a - u * germ (h.map i.continuous) b
        ∈ IsLocalRing.maximalIdeal (LocalRing (i x)) := by
    rw [← germ_stalk, ← germ_stalk, ← map_mul, ← map_sub]
    exact not_congr (isUnit_map_iff (i.stalkMap x).hom _)
  constructor
  · rintro ⟨a,b,m,n,ha,hb,hab,hm,hn,hr⟩
    refine ⟨(i.stalkMap y).hom a,(i.stalkMap y).hom b,m,n,
      (unit a).mpr ha,(unit b).mpr hb,(mem a b).mpr hab,?_,?_,hr⟩
    · exact (colength_stalk i h a).symm.trans hm
    · exact (colength_stalk i h b).symm.trans hn
  · rintro ⟨a,b,m,n,ha,hb,hab,hm,hn,hr⟩
    obtain ⟨a,rfl⟩ := i.stalkMap_surjective y a
    obtain ⟨b,rfl⟩ := i.stalkMap_surjective y b
    refine ⟨a,b,m,n,(unit a).mp ha,(unit b).mp hb,(mem a b).mp hab,?_,?_,hr⟩
    · exact (colength_stalk i h a).trans hm
    · exact (colength_stalk i h b).trans hn
end H4.Generic.Cycles

namespace H4.LM
open H4.Generic.Cycles

variable {D Y : Scheme.{0}} (i : D ⟶ Y) [IsClosedImmersion i]

theorem closed_lower {x : D} {t : Y} (h : t ≤ i x) : ∃ y : D, i y = t :=
  closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self x))
    i.isClosedEmbedding.isClosed_range (specializes_iff_mem_closure.mp h)

theorem closed_lt_iff {x y : D} : i y < i x ↔ y < x := by
  have lower : ∀ a b : D, i a ≤ i b ↔ a ≤ b := fun a b =>
    i.isEmbedding.toIsInducing.specializes_iff
  rw [lt_iff_le_not_ge,lower,lower,lt_iff_le_not_ge]

theorem closed_covBy_iff {x y : D} : i y ⋖ i x ↔ y ⋖ x := by
  constructor
  · intro h
    exact ⟨(closed_lt_iff i).mp h.1, fun _ hy hz =>
      h.2 ((closed_lt_iff i).mpr hy) ((closed_lt_iff i).mpr hz)⟩
  · intro h
    refine ⟨(closed_lt_iff i).mpr h.1, ?_⟩
    intro t ht hs
    obtain ⟨z,rfl⟩ := closed_lower i hs.le
    exact h.2 ((closed_lt_iff i).mp ht) ((closed_lt_iff i).mp hs)


theorem directImage_closed_apply (z : Z D) (x : D) :
    directImage i z (i x) = z x := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add _ _ ha hb => rw [map_add,Finsupp.add_apply,Finsupp.add_apply,ha,hb]
  | single a m =>
    classical
    rw [directImage_closed, Finsupp.single_apply, Finsupp.single_apply,
      i.isEmbedding.injective.eq_iff]

theorem directImage_closed_outside (z : Z D) {t : Y} (ht : t ∉ Set.range i) :
    directImage i z t = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add _ _ ha hb => rw [map_add,Finsupp.add_apply,ha,hb,zero_add]
  | single a m =>
    rw [directImage_closed, Finsupp.single_eq_of_ne (fun e => ht ⟨a, e.symm⟩)]

theorem closed_support {z : Z D} {x : D} (hz : ∀ y, z y ≠ 0 → y ⋖ x) :
    ∀ t, directImage i z t ≠ 0 → t ⋖ i x := by
  intro t ht
  obtain ⟨y,rfl⟩ : t ∈ Set.range i :=
    Classical.byContradiction fun h => ht (directImage_closed_outside i z h)
  rw [directImage_closed_apply] at ht
  exact (closed_covBy_iff i).mpr (hz y ht)


end H4.LM
end
end
/-! ## PrincipalNorm -/
section
/-!
# 有理関数のノルムと主因子

固有射で閉包の次元が保たれる場合は剰余体のノルムを使い、次元が下がる
場合は主因子の押し出しが零になるという標準公式に帰着する。
引き戻した関数のノルムは拡大次数を指数とする冪である。
-/
set_option maxHeartbeats 600000
noncomputable section
open CategoryTheory AlgebraicGeometry Topology H4.Generic.Cycles
namespace H4.LM
open LogModel
variable {T S : Scheme.{0}}

abbrev pullUnit (f : T ⟶ S) (x : T) :
    (LocalRing (f x))ˣ →* (LocalRing x)ˣ :=
  Units.map (f.stalkMap x).hom.toMonoidHom

namespace LogModel.DivOf
variable {x : T} {u v : (LocalRing x)ˣ} {z t : Z T}

theorem of_residue_eq (h : DivOf x u z) (hv : (T.residue x).hom u.val = (T.residue x).hom v.val) :
    DivOf x v z := by
  change IsLocalRing.residue (LocalRing x) u.val = IsLocalRing.residue (LocalRing x) v.val at hv
  refine ⟨h.1, ?_⟩
  intro y hy
  obtain ⟨a,b,m,n,ha,hb,hab,hm,hn,hr⟩ := h.2 y hy
  refine ⟨a,b,m,n,ha,hb,?_,hm,hn,hr⟩
  rw [residue_test, ← hv]
  exact (residue_test _ _ _ _).mp hab

theorem one (x : T) : DivOf x 1 0 := by
  refine ⟨fun y h => False.elim (h rfl), fun y h => ?_⟩
  have he := order_zero_of_unit h.1.le 1 isUnit_one
  rw [map_one] at he
  exact he

theorem mul (hz : DivOf x u z) (ht : DivOf x v t) : DivOf x (u * v) (z + t) := by
  constructor
  · intro y hy
    by_contra h
    exact hy (by rw [Finsupp.add_apply,not_ne_iff.mp (mt (hz.1 y) h),
      not_ne_iff.mp (mt (ht.1 y) h),zero_add])
  · intro y hy
    rw [Finsupp.add_apply,Units.val_mul]
    exact order_mul _ (hz.2 y hy) (ht.2 y hy)

theorem pow (h : DivOf x u z) (n : ℕ) : DivOf x (u ^ n) ((n : ℤ) • z) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_smul]
    exact one x
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    exact ih.mul h

theorem principal (h : DivOf x u z) : Principal z := ⟨x,u.val,u.isUnit,h.1,h.2⟩
end LogModel.DivOf

/-- 各点の剰余体の射で定めた体ノルムを、茎の単元の剰余類に適用する。
有限でない拡大では mathlib の規約で値は 1。 -/
def unitResidueNorm (f : T ⟶ S) (x : T) (u : (LocalRing x)ˣ) : S.residueField (f x) :=
  let _ := (f.residueFieldMap x).hom.toAlgebra
  Algebra.norm (S.residueField (f x)) ((T.residue x).hom u.val)

theorem unitResidueNorm_pull (f : T ⟶ S) (x : T) (u : (LocalRing (f x))ˣ) :
    unitResidueNorm f x (pullUnit f x u) = ((S.residue (f x)).hom u.val) ^ f.residueDegree x := by
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have e : (T.residue x).hom (pullUnit f x u).val =
      algebraMap (S.residueField (f x)) (T.residueField x) ((S.residue (f x)).hom u.val) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap f x).symm) u.val
  change Algebra.norm (S.residueField (f x)) ((T.residue x).hom (pullUnit f x u).val) = _
  rw [e,Algebra.norm_algebraMap]
  rfl

/-- 主因子の固有押し出しの公式。等次元の場合は Stacks Project 02RS、
次元低下の場合は像の各係数が零になるという主張。 -/
def PrincipalNorm (f : T ⟶ S) : Prop :=
  ∀ (x : T) (u : (LocalRing x)ˣ) (z : Z T), DivOf x u z →
    if Order.height x = Order.height (f x) then
      ∃ v : (LocalRing (f x))ˣ, (S.residue (f x)).hom v.val = unitResidueNorm f x u ∧
        DivOf (f x) v (directImage f z)
    else directImage f z = 0

namespace PrincipalNorm
variable {f : T ⟶ S}

theorem of_closed (f : T ⟶ S) [IsClosedImmersion f] : PrincipalNorm f := by
  intro x u z hz
  rw [if_pos (height_closed f x)]
  obtain ⟨a,ha⟩ := f.stalkMap_surjective x u.val
  change (f.stalkMap x).hom a = u.val at ha
  have hv := (isUnit_map_iff (f.stalkMap x).hom a).mp (ha.symm ▸ u.isUnit)
  have e : pullUnit f x hv.unit = u := Units.ext ha
  refine ⟨hv.unit, ?_, closed_support f hz.1, ?_⟩
  · rw [← e,unitResidueNorm_pull,residueDegree_closed,pow_one]
  · intro y hy
    obtain ⟨w,rfl⟩ := closed_lower f hy.1.le
    have hw := (closed_covBy_iff f).mp hy
    rw [directImage_closed_apply]
    apply (hasOrder_stalk_iff f hw.1.le hv.unit.val _).mpr
    rw [hv.unit_spec,ha]
    exact hz.2 w hw

end PrincipalNorm
end H4.LM
end
end

/-! ## ProjectiveNorm -/
section
/-!
# 射影空間からの射影の場合への帰着

閉埋め込みを前に合成するとノルムの相対的な体は同型となる。
これを用いて滑らかな生成元の射についての主因子の公式を
相対射影空間の第一射影の場合に帰着する。
-/
set_option maxHeartbeats 700000
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology H4.Generic.Cycles
namespace H4.LM
open LogModel
variable {D T S : Scheme.{0}}

theorem algebraNorm_equiv {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (e : L ≃ₐ[K] M) (x : L) :
    Algebra.norm K (e x) = Algebra.norm K x := by
  let j := e.toLinearEquiv
  have eq : Algebra.lmul K M (e x) =
      j.toLinearMap.comp ((Algebra.lmul K L x).comp j.symm.toLinearMap) := by
    apply LinearMap.ext
    intro y
    change e x * y = e (x * e.symm y)
    rw [map_mul,e.apply_symm_apply]
  rw [Algebra.norm_apply,Algebra.norm_apply,eq]
  exact LinearMap.det_conj _ _

theorem unitResidueNorm_precomp_closed (i : D ⟶ T) [IsClosedImmersion i] (f : T ⟶ S)
    (x : D) (v : (LocalRing (i x))ˣ) :
    unitResidueNorm (i ≫ f) x (pullUnit i x v) = unitResidueNorm f (i x) v := by
  let _ := (f.residueFieldMap (i x)).hom.toAlgebra
  letI : Algebra (S.residueField (f (i x))) (D.residueField x) :=
    ((i ≫ f).residueFieldMap x).hom.toAlgebra
  let a : T.residueField (i x) →ₐ[S.residueField (f (i x))] D.residueField x :=
    { (i.residueFieldMap x).hom with
      commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.residueFieldMap_comp i f x).symm) r }
  have bij : Function.Bijective a := by
    refine ⟨(i.residueFieldMap x).hom.injective, ?_⟩
    intro y
    obtain ⟨z,rfl⟩ := D.residue_surjective _ y
    obtain ⟨r,rfl⟩ := i.stalkMap_surjective _ z
    exact ⟨T.residue _ r, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.residue_residueFieldMap i x)) r⟩
  let e := AlgEquiv.ofBijective a bij
  have he : (D.residue x).hom (pullUnit i x v).val = e ((T.residue (i x)).hom v.val) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap i x).symm) v.val
  change Algebra.norm (S.residueField (f (i x))) ((D.residue x).hom (pullUnit i x v).val) = _
  rw [he,algebraNorm_equiv]
  rfl

theorem PrincipalNorm.precomp_closed {f : T ⟶ S} [IsProper f] (h : PrincipalNorm f)
    (i : D ⟶ T) [IsClosedImmersion i] : PrincipalNorm (i ≫ f) := by
  intro x u z hz
  have hi := PrincipalNorm.of_closed i x u z hz
  rw [if_pos (height_closed i x)] at hi
  obtain ⟨v,hv,hd⟩ := hi
  obtain ⟨a,ha⟩ := i.stalkMap_surjective x u.val
  change (i.stalkMap x).hom a = u.val at ha
  let ha' := (isUnit_map_iff (i.stalkMap x).hom a).mp (ha.symm ▸ u.isUnit)
  have he : pullUnit i x ha'.unit = u := Units.ext ha
  rw [← he,unitResidueNorm_pull,residueDegree_closed,pow_one] at hv
  have hz' := hd.of_residue_eq hv
  have g := h (i x) ha'.unit _ hz'
  rw [height_closed i x,← he,unitResidueNorm_precomp_closed,directImage_comp,AddMonoidHom.comp_apply]
  exact g

section Projective
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}

theorem projectiveMap_proper (k : Type) [Field k] (n : ℕ) :
    IsProper (projectiveMap k n) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n+1)) k
  have tower : IsScalarTower k ↥(A 0) (MvPolynomial (Fin (n+1)) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := ↥(A 0)) (A := MvPolynomial (Fin (n+1)) k) (fun x => rfl)
  have ft : Algebra.FiniteType ↥(A 0) (MvPolynomial (Fin (n+1)) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  let φ := CommRingCat.ofHom (algebraMap k ↥(A 0))
  have iso : IsIso φ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y h => (MvPolynomial.C_injective (Fin (n+1)) k) (congrArg Subtype.val h),?_⟩
    intro a
    have ha : a.val ∈ (1 : Submodule k (MvPolynomial (Fin (n+1)) k)) := by
      rw [← MvPolynomial.homogeneousSubmodule_zero]
      exact a.property
    obtain ⟨x,hx⟩ := Submodule.mem_one.mp ha
    exact ⟨x,Subtype.ext hx⟩
  change IsProper (Proj.toSpecZero A ≫ Spec.map φ)
  infer_instance

def ProjectionNorm (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ n : ℕ, PrincipalNorm (pullback.fst p (projectiveMap k n))

theorem ProjectionNorm.source (h : ProjectionNorm p) (W : Source p) : PrincipalNorm W.f := by
  obtain ⟨n,i,hi,he⟩ := W.projective
  haveI := projectiveMap_proper k n
  rw [← he]
  exact (h n).precomp_closed i

end Projective
end H4.LM
end
end

