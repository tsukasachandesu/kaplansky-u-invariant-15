import H4CorrectedSpread

/-!
# 補正 Chow 群の還元

既存のサイクル商 CH P 8 に値を取る定数項を用いる。
全射性は広中の解消から従う。核については、次数公式と主因子の消滅を
指定した次数だけで仮定する。補正した類どうしの積は使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Corrected
open Generic.Cycles Generic.Cycles.Product

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {A : Type*} [AddCommGroup A] [Module (ZMod 8) A]
  {C : Corrected p A}

/-- 補正順像の定数項は通常の基本サイクルの順像。 -/
structure Reduction (C : Corrected p A) where
  red : A →+ CH P 8
  on_gen : ∀ a, red (C.gen a) = a.degree • prime 8 a.image
  on_v : ∀ x, red (C.v x) = 0

variable [IsIntegral P]

def pointCodim (x : P) : ℤ :=
  ((Order.height (genericPoint P)).toNat : ℤ) - (Order.height x).toNat

/-- 次元差で次数を指定した、通常の Chow 群の部分群。 -/
def chow (P : Scheme.{0}) [IsIntegral P] (d : ℤ) : AddSubgroup (CH P 8) :=
  AddSubgroup.closure {y | ∃ x : P, pointCodim x = d ∧ y = prime 8 x}

theorem codim_model (r : Resolution p) (x : P) : codim (r.model x) = pointCodim x := by
  rw [codim, Source.dim, r.dim, r.image, pointCodim]

theorem pointCodim_image (a : Source p) (ha : a.degree ≠ 0) :
    pointCodim a.image = codim a := by
  have h : Order.height (genericPoint a.Y) = Order.height a.image :=
    Classical.byContradiction fun h => ha (a.degree_eq_zero h)
  rw [codim, Source.dim, h, pointCodim]

/-- vMᵈ⁺³ と同じ周囲の加法群の中で計算する。 -/
def multiples (C : Corrected p A) (d : ℤ) : AddSubgroup A :=
  ((C.M (d+3)).map C.v).toAddSubgroup

theorem multiples_le (C : Corrected p A) (d : ℤ) :
    C.multiples d ≤ (C.M d).toAddSubgroup := by
  rintro x ⟨y, hy, rfl⟩
  exact C.v_mem d hy

/-- 次数 d の通常の生成元と vMᵈ⁺³ 上での検査を全体へ延長する。 -/
theorem M_le (C : Corrected p A) (d : ℤ) (N : AddSubgroup A)
    (hgen : ∀ a : Source p, codim a = d → C.gen a ∈ N)
    (hv : C.multiples d ≤ N) : (C.M d).toAddSubgroup ≤ N := by
  intro x hx
  change x ∈ C.M d at hx
  unfold M at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,i,hi,ha,rfl⟩ := hx
    cases i with
    | zero => simpa using hgen a (by simpa using ha)
    | succ i =>
      apply hv
      exact ⟨(C.v ^ i) (C.gen a), Submodule.subset_span ⟨a,i,by omega,by omega,rfl⟩,
        by rw [pow_succ', Module.End.mul_apply]⟩
  | zero => exact N.zero_mem
  | add x y _ _ hx hy => exact N.add_mem hx hy
  | smul r x _ hx =>
    rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
    exact N.nsmul_mem hx _

namespace Reduction
variable (R : Reduction C) (r : Resolution p) (d : ℤ)

theorem red_mem {x : A} (hx : x ∈ C.M d) : R.red x ∈ chow P d := by
  refine C.M_le d ((chow P d).comap R.red) ?_ ?_ hx
  · intro a ha
    change R.red (C.gen a) ∈ chow P d
    rw [R.on_gen]
    by_cases hz : a.degree = 0
    · simp [hz]
    exact (chow P d).zsmul_mem
      (AddSubgroup.subset_closure ⟨a.image, (pointCodim_image a hz).trans ha, rfl⟩) _
  · rintro _ ⟨y,_,rfl⟩
    change R.red (C.v y) ∈ chow P d
    rw [R.on_v]; exact (chow P d).zero_mem

include r in
/-- 次数公式も主因子の消滅も、全射性には不要。 -/
theorem image : (C.M d).toAddSubgroup.map R.red = chow P d := by
  refine le_antisymm (AddSubgroup.map_le_iff_le_comap.mpr (fun _ h => R.red_mem d h))
    ((AddSubgroup.closure_le _).mpr ?_)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨C.gen (r.model x), ?_, ?_⟩
  · change C.gen (r.model x) ∈ C.M d
    exact Submodule.subset_span ⟨r.model x,0,by decide,by simp [codim_model, hx],by simp⟩
  · rw [R.on_gen, (r.model x).degree_eq_of_birational (r.dim x) (r.birational x),
      one_smul, r.image]

include r in
theorem surjective (y : chow P d) : ∃ x : C.M d, R.red x = y := by
  have h := (R.image r d).ge y.property
  obtain ⟨x,hx,e⟩ := h
  exact ⟨⟨x,hx⟩,e⟩

end Reduction

variable (C) (r : Resolution p) (d : ℤ)

/-- 持ち上げは余次元 d の成分にだけ適用する。 -/
def liftCycle : Generic.Cycles.Cycle P →+ A :=
  Finsupp.liftAddHom fun x => (smulAddHom ℤ A).flip
    (if pointCodim x = d then C.gen (r.model x) else 0)

theorem liftCycle_prime (x : P) (hx : pointCodim x = d) :
    C.liftCycle r d (Finsupp.single x 1) = C.gen (r.model x) := by
  rw [liftCycle,Finsupp.liftAddHom_apply_single, if_pos hx]
  exact one_smul ℤ _

/-- (K) に用いる幾何学的な等式。主因子の消滅は次数 d の成分のみでよい。 -/
structure Formula : Prop where
  principal : ∀ z : Generic.Cycles.Cycle P, Principal z → C.liftCycle r d z ∈ C.multiples d
  degree : ∀ a : Source p, codim a = d →
    C.gen a - a.degree • C.gen (r.model a.image) ∈ C.multiples d

namespace Formula
variable {C r d} (h : C.Formula r d)

/-- 関係式を消してサイクルの持ち上げを商へ降ろす。 -/
def descend : CH P 8 →+ A ⧸ C.multiples d :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' (C.multiples d)).comp (C.liftCycle r d)) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change QuotientAddGroup.mk (C.liftCycle r d z) = (0 : A ⧸ C.multiples d)
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    rcases hz with hp | ⟨w, rfl⟩
    · exact h.principal z hp
    · rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod 8),
        show ((8 : ℤ) : ZMod 8) = 0 by decide, zero_smul]
      exact (C.multiples d).zero_mem)

variable (R : Reduction C)

theorem on_gen (a : Source p) (ha : codim a = d) :
    h.descend (R.red (C.gen a)) = QuotientAddGroup.mk (C.gen a) := by
  rw [R.on_gen,map_zsmul]
  have he := (QuotientAddGroup.eq_zero_iff (N := C.multiples d) _).mpr (h.degree a ha)
  rw [QuotientAddGroup.mk_sub, sub_eq_zero, QuotientAddGroup.mk_zsmul] at he
  rw [he]
  by_cases hz : a.degree = 0
  · simp [hz]
  change a.degree • QuotientAddGroup.mk (C.liftCycle r d (Finsupp.single a.image 1)) = _
  rw [liftCycle_prime C r d _ ((pointCodim_image a hz).trans ha)]

theorem factor {x : A} (hx : x ∈ C.M d) :
    h.descend (R.red x) = QuotientAddGroup.mk x := by
  let f := h.descend.comp R.red - QuotientAddGroup.mk' (C.multiples d)
  have hle : (C.M d).toAddSubgroup ≤ f.ker := by
    refine C.M_le d _ (fun a ha => sub_eq_zero.mpr (h.on_gen R a ha)) ?_
    rintro _ ⟨y,hy,rfl⟩
    change h.descend (R.red (C.v y)) - QuotientAddGroup.mk (C.v y) = 0
    rw [R.on_v,map_zero,sub_eq_zero]
    exact ((QuotientAddGroup.eq_zero_iff (N := C.multiples d) (C.v y)).mpr ⟨y,hy,rfl⟩).symm
  exact sub_eq_zero.mp (hle hx)

include h in
/-- ker(red | Mᵈ) = v Mᵈ⁺³。 -/
theorem kernel : (C.M d).toAddSubgroup ⊓ R.red.ker = C.multiples d := by
  apply le_antisymm
  · intro x hx
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [← h.factor R hx.1, show R.red x = 0 from hx.2, map_zero]
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨C.v_mem d hy, R.on_v y⟩

include h in
theorem difference {x y : A} (hx : x ∈ C.M d) (hy : y ∈ C.M d) (e : R.red x = R.red y) :
    ∃ γ : C.M (d+3), x = y + C.v γ := by
  have hm : x - y ∈ C.multiples d := by
    rw [← h.kernel R]
    exact ⟨(C.M d).sub_mem hx hy, show R.red (x-y) = 0 by rw [map_sub,e,sub_self]⟩
  obtain ⟨z,hz,hv⟩ := hm
  exact ⟨⟨z,hz⟩, by change x = y + C.v z; rw [hv,add_sub_cancel]⟩

end Formula

/-- vMᵈ⁺³ を Mᵈ の中で取った部分群。 -/
def vPart : AddSubgroup (C.M d) :=
  (C.multiples d).comap (C.M d).subtype.toAddMonoidHom

namespace Reduction
variable {C r d} (R : Reduction C)

def graded (d : ℤ) : C.M d →+ chow P d where
  toFun x := ⟨R.red x, R.red_mem d x.property⟩
  map_zero' := Subtype.ext (map_zero R.red)
  map_add' x y := Subtype.ext (map_add R.red x.val y.val)

def comparison (h : C.Formula r d) : (C.M d ⧸ C.vPart d) ≃+ chow P d := by
  have he : C.vPart d = (R.graded d).ker := by
    ext x
    change x.val ∈ C.multiples d ↔ R.graded d x = 0
    rw [← h.kernel R]
    exact ⟨fun hx => Subtype.ext hx.2,
      fun hx => ⟨x.property, congrArg Subtype.val hx⟩⟩
  refine (QuotientAddGroup.quotientAddEquivOfEq he).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (R.graded d) ?_)
  intro y
  obtain ⟨x,hx⟩ := R.surjective r d y
  exact ⟨x,Subtype.ext hx⟩

theorem comparison_mk (h : C.Formula r d) (x : C.M d) :
    R.comparison h (QuotientAddGroup.mk x) = R.graded d x := rfl

end Reduction

/-- 余次元 d の通常の Chow 群を生成する類の持ち上げ。
    各生成元で調べる加法写像は次数ごとに変更できる。 -/
structure Generators {C : Corrected p A} (R : Reduction C) (d : ℤ) (w : A →+ ZMod 8) where
  classes : Set A
  mem : ∀ a ∈ classes, a ∈ C.M d
  span : chow P d ≤ (AddSubgroup.closure classes).map R.red
  vanish : ∀ a ∈ classes, w a = 0

namespace Generators
variable {C r d} {R : Reduction C} {w : A →+ ZMod 8}

theorem split (g : Generators R d w) (h : C.Formula r d) (x : C.M d) :
    ∃ y : C.M (d+3), w x = w (C.v y) := by
  obtain ⟨a,ha,he⟩ := g.span (R.red_mem d x.property)
  have hm : AddSubgroup.closure g.classes ≤ (C.M d).toAddSubgroup :=
    (AddSubgroup.closure_le _).mpr (fun x hx => g.mem x hx)
  have hz : AddSubgroup.closure g.classes ≤ w.ker :=
    (AddSubgroup.closure_le _).mpr (fun x hx => g.vanish x hx)
  obtain ⟨y,hy⟩ := h.difference R x.property (hm ha) he.symm
  exact ⟨y, by rw [hy,map_add, show w a = 0 from hz ha, zero_add]⟩

/-- (K) と初期生成を 2、5、8 次でそれぞれ一度使う。 -/
theorem initial_weight
    (h₂ : C.Formula r 2) (h₅ : C.Formula r 5) (h₈ : C.Formula r 8)
    (g₂ : Generators R 2 w)
    (g₅ : Generators R 5 (w.comp C.v.toAddMonoidHom))
    (g₈ : Generators R 8 ((w.comp C.v.toAddMonoidHom).comp C.v.toAddMonoidHom))
    (x : C.M 2) : w x = 0 := by
  obtain ⟨y,hy⟩ := g₂.split h₂ x
  obtain ⟨z,hz⟩ := g₅.split h₅ y
  obtain ⟨t,ht⟩ := g₈.split h₈ z
  have e : C.v (C.v (C.v t)) = 0 := by
    change (C.v ^ 3) t = 0
    rw [C.cube]; rfl
  exact hy.trans (hz.trans (ht.trans (by
    change w (C.v (C.v (C.v t))) = 0
    rw [e, map_zero])))

end Generators

#print axioms Generators.initial_weight
#print axioms Formula.kernel

#print axioms Reduction.image
#print axioms Reduction.comparison
end H4.LM.Corrected
end
