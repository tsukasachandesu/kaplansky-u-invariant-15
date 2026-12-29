import H4TowerNine

/-! # 同じ五重交点次数を 256、128、64 で測る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}

variable (f)
local notation "nineTerms" => D5.terms @D5.allModels f

/-- 補正群全体の判定を、余次元 2、5 の源と通常の整数 Chow 群に分ける。 -/
theorem tests (k : ZMod 8) :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) f, k * ninth f x.val.2.2 = 0) ↔
    (∀ a : Source (proj f), codim a = 2 → k * ninth f (nineTerms a).2 = 0) ∧
    (∀ a : Source (proj f), codim a = 5 → (2*k) * ninth f (nineTerms a).1 = 0) ∧
    (∀ x : CH (model f) 0, (4*k) * ninth f (reduce 8 x) = 0) := by
  let C := corrected nineTerms
  let l : Carrier (model f) →+ ZMod 8 :=
    AddMonoidHom.mk' (fun y => k * ninth f y.2.2) (by intros; simp [mul_add])
  have mem (a : Source (proj f)) {d : ℤ} (ha : codim a = d) : C.gen a ∈ C.M d :=
    Submodule.subset_span ⟨a,0,by decide,by simpa using ha,by simp⟩
  have first (a : Source (proj f)) :
      l (C.v (C.gen a)) = -((2*k) * ninth f (nineTerms a).1) := by
    change k * ninth f ((-2:ℤ) • (nineTerms a).1) = _
    rw [map_zsmul,zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat]
    ring
  have last (y : Carrier (model f)) : l (C.v (C.v y)) = (4*k) * ninth f y.1 := by
    change l (timesV _ (timesV _ y)) = _
    rw [Truncated.square]
    change k * ninth f ((4:ℤ) • y.1) = _
    rw [map_zsmul,zsmul_eq_mul,Int.cast_ofNat]
    ring
  constructor
  · intro all
    have zero (y : Carrier (model f)) (hy : y ∈ C.M 2) : l y = 0 :=
      all ((identify nineTerms).symm ⟨y,hy⟩)
    refine ⟨fun a ha => zero _ (mem a ha),fun a ha =>
      neg_eq_zero.mp ((first a).symm.trans (zero _ (C.v_mem 2 (mem a ha)))),?_⟩
    intro x
    let b := TopNumbers.select f 8 x
    have hb : b ∈ degree (model f) 0 8 := projectCH_mem _ _ _ _
    have eq : ninth f (reduce 8 b) = ninth f (reduce 8 x) := by
      rw [ninth_reduce,ninth_reduce]
      have e := slice_measure f b
      rw [slice_fix f hb] at e
      have z : fiveDegree f b = 32 * measure f 9 x := slice_measure f x
      exact congrArg (fun n : ℤ => (n : ZMod 8)) (show measure f 9 b = measure f 9 x by omega)
    have hm : reduce 8 b ∈ Corrected.chow (model f) 8 := by
      apply (Low.chow_eq (proj f) 8).ge
      obtain ⟨z,hz,h⟩ := hb
      exact ⟨z,hz,by rw [← h]; rfl⟩
    obtain ⟨u,hu⟩ := (reduction nineTerms).surjective (resolve f) 8 ⟨_,hm⟩
    change u.val.1 = reduce 8 b at hu
    rw [← eq,← hu,← last]
    exact zero _ (C.v_mem 2 (C.v_mem 5 u.property))
  rintro ⟨two,five,eight⟩ x
  suffices sub : (C.M 2).toAddSubgroup ≤ l.ker from sub (identify nineTerms x).property
  refine C.M_le 2 _ (fun y hy => two y hy) ?_
  rintro _ ⟨w,hw,rfl⟩
  suffices sub : (C.M 5).toAddSubgroup ≤ (l.comp C.v.toAddMonoidHom).ker from sub hw
  refine C.M_le 5 _ (fun y hy => ?_) ?_
  · exact (first y).trans (by rw [five y hy,neg_zero])
  rintro _ ⟨y,_,rfl⟩
  change l (C.v (C.v y)) = 0
  obtain ⟨a,ha⟩ := reduce_surjective 8 y.1
  rw [last,← ha,eight]

/-- 一つの整数次数で測る。代表は任意に選べる。 -/
def Divides (d : ℤ) (x : CH (model f) 8) : Prop :=
  ∀ z, reduce 8 z = x → d ∣ Rational.slice f z

private theorem read_iff {d : ℤ} {k : ZMod 8}
    (e : ∀ z, k * ninth f (reduce 8 z) = 0 ↔ d ∣ Rational.slice f z)
    (x : CH (model f) 8) : k * ninth f x = 0 ↔ Divides f d x := by
  constructor
  · rintro h z rfl
    exact (e z).mp h
  · obtain ⟨z,rfl⟩ := reduce_surjective 8 x
    exact fun h => (e z).mpr (h z rfl)

theorem full_iff :
    Good f ↔
    (∀ a : Source (proj f), codim a = 2 → Divides f 256 (nineTerms a).2) ∧
    (∀ a : Source (proj f), codim a = 5 → Divides f 128 (nineTerms a).1) ∧
    (∀ x : CH (model f) 0, (64:ℤ) ∣ Rational.slice f x) := by
  have e (x : CH (model f) 8) : ninth f x = 0 ↔ Divides f 256 x := by
    simpa only [one_mul] using read_iff f (k:=1) (d:=256) (by simpa using ninth_zero f) x
  simpa only [Good,one_mul,mul_one,e,read_iff f (twice_ninth f),four_ninth] using tests f 1

theorem flag_iff :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) f, 2 * ninth f x.val.2.2 = 0) ↔
    (∀ a : Source (proj f), codim a = 2 → Divides f 128 (nineTerms a).2) ∧
    (∀ a : Source (proj f), codim a = 5 → Divides f 64 (nineTerms a).1) := by
  simpa only [show (2:ZMod 8)*2 = 4 by decide,show (4:ZMod 8)*2 = 0 by decide,
    zero_mul,forall_const,and_true,read_iff f (twice_ninth f),read_iff f (four_ninth f)]
    using tests f 2

#check full_iff
#check flag_iff
#print axioms full_iff
#print axioms flag_iff
end H4.Stacks433.TowerNine
end
