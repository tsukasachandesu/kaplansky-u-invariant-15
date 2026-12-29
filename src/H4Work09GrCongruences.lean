import H4Work09GrNumbers
import H4CommonComponents

/-!
# 初期値を三つの合同式で判定する

塔の座標自体は変えない。初期値の比較だけを seedGroup を核とする写像に通す。
余次元 2 は同時に選んだ三成分、余次元 5 は一次補正の一成分を使う。
余次元 8 は通常の Gr からの全射性だけで処理する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15 Kap15.LowFlag
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.IAS H4.LM.Corrected H4.LM.Truncated H4.Work.T10
open H4.Work.T09.Seed
namespace H4.Work.T09.GrNumbers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def obstruction : Triple →+ Triple where
  toFun x := (4*x.1, 2*(x.1 + x.2.1), x.1 + x.2.1 + x.2.2)
  map_zero' := by simp
  map_add' := by
    intros
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩

theorem obstruction_row (A D B Z : Z8) :
    obstruction (row A D B Z) = (4*A, 2*(B-A), Z+4*D) := by
  change (4*A,2*(A+(B-2*A)),A+(B-2*A)+(Z+4*D+A-B)) = _
  simp only [Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring⟩

theorem mem_seed_iff (x : Triple) : x ∈ seedGroup ↔ obstruction x = 0 := by
  constructor
  · rintro ⟨m,n,rfl⟩
    change obstruction (encode (generated m n)) = ((0,0,0) : Triple)
    simp only [obstruction,AddMonoidHom.coe_mk,ZeroHom.coe_mk,encode,generated,
      Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_ofNat,Prod.mk.injEq]
    have h : (8 : Z8) = 0 := by decide
    refine ⟨?_,?_,?_⟩
    · rw [← mul_assoc,show (4 : Z8)*2 = 0 by decide,zero_mul]
    · linear_combination -(n : Z8) * h
    · ring
  · rcases x with ⟨a,b,c⟩
    change (4*a,2*(a+b),a+b+c) = ((0,0,0) : Triple) → _
    simp only [Prod.mk.injEq]
    rintro ⟨ha,hb,hc⟩
    obtain ⟨m,hm⟩ := (show ∀ a : Z8, 4*a = 0 → ∃ m : Z8, a = 2*m by decide) a ha
    obtain ⟨n,hn⟩ := (show ∀ c : Z8, 2*c = 0 → ∃ n : Z8, c = 4*n by decide) c
      (by linear_combination 2*hc - hb)
    refine ⟨m.val,n.val,?_⟩
    simp only [encode,generated,Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_ofNat,
      Int.cast_natCast,ZMod.natCast_zmod_val,Prod.mk.injEq]
    exact ⟨hm,by linear_combination hc - hm - hn,hn⟩

def sum5 (y : Fin 7 → ℤ) : ℤ := y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6

/-- Z の係数を 2 で割って奇数となる 5 項。 -/
def odd8 (z : Fin 14 → ℤ) : ℤ := z 0 + z 2 + z 4 + z 5 + z 8

theorem obstruction_degrees (m : Tests) (x y z : G) :
    obstruction (degrees m x y z) =
      (0, 4*((m.p11 x + sum5 (fun i => m.p5 i y) : ℤ) : Z8),
        ↑(Z (fun i => m.p8 i z) + 4*(m.p11 x - m.p2 x))) := by
  rw [degrees,obstruction_row]
  simp only [B,sum5,Prod.mk.injEq,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  have h : (8 : Z8) = 0 := by decide
  constructor
  · linear_combination (2*(m.p2 x : Z8) - (m.p11 x : Z8)) * h
  constructor
  · linear_combination ((m.p5 1 y : Z8) + (m.p5 4 y : Z8) + (m.p5 5 y : Z8) -
      (m.p2 x : Z8)) * h
  · trivial

variable (m : Tests) (read : Carrier Gr.fiber →+ Triple)

/-- E1 で照合するのは余次元ごとの三つの合同式だけ。 -/
def TableMod : Prop :=
  ∀ x ∈ degree Gr.scheme 0 2, ∀ y ∈ degree Gr.scheme 0 5, ∀ z ∈ degree Gr.scheme 0 8,
    obstruction (read (toFiber x, toFiber y, toFiber z)) =
      obstruction (degrees m x y z)

open H4.Work.T10.Family
local notation "ι₀" => RingHom.id K₀
variable {t : Terms (proj ι₀)}

def TwoTests (t : Terms (proj ι₀)) : Prop :=
  ∀ w : Source (proj ι₀), codim w = 2 →
    ∃ x ∈ degree Gr.scheme 0 2, ∃ y ∈ degree Gr.scheme 0 5, ∃ z ∈ degree Gr.scheme 0 8,
      restrictAll (Initial.h 8) ((corrected t).gen w) = (toFiber x, toFiber y, toFiber z) ∧
      2 ∣ m.p11 x + sum5 (fun i => m.p5 i y) ∧
      8 ∣ Z (fun i => m.p8 i z) + 4*(m.p11 x - m.p2 x)

def FiveTest (t : Terms (proj ι₀)) : Prop :=
  ∀ w : Source (proj ι₀), codim w = 5 →
    ∃ z ∈ degree Gr.scheme 0 8, Initial.h 8 (t w).1 = toFiber z ∧ 2 ∣ odd8 (fun i => m.p8 i z)

attribute [local instance] noethStage
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth (genericMap Gr.π)

/-- 初期の実際の射で余次元を保つ。補正群への所属は使わない。 -/
theorem h_chow (d : ℕ) {a : CH (model ι₀) 8} (ha : a ∈ chow (model ι₀) d) :
    Initial.h 8 a ∈ chow Gr.fiber d := by
  obtain ⟨z,hz,rfl⟩ := (Low.chow_eq (proj ι₀) d).le ha
  change Initial.h 8 (cl 8 z) ∈ chow Gr.fiber d
  rw [Initial.h_cl,Low.chow_eq (genericMap Gr.π)]
  let p := Initial.diagonal.hom ≫ modelMap ι₀ Diagonal.Symmetric.embed rfl
  have : Flat p := MorphismProperty.of_isPullback Initial.h_pullback.flip
    (Gr.fpqc_field Diagonal.Symmetric.embed).1.2
  refine ⟨_,?_,rfl⟩
  intro y hy
  change H4.LM.BaseChange.pullCycle p z y ≠ 0 at hy
  rw [pull_value p] at hy
  split at hy
  · rename_i hg
    exact (H4.CommonField.coheight_generic p y hg).trans (hz _ hy)
  · exact (hy rfl).elim

private theorem lift_leading (t : Terms (proj ι₀))
    (w : Source (proj ι₀)) (d : ℕ) (hd : codim w = d) :
    ∃ y ∈ degree Gr.scheme 0 d, Initial.h 8 (w.degree • prime 8 w.image) = toFiber y := by
  have hw : (corrected t).gen w ∈ (corrected t).M d :=
    Submodule.subset_span ⟨w,0,by decide,by simp [hd],by simp⟩
  obtain ⟨y,hy,e⟩ := Gr.chow_onto d (h_chow d ((reduction t).red_mem d hw))
  exact ⟨y,hy,e.symm⟩

private theorem scaled_zero (r a : ℤ) (h : 8 ∣ r*a) : (r : Z8) * (a : Z8) = 0 := by
  rw [← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

variable (table : TableMod m read) (two : TwoTests m t) (five : FiveTest m t)
include table

private theorem tail (w : Source (proj ι₀)) (hw : codim w = 5)
    (test : ∃ z ∈ degree Gr.scheme 0 8, Initial.h 8 (t w).1 = toFiber z ∧ 2 ∣ odd8 (fun i => m.p8 i z)) :
    read (timesV Gr.fiber (restrictAll (Initial.h 8) ((corrected t).gen w))) ∈ seedGroup := by
  obtain ⟨y,hy,ey⟩ := lift_leading t w 5 hw
  obtain ⟨z,hz,ez,he⟩ := test
  have eq : timesV Gr.fiber (restrictAll (Initial.h 8) ((corrected t).gen w)) =
      (-2 : ℤ) • (toFiber 0, toFiber y, toFiber z) := by
    change (0,(-2 : ℤ) • Initial.h 8 (w.degree • prime 8 w.image),
      (-2 : ℤ) • Initial.h 8 (t w).1) = _
    rw [ey,ez]
    simp [toFiber]
  have h : 8 ∣ (-2 : ℤ) * Z (fun i => m.p8 i z) := by
    unfold odd8 at he
    unfold Z
    omega
  rw [mem_seed_iff,eq,map_zsmul,map_zsmul,table 0 (AddSubgroup.zero_mem _) y hy z hz,
    obstruction_degrees]
  simp only [map_zero,zero_add,sub_zero,mul_zero,add_zero,Prod.smul_mk,smul_zero,zsmul_eq_mul]
  exact Prod.ext rfl (Prod.ext
    (by rw [← mul_assoc, show ((-2 : ℤ) : Z8) * 4 = 0 by decide,zero_mul]; rfl)
    (scaled_zero _ _ h))

/-- v² 消去には補正項も、特性数の整除性も使わない。 -/
theorem square_source (t : Terms (proj ι₀))
    (w : Source (proj ι₀)) (hw : codim w = 8) :
    read (timesV Gr.fiber (timesV Gr.fiber
      (restrictAll (Initial.h 8) ((corrected t).gen w)))) ∈ seedGroup := by
  obtain ⟨z,hz,ez⟩ := lift_leading t w 8 hw
  have eq : timesV Gr.fiber (timesV Gr.fiber
      (restrictAll (Initial.h 8) ((corrected t).gen w))) =
      (4 : ℤ) • (toFiber 0, toFiber 0, toFiber z) := by
    rw [Truncated.square]
    change (0,0,(4 : ℤ) • Initial.h 8 (w.degree • prime 8 w.image)) = _
    rw [ez]
    simp [toFiber]
  have h : 8 ∣ (4 : ℤ) * Z (fun i => m.p8 i z) := by unfold Z; omega
  rw [mem_seed_iff,eq,map_zsmul,map_zsmul,table 0 (AddSubgroup.zero_mem _)
    0 (AddSubgroup.zero_mem _) z hz,obstruction_degrees]
  simp only [sum5,map_zero,sub_zero,mul_zero,add_zero,Int.cast_zero,
    Prod.smul_mk,smul_zero,zsmul_eq_mul]
  exact Prod.ext rfl (Prod.ext rfl (scaled_zero _ _ h))

include two five in
theorem on_initial (x : (corrected t).M 2) :
    read (restrictAll (Initial.h 8) x.val) ∈ seedGroup := by
  have all : (corrected t).M 2 ≤ (AddMonoidHom.toZModLinearMap 8
      ((obstruction.comp read).comp (restrictAll (Initial.h 8)).toAddMonoidHom)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,i,hi,hw,rfl⟩
    change obstruction (read (restrictAll (Initial.h 8)
      ((timesV (model ι₀) ^ i) ((corrected t).gen w)))) = 0
    interval_cases i
    · obtain ⟨a,ha,b,hb,c,hc,e,h,k⟩ := two w (by omega)
      rw [pow_zero,Module.End.one_apply,e,table a ha b hb c hc,obstruction_degrees]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · exact scaled_zero 4 _ (by omega)
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr k
    · rw [pow_one,restrict_v]
      exact (mem_seed_iff _).mp (tail m read table w (by omega) (five w (by omega)))
    · rw [pow_two,Module.End.mul_apply,restrict_v,restrict_v]
      exact (mem_seed_iff _).mp (square_source m read table t w (by omega))
  exact (mem_seed_iff _).mpr (all x.property)

/-- D2 の制限を固定。初期比較は M₂ の像で obstruction が一致すればよい。 -/
theorem initial_mod
    (terms : ∀ {L : Type} [Field L] (f : K₀ →+* L), Terms (proj f))
    (twoBase : TwoTests m (terms ι₀)) (fiveBase : FiveTest m (terms ι₀))
    (base : Carrier (model ι₀) →+ Triple)
    (compare : ∀ x : Family.M₂ @terms ι₀,
      obstruction (base x.val) = obstruction (read (restrictAll (Initial.h 8) x.val)))
    (x : Family.M₂ @terms ι₀) :
    Valid (base x.val) ∧ ∃ r s, same (decode (base x.val)) (generated r s) := by
  apply seed_valid
  rw [mem_seed_iff,compare]
  exact (mem_seed_iff _).mp
    (on_initial m read table twoBase fiveBase (identify (terms ι₀) x))

/-- 保存・終端では各体の元の読み取りを使う。 -/
def inputs_mod
    (terms : ∀ {L : Type} [Field L] (f : K₀ →+* L), Terms (proj f))
    (twoBase : TwoTests m (terms ι₀)) (fiveBase : FiveTest m (terms ι₀))
    (base : ∀ {L : Type} [Field L] (f : K₀ →+* L), Carrier (model f) →+ Triple)
    (compare : ∀ x : Family.M₂ @terms ι₀,
      obstruction (base ι₀ x.val) = obstruction (read (restrictAll (Initial.h 8) x.val)))
    (ext : ExtensionLaw (fun {_} [_] f => Family.M₂ @terms f)
      (fun {_} [_] f x => decode (base f x.val))) : AnisoInputs where
  M₂ := fun {_} [_] f => Family.M₂ @terms f
  coord := fun {_} [_] f x => decode (base f x.val)
  seed x := (initial_mod m read table @terms twoBase fiveBase (base ι₀) compare x).2
  extend := ext

#print axioms mem_seed_iff
#print axioms h_chow
#print axioms obstruction_degrees
#print axioms square_source
#print axioms initial_mod
#print axioms inputs_mod
end H4.Work.T09.GrNumbers
end
