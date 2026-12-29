import H4SeedIncidence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # 直交六枠を結ぶ曲線
グラフ座標での直交条件を保ったまま二点を同時に持ち上げる。
係数環は 0 と 1 の両方で正則な有理関数の環。 -/
noncomputable section
namespace H4.Generic.IncidenceChart.Gr.Curve
set_option maxHeartbeats 700000

variable {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]
def dot (a x y : W → R) : R := ∑ j, a j * x j * y j
def FrameEq (a : W → R) (d : U → R) (X : U → W → R) : Prop :=
  ∀ i j, dot a (X i) (X j) = if i = j then d i else 0

theorem dot_map (f : R →+* S) (a x y : W → R) :
    dot (f ∘ a) (f ∘ x) (f ∘ y) = f (dot a x y) := by
  simp [dot,map_sum]

theorem frame_map (f : R →+* S) {a : W → R} {d : U → R} {X : U → W → R}
    (h : FrameEq a d X) : FrameEq (f ∘ a) (f ∘ d) (fun i => f ∘ X i) := by
  intro i j
  rw [dot_map,h]
  split <;> simp_all only [Function.comp_apply, map_zero]

variable (a x y z : W → R) (s : R)
theorem symm : dot a x y = dot a y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intros
  ring
theorem sub : dot a (x-y) z = dot a x z - dot a y z := by
  simp [dot,mul_sub,sub_mul,Finset.sum_sub_distrib]
theorem add : dot a (x+y) z = dot a x z + dot a y z := by
  simp [dot,mul_add,add_mul,Finset.sum_add_distrib]
theorem smul : dot a (s • x) y = s * dot a x y := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

def reflVec (a v : W → R) (u : R) (x : W → R) : W → R :=
  x - (2 * dot a v x * u) • v

theorem reflected (v : W → R) (u : R) (hu : u * dot a v v = 1) :
    dot a (reflVec a v u x) (reflVec a v u y) = dot a x y := by
  unfold reflVec
  rw [sub,smul,symm a x,sub,smul,symm a v (y-_),sub,smul,symm a x y,symm a y v]
  linear_combination 4 * dot a v x * dot a v y * u * hu

theorem stays {v : W → R} (u : R) (h : dot a v x = 0) :
    reflVec a v u x = x := by simp [reflVec,h]

theorem mapped (f : R →+* S) (v : W → R) (u : R) :
    f ∘ reflVec a v u x = reflVec (f ∘ a) (f ∘ v) (f u) (f ∘ x) := by
  ext j
  simp [reflVec,dot,map_sum,map_ofNat]

theorem dot_sum (a y : W → R) (X : U → W → R) :
    dot a (∑ i, X i) y = ∑ i, dot a (X i) y := by
  simp only [dot, Finset.sum_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

/-- 射影の跡が 9-6 なので、直交補に非等方ベクトルが存在する。 -/
theorem spare [CharZero K] {a : W → K} {d : U → K} {X : U → W → K}
    (ha : ∀ j, a j ≠ 0) (hd : ∀ i, d i ≠ 0) (h : FrameEq a d X) :
    ∃ w, dot a w w ≠ 0 ∧ ∀ i, dot a w (X i) = 0 := by
  unfold FrameEq at h
  let e (j : W) : W → K := fun k => if j = k then 1 else 0
  have ev (j) (v : W → K) : dot a (e j) v = a j * v j := by
    simp [dot,e,ite_mul]
  let c (j : W) (i : U) := a j * X i j / d i
  let p (j) := ∑ i, c j i • X i
  let w (j) := e j - p j
  have hw (j i) : dot a (w j) (X i) = 0 := by
    unfold w p
    rw [sub,ev,dot_sum]
    simp only [smul,h,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp [c,hd i]
  by_contra hn
  have hz (j) : dot a (w j) (w j) = 0 := by
    by_contra hne
    exact hn ⟨w j,hne,hw j⟩
  have atj (j : W) : ∑ i, c j i * X i j = 1 := by
    have z := hz j
    have h2 : dot a (p j) (w j) = 0 := by
      unfold p
      rw [dot_sum]
      simp only [smul,fun i => symm a (X i) (w j),hw,mul_zero,Finset.sum_const_zero]
    conv_lhs at z => arg 2; unfold w
    rw [sub,ev,h2,sub_zero] at z
    have z' := (mul_eq_zero.mp z).resolve_left (ha j)
    simp [w,p,e,Finset.sum_apply] at z'
    exact (sub_eq_zero.mp z').symm
  have ati (i : U) : ∑ j, c j i * X i j = 1 := by
    have t := h i i
    rw [if_pos rfl,dot] at t
    simp only [c,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← Finset.sum_mul,t,mul_inv_cancel₀ (hd i)]
  have r : ∑ j, ∑ i, c j i * X i j = ∑ i, ∑ j, c j i * X i j := Finset.sum_comm
  simp only [atj,ati,Finset.sum_const,Finset.card_univ, W, U,Fintype.card_fin,nsmul_eq_mul,mul_one] at r
  norm_num at r

open Polynomial
def den (K : Type) [Field K] : Submonoid (Polynomial K) where
  carrier := {p | eval 0 p ≠ 0 ∧ eval 1 p ≠ 0}
  one_mem' := by simp
  mul_mem' := by
    rintro p q ⟨p0,p1⟩ ⟨q0,q1⟩
    simp [eval_mul,p0,p1,q0,q1]

abbrev PathRing (K : Type) [Field K] := Localization (den K)
instance path_domain : IsDomain (PathRing K) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := den K) (PathRing K) (by
    intro p hp
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro e
    exact hp.1 (by rw [e,eval_zero]))

def atZero : PathRing K →+* K :=
  IsLocalization.lift (M := den K) (g := evalRingHom 0) (fun p => isUnit_iff_ne_zero.mpr p.property.1)
def atOne : PathRing K →+* K :=
  IsLocalization.lift (M := den K) (g := evalRingHom 1) (fun p => isUnit_iff_ne_zero.mpr p.property.2)
abbrev send : Polynomial K →+* PathRing K := algebraMap _ _
abbrev const : K →+* PathRing K := send.comp C
@[simp] theorem ev0 (p : Polynomial K) : atZero (send p) = eval 0 p :=
  IsLocalization.lift_eq _ _
@[simp] theorem ev1 (p : Polynomial K) : atOne (send p) = eval 1 p :=
  IsLocalization.lift_eq _ _
@[simp] theorem at_const0 (x : K) : atZero (const x) = x := by simp [const]
@[simp] theorem at_const1 (x : K) : atOne (const x) = x := by simp [const]
variable {a : W → K} {d : U → K} {X Y : U → W → K}
/-- 一致した列を全て固定しながら、始点を保ち終点だけを反射する。 -/
def Joins (a : W → K) (d : U → K) (X Y : U → W → K) : Prop :=
  ∃ Z : U → W → PathRing K, FrameEq (const ∘ a) (const ∘ d) Z ∧
    (∀ i, atZero ∘ Z i = X i) ∧ (∀ i, atOne ∘ Z i = Y i)

theorem keep {w : W → K} (hw : dot a w w ≠ 0) (hx : ∀ i, dot a w (X i) = 0)
    (h : Joins a d X Y) (v : W → K) (hv : dot a v v ≠ 0) :
    Joins a d X (fun i => reflVec a v (dot a v v)⁻¹ (Y i)) := by
  obtain ⟨Z,hZ,h0,h1⟩ := h
  let p : W → Polynomial K := fun j => C (w j) + Polynomial.X * C (v j - w j)
  have p0 : evalRingHom 0 ∘ p = w := by ext j; simp [p]
  have p1 : evalRingHom 1 ∘ p = v := by ext j; simp [p]
  let V := send ∘ p
  have v0 : atZero ∘ V = w := by ext j; simp [V,p]
  have v1 : atOne ∘ V = v := by ext j; simp [V,p]
  have c0 : atZero ∘ (const ∘ a) = a := by ext j; simp
  have c1 : atOne ∘ (const ∘ a) = a := by ext j; simp
  have unit : IsUnit (dot (const ∘ a) V V) := by
    change IsUnit (dot (send ∘ (C ∘ a)) (send ∘ p) (send ∘ p))
    rw [dot_map]
    refine IsLocalization.map_units (M := den K) (PathRing K) ⟨dot (C ∘ a) p p,?_⟩
    change evalRingHom 0 (dot (C ∘ a) p p) ≠ 0 ∧ evalRingHom 1 (dot (C ∘ a) p p) ≠ 0
    rw [← dot_map,← dot_map,p0,p1,
        show evalRingHom 0 ∘ (C ∘ a) = a by ext; simp,
        show evalRingHom 1 ∘ (C ∘ a) = a by ext; simp]
    exact ⟨hw,hv⟩
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp unit
  have e : atOne u = (dot a v v)⁻¹ := by
    have t := congrArg atOne hu
    rw [map_mul,map_one,← dot_map,v1,c1] at t
    exact eq_inv_of_mul_eq_one_left t
  refine ⟨fun i => reflVec (const ∘ a) V u (Z i),fun i j => ?_,fun i => ?_,fun i => ?_⟩
  · rw [reflected _ _ _ _ _ hu,hZ]
  · rw [mapped,v0,c0,h0,stays _ _ _ (hx i)]
  · rw [mapped,v1,c1,h1,e]

theorem minus_step {a x y : W → K} (h : dot a x x = dot a y y)
    (hd : dot a (x-y) (x-y) ≠ 0) :
    reflVec a (x-y) (dot a (x-y) (x-y))⁻¹ x = y := by
  have e : 2 * dot a (x-y) x = dot a (x-y) (x-y) := by
    rw [sub,sub,symm a x (x-y),symm a y (x-y),sub,sub,symm a y x,h]
    ring
  rw [reflVec,e,mul_inv_cancel₀ hd,one_smul,sub_sub_cancel]

theorem join [CharZero K] (ha : ∀ j, a j ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hx : FrameEq a d X) (hy : FrameEq a d Y) : Joins a d X Y := by
  obtain ⟨w,hw,hfix⟩ := spare ha hd hx
  unfold FrameEq at hy
  have matchSet (s : Finset U) : ∃ Z, Joins a d X Z ∧ FrameEq a d Z ∧
      ∀ i ∈ s, Z i = Y i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨X,⟨_,frame_map const hx,?_,?_⟩,hx,by simp⟩ <;> intro i <;> ext j <;> simp
    | @insert i s hi ih =>
      obtain ⟨Z,path,hz,eq⟩ := ih
      unfold FrameEq at hz
      have selfZ : dot a (Z i) (Z i) = d i := by rw [hz,if_pos rfl]
      have selfY : dot a (Y i) (Y i) = d i := by rw [hy,if_pos rfl]
      have ort (j) (hj : j ∈ s) : dot a (Z i) (Z j) = 0 ∧ dot a (Y i) (Z j) = 0 := by
        have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
        rw [hz,eq j hj,hy,if_neg ne]; exact ⟨rfl,rfl⟩
      by_cases dn : dot a (Z i - Y i) (Z i - Y i) ≠ 0
      · refine ⟨_,keep hw hfix path _ dn,fun l j => ?_,?_⟩
        · rw [reflected _ _ _ _ _ (inv_mul_cancel₀ dn),hz]
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | mem
        · exact minus_step (selfZ.trans selfY.symm) dn
        rw [stays _ _ _ (by rw [sub,(ort j mem).1,(ort j mem).2,sub_zero]),eq j mem]
      · have dz := not_not.mp dn
        have ne : dot a (Z i - -Y i) (Z i - -Y i) ≠ 0 := by
          have t : dot a (Z i - -Y i) (Z i - -Y i) = 4 * d i := by
            rw [sub_neg_eq_add,add,symm a (Z i) (_+_),symm a (Y i) (_+_),add,add,selfZ,selfY]
            rw [sub,symm a (Z i) (_-_),symm a (Y i) (_-_),sub,sub,selfZ,selfY] at dz
            linear_combination -dz
          rw [t]; exact mul_ne_zero (by norm_num) (hd i)
        have yy : dot a (Y i) (Y i) ≠ 0 := selfY.symm ▸ hd i
        refine ⟨_,keep hw hfix (keep hw hfix path _ ne) _ yy,fun l j => ?_,?_⟩
        · rw [reflected _ _ _ _ _ (inv_mul_cancel₀ yy),
            reflected _ _ _ _ _ (inv_mul_cancel₀ ne),hz]
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | mem
        · subst j
          have neg : dot a (-Y i) (-Y i) = dot a (Y i) (Y i) := by simp [dot]
          rw [minus_step (selfZ.trans (neg.trans selfY).symm) ne]
          have t : dot a (Y i) (-Y i) = -dot a (Y i) (Y i) := by simp [dot,Finset.sum_neg_distrib]
          rw [reflVec,t,mul_neg,neg_mul,mul_assoc,mul_inv_cancel₀ yy,mul_one,neg_smul,
            sub_neg_eq_add,two_smul,← add_assoc,neg_add_cancel,zero_add]
        rw [stays a (Z j) (v:=Z i - -Y i) _ (by rw [sub_neg_eq_add,add,(ort j mem).1,(ort j mem).2,add_zero]),
          stays _ _ _ (ort j mem).2,eq j mem]
  obtain ⟨Z,path,_,eq⟩ := matchSet Finset.univ
  rwa [← show Z = Y from funext (fun i => eq i (Finset.mem_univ i))]
#print axioms join

end H4.Generic.IncidenceChart.Gr.Curve
end
