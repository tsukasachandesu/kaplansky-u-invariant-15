import H4EulerFactor
import H4ToddCoefficients

/-!
# B6　射影束と底からの直線束列の消去

局所的に超平面束付き射影空間となる源に対して、
変形列の例外成分に必要な v 倍性と二係数の持ち上げを証明する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory.Limits Topology
open CategoryTheory hiding Projective
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 660000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [CompactSpace P]

omit [QuasiCompact p] [CompactSpace P] in
/-- 標的の準コンパクト性を仮定せず、挿入のある射影束の補正順像を消去する。 -/
theorem projective_raw (W : Source p) (V : Source (W.f ≫ₘ p))
    (l : Line V.Y) {r : ℕ} (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) (hr : 0 < r)
    (ls : List (Line W.Y)) (d : ℤ) :
    (raw (EulerGeometry.data p) (composite W V)).act d (ls.map (Line.pull V.f)) ∈
      (corrected (canonical p)).multiples d := by
  let D := EulerGeometry.data p
  change (raw D (composite W V)).act d (ls.map (Line.pull V.f)) ∈ _
  rw [act_eq,List.length_map,EulerGeometry.codim_comp]
  split
  · rename_i hd
    rw [send_pulled_lines (W:=W) (Y:=composite W V) V.f rfl D (Work.T03.descend _ V)]
    change Work.T06.send D W (Work.T06.act W ls (EulerGeometry.pushed W V)) ∈ _
    obtain ⟨z,hz,e⟩ := EulerGeometry.factor W V l c hr
    rw [e,← hd]
    exact EulerGeometry.local_multiple W hz ls
  · exact AddSubgroup.zero_mem _

/-- A6 の補正交叉に対する射影束の消去。 -/
theorem projective_multiples (W : Source p) (V : Source (W.f ≫ₘ p))
    (l : Line V.Y) {r : ℕ} (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) (hr : 0 < r)
    (ls : List (Line W.Y)) (d : ℤ) :
    integral (A6.charts (p:=p)) d ⟨composite W V,ls.map (Line.pull V.f)⟩ ∈
      (corrected (canonical p)).multiples d :=
  projective_raw W V l c hr ls d

namespace ParityPencil.Projective

variable {w : Decorated p}

omit [QuasiCompact p] [CompactSpace P] in
theorem raw_multiples (hw : Projective w) (d : ℤ) :
    Raw.eval (raw (EulerGeometry.data p)) d w ∈ (corrected (canonical p)).multiples d := by
  cases hw with
  | bundle W V l c hr ls => exact projective_raw W V l c hr ls d

theorem multiples (hw : Projective w) (d : ℤ) :
    integral (A6.charts (p:=p)) d w ∈ (corrected (canonical p)).multiples d :=
  hw.raw_multiples d

omit [QuasiCompact p] [CompactSpace P] in
/-- 原稿の係数条件に、同じ持ち上げを二つの係数で用いる。 -/
theorem raw_coefficients (hw : Projective w) (d : ℤ) :
    let z := Raw.eval (raw (EulerGeometry.data p)) d w
    z.1 = 0 ∧ CoefficientLift (canonical p) d z := by
  obtain ⟨y,hy,e⟩ := hw.raw_multiples d
  dsimp only
  rw [← e]
  refine ⟨rfl,⟨y,hy⟩,0,rfl,?_⟩
  change (-2 : ℤ) • y.2.1 = (-2 : ℤ) • y.2.1 + (4 : ℤ) • (0 : CH P 8)
  rw [smul_zero,add_zero]

theorem coefficients (hw : Projective w) (d : ℤ) :
    let z := integral (A6.charts (p:=p)) d w
    z.1 = 0 ∧ CoefficientLift (canonical p) d z :=
  hw.raw_coefficients d

omit [IsIntegral P] [CharZero k] [QuasiCompact p] [CompactSpace P] in
theorem degree (hw : Projective w) : w.1.degree = 0 := by
  cases hw with
  | bundle W V l c hr ls => exact projective_degree W V l c hr

omit [QuasiCompact p] [CompactSpace P] in
theorem generator {Z : Source p} (hZ : Projective ⟨Z,[]⟩) {d : ℤ}
    (hd : Corrected.codim Z = d) :
    (corrected (canonical p)).gen Z ∈ (corrected (canonical p)).multiples d := by
  have h := hZ.raw_multiples d
  let D := EulerGeometry.data p
  change (raw D Z).act d [] ∈ _ at h
  rw [act_eq,if_pos (by simpa using hd)] at h
  change Work.T06.send D Z (fundamental D Z) ∈ _ at h
  rw [basic] at h
  exact h

omit [QuasiCompact p] [CompactSpace P] in
/-- v 倍の二係数を法 4 の判定に送る向きでは、解消を選ぶ必要がない。 -/
theorem short_of_multiple (M : Models p) {z : Carrier P} {d : ℤ}
    (hz : z ∈ (corrected (chernData M).terms).multiples d) :
    modFour z.2 ∈ shortPairs (chernData M).terms d := by
  let u := (chernData M).terms
  let C := corrected u
  let S := shortPairs u d
  let F : Carrier P →+ CH P 8 × CH P 4 :=
    modFour.comp ((AddMonoidHom.snd _ _).comp C.v.toAddMonoidHom)
  obtain ⟨x,hx,rfl⟩ := hz
  suffices (C.M (d+3)).toAddSubgroup ≤ S.comap F from this hx
  apply C.M_le
  · intro W hw
    change modFour ((-2 : ℤ) • (W.degree • prime 8 W.image),(-2 : ℤ) • ((chernData M).terms W).1) ∈ S
    rw [modFour_apply,map_zsmul]
    by_cases low : gap W ≤ 3
    · exact AddSubgroup.subset_closure ⟨W,hw,low,rfl⟩
    rw [degree_zero W (by omega),zero_zsmul,first_zero M W (by omega),map_zero]
    exact S.zsmul_mem S.zero_mem (-2 : ℤ)
  rintro _ ⟨y,_,rfl⟩
  change modFour (timesV P (timesV P y)).2 ∈ S
  rw [Truncated.square,modFour_apply,residue_zero]
  exact S.zero_mem

omit [QuasiCompact p] [CompactSpace P] in
theorem short {Z : Source p} (hZ : Projective ⟨Z,[]⟩) (s : Resolution p) {d : ℤ}
    (hd : Corrected.codim Z = d) :
    let u := canonical p
    modFour (u Z - Z.degree • u (s.model Z.image)) ∈ shortPairs u d := by
  dsimp only
  rw [show Z.degree = 0 from hZ.degree,zero_zsmul,sub_zero]
  exact short_of_multiple (Cotangent.models p) (hZ.generator hd)

end ParityPencil.Projective

open ParityPencil

/-- H4 の核問題で残るのは、射影束以外のうち次数差と点の判定を通る源。 -/
theorem kernel_iff_nonprojective (s : Resolution p) (d : ℤ) :
    let u := canonical p
    let C := corrected u
    (C.M d).toAddSubgroup ⊓ (reduction u).red.ker = C.multiples d ↔
      ∀ Z : Source p, Corrected.codim Z = d → gap Z ≤ 6 →
        (gap Z ≤ 3 ∨ Contributes Z 6 4) → ¬ Projective ⟨Z,[]⟩ →
        modFour (u Z - Z.degree • u (s.model Z.image)) ∈ shortPairs u d := by
  refine (kernel_iff_short s d).trans ?_
  refine (shortTest_iff_points (Cotangent.models p) s d).trans ⟨fun h Z hd hg hp _ => h Z hd hg hp,?_⟩
  intro h Z hd hg hp
  by_cases hz : Projective ⟨Z,[]⟩
  · exact hz.short s hd
  exact h Z hd hg hp hz

/-- 変形表示から次数公式への接続。例外射影束の係数条件は上で証明した。 -/
theorem formula_of_projective_pencil (s : Resolution p) (d : ℤ)
    (h : Pencil.Models {w | Projective w} s d) : (corrected (canonical p)).Formula s d :=
  A6.of_pencil s d (fun _ hw => Projective.multiples hw d) h

#print axioms projective_raw
#print axioms projective_multiples
#print axioms Projective.coefficients
#print axioms Projective.generator
#print axioms Projective.short_of_multiple
#print axioms Projective.short
#print axioms kernel_iff_nonprojective
#print axioms formula_of_projective_pencil
end H4.Stacks433.B

namespace H4.Stacks433.EulerGeometry
open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]

/-- 任意の模型での v 倍性。標的に準コンパクト性を課さない。 -/
theorem model_multiples (M : Models p) {w : Decorated p} (hw : B.ParityPencil.Projective w)
    (d : ℤ) :
    Raw.eval (raw (chernData M)) d w ∈ (corrected (chernData M).terms).multiples d := by
  rw [model_data M (models p)]
  exact hw.raw_multiples d

theorem model_coefficients (M : Models p) {w : Decorated p} (hw : B.ParityPencil.Projective w)
    (d : ℤ) :
    let z := Raw.eval (raw (chernData M)) d w
    z.1 = 0 ∧ CoefficientLift (chernData M).terms d z := by
  rw [model_data M (models p)]
  exact hw.raw_coefficients d

/-- 装飾付きの源そのものの二係数に対する短い判定。解消を使わない。 -/
theorem model_short (M : Models p) {w : Decorated p} (hw : B.ParityPencil.Projective w)
    (d : ℤ) :
    B.modFour (Raw.eval (raw (chernData M)) d w).2 ∈ B.shortPairs (chernData M).terms d :=
  B.ParityPencil.Projective.short_of_multiple M (model_multiples M hw d)

#check model_multiples
#print axioms model_multiples
#check model_coefficients
#print axioms model_coefficients
#check model_short
#print axioms model_short

end H4.Stacks433.EulerGeometry
