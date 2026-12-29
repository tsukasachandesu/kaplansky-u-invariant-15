import H4BOperation
import H4BBoundedPencil

/-! # B2・B3　一次項には変形列の重複度を偶奇だけで指定できる -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)}

namespace ParityPencil

variable {S : Set (Decorated p)} (F : (system p).Plus →+ CH P 2)

def value (w : Decorated p) := F ((system p).gen w)

private theorem section_eq {W : Source p} {a : Line W.Y} {ds : Pieces p W}
    (ls : List (Line W.Y)) (h : Cut p W a ds) :
    value F ⟨W,a :: ls⟩ = (ds.map fun b => value F ⟨b.1,ls.map b.2⟩).sum := by
  have e := congrArg F ((system p).gen_additive.sect (Y := W) (l := a) (ds := ds) ls h)
  erw [AddMonoidHom.map_list_sum,List.map_map] at e
  exact e

private theorem add_eq {W : Source p} (a b : Line W.Y) (ls : List (Line W.Y)) :
    value F ⟨W,Line.tensor a b :: ls⟩ = value F ⟨W,a :: ls⟩ + value F ⟨W,b :: ls⟩ :=
  (congrArg F ((system p).gen_additive.law (Y := W) a b ls)).trans (map_add _ _ _)

variable (kill : ∀ w ∈ S, value F w = 0)
include kill in
theorem invariant {x y : Decorated p} (e : Pencil.Chain S x y) : value F x = value F y := by
  induction e with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij
  | rel x y m =>
    cases m with
    | iso h => exact congrArg F ((system p).gen_additive.iso (w := x) (w' := y) h)
    | sectionCut t h => rw [section_eq F t h]; simp
    | exceptional a t h hb =>
      rw [add_eq,section_eq F t h,add_eq_left]
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hz
      exact kill _ (hb b hm)

include kill in
theorem finite {W Z : Source p} {n : ℕ} (e : Pencil.Presentation S W Z n) :
    value F ⟨W,[]⟩ = (n : ℤ) • value F ⟨Z,[]⟩ := by
  obtain ⟨V,a,b,ha,k,g⟩ := e
  rw [invariant F kill k,← invariant F kill g,natCast_zsmul]
  clear k
  induction n with
  | zero => rw [zero_nsmul]; exact kill _ ha
  | succ n ih => rw [Pencil.twist,add_eq,ih,succ_nsmul]

/-- 偶数次数のときは偶数枚の表示なら中間の行き先は任意。 -/
def Presented (r : Resolution p) (S : Set (Decorated p)) (W : Source p) : Prop :=
  ∃ Z n, Pencil.Presentation S W Z n ∧
    ((Z = r.model W.image ∧ (2 : ℤ) ∣ (n : ℤ) - W.degree) ∨
      ((2 : ℤ) ∣ W.degree ∧ ((2 : ℤ) ∣ (n : ℤ) ∨ (⟨Z,[]⟩ : Decorated p) ∈ S)))

theorem even_zero {m : ℤ} (h : 2 ∣ m) (x : CH P 2) : m • x = 0 := by
  obtain ⟨a,rfl⟩ := h
  rw [mul_smul,multiple_zero]

include kill in
theorem compare {r : Resolution p} {W : Source p} (h : Presented r S W) :
    value F ⟨W,[]⟩ = W.degree • value F ⟨r.model W.image,[]⟩ := by
  obtain ⟨Z,n,hp,h⟩ := h
  rw [finite F kill hp]
  rcases h with ⟨rfl',he⟩ | ⟨hw,hn⟩
  · rw [rfl',← sub_eq_zero,← sub_smul]
    exact even_zero he _
  · rw [even_zero hw]
    rcases hn with hn | hz
    · exact even_zero hn _
    · rw [kill _ hz,smul_zero]

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P] (d : ℤ)

def read : (system p).Plus →+ CH P 2 :=
  (firstRead (canonical p) d).comp (A6.intersection d).specialization.apply

theorem read_word (w : Decorated p) : value (read (p:=p) d) w =
    residue 2 (by decide) (integral (A6.charts (p:=p)) d w).2.1 := by
  let H := A6.intersection (p:=p) d
  change firstRead (canonical p) d
    ((system p).lift (Intersection.value (A6.charts (p:=p)) d) H.additive ((system p).gen w)) = _
  rw [System.lift_gen]
  exact firstRead_mk _ _ _

theorem read_bare (W : Source p) (hw : codim W = d) :
    value (read (p:=p) d) ⟨W,[]⟩ = residue 2 (by decide) (canonical p W).1 := by
  let H := A6.intersection (p:=p) d
  change firstRead (canonical p) d (H.specialization.apply ((system p).gen ((system p).bare W))) = _
  rw [H.specialization.bare,if_pos hw,firstRead_gen]

/-- 射影束に課す条件も、一次成分だけの法 2 の消滅に限る。 -/
theorem mod_two (r : Resolution p)
    (bundle : ∀ w ∈ S, residue 2 (by decide) (integral (A6.charts (p:=p)) d w).2.1 = 0)
    (small : ∀ W : Source p, codim W = d → gap W ≤ 3 → Presented r S W) :
    ModTwo (canonical p) r d := by
  intro W hw hg
  have proj : ∀ w ∈ S, value (read (p:=p) d) w = 0 :=
    fun w h => (read_word d w).trans (bundle w h)
  have e := compare _ proj (small W hw hg)
  rw [read_bare d W hw] at e
  by_cases hz : W.degree = 0
  · rw [hz,zero_zsmul] at e ⊢
    exact e
  rw [read_bare d _ ((codim_model r W.image).trans ((pointCodim_image W hz).trans hw))] at e
  exact e

#print axioms mod_two
end ParityPencil
end H4.Stacks433.B
end
