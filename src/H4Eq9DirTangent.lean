import H4Eq9DirFrame
import H4Eq9DirMatrix
import H4TowerPlaneSpeed

/-! # 式 (9)　接方向から作る 34 本の切断

担当：Claude（`H4Eq9Split.md`）。監査書 §3。

`S` は補助塔の底、`r : S ⟶ V` はそこからの射。`T` は接方向の射影束を引き戻したもので
`g : T ⟶ S`、`u : T ⟶ P(O ⊕ T_V)`。微分するのは `V` 上の標準枠だけで、
`S` 上にしかない双対系は微分しない。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.Cycles H4.Generic.IncidenceChart H4.LM H4.LM.Bertini H4.Work.T17 H4.Work.T06
open H4.Work.T10.Family H4.Work.T05.Plucker Kap15
open H4.Stacks433.EulerGeometry H4.Stacks433.Plane
open Hironaka
namespace H4.Stacks433.Eq9Dir
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-! ## 一般の補題 -/

section Germ
variable {Y : Scheme.{0}} {x : Y}

theorem germAt_zero : GermAt x (fun _ => 0) :=
  ⟨⊤, trivial, 0, fun z h => map_zero (Y.presheaf.germ ⊤ z h).hom⟩

theorem germAt_add {a b : Values Y} (ha : GermAt x a) (hb : GermAt x b) :
    GermAt x (fun z => a z + b z) := by
  obtain ⟨U, hU, s, hs⟩ := ha
  obtain ⟨W, hW, t, ht⟩ := hb
  let i : U ⊓ W ⟶ U := homOfLE inf_le_left
  let j : U ⊓ W ⟶ W := homOfLE inf_le_right
  refine ⟨U ⊓ W, ⟨hU, hW⟩, Y.presheaf.map i.op s + Y.presheaf.map j.op t, fun z hz => ?_⟩
  rw [map_add, Y.presheaf.germ_res_apply i z hz s, Y.presheaf.germ_res_apply j z hz t,
    hs z _, ht z _]

theorem germAt_sum {ι : Type} (s : Finset ι) (a : ι → Values Y) (h : ∀ i ∈ s, GermAt x (a i)) :
    GermAt x (fun z => ∑ i ∈ s, a i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using germAt_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact germAt_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem germAt_congr (W : Y.Opens) (hx : x ∈ W) {a b : Values Y} (h : GermAt x a)
    (eq : ∀ z ∈ W, a z = b z) : GermAt x b := by
  obtain ⟨U, hU, s, hs⟩ := h
  let i : U ⊓ W ⟶ U := homOfLE inf_le_left
  refine ⟨U ⊓ W, ⟨hU, hx⟩, Y.presheaf.map i.op s, fun z hz => ?_⟩
  rw [Y.presheaf.germ_res_apply i z hz s, hs z _, eq z hz.2]

end Germ

/-- 自明な直線束。定数の切断が入る。 -/
def unitLine (Y : Scheme.{0}) : Line Y where
  chart _ := ⊤
  mem _ := trivial
  frame _ := fun _ => 1
  regular x y z _ _ := by
    change RegularUnit z ((fun _ => 1) / (fun _ => 1))
    rw [div_self']
    exact RegularUnit.one z

theorem germ_pull_eq {Z X : Scheme.{0}} {m m' : Z ⟶ X} (e : m = m') (z : Z) (U : X.Opens)
    (h : m z ∈ U) (h' : m' z ∈ U) (s : Γ(X, U)) :
    (m.stalkMap z).hom (X.presheaf.germ U (m z) h s) =
      (m'.stalkMap z).hom (X.presheaf.germ U (m' z) h' s) := by
  subst e; rfl

theorem const_pull {F : Type} [Field F] {X Y : Scheme.{0}} (m : X ⟶ Y) (p : Y ⟶ Spec (.of F))
    (x : X) (c : F) : (m.stalkMap x).hom (stalkAlgebraMap F p (m x) c) =
      stalkAlgebraMap F (CategoryStruct.comp m p) x c := by
  change (m.stalkMap x).hom (Y.presheaf.germ ⊤ (m x) trivial (sectionsAlgebraMap F p ⊤ c)) =
    X.presheaf.germ ⊤ x trivial (sectionsAlgebraMap F (CategoryStruct.comp m p) ⊤ c)
  rw [Scheme.Hom.germ_stalkMap_apply]
  have e : m.app ⊤ (sectionsAlgebraMap F p ⊤ c) =
      sectionsAlgebraMap F (CategoryStruct.comp m p) ⊤ c := by
    simp [sectionsAlgebraMap, Scheme.Hom.appLE]
  rw [e]
  rfl

section Rule
variable {R S : Type} [CommRing R] [CommRing S] {α : R →+* S} {δ : R → S}
    (rule : Spread.Rule α δ) {m n o : Type} [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq m] [DecidableEq n]

include rule in
theorem rule_zero : δ 0 = 0 := by simpa using rule.mul 0 0

include rule in
theorem rule_one : δ 1 = 0 := by
  have h := rule.mul 1 1
  simp only [one_mul, map_one] at h
  exact add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 by rw [add_zero]; exact h.symm)

include rule in
theorem rule_sum {ι : Type} (s : Finset ι) (a : ι → R) : δ (∑ i ∈ s, a i) = ∑ i ∈ s, δ (a i) := by
  let h : R →+ S := AddMonoidHom.mk' δ rule.add
  exact map_sum h a s

include rule in
theorem rule_mul (M : Matrix m n R) (N : Matrix n o R) :
    (M * N).map δ = M.map δ * N.map α + M.map α * N.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [rule_sum rule, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rule.mul]
  ring

include rule in
/-- 直交式を微分する。`D` の成分は定数。 -/
theorem rule_iso (E : Matrix m n R) (D : m → R) (con : ∀ v, δ (D v) = 0)
    (iso : Eᵀ * diagonal D * E = 0) :
    (E.map δ)ᵀ * diagonal (fun v => α (D v)) * E.map α +
      (E.map α)ᵀ * diagonal (fun v => α (D v)) * E.map δ = 0 := by
  ext i j
  have h := congrArg δ (congrFun (congrFun iso i) j)
  rw [Matrix.zero_apply, rule_zero rule, Matrix.mul_apply] at h
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at h
  rw [rule_sum rule] at h
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
    Matrix.zero_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
  rw [rule.mul, rule.mul, con, map_mul]
  ring
end Rule

variable {F : Type} [Field F] [CharZero F] (f : K₀ →+* F)

/-- 接方向の射影束の上で、基礎体の定数の微分は零。 -/
theorem slope_const (A : Projectivization (proj f) (proj f) (𝟙 (model f)))
    {Z : Scheme.{0}} (u : Z ⟶ A.space.Y) (t : Z) (c : F) :
    slope A u t (stalkAlgebraMap F (proj f) ((CategoryStruct.comp u A.space.f) t) c) = 0 := by
  let y := (CategoryStruct.comp A.space.f (𝟙 (model f))) (u t)
  let _ := stalkAlgebra F (proj f) y
  let _ := ((CategoryStruct.comp A.space.f (𝟙 (model f))).stalkMap (u t)).hom.toAlgebra
  change (u.stalkMap t).hom (Spread.read F (A.quotient.d (u t)) (algebraMap F (LocalRing y) c)) = 0
  rw [Spread.read_const, map_zero]

/-- 補助塔の底が持つ双対系。`a` は `V` の普遍 6 平面の基底、`c` は残り 3 本の行。
直交性と標準枠への所属、完全性の恒等式だけを点ごとに要求する。 -/
structure Frames {S : Scheme.{0}} (r : S ⟶ model f) where
  X : Generic.IncidenceChart.U → Line S
  Y : Fin 3 → Line S
  a : V → Generic.IncidenceChart.U → Values S
  c : Fin 3 → V → Values S
  a_section : ∀ v i, (X i).IsSection (a v i)
  c_section : ∀ s v, (Y s).IsSection (c s v)
  plane : ∀ (z : S) (ch : GrChart f) (h : r z ∈ ch.dom),
    Matrix.of (fun v i => a v i z) =
      (ch.frame (r z) h).map (r.stalkMap z).hom * Gr.rows ch.e (Matrix.of fun v i => a v i z)
  split : ∀ z : S, ∃ (B : Matrix Generic.IncidenceChart.U V (LocalRing z))
    (W : Matrix V Generic.IncidenceChart.U (LocalRing z)) (Z : Matrix V (Fin 3) (LocalRing z)),
    (Matrix.of fun v i => a v i z) * B +
      W * ((Matrix.of fun v i => a v i z)ᵀ * diagonal fun v =>
        stalkAlgebraMap F (CategoryStruct.comp r (proj f)) z (coeff f v)) +
      Z * (Matrix.of fun s v => c s v z) = 1 ∧
    B * (Matrix.of fun v i => a v i z) = 1 ∧
    (Matrix.of fun s v => c s v z) * (Matrix.of fun v i => a v i z) = 0

/-- 34 本の添字：スカラー 1、`(dJ)_{ji}` が 15、`(cJ)_{si}` が 18。 -/
abbrev Index := Unit ⊕ {p : Generic.IncidenceChart.U × Generic.IncidenceChart.U // p.1 < p.2} ⊕
  (Fin 3 × Generic.IncidenceChart.U)

theorem index_card : Fintype.card Index = 34 := by decide

variable {f}
variable {S T : Scheme.{0}} {r : S ⟶ model f} (D : Frames f r)
    (A : Projectivization (proj f) (proj f) (𝟙 (model f))) (u : T ⟶ A.space.Y) (g : T ⟶ S)
    (comm : CategoryStruct.comp u A.space.f = CategoryStruct.comp g r)

/-- 各切断の重みの直線束。 -/
def lines : Index → Line S
  | .inl _ => unitLine S
  | .inr (.inl p) => (D.X p.val.1).tensor (D.X p.val.2)
  | .inr (.inr q) => (D.Y q.1).tensor (D.X q.2)

local notation "ρ" => CategoryStruct.comp u A.space.f

/-- `S` の列を `T` に引き戻す。 -/
def cols (t : T) : Matrix V Generic.IncidenceChart.U (LocalRing t) :=
  (Matrix.of fun v i => D.a v i (g t)).map (g.stalkMap t).hom

def rowsc (t : T) : Matrix (Fin 3) V (LocalRing t) :=
  (Matrix.of fun s v => D.c s v (g t)).map (g.stalkMap t).hom

def diag (t : T) : Matrix V V (LocalRing t) :=
  diagonal fun v => stalkAlgebraMap F (CategoryStruct.comp ρ (proj f)) t (coeff f v)

def pairing (t : T) := (cols D g t)ᵀ * diag A u t

/-- 標準枠を `T` の茎で読んだもの。 -/
def lifted (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    Matrix V Generic.IncidenceChart.U (LocalRing t) :=
  (ch.frame (ρ t) h).map ((ρ).stalkMap t).hom

/-- 標準枠の微分。 -/
def moved (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    Matrix V Generic.IncidenceChart.U (LocalRing t) :=
  (ch.frame (ρ t) h).map (slope A u t)

def coefficient (ch : GrChart f) (t : T) :
    Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U (LocalRing t) :=
  Gr.rows ch.e (cols D g t)

/-- `J = δ(E) C`。 -/
def jet (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    Matrix V Generic.IncidenceChart.U (LocalRing t) :=
  moved A u ch t h * coefficient D g ch t

theorem diag_lift (t : T) : (form f (ρ t)).map ((ρ).stalkMap t).hom = diag A u t := by
  ext v w
  by_cases e : v = w
  · subst e
    simp only [Matrix.map_apply, form, diag, diagonal_apply_eq]
    exact const_pull _ _ _ _
  · simp [form, diag, e]

include comm in
theorem cols_eq (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    cols D g t = lifted A u ch t h * coefficient D g ch t := by
  have hr : r (g t) ∈ ch.dom := by
    rw [← Scheme.Hom.comp_apply, ← comm]; exact h
  have p := congrArg (fun M : Matrix V Generic.IncidenceChart.U (LocalRing (g t)) =>
    M.map (g.stalkMap t).hom) (D.plane (g t) ch hr)
  rw [Matrix.map_mul] at p
  have l : ((ch.frame (r (g t)) hr).map (r.stalkMap (g t)).hom).map (g.stalkMap t).hom =
      lifted A u ch t h := by
    ext v i
    simp only [Matrix.map_apply, lifted, GrChart.frame, GrChart.germ, RingHom.coe_comp,
      Function.comp_apply]
    have c : (g.stalkMap t).hom ((r.stalkMap (g t)).hom ((model f).presheaf.germ ch.dom
        (r (g t)) hr (ch.dom.topIso.hom (Gr.frame ch.e ch.y v i)))) =
        ((CategoryStruct.comp g r).stalkMap t).hom ((model f).presheaf.germ ch.dom
          ((CategoryStruct.comp g r) t) hr (ch.dom.topIso.hom (Gr.frame ch.e ch.y v i))) := by
      rw [Scheme.Hom.stalkMap_comp]
      rfl
    exact c.trans (germ_pull_eq comm.symm t _ _ h _)
  rw [l] at p
  exact p

include comm in
theorem split_pull (t : T) : ∃ (B : Matrix Generic.IncidenceChart.U V (LocalRing t))
    (W : Matrix V Generic.IncidenceChart.U (LocalRing t)) (Z : Matrix V (Fin 3) (LocalRing t)),
    cols D g t * B + W * pairing D A u g t + Z * rowsc D g t = 1 ∧ B * cols D g t = 1 ∧
      rowsc D g t * cols D g t = 0 := by
  obtain ⟨B, W, Z, one, left, zero⟩ := D.split (g t)
  refine ⟨B.map (g.stalkMap t).hom, W.map (g.stalkMap t).hom, Z.map (g.stalkMap t).hom,
    ?_, ?_, ?_⟩
  · have h := congrArg (fun M : Matrix V V (LocalRing (g t)) => M.map (g.stalkMap t).hom) one
    have d : (diagonal fun v => stalkAlgebraMap F (CategoryStruct.comp r (proj f)) (g t)
        (coeff f v)).map (g.stalkMap t).hom = diag A u t := by
      ext v w
      by_cases e : v = w
      · subst e
        simp only [Matrix.map_apply, diag, diagonal_apply_eq]
        rw [const_pull, ← Category.assoc, ← comm]
      · simp [diag, e]
    simp only [Matrix.map_add _ (map_add _), Matrix.map_mul, transpose_map, d,
      Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  · have h := congrArg (fun M : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U
      (LocalRing (g t)) => M.map (g.stalkMap t).hom) left
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  · have h := congrArg (fun M : Matrix (Fin 3) Generic.IncidenceChart.U (LocalRing (g t)) =>
      M.map (g.stalkMap t).hom) zero
    simp only [Matrix.map_mul, Matrix.map_zero _ (map_zero _)] at h
    exact h

include comm in
theorem unit_coefficient (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    IsUnit (coefficient D g ch t) := by
  obtain ⟨B, _, _, _, left, _⟩ := split_pull D A u g comm t
  exact basis_unit (cols_eq D A u g comm ch t h) left

include comm in
/-- `d E = 0`。 -/
theorem pairing_lifted (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    pairing D A u g t * lifted A u ch t h = 0 := by
  have iso : (lifted A u ch t h)ᵀ * diag A u t * lifted A u ch t h = 0 := by
    have k := congrArg (fun M : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U
      (LocalRing (ρ t)) => M.map ((ρ).stalkMap t).hom) (ch.isotropic (ρ t) h)
    simp only [Matrix.map_mul, transpose_map, diag_lift, Matrix.map_zero _ (map_zero _)] at k
    exact k
  rw [pairing, cols_eq D A u g comm ch t h, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (diag A u t), iso, Matrix.mul_zero]

include comm in
/-- `c E = 0`。 -/
theorem rows_lifted (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    rowsc D g t * lifted A u ch t h = 0 := by
  obtain ⟨_, _, _, _, _, zero⟩ := split_pull D A u g comm t
  rw [cols_eq D A u g comm ch t h, ← Matrix.mul_assoc] at zero
  obtain ⟨w, hw⟩ := unit_coefficient D A u g comm ch t h
  rw [← hw] at zero
  have k := congrArg (fun M => M * (↑w⁻¹ : Matrix Generic.IncidenceChart.U
    Generic.IncidenceChart.U (LocalRing t))) zero
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.zero_mul] using k

theorem pivot_lifted (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    Gr.rows ch.e (lifted A u ch t h) = 1 := by
  have k := congrArg (fun M : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U
    (LocalRing (ρ t)) => M.map ((ρ).stalkMap t).hom) (ch.pivot (ρ t) h)
  change Gr.rows ch.e (lifted A u ch t h) =
    (1 : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U (LocalRing (ρ t))).map
      ((ρ).stalkMap t).hom at k
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at k
  exact k

theorem pivot_moved (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    Gr.rows ch.e (moved A u ch t h) = 0 := by
  have k := congrArg (fun M : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U
    (LocalRing (ρ t)) => M.map (slope A u t)) (ch.pivot (ρ t) h)
  change Gr.rows ch.e (moved A u ch t h) =
    (1 : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U (LocalRing (ρ t))).map
      (slope A u t) at k
  rw [k]
  ext i j
  by_cases e : i = j
  · subst e
    rw [Matrix.map_apply, Matrix.one_apply_eq, Matrix.zero_apply, rule_one (slope_rule A u t)]
  · rw [Matrix.map_apply, Matrix.one_apply_ne e, Matrix.zero_apply, rule_zero (slope_rule A u t)]

include comm in
/-- チャートを取り替えても `dJ` と `cJ` は変わらない。 -/
theorem jet_change (ch ch' : GrChart f) (t : T) (h : ρ t ∈ ch.dom) (h' : ρ t ∈ ch'.dom) :
    pairing D A u g t * jet D A u g ch' t h' = pairing D A u g t * jet D A u g ch t h ∧
      rowsc D g t * jet D A u g ch' t h' = rowsc D g t * jet D A u g ch t h := by
  obtain ⟨G, _, e⟩ := ch.change ch' (ρ t) h h'
  have rule := slope_rule A u t
  have e1 : lifted A u ch' t h' = lifted A u ch t h * G.map ((ρ).stalkMap t).hom := by
    unfold lifted; rw [e, Matrix.map_mul]
  have e2 : moved A u ch' t h' = moved A u ch t h * G.map ((ρ).stalkMap t).hom +
      lifted A u ch t h * G.map (slope A u t) := by
    unfold moved lifted; rw [e, rule_mul rule]
  have inv : G.map ((ρ).stalkMap t).hom * Gr.rows ch'.e (lifted A u ch t h) = 1 := by
    apply mul_eq_one_comm.mp
    rw [← Gr.rows_mul, ← e1]
    exact pivot_lifted A u ch' t h'
  have C : G.map ((ρ).stalkMap t).hom * coefficient D g ch' t = coefficient D g ch t := by
    have k : coefficient D g ch' t =
        Gr.rows ch'.e (lifted A u ch t h) * coefficient D g ch t := by
      conv_lhs => rw [coefficient, cols_eq D A u g comm ch t h]
      rw [Gr.rows_mul]
    rw [k, ← Matrix.mul_assoc, inv, Matrix.one_mul]
  have J : jet D A u g ch' t h' = jet D A u g ch t h +
      lifted A u ch t h * (G.map (slope A u t) * coefficient D g ch' t) := by
    unfold jet
    rw [e2, Matrix.add_mul, Matrix.mul_assoc, C, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [J, Matrix.mul_add, ← Matrix.mul_assoc _ (lifted A u ch t h),
      pairing_lifted D A u g comm ch t h, Matrix.zero_mul, add_zero]
  · rw [J, Matrix.mul_add, ← Matrix.mul_assoc _ (lifted A u ch t h),
      rows_lifted D A u g comm ch t h, Matrix.zero_mul, add_zero]

/-- 各点で一つチャートを選ぶ。値は選び方によらない。 -/
def chartAt (t : T) : GrChart f := Classical.choose (exists_chart f ((ρ) t))

theorem chartAt_mem (t : T) : ρ t ∈ (chartAt A u t).dom :=
  Classical.choose_spec (exists_chart f ((ρ) t))

def dJ (t : T) : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U (LocalRing t) :=
  pairing D A u g t * jet D A u g (chartAt A u t) t (chartAt_mem A u t)

def cJ (t : T) : Matrix (Fin 3) Generic.IncidenceChart.U (LocalRing t) :=
  rowsc D g t * jet D A u g (chartAt A u t) t (chartAt_mem A u t)

include comm in
theorem dJ_eq (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    dJ D A u g t = pairing D A u g t * jet D A u g ch t h :=
  (jet_change D A u g comm ch (chartAt A u t) t h (chartAt_mem A u t)).1

include comm in
theorem cJ_eq (ch : GrChart f) (t : T) (h : ρ t ∈ ch.dom) :
    cJ D A u g t = rowsc D g t * jet D A u g ch t h :=
  (jet_change D A u g comm ch (chartAt A u t) t h (chartAt_mem A u t)).2

/-- 34 本の切断。 -/
def values : Index → Values T
  | .inl _ => fun t => (u.stalkMap t).hom (A.quotient.scalar (u t))
  | .inr (.inl p) => fun t => dJ D A u g t p.val.1 p.val.2
  | .inr (.inr q) => fun t => cJ D A u g t q.1 q.2

include comm in
/-- 監査書 §3.3。34 本は共通零点を持たない。 -/
theorem values_unit (t : T) : ∃ i, IsUnit (values D A u g i t) := by
  by_contra none
  push Not at none
  let K := IsLocalRing.ResidueField (LocalRing t)
  let res : LocalRing t →+* K := IsLocalRing.residue (LocalRing t)
  have zero (x : LocalRing t) (hx : ¬IsUnit x) : res x = 0 :=
    (IsLocalRing.residue_eq_zero_iff x).mpr hx
  have nz (x : LocalRing t) (hx : IsUnit x) : res x ≠ 0 := (hx.map res).ne_zero
  have two : IsUnit (2 : K) := by
    let φ : F →+* K := res.comp (stalkAlgebraMap F (CategoryStruct.comp ρ (proj f)) t)
    have h : φ 2 ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact two_ne_zero
    rw [map_ofNat] at h
    exact isUnit_iff_ne_zero.mpr h
  let ch := chartAt A u t
  have h := chartAt_mem A u t
  obtain ⟨B, W, Z, one, left, _⟩ := split_pull D A u g comm t
  have iso : (moved A u ch t h)ᵀ * diag A u t * lifted A u ch t h +
      (lifted A u ch t h)ᵀ * diag A u t * moved A u ch t h = 0 := by
    have con (v : V) : slope A u t (form f ((ρ) t) v v) = 0 := by
      rw [form, diagonal_apply_eq]
      exact slope_const f A u t (coeff f v)
    have off : form f ((ρ) t) = diagonal fun v => form f ((ρ) t) v v := by
      ext v w
      by_cases e : v = w
      · subst e; simp
      · simp [form, e]
    have k := rule_iso (slope_rule A u t) (ch.frame ((ρ) t) h) (fun v => form f ((ρ) t) v v) con
      (by rw [← off]; exact ch.isotropic ((ρ) t) h)
    have d : (diagonal fun v => ((ρ).stalkMap t).hom (form f ((ρ) t) v v)) = diag A u t := by
      rw [← diag_lift A u t]
      conv_rhs => rw [off]
      exact (diagonal_map (map_zero _)).symm
    rw [d] at k
    exact k
  have skewJ : dJ D A u g t + (dJ D A u g t)ᵀ = 0 := by
    have k := skew (D := fun v => stalkAlgebraMap F (CategoryStruct.comp ρ (proj f)) t (coeff f v))
      (E := lifted A u ch t h) (δE := moved A u ch t h) iso (coefficient D g ch t)
    simp only at k
    rw [← cols_eq D A u g comm ch t h] at k
    rw [dJ_eq D A u g comm ch t h]
    exact k
  let M := (dJ D A u g t).map res
  have M0 : M = 0 := by
    apply zero_of_skew two
    · have k := congrArg (fun N : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U
        (LocalRing t) => N.map res) skewJ
      simp only [Matrix.map_add _ (map_add _), transpose_map, Matrix.map_zero _ (map_zero _)] at k
      exact k
    · intro i j lt
      exact zero _ (none (.inr (.inl ⟨(j, i), lt⟩)))
  let J := (jet D A u g ch t h).map res
  let Q : Matrix Generic.IncidenceChart.U V K := (1 : Matrix V V K).submatrix
    (fun i => ch.e (.inl i)) id
  have Qrows (N : Matrix V Generic.IncidenceChart.U K) : Q * N = Gr.rows ch.e N := by
    ext i j
    simp [Q, Gr.rows, Matrix.mul_apply, Matrix.one_apply]
  have J0 : J = 0 := by
    have oneK := congrArg (fun N : Matrix V V (LocalRing t) => N.map res) one
    simp only [Matrix.map_add _ (map_add _), Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] at oneK
    apply vanish oneK (Q := Q) (C := (coefficient D g ch t).map res)
    · exact (unit_coefficient D A u g comm ch t h).map res.mapMatrix
    · rw [Qrows]; rfl
    · rw [Qrows]
      have k : Gr.rows ch.e (jet D A u g ch t h) = 0 := by
        rw [jet, show Gr.rows ch.e (moved A u ch t h * coefficient D g ch t) =
          Gr.rows ch.e (moved A u ch t h) * coefficient D g ch t from Gr.rows_mul _ _ _,
          pivot_moved, Matrix.zero_mul]
      change (Gr.rows ch.e (jet D A u g ch t h)).map res = 0
      rw [k, Matrix.map_zero _ (map_zero _)]
    · have k : (pairing D A u g t).map res * J = M := by
        unfold J M
        rw [← Matrix.map_mul, dJ_eq D A u g comm ch t h]
      rw [k, M0]
    · have k : (rowsc D g t).map res * J = (cJ D A u g t).map res := by
        unfold J
        rw [← Matrix.map_mul, cJ_eq D A u g comm ch t h]
      rw [k]
      ext s i
      exact zero _ (none (.inr (.inr (s, i))))
  have E0 : (moved A u ch t h).map res = 0 := by
    have k : (moved A u ch t h).map res * (coefficient D g ch t).map res = 0 := by
      rw [← Matrix.map_mul]; exact J0
    obtain ⟨w, hw⟩ := (unit_coefficient D A u g comm ch t h).map res.mapMatrix
    change (w : Matrix Generic.IncidenceChart.U Generic.IncidenceChart.U K) =
      (coefficient D g ch t).map res at hw
    rw [← hw] at k
    have l := congrArg (fun N => N * (↑w⁻¹ : Matrix Generic.IncidenceChart.U
      Generic.IncidenceChart.U K)) k
    simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.zero_mul] using l
  have rule : Spread.Rule (res.comp ((ρ).stalkMap t).hom) (fun a => res (slope A u t a)) := by
    constructor
    · intro x y
      rw [(slope_rule A u t).add, map_add]
    · intro x y
      rw [(slope_rule A u t).mul, map_add, map_mul, map_mul]
      rfl
  have flat : ∀ a, res (slope A u t a) = 0 := by
    apply flat_of_coords f (x := (ρ) t) rule (fun c => by
      rw [slope_const f A u t c, map_zero]) ch.dom h ch.e ch.y ch.h
    intro w j
    have k := congrFun (congrFun E0 (ch.e (.inr w))) j
    rw [Matrix.map_apply, Matrix.zero_apply, moved, Matrix.map_apply, ch.coord_entry] at k
    exact k
  rcases A.quotient.onto (u t) with h1 | ⟨Uo, a, ha, h2⟩
  · exact nz _ (h1.map (u.stalkMap t).hom) (zero _ (none (.inl ())))
  · have ha' : (ρ) t ∈ Uo := ha
    have e : slope A u t ((model f).presheaf.germ Uo ((ρ) t) ha' a) =
        (u.stalkMap t).hom (Work.T06.evaluate (proj f) (CategoryStruct.comp A.space.f
          (𝟙 (model f))) A.quotient.d Uo a (u t) ha) := rfl
    exact nz _ (h2.map (u.stalkMap t).hom) (by rw [← e]; exact flat _)

#print axioms rule_iso
#print axioms cols_eq
#print axioms jet_change
#print axioms values_unit
end H4.Stacks433.Eq9Dir
end
