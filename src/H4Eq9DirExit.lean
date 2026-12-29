import H4Eq9DirRegular
import H4Eq9Project

/-! # 式 (9)　15 本の双対系から 34 本の切断へ

担当：Claude（`H4Eq9Split.md`）。監査書 §3 の出口。
列の選び方（6 本 → 12 本 → 15 本）には依存せず、できた双対系だけを受け取る。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.Cycles H4.Generic.IncidenceChart H4.LM H4.LM.Bertini H4.Work.T17 H4.Work.T06
open H4.Work.T10.Family H4.Work.T05.Plucker Kap15
open H4.Stacks433.EulerGeometry H4.Stacks433.A3
open H4.Stacks433.Eq9 H4.Stacks433.Plane
open Hironaka
namespace H4.Stacks433.Eq9Dir
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [CharZero F] (f : K₀ →+* F)

/-- `u` は `g` で引き戻した普遍 6 平面の切断。標準枠 `E` とピボット行で `u = E (rows u)`。 -/
def InPlane {X : Scheme.{0}} (g : X ⟶ model f) (u : Vec X) : Prop :=
  ∀ (x : X) (ch : GrChart f) (h : g x ∈ ch.dom),
    (fun v => u v x) = ((ch.frame (g x) h).map (g.stalkMap x).hom).mulVec
      (fun i => u (ch.e (.inl i)) x)

/-- `u = E w` の形で与えられれば `w` はピボット行。 -/
theorem inPlane_of_exists {X : Scheme.{0}} (g : X ⟶ model f) (u : Vec X)
    (h : ∀ (x : X) (ch : GrChart f) (h : g x ∈ ch.dom), ∃ w,
      (fun v => u v x) = ((ch.frame (g x) h).map (g.stalkMap x).hom).mulVec w) :
    InPlane f g u := by
  intro x ch hx
  obtain ⟨w, e⟩ := h x ch hx
  have p : Gr.rows ch.e ((ch.frame (g x) hx).map (g.stalkMap x).hom) = 1 := by
    change (Gr.rows ch.e (ch.frame (g x) hx)).map (g.stalkMap x).hom = _
    rw [ch.pivot, Matrix.map_one _ (map_zero _) (map_one _)]
  have z : (fun i => u (ch.e (.inl i)) x) =
      (Gr.rows ch.e ((ch.frame (g x) hx).map (g.stalkMap x).hom)).mulVec w :=
    funext fun i => congrFun e (ch.e (.inl i))
  rw [p, Matrix.one_mulVec] at z
  rw [z]
  exact e

/-- 対角形式の成分。基礎体の零でない定数。 -/
def weight {X : Scheme.{0}} (g : X ⟶ model f) (v : V) : Values X := fun x =>
  stalkAlgebraMap F (CategoryStruct.comp g (proj f)) x (coeff f v)

/-- 15 本の添字。前から「普遍 6 平面」「その相手」「残り 3 本」。 -/
abbrev Fifteen := (Generic.IncidenceChart.U ⊕ Generic.IncidenceChart.U) ⊕ Fin 3

section Build
variable {S : Scheme.{0}} (r : S ⟶ model f) (G : H4.Stacks433.Eq9.Rows S Fifteen)
    (plane : ∀ i, InPlane f r (G.a (.inl (.inl i))))
    (metric : ∀ i v x, G.b (.inl (.inr i)) v x = weight f r v x * G.a (.inl (.inl i)) v x)

include metric plane in
/-- 15 本の双対系が `Frames` の条件を満たす。 -/
def framesOfRows : Frames f r where
  X i := G.L (.inl (.inl i))
  Y s := dual (G.L (.inr s))
  a v i := G.a (.inl (.inl i)) v
  c s v := G.b (.inr s) v
  a_section v i := G.col (.inl (.inl i)) v
  c_section s v := G.row (.inr s) v
  plane z ch h := by
    ext v i
    exact congrFun (plane i z ch h) v
  split z := by
    let Ma : Matrix V Fifteen (LocalRing z) := Matrix.of fun v i => G.a i v z
    let Mb : Matrix Fifteen V (LocalRing z) := Matrix.of fun i v => G.b i v z
    have pair (i j : Fifteen) : ∑ v, G.b i v z * G.a j v z = if i = j then 1 else 0 :=
      G.pair i j z
    have one : Mb * Ma = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact pair i j
    have card : Fintype.card Fifteen = Fintype.card V := by decide
    have two : Ma * Mb = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq card)).mp one
    refine ⟨Matrix.of fun i v => G.b (.inl (.inl i)) v z,
      Matrix.of fun v i => G.a (.inl (.inr i)) v z,
      Matrix.of fun v s => G.a (.inr s) v z, ?_, ?_, ?_⟩
    · rw [← two]
      ext v w
      have d (i : Generic.IncidenceChart.U) :
          ((Matrix.of fun v i => G.a (.inl (.inl i)) v z)ᵀ * diagonal fun v =>
            stalkAlgebraMap F (CategoryStruct.comp r (proj f)) z (coeff f v)) i w =
            G.b (.inl (.inr i)) w z := by
        rw [Matrix.mul_diagonal, Matrix.transpose_apply, metric i w z]
        exact mul_comm _ _
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun i _ => congrArg _ (d i)
    · ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine (pair (.inl (.inl i)) (.inl (.inl j))).trans ?_
      simp only [Sum.inl.injEq]
    · ext s j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine (pair (.inr s) (.inl (.inl j))).trans ?_
      simp

include plane metric in
/-- 監査書 §3 の出口。射影化の超平面束と底の重みについて、34 本は切断で共通零点を持たない。 -/
theorem tangent_sections (A : Projectivization (proj f) (proj f) (𝟙 (model f)))
    {T : Scheme.{0}} (u : T ⟶ A.space.Y) (g : T ⟶ S)
    (comm : CategoryStruct.comp u A.space.f = CategoryStruct.comp g r) :
    (∀ i, ((A.hyperplane.pull u).tensor
        ((lines (framesOfRows f r G plane metric) i).pull g)).IsSection
          (values (framesOfRows f r G plane metric) A u g i)) ∧
      ∀ t, ∃ i, IsUnit (values (framesOfRows f r G plane metric) A u g i t) :=
  ⟨fun i => values_isSection _ A u g comm i, fun t => values_unit _ A u g comm t⟩
end Build

#print axioms inPlane_of_exists
#print axioms framesOfRows
#print axioms tangent_sections
end H4.Stacks433.Eq9Dir
end
