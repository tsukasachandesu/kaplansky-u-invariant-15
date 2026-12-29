import H4DegreePencil

/-!
# 滑らかなファイバーと狭義変換から射影直線上の表示へ

変形空間の滑らかな成分を LogModel.Prime で与えると、切断の証明は
局所方程式から復元できる。変形列と埋め込み解消列の長さは任意。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Corrected.Pencil
open LogModel
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {B : Set (Decorated p)}

/-- 変形空間の一般ファイバーと特殊ファイバー。
    line bundle の列 t には底からの引き戻しを指定できる。 -/
inductive FiberStep (B : Set (Decorated p)) : Decorated p → Decorated p → Prop
  | iso {x y} (h : Same p x y) : FiberStep B x y
  | fibers {W : Source p} (a b e : Prime W) (t : List (Line W.Y))
      (eq : Same p ⟨W,a.line :: t⟩ ⟨W,Line.tensor b.line e.line :: t⟩)
      (proj : (⟨e.c.D,t.map (Line.pull e.c.i)⟩ : Decorated p) ∈ B) :
      FiberStep B ⟨a.c.D,t.map (Line.pull a.c.i)⟩ ⟨b.c.D,t.map (Line.pull b.c.i)⟩

abbrev Changes (B : Set (Decorated p)) := Relation.EqvGen (FiberStep B)

theorem chain_of_changes {x y : Decorated p} (h : Changes B x y) : Chain B x y := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂
  | rel x y h =>
    cases h with
    | iso e => exact .rel _ _ (.iso e)
    | fibers a b e t eq proj => exact deformation t a.cut b.cut e.cut eq proj

/-- 埋め込み解消で追跡するのは、全変換の直線束と例外成分の重複度。
    最後の狭義変換が滑らかなら局所方程式を使って切断する。 -/
inductive StrictTransform (B : Set (Decorated p)) (Y : Source p) :
    ∀ W : Source p, Line W.Y → Prop
  | smooth {W : Source p} {l : Line W.Y} (D : Prime W)
      (line : l.Equiv D.line) (compare : Changes B ⟨Y,[]⟩ ⟨D.c.D,[]⟩) :
      StrictTransform B Y W l
  | blowup {W U : Source p} (π : U.Y ⟶ W.Y) (overBase : π ≫ W.f = U.f)
      {l : Line W.Y} {b : Line U.Y} (e : Prime U) (m : ℕ)
      (ambient : Changes B ⟨W,[l]⟩ ⟨U,[Line.pull π l]⟩)
      (total : (Line.pull π l).Equiv (twist b e.line m))
      (exceptional : (⟨e.c.D,[]⟩ : Decorated p) ∈ B)
      (next : StrictTransform B Y U b) : StrictTransform B Y W l

theorem StrictTransform.chain {Y W : Source p} {l : Line W.Y}
    (h : StrictTransform B Y W l) : Chain B ⟨Y,[]⟩ ⟨W,[l]⟩ := by
  induction h with
  | smooth D line cmp =>
    exact .trans _ _ _ (chain_of_changes cmp)
      (.symm _ _ (.trans _ _ _ (.rel _ _ (.iso (same_single line)))
        (.rel _ _ (.sectionCut [] D.cut))))
  | @blowup W U π _ l b e m ambient total exc _ ih =>
    have rm : Chain B ⟨U,[twist b e.line m]⟩ ⟨U,[b]⟩ :=
      remove_multiplicity b [] e.cut (by simpa using exc) m
    exact .trans _ _ _ ih (.symm _ _ (.trans _ _ _ (chain_of_changes ambient)
      (.trans _ _ _ (.rel _ _ (.iso (same_single total))) rm)))

/-- 原始元の閉包の直線束が底からの束に超平面を n 回足したものになる場合。 -/
def DivisorModel (B : Set (Decorated p)) (Y Z : Source p) (n : ℕ) : Prop :=
  ∃ (W : Source p) (a : Line W.Y) (H : Prime W) (l : Line W.Y),
    (⟨W,[a]⟩ : Decorated p) ∈ B ∧ Same p ⟨H.c.D,[]⟩ ⟨Z,[]⟩ ∧
    l.Equiv (twist a H.line n) ∧ StrictTransform B Y W l

theorem DivisorModel.presentation {Y Z : Source p} {n : ℕ} (h : DivisorModel B Y Z n) :
    Presentation B Y Z n := by
  obtain ⟨W,a,H,l,ha,hZ,eq,st⟩ := h
  exact ⟨W,a,H.line,ha,
    .trans _ _ _ st.chain (.rel _ _ (.iso (same_single eq))),
    .trans _ _ _ (.rel _ _ (.sectionCut [] H.cut)) (.rel _ _ (.iso hZ))⟩

variable [IsIntegral P] {r : Resolution p} {d : ℤ}

/-- 高さが等しければ次数は剰余体の拡大次数。次元が落ちれば
    中間射影束への次数は任意でよい。 -/
theorem models_of_divisors
    (finite : ∀ Y : Source p, codim Y = d →
      Order.height (genericPoint Y.Y) = Order.height Y.image →
      DivisorModel B Y (r.model Y.image) (Y.f.residueDegree (genericPoint Y.Y)))
    (drop : ∀ Y : Source p, codim Y = d →
      Order.height (genericPoint Y.Y) ≠ Order.height Y.image →
      ∃ Z n, (⟨Z,[]⟩ : Decorated p) ∈ B ∧ DivisorModel B Y Z n) :
    Models B r d := by
  intro Y hy
  by_cases h : Order.height (genericPoint Y.Y) = Order.height Y.image
  · exact Or.inl ⟨_,(finite Y hy h).presentation,(if_pos h).symm⟩
  obtain ⟨Z,n,hZ,g⟩ := drop Y hy h
  exact Or.inr ⟨h,Z,n,hZ,g.presentation⟩

#print axioms StrictTransform.chain
#print axioms models_of_divisors
end H4.LM.Corrected.Pencil
end
