import H4CorrectedChern

/-!
# 原稿 5–6 頁の因子計算による次数公式

境界展開 BoundaryFormula を使わない経路。B は計算に現れる正の相対次元の
射影束（底からの直線束を付けてもよい）の集合。変形列には等式を入れず、
同型・滑らかな切断・例外因子を加える操作だけを記録する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Corrected.Pencil
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {B : Set (Decorated p)}

/-- 反復する成分はテンソル積を反復する。 -/
def twist {Y : Scheme.{0}} (a h : Line Y) : ℕ → Line Y
  | 0 => a
  | n+1 => Line.tensor (twist a h n) h

/-- 滑らかな因子の同一視と全変換から例外成分を取り去る一段。
    t は補助の直線束の列。変形空間上での引き戻しにも同じ操作が使える。 -/
inductive Move (B : Set (Decorated p)) : Decorated p → Decorated p → Prop
  | iso {x y} (h : Same p x y) : Move B x y
  | sectionCut {W D : Source p} {a : Line W.Y} {f : Line W.Y → Line D.Y}
      (t : List (Line W.Y)) (h : Cut p W a [⟨D,f⟩]) :
      Move B ⟨W,a :: t⟩ ⟨D,t.map f⟩
  | exceptional {W : Source p} {e : Line W.Y} {ds : Pieces p W}
      (a : Line W.Y) (t : List (Line W.Y)) (h : Cut p W e ds)
      (hb : ∀ b ∈ ds, (⟨b.1,t.map b.2⟩ : Decorated p) ∈ B) :
      Move B ⟨W,Line.tensor a e :: t⟩ ⟨W,a :: t⟩

abbrev Chain (B : Set (Decorated p)) := Relation.EqvGen (Move B)

/-- 一般ファイバーと特殊ファイバーが同じ直線束を与え、特殊ファイバーが
    狭義変換と射影束の和になる変形。 -/
theorem deformation {W D D' E : Source p} {a b e : Line W.Y}
    {f : Line W.Y → Line D.Y} {g : Line W.Y → Line D'.Y} {j : Line W.Y → Line E.Y}
    (ls : List (Line W.Y)) (ha : Cut p W a [⟨D,f⟩]) (hb : Cut p W b [⟨D',g⟩])
    (he : Cut p W e [⟨E,j⟩]) (hs : Same p ⟨W,a :: ls⟩ ⟨W,Line.tensor b e :: ls⟩)
    (hE : (⟨E,ls.map j⟩ : Decorated p) ∈ B) :
    Chain B ⟨D,ls.map f⟩ ⟨D',ls.map g⟩ := by
  exact .trans _ _ _ (.symm _ _ (.rel _ _ (.sectionCut ls ha)))
    (.trans _ _ _ (.rel _ _ (.iso hs))
      (.trans _ _ _ (.rel _ _ (.exceptional b ls he (by simpa using hE)))
        (.rel _ _ (.sectionCut ls hb))))

theorem remove_multiplicity {W : Source p} {e : Line W.Y} {ds : Pieces p W}
    (a : Line W.Y) (t : List (Line W.Y)) (h : Cut p W e ds)
    (hb : ∀ b ∈ ds, (⟨b.1,t.map b.2⟩ : Decorated p) ∈ B) (n : ℕ) :
    Chain B ⟨W,twist a e n :: t⟩ ⟨W,a :: t⟩ := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .trans _ _ _ (.rel _ _ (.exceptional (twist a e n) t h hb)) ih

/-- 一般点で有限な写像の射影直線上での表示。a は底からの直線束、
    h は超平面。Y と Z の間の次数 n は自然数で指定する。 -/
def Presentation (B : Set (Decorated p)) (Y Z : Source p) (n : ℕ) : Prop :=
  ∃ (W : Source p) (a h : Line W.Y), (⟨W,[a]⟩ : Decorated p) ∈ B ∧
    Chain B ⟨Y,[]⟩ ⟨W,[twist a h n]⟩ ∧ Chain B ⟨W,[h]⟩ ⟨Z,[]⟩

/-- 像の解消上での表示。相対次元が正なら、超越基底による中間の
    射影束を Z に取る。中間写像の次数は指定しなくてよい。 -/
def Models (B : Set (Decorated p)) (r : Resolution p) [IsIntegral P] (d : ℤ) : Prop :=
  ∀ Y : Source p, codim Y = d →
    (∃ n, Presentation B Y (r.model Y.image) n ∧ (n : ℤ) = Y.degree) ∨
    (Order.height (genericPoint Y.Y) ≠ Order.height Y.image ∧
      ∃ Z n, (⟨Z,[]⟩ : Decorated p) ∈ B ∧ Presentation B Y Z n)

variable [IsIntegral P] {d : ℤ} {r : Resolution p}
    {A : Type*} [AddCommGroup A] [Module (ZMod 8) A] {C : Corrected p A}
    (F : C.Specialization d)

def val (w : Decorated p) := F.apply ((system p).gen w)

private theorem section_eq {W : Source p} {a : Line W.Y} {ds : Pieces p W}
    (ls : List (Line W.Y)) (h : Cut p W a ds) :
    val F ⟨W,a :: ls⟩ = (ds.map fun b => val F ⟨b.1,ls.map b.2⟩).sum := by
  have e := congrArg F.apply ((system p).gen_additive.sect (Y := W) (l := a) (ds := ds) ls h)
  erw [AddMonoidHom.map_list_sum,List.map_map] at e
  exact e

private theorem add_eq {W : Source p} (a b : Line W.Y) (ls : List (Line W.Y)) :
    val F ⟨W,Line.tensor a b :: ls⟩ = val F ⟨W,a :: ls⟩ + val F ⟨W,b :: ls⟩ :=
  (congrArg F.apply ((system p).gen_additive.law (Y := W) a b ls)).trans (map_add _ _ _)

variable (proj : ∀ w ∈ B, val F w = 0)
include proj

theorem invariant {x y : Decorated p} (e : Chain B x y) : val F x = val F y := by
  induction e with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij
  | rel x y m =>
    cases m with
    | iso h => exact congrArg F.apply ((system p).gen_additive.iso (w := x) (w' := y) h)
    | sectionCut t h => rw [section_eq F t h]; simp
    | exceptional a t h hb =>
      rw [add_eq,section_eq F t h,add_eq_left]
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hz
      exact proj _ (hb b hm)

theorem finite {Y Z : Source p} {n : ℕ} (h : Presentation B Y Z n) :
    val F ⟨Y,[]⟩ = n • val F ⟨Z,[]⟩ := by
  obtain ⟨W,a,b,ha,e,g⟩ := h
  rw [invariant F proj e,← invariant F proj g]
  clear e
  induction n with
  | zero => rw [zero_smul]; exact proj _ ha
  | succ n ih => rw [twist,add_eq,ih,succ_nsmul]

theorem degree (h : Models B r d) : C.DegreeFormula r d := by
  intro Y hy
  have eq : val F ⟨Y,[]⟩ = Y.degree • val F ⟨r.model Y.image,[]⟩ := by
    rcases h Y hy with ⟨n,hp,hn⟩ | ⟨hd,Z,n,hZ,hp⟩
    · rw [← hn,natCast_zsmul]
      exact finite F proj hp
    · rw [finite F proj hp,proj _ hZ,smul_zero,Y.degree_eq_zero hd,zero_smul]
  change F.apply ((system p).gen ((system p).bare Y)) =
    Y.degree • F.apply ((system p).gen ((system p).bare (r.model Y.image))) at eq
  rw [F.bare,F.bare,if_pos hy] at eq
  apply (QuotientAddGroup.eq_zero_iff _).mp
  rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_zsmul,sub_eq_zero]
  by_cases hz : Y.degree = 0
  · simpa only [hz,zero_smul] using eq
  rw [if_pos ((codim_model r Y.image).trans ((pointCodim_image Y hz).trans hy))] at eq
  exact eq

theorem formula (h : Models B r d) (log : LogResolution p)
    (norm : ∀ W : Source p, NormFormula W.f) : C.Formula r d :=
  F.divisorLaw.formula (degree F proj h) (graph_of_norm log norm)

omit proj in
/-- 射影束については使用する積の順像だけを計算すればよい。 -/
theorem formula_of_intersection {T : ∀ W : Source p, Chart C W}
    (H : Intersection T d) (bundle : ∀ w ∈ B, integral T d w ∈ C.multiples d)
    (h : Models B r d) (log : LogResolution p) (norm : ∀ W : Source p, NormFormula W.f) :
    C.Formula r d := by
  apply formula H.specialization _ h log norm
  intro w hw
  change (system p).lift (Intersection.value T d) H.additive ((system p).gen w) = 0
  exact ((system p).lift_gen _ H.additive w).trans
    ((QuotientAddGroup.eq_zero_iff _).mpr (bundle w hw))

#print axioms formula_of_intersection
#print axioms deformation
#print axioms remove_multiplicity
#print axioms degree
#print axioms formula
end H4.LM.Corrected.Pencil
end
