import H4EulerPointRealize

/-!
# 局所環に値をとる点での斉次座標の評価

試験点の閉点の茎と試験環の標準同型を通す。
斉次座標の取り替えに伴う単元を各列について一度だけ取り出す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open IsLocalRing H4.Stacks433.Homogeneous
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
variable [IsLocalRing R] {Y : Scheme.{0}}

abbrev ptOf (R : Type) [CommRing R] [IsLocalRing R] : Spec (.of R) := closedPoint R
abbrev atClosed (t : Spec (.of R) ⟶ Y) : LocalRing (t (ptOf R)) →+* R :=
  (Scheme.stalkClosedPointTo t).hom

theorem gamma_eval (a : R) :
    (stalkClosedPointIso (.of R)).hom.hom
      ((Spec (.of R)).presheaf.germ ⊤ (ptOf R) trivial (gamma R a)) = a := by
  have eq : (Scheme.ΓSpecIso (.of R)).inv ≫ₘ
      (Spec (.of R)).presheaf.germ ⊤ (ptOf R) trivial ≫ₘ
      (stalkClosedPointIso (.of R)).hom = 𝟙 (CommRingCat.of R) := by
    rw [germ_stalkClosedPointIso_hom,Iso.inv_hom_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) a

theorem field_eval {b : F →+* R} {t : Spec (.of R) ⟶ Y} {a : Y ⟶ Spec (.of F)}
    (h : t ≫ₘ a = spec b) :
    (atClosed t).comp (constAt a (t (ptOf R))) = b := by
  ext x
  have e := congrFun (constant_pull t a x) (ptOf R)
  simp only [h,constant,globalValue,spec_read] at e
  exact (congrArg (stalkClosedPointIso (.of R)).hom.hom e).trans (gamma_eval _)

theorem read_at_closed {n : ℕ} {v : Fin (n+1) → R} {t : Spec (.of R) ⟶ Y}
    {l : Homogeneous.Family Y n}
    (h : Homogeneous.Same (Homogeneous.row (gamma R ∘ v)) (Homogeneous.read t l)) :
    ∃ u : Rˣ, ∀ i, atClosed t (l i (t (ptOf R))) = u.val * v i := by
  obtain ⟨u,hu⟩ := h.symm (ptOf R)
  refine ⟨Units.map (stalkClosedPointIso (.of R)).hom.hom u,fun i => ?_⟩
  have e := congrArg (stalkClosedPointIso (.of R)).hom.hom (hu i)
  rw [map_mul,Homogeneous.row,Function.comp_apply,gamma_eval] at e
  exact e

omit [IsLocalRing R] in
theorem same_of_read {K : Type} [Field K] {n : ℕ} {v : Fin (n+1) → K} {t : Spec (.of K) ⟶ Y}
    {l : Homogeneous.Family Y n} (u : Kˣ)
    (e : ∀ i, atClosed t (l i (t (ptOf K))) = u.val * v i) :
    Homogeneous.Same (Homogeneous.row (gamma K ∘ v)) (Homogeneous.read t l) := by
  apply Homogeneous.Same.symm
  intro x
  rw [Subsingleton.elim x (ptOf K)]
  let w := (stalkClosedPointIso (.of K))
  refine ⟨Units.map w.inv.hom u,fun i => ?_⟩
  apply (ConcreteCategory.bijective_of_isIso w.hom).1
  have unit : w.hom.hom (w.inv.hom u.val) = u.val :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom w.inv_hom_id) _
  change atClosed t (l i (t (ptOf K))) =
      w.hom.hom (w.inv.hom u.val * (Spec (.of K)).presheaf.germ ⊤ (ptOf K) trivial (gamma K (v i)))
  rw [map_mul,unit]
  exact (e i).trans (congrArg (u.val * ·) (gamma_eval _).symm)

#print axioms field_eval
#print axioms read_at_closed
#print axioms same_of_read

variable {D : Source (Family.proj f)} (r : Col → (D.Y ⟶ (bundle f).Y))
    (c : Scales f)

/-- 一つの点の局所環に十五成分を読み、双曲座標に変換する。 -/
def raw (x : D.Y) (i : Col) (j : V) : LocalRing x := vec r i j x
def columns (x : D.Y) (i : Col) : Column (LocalRing x) :=
  c.read (constAt (baseMap D) x) (raw r x i)

theorem column_eval {b : F →+* R} {t : Spec (.of R) ⟶ D.Y}
    {v : Col → V → R} (h : Realizes r b v t) (i : Col) :
    ∃ u : Rˣ, Column.map (atClosed t) (columns r c (t (ptOf R)) i) =
      Column.mul u.val (c.read b (v i)) := by
  obtain ⟨u,e⟩ := read_at_closed (h.rows i)
  have w : atClosed t ∘ raw r (t (ptOf R)) i = u.val • v i := funext e
  refine ⟨u,?_⟩
  rw [columns,← Scales.read_map,field_eval h.fld,w,Scales.read_mul]

omit [IsLocalRing R] in
theorem columns_axis {K : Type} [Field K] {b : F →+* K} {t : Spec (.of K) ⟶ D.Y}
    (h : t ≫ₘ baseMap D = spec b)
    (eq : ∀ i, ∃ u : Kˣ, Column.map (atClosed t) (columns r c (t (ptOf K)) i) =
      Column.mul u.val (Column.axis K i)) :
    Realizes r b (c.axes b) t := by
  refine ⟨h,fun i => ?_⟩
  obtain ⟨u,e⟩ := eq i
  rw [columns,← Scales.read_map,field_eval h] at e
  have d := congrArg (c.write b) e
  rw [Scales.write_read,Scales.write_mul] at d
  exact same_of_read u (congrFun d)

#print axioms column_eval
#print axioms columns_axis

end H4.Stacks433.Two.Ground.PointCut
end
