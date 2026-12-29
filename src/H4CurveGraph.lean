import H4GenericNorm

/-!
# 曲線の次数零を、グラフと等次元のノルムに帰着する

値域の関数を引き戻した主因子には、一般点の上の成分がない。
射影直線の座標を使うと、グラフの次元が落ちる場合はこの事実が、
落ちない場合は零と極の切断の相殺が使える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
namespace H4.LM
open Generic.Cycles LogModel
variable {k : Type} [Field k] {T P Y Q : Scheme.{0}}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem unit_germ {x y : Q} (h : x ⤳ y) (e : y = x) (v : (LocalRing x)ˣ) :
    ∃ a : LocalRing y, IsUnit a ∧ germ h a = v.val := by
  subst y
  obtain ⟨U,hx,a,ha⟩ := Q.presheaf.exists_germ_eq v.val
  refine ⟨Q.presheaf.germ U x hx a,ha.symm ▸ v.isUnit,?_⟩
  rw [germ_of_section,ha]

/-- 一般ファイバー上では、底からの単元はどの点でも単元である。 -/
theorem pulled_coeff (q : Y ⟶ Q) (x : Y) (v : (LocalRing (q x))ˣ)
    {z : Z Y} (hz : DivOf x (pullUnit q x v) z) (y : Y) (e : q y = q x) : z y = 0 := by
  by_contra hn
  have h := hz.1 y hn
  obtain ⟨a,ha,he⟩ := unit_germ (h.1.le.map q.continuous) e v
  have ha' := order_zero_of_unit h.1.le _ (ha.map (q.stalkMap y).hom)
  rw [← germ_stalk,he] at ha'
  exact hn (order_unique h.1.le (hz.2 y h) ha')

theorem fiber_zero (q : Y ⟶ Q) (x : Q) (z : Z Y) (h : ∀ y, q y = x → z y = 0) :
    fiberDegree q x z = 0 := by
  induction z using Finsupp.induction with
  | zero => exact map_zero _
  | @single_add y m z hy hm ih =>
    have hn : q y ≠ x := by
      intro he
      have a := h y he
      rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp hy,add_zero] at a
      exact hm a
    have h' : ∀ t, q t = x → z t = 0 := by
      intro t ht
      have ne : t ≠ y := by rintro rfl; exact hn ht
      simpa only [Finsupp.add_apply,Finsupp.single_eq_of_ne ne,zero_add] using h t ht
    rw [map_add,ih h',add_zero,fiberDegree,extendPoints_single,if_neg hn,smul_zero]

/-- 縮約される場合、引き戻しの主因子の順像は零。 -/
theorem pulled_drop [IsIntegral Y] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (q : Y ⟶ Q) [IsProper q] (v : (LocalRing (q (genericPoint Y)))ˣ)
    {z : Z Y} (hz : DivOf (genericPoint Y) (pullUnit q _ v) z)
    (ne : Order.height (genericPoint Y) ≠ Order.height (q (genericPoint Y))) :
    directImage q z = 0 := by
  rw [directImage_of_height_drop q z hz.1 (generic_step s)
    (lt_of_le_of_ne (height_proper_le q _) ne.symm),
    fiber_zero q _ z (pulled_coeff q _ v hz),Finsupp.single_zero,ite_self]

/-- 等次元のノルムを一つの点でだけ要求する。 -/
def NormAt (f : Y ⟶ Q) (x : Y) : Prop :=
  ∀ (u : kappa x) (z : Z Y), DivisorAt x u z →
    Order.height x = Order.height (f x) →
    DivisorAt (f x) (residueNorm f x u) (directImage f z)

/-- 等次元なら div(q* v) の順像は剰余次数倍の div(v)。 -/
theorem pulled_equal (q : Y ⟶ Q) (x : Y) (v : (LocalRing (q x))ˣ)
    {z : Z Y} {b : Z Q} (hz : DivOf x (pullUnit q x v) z) (hb : DivOf (q x) v b)
    (N : NormAt q x) (e : Order.height x = Order.height (q x)) :
    directImage q z = (q.residueDegree x : ℤ) • b := by
  have h := N _ _ (divOf_iff_at.mp hz) e
  have eq : residueNorm q x (IsLocalRing.residue _ (pullUnit q x v).val) =
      IsLocalRing.residue _ (v ^ q.residueDegree x).val := by
    rw [Units.val_pow_eq_pow_val,map_pow]
    exact unitResidueNorm_pull q x v
  rw [eq] at h
  exact (divOf_iff_at.mpr h).unique (hb.pow _)

/-- 零と極は同じサイクルの二つの切断上の像。 -/
def Coordinate (π : Q ⟶ P) (a : Q) (v : (LocalRing a)ˣ) : Prop :=
  ∃ (i j : P ⟶ Q) (_ : IsProper i) (_ : IsProper j) (c : Z P),
    i ≫ π = 𝟙 P ∧ j ≫ π = 𝟙 P ∧ DivOf a v (directImage i c - directImage j c)

theorem coordinate_push [IsIntegral Y] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (q : Y ⟶ Q) [IsProper q] (π : Q ⟶ P) [IsProper π]
    (v : (LocalRing (q (genericPoint Y)))ˣ) {z : Z Y}
    (hz : DivOf (genericPoint Y) (pullUnit q _ v) z)
    (N : NormAt q (genericPoint Y))
    (coord : Order.height (genericPoint Y) = Order.height (q (genericPoint Y)) →
      Coordinate π (q (genericPoint Y)) v) :
    directImage (q ≫ π) z = 0 := by
  rw [directImage_comp,AddMonoidHom.comp_apply]
  by_cases e : Order.height (genericPoint Y) = Order.height (q (genericPoint Y))
  · obtain ⟨i,j,hi,hj,c,ei,ej,hb⟩ := coord e
    have eq : directImage π (directImage i c) = directImage π (directImage j c) := by
      rw [← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,← directImage_comp,← directImage_comp,ei,ej]
    rw [pulled_equal q _ v hz hb N e,map_zsmul,map_sub,eq,sub_self,smul_zero]
  · rw [pulled_drop s q v hz e,map_zero]

#print axioms pulled_drop
#print axioms pulled_equal
#print axioms coordinate_push
end H4.LM
end
