import H4FlagMomentAction
import H4FlagMomentCharts
import H4Work05Homogeneous

/-! # 通常の Chern 作用の比較から Direct.Moments を構成
試験束への加法写像が基本類を保ち、素サイクル上で一因子ずつ比較できればよい。
移動族を使う場合は moving と moving_unit が最初の二条件を与える。
異なる余次元の消滅は整数 Chow 群の次数射影から従う。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag
open H4.Work.T04 H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
open H4.Work.T05.Weight
namespace H4.Work.T09.Direct
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

section Motion
variable {T X Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian Z]
  (p : Z ⟶ T) [Flat p] [LocallyOfFinitePresentation p] [GeometricallyIntegral p]
  (j : X ⟶ Z) [IsPreimmersion j] [Flat j]

/-- 移動族上への平坦逆像と、パラメータの一般ファイバーへの制限。 -/
def moving : CH T 0 →+ CH X 0 := (Low.openChow j 0).comp (flatCH p 0)

theorem moving_unit [IsIntegral T] [IsIntegral X] :
    moving p j (prime 0 (genericPoint T)) = prime 0 (genericPoint X) := by
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  have e : liftPoint p (genericPoint T) = genericPoint Z :=
    (Specializes.antisymm ((le_lift p (genericPoint Z) _).mpr
      (genericPoint_specializes _)) (genericPoint_specializes _)).eq
  have ej : j (genericPoint X) = genericPoint Z := by
    by_contra ne
    have pos := Order.coheight_pos_of_lt_top (Low.strict_generic ne)
    rw [Low.flat_preimmersion_height,Curve.generic_height] at pos
    exact lt_irrefl _ pos
  rw [moving,AddMonoidHom.comp_apply,flat_prime,e,← ej,Low.openChow_prime]
end Motion

variable {T : Scheme.{0}} [IsIntegral T] (g : UniformCovers T)
    (E : ℕ → AddMonoid.End (CH T 0))

/-- 移動族による制限と、滑らかな模型間の Gysin 写像に共通の入力。
    非平坦な射を flatCH に渡す必要はない。 -/
structure Trial (a b : ℕ) (limit : ℕ := 8) where
  k : Type
  [field : Field k]
  [infinite : Infinite k]
  X : Scheme.{0}
  π : X ⟶ prod k a b
  line : Frames X
  charts : Charts π line
  qp : H4.LM.QuasiProjective (π ≫ₘ baseP k a b)
  descent : DivisorCriterion (π ≫ₘ baseP k a b)
  move : CH T 0 →+ CH X 0
  move_unit : ∀ [IsIntegral X], move (prime 0 (genericPoint T)) = prime 0 (genericPoint X)
  chernPrime :
    letI := charts.proper
    letI := Hironaka.isNoetherian_of_locallyOfFiniteType π
    ∀ n i : ℕ, n+(i+1) ≤ 8 → i < limit → ∀ y : T, Order.coheight y = n →
      move ((if i = 0 then (1 : ℤ) else 2) • shift g E (i+1) (prime 0 y)) =
        fiberC qp π line (i+1) (move (prime 0 y))

attribute [instance] Trial.field Trial.infinite

def column (j : Fin 20) := applyList (shift g E) (factors j) (prime 0 (genericPoint T))

theorem column_degree (j : Fin 20) : column g E j ∈ degree T 0 (index j).1 := by
  have graded (l : List ℕ) (n : ℕ) (x : CH T 0) (hx : x ∈ degree T 0 n) :
      applyList (shift g E) l x ∈ degree T 0 (n+l.sum+l.length) := by
    induction l generalizing x n with
    | nil => simpa [applyList] using hx
    | cons p l ih =>
      rw [List.sum_cons,List.length_cons,
        show n+(p+l.sum)+(l.length+1) = n+(p+1)+l.sum+l.length by omega]
      exact ih _ _ (shift_mem g E (p+1) n x hx)
  have h0 : prime 0 (genericPoint T) ∈ degree T 0 0 :=
    ⟨_,Low.single_hom (k:=0) (by rw [Nat.cast_zero]; exact Curve.generic_height),rfl⟩
  simpa only [column,Nat.zero_add,(sizes j).1] using graded (factors j) 0 _ h0

variable {g E} {a b limit : ℕ} (B : Trial g E a b limit)

abbrev Trial.q := B.π ≫ₘ baseP B.k a b
instance Trial.proper : IsProper B.π := B.charts.proper
instance Trial.flat : Flat B.π := B.charts.flat
instance Trial.fp : LocallyOfFinitePresentation B.π := B.charts.fp
instance Trial.gi : GeometricallyIntegral B.π := B.charts.integral
instance Trial.noeth : AlgebraicGeometry.IsNoetherian B.X :=
  Hironaka.isNoetherian_of_locallyOfFiniteType B.π

theorem Trial.unit : B.move (prime 0 (genericPoint T)) = start B.π := by
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian B.π
  have e : liftPoint B.π (genericPoint _) = genericPoint B.X :=
    (Specializes.antisymm ((le_lift B.π (genericPoint B.X) _).mpr
      (genericPoint_specializes _)) (genericPoint_specializes _)).eq
  have base : baseCut B.k a b 0 0 = prime 0 (genericPoint (prod B.k a b)) := by
    simp only [baseCut,pow_zero,AddMonoid.End.one_apply]
  rw [B.move_unit,start,base,flat_prime,e]

theorem Trial.chernBelow (n i : ℕ) (ok : i < limit) (hi : n+(i+1) ≤ 8) (z : CH T 0) (hz : z ∈ degree T 0 n) :
    B.move ((if i = 0 then (1 : ℤ) else 2) • shift g E (i+1) z) =
      fiberC B.qp B.π B.line (i+1) (B.move z) := by
  let u := B.move.comp ((if i = 0 then (1 : ℤ) else 2) • shift g E (i+1))
  let v := (fiberC B.qp B.π B.line (i+1)).comp B.move
  change u z = v z
  obtain ⟨w,hw,rfl⟩ := hz
  apply sub_eq_zero.mp
  change cl 0 w ∈ (u-v).ker
  apply Low.of_primes
  intro y hy
  exact sub_eq_zero.mpr (B.chernPrime n i hi ok y (hw y hy))

theorem Trial.transferBelow (l : List ℕ) (ok : ∀ u ∈ l, u < limit) (n : ℕ) (bound : n+l.sum+l.length ≤ 8)
    (x : CH T 0) (hx : x ∈ degree T 0 n) :
    B.move (scale l • applyList (shift g E) l x) =
      applyList (fiberC B.qp B.π B.line) l (B.move x) := by
  induction l generalizing x n with
  | nil => simp [applyList,scale]
  | cons p l ih =>
    let c : ℤ := if p = 0 then 1 else 2
    rw [applyList,applyList,scale,mul_comm,mul_smul]
    change B.move (scale l • c • applyList (shift g E) l (shift g E (p+1) x)) =
      applyList _ _ (fiberC B.qp B.π B.line (p+1) (B.move x))
    rw [List.sum_cons,List.length_cons] at bound
    have hn : c • shift g E (p+1) x ∈ degree T 0 (n+(p+1)) :=
      (degree T 0 _).zsmul_mem (shift_mem g E (p+1) n x hx) c
    rw [← map_zsmul,ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)) (n+(p+1)) (by omega) _ hn]
    exact congrArg (applyList (fiberC B.qp B.π B.line) l) (B.chernBelow n p (ok p (by simp)) (by omega) x hx)

def Trial.measure (m L : ℕ) : CH T 0 →+ ℤ :=
  (cycleDegree B.q B.descent).comp ((first B.line 0 B.qp ^ (6-L)).comp
    (B.move.comp (projectCH g 0 m)))

theorem Trial.valueBelow (m L : ℕ) (j : Fin 20) (ok : ∀ u ∈ factors j, u < limit) (hm : (index j).1 = m) :
    scale (factors j) * B.measure m L (column g E j) =
      cycleDegree B.q B.descent (expand (cut B.qp B.π B.line) (factors j) 0 0 (6-L)) := by
  have bound : 0+(factors j).sum+(factors j).length ≤ 8 := by
    rw [Nat.zero_add,(sizes j).1]
    exact (show ∀ j : Fin 20, (index j).1 ≤ 8 by decide) j
  have h0 : prime 0 (genericPoint T) ∈ degree T 0 0 :=
    ⟨_,Low.single_hom (k:=0) (by rw [Nat.cast_zero]; exact Curve.generic_height),rfl⟩
  rw [← @Int.cast_id (scale (factors j)),← zsmul_eq_mul,← map_zsmul]
  unfold Trial.measure
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    map_zsmul,project_on_degree g _ _ (column_degree g E j),if_pos hm]
  unfold column
  rw [B.transferBelow _ ok 0 bound _ h0,B.unit,class_formula]

theorem Trial.shortBelow (i j : Fin 20) (ok : ∀ u ∈ factors j, u < limit) (ha : a+b = (index i).1 - (index i).2.1)
    (hs : (index j).1 ≠ (index i).1 ∨ (index j).2.1 < (index i).2.1) :
    B.measure (index i).1 (index i).2.1 (column g E j) = 0 := by
  by_cases hm : (index j).1 = (index i).1
  · apply mul_left_cancel₀ (scale_ne (factors j))
    rw [B.valueBelow _ _ j ok hm,short_class _ _ _ i j ha hm (hs.resolve_left (not_not.mpr hm)),
      map_zero,mul_zero]
  · unfold Trial.measure
    simp only [AddMonoidHom.comp_apply,project_on_degree g _ _ (column_degree g E j),
      if_neg hm,map_zero]

theorem Trial.topBelow (i j : Fin 20) (ok : ∀ u ∈ factors j, u < limit) (r : Fin 3)
    (ha : a+b = (index i).1 - (index i).2.1)
    (hb : b = r.val) (hr : r ≤ (index i).2.2)
    (hm : (index j).1 = (index i).1) (hl : (index j).2.1 = (index i).2.1) :
    B.measure (index i).1 (index i).2.1 (column g E j) = lead r (index j).2.2 := by
  obtain ⟨x,hx,hd⟩ := cut_top B.qp B.π B.line rfl B.charts.fiber
  have one : cycleDegree B.q B.descent (prime 0 x) = 1 := by
    refine (cycleDegree_single B.q B.descent x 1).trans ?_
    rw [hd,Nat.cast_one,mul_one]
  apply mul_left_cancel₀ (scale_ne (factors j))
  rw [B.valueBelow _ _ j ok hm,top_class _ _ _ i j r ha hb hr hm hl,hx,
    map_zsmul,one,zsmul_eq_mul,mul_one,Int.cast_id]

section Full
variable (B : Trial g E a b)

theorem factor_bound : ∀ j : Fin 20, ∀ u ∈ factors j, u < 8 := by
  intro j
  fin_cases j <;> simp [factors]

theorem Trial.chern (n i : ℕ) (hi : n+(i+1) ≤ 8) (z : CH T 0) (hz : z ∈ degree T 0 n) :
    B.move ((if i = 0 then (1 : ℤ) else 2) • shift g E (i+1) z) =
      fiberC B.qp B.π B.line (i+1) (B.move z) :=
  B.chernBelow n i (by omega) hi z hz

theorem Trial.transfer (l : List ℕ) (n : ℕ) (bound : n+l.sum+l.length ≤ 8)
    (x : CH T 0) (hx : x ∈ degree T 0 n) :
    B.move (scale l • applyList (shift g E) l x) =
      applyList (fiberC B.qp B.π B.line) l (B.move x) :=
  B.transferBelow l (fun u hu => by
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hu
    rw [List.sum_append,List.sum_cons,List.length_append,List.length_cons] at bound
    omega) n bound x hx

theorem Trial.value (m L : ℕ) (j : Fin 20) (hm : (index j).1 = m) :
    scale (factors j) * B.measure m L (column g E j) =
      cycleDegree B.q B.descent (expand (cut B.qp B.π B.line) (factors j) 0 0 (6-L)) :=
  B.valueBelow m L j (factor_bound j) hm

theorem Trial.short (i j : Fin 20) (ha : a+b = (index i).1 - (index i).2.1)
    (hs : (index j).1 ≠ (index i).1 ∨ (index j).2.1 < (index i).2.1) :
    B.measure (index i).1 (index i).2.1 (column g E j) = 0 :=
  B.shortBelow i j (factor_bound j) ha hs

theorem Trial.top (i j : Fin 20) (r : Fin 3)
    (ha : a+b = (index i).1 - (index i).2.1)
    (hb : b = r.val) (hr : r ≤ (index i).2.2)
    (hm : (index j).1 = (index i).1) (hl : (index j).2.1 = (index i).2.1) :
    B.measure (index i).1 (index i).2.1 (column g E j) = lead r (index j).2.2 :=
  B.topBelow i j (factor_bound j) r ha hb hr hm hl

end Full

/-- 実際に参照される行だけに束を要求する。 -/
def Used (m L : ℕ) (r : Fin 3) : Prop :=
  ∃ i, (index i).1 = m ∧ (index i).2.1 = L ∧ r ≤ (index i).2.2

variable (g E)
def momentsOfBundles (rows : ∀ m L r, Used m L r → Trial g E (m-L-r.val) r.val) :
    Moments T := by
  classical
  refine ⟨fun m L r => if h : Used m L r then (rows m L r h).measure m L else 0,
    column g E,?_,?_⟩
  · intro i j hs r hr
    rw [dif_pos (show Used (index i).1 (index i).2.1 r from ⟨i,rfl,rfl,hr⟩)]
    apply Trial.short _ i j _ hs
    have h := sizes i
    omega
  · intro i j hm hl r hr
    rw [dif_pos (show Used (index i).1 (index i).2.1 r from ⟨i,rfl,rfl,hr⟩)]
    apply Trial.top _ i j r _ rfl hr hm hl
    have h := sizes i
    omega

#print axioms Trial.short
#print axioms Trial.top
#print axioms momentsOfBundles
end H4.Work.T09.Direct
end
