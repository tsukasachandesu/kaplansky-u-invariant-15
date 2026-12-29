import H4FlagPlaneCut
import H4FlagFlatChern
import H4Segre

/-! # 射影空間の積での整数交点
一方の射影空間を座標超平面で切り、残った因子を閉埋め込みで戻す。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.LM.ProjectiveBaseChange
open H4.LM (projectiveSpace projectiveMap)
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag
open H4.Work.T04 H4.Work.T04.Hyperplane
namespace H4.Work.FlagProbe.Plane
local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable (k : Type) [Field k]

instance geometric (d : ℕ) : GeometricallyIntegral (projectiveMap k d) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) (IsIntegral ·) :=
    ⟨fun e hX => have := hX; IsIntegral.of_isIso e.hom⟩
  rw [geometricallyIntegral_iff,geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  have sq := isPullback_projectiveSpaceOfDim (algebraMap k K) d
  exact IsIntegral.of_isIso (X:=projectiveSpace K d) sq.isoPullback.hom

section
variable {Y Z : Scheme.{0}} (q : Y ⟶ Spec (.of k)) (p : Z ⟶ Spec (.of k))
    (s : Spec (.of k) ⟶ Z) (hs : s ≫ₘ p = 𝟙 _)

def rowSection (hs : s ≫ₘ p = 𝟙 _) : Y ⟶ pullback q p :=
  pullback.lift (𝟙 _) (q ≫ₘ s) (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])

theorem row_fst : rowSection k q p s hs ≫ₘ pullback.fst q p = 𝟙 _ := pullback.lift_fst ..
theorem row_snd : rowSection k q p s hs ≫ₘ pullback.snd q p = q ≫ₘ s := pullback.lift_snd ..

theorem row_square :
    IsPullback (rowSection k q p s hs) q (pullback.snd q p) s := by
  have outer : IsPullback (rowSection k q p s hs ≫ₘ pullback.fst q p) q q (s ≫ₘ p) := by
    rw [row_fst,hs]; exact IsPullback.id_horiz q
  exact outer.of_right (row_snd ..) (IsPullback.of_hasPullback q p)

instance row_closed [IsSeparated p] : IsClosedImmersion (rowSection k q p s hs) := by
  have : IsClosedImmersion (rowSection k q p s hs ≫ₘ pullback.fst q p) := by
    rw [row_fst];infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst q p)

theorem row_lift [IsIntegral Y] [GeometricallyIntegral q] [LocallyOfFinitePresentation q]
    {x : Z} (h : ∀ t, s t = x) :
    liftPoint (pullback.snd q p) x = rowSection k q p s hs (genericPoint Y) := by
  let j := rowSection k q p s hs
  let r := pullback.snd q p
  let a := liftPoint r x
  have le : j (genericPoint Y) ≤ a := by
    apply (le_lift r _ x).mpr
    rw [show r (j (genericPoint Y)) = x by
      rw [← Scheme.Hom.comp_apply,row_snd,Scheme.Hom.comp_apply,h]]
  have mem : a ∈ Set.range (pullback.fst r s) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨q (genericPoint Y), (h _).trans (projection r x).symm⟩
  obtain ⟨w,hw⟩ := mem
  let e := (row_square k q p s hs).isoPullback
  have ew : j (e.inv w) = a := by
    rw [← Scheme.Hom.comp_apply,show e.inv ≫ₘ j = pullback.fst r s from
      (row_square k q p s hs).isoPullback_inv_fst]
    exact hw
  have ge : a ≤ j (genericPoint Y) := ew ▸
    (genericPoint_specializes (e.inv w)).map j.continuous
  exact (Specializes.antisymm le ge).eq
end

theorem pull_section {X Y : Scheme.{0}} (p : X ⟶ Y) (j : Y ⟶ X) (e : j ≫ₘ p = 𝟙 _)
    (L : Frames Y) : (L.pull p).pull j = L := by
  have hc : (L.pull p).pull j = L.pull (j ≫ₘ p) := by rfl
  rw [hc,e]
  rfl

variable [Infinite k]

/-- 超平面を基底から引いたとき、束の自明化を選ばずに点の上の
ファイバーを重複度一で取り出す。 -/
theorem cut_base {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    {b : X ⟶ Spec (.of k)} [LocallyOfFiniteType b] (hb : H4.LM.QuasiProjective b)
    {n : ℕ} (p : X ⟶ projectiveSpace k n)
    [Flat p] [LocallyOfFinitePresentation p] [GeometricallyIntegral p] :
    letI := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
    (first ((bundle (𝟙 (projectiveSpace k n))).pull p) 0 hb ^ n)
      (prime 0 (genericPoint X)) = prime 0 (liftPoint p (face k n n)) := by
  let _ := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  have e : liftPoint p (eta k n) = genericPoint X :=
    (Specializes.antisymm ((le_lift p (genericPoint X) (eta k n)).mpr
      (genericPoint_specializes _)) (genericPoint_specializes _)).eq
  have t := flat_power p (bundle (𝟙 (projectiveSpace k n))) 0 (qp k n) hb n (prime 0 (eta k n))
  rw [flat_prime,e,show (first _ 0 (qp k n) ^ n) _ = _ from power k n n le_rfl,flat_prime] at t
  exact t.symm

section
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
  {b : X ⟶ Spec (.of k)} [LocallyOfFiniteType b] (hb : H4.LM.QuasiProjective b)
  {a : Y ⟶ Spec (.of k)} [LocallyOfFiniteType a] (ha : H4.LM.QuasiProjective a)
  (j : Y ⟶ X) [IsClosedImmersion j] (L : Frames X)

theorem through_closed (r : ℕ) (z : CH Y 0) :
    (first L 0 hb ^ r) (closedPush j 0 z) =
      closedPush j 0 ((first (L.pull j) 0 ha ^ r) z) := by
  have sq : (first L 0 hb).comp (closedPush j 0) =
      (closedPush j 0).comp (first (L.pull j) 0 ha) := by
    apply ext_prime
    intro x
    have e : closedPush j 0 (prime 0 x) = prime 0 (j x) := closedPush_single ..
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,e,first_prime,first_prime,
      Frames.closedPush_firstPrime]
  induction r with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ r ih =>
    rw [pow_succ',pow_succ']
    exact (congrArg (first L 0 hb) ih).trans (DFunLike.congr_fun sq _)
end

variable (m n : ℕ)
abbrev prod := pullback (projectiveMap k m) (projectiveMap k n)
abbrev leftP := pullback.fst (projectiveMap k m) (projectiveMap k n)
abbrev rightP := pullback.snd (projectiveMap k m) (projectiveMap k n)
abbrev baseP := leftP k m n ≫ₘ projectiveMap k m
instance prod_noeth : AlgebraicGeometry.IsNoetherian (prod k m n) :=
  Hironaka.isNoetherian_of_locallyOfFiniteType (leftP k m n)
instance prod_integral : IsIntegral (prod k m n) :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (leftP k m n)
omit [Infinite k] in
theorem prod_qp : H4.LM.QuasiProjective (baseP k m n) :=
  H4.LM.quasiProjective_product _ _ (qp k m) (qp k n)
abbrev leftH :=
  first ((bundle (𝟙 (projectiveSpace k m))).pull (leftP k m n)) 0 (prod_qp k m n)
abbrev rightH :=
  first ((bundle (𝟙 (projectiveSpace k n))).pull (rightP k m n)) 0 (prod_qp k m n)

/-- 右の因子を切り終えた時点で残る左の交叉。 -/
theorem product_cut (r : ℕ) :
    ∃ (j : projectiveSpace k m ⟶ prod k m n) (_ : IsClosedImmersion j),
      j ≫ₘ leftP k m n = 𝟙 _ ∧
      (leftH k m n ^ r) ((rightH k m n ^ n) (prime 0 (genericPoint (prod k m n)))) =
        closedPush j 0 ((act k (bundle (𝟙 (projectiveSpace k m))) ^ r) (prime 0 (eta k m))) := by
  obtain ⟨s,hs,h⟩ := rational k n
  let j := rowSection k (projectiveMap k m) (projectiveMap k n) s hs
  have e : j ≫ₘ leftP k m n = 𝟙 _ := row_fst ..
  refine ⟨j,inferInstance,e,?_⟩
  have w : (rightH k m n ^ n) (prime 0 (genericPoint (prod k m n))) =
      closedPush j 0 (prime 0 (eta k m)) := by
    rw [rightH,cut_base, row_lift k (projectiveMap k m) (projectiveMap k n) s hs h]
    exact (closedPush_single j 0 _ _).symm
  rw [w,leftH,through_closed k (prod_qp k m n) (qp k m) j _ r,pull_section _ _ e]

/-- 実際の積の整数 Chow 群での規格化。 -/
theorem product_top :
    ∃ x : prod k m n,
      (leftH k m n ^ m) ((rightH k m n ^ n) (prime 0 (genericPoint (prod k m n)))) =
        prime 0 x ∧ residueDegree (baseP k m n) x = 1 := by
  obtain ⟨j,hj,e,c⟩ := product_cut k m n m
  obtain ⟨x,hx,hd⟩ := top k m
  refine ⟨j x,?_,?_⟩
  · rw [c,hx]; exact closedPush_single ..
  · have w := residueDegree_comp j (baseP k m n) x
    rw [residueDegree_one j,mul_one,baseP,← Category.assoc,e,Category.id_comp,hd] at w
    exact w.symm

#print axioms cut_base
#print axioms product_top

section
variable {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] {b : X ⟶ Spec (.of k)}
  [LocallyOfFiniteType b] (hb : H4.LM.QuasiProjective b) {d : ℕ} (p : X ⟶ projectiveSpace k d)

/-- 各素サイクルで、一般点で非零の座標を選んで切る。その後の全ての
成分で非零の座標が少なくとも一つ減る。平坦性も正則性も要らない。 -/
theorem pulled_excess (r : ℕ) (hr : d < r) (z : CH X 0) :
    (first ((bundle (𝟙 (projectiveSpace k d))).pull p) 0 hb ^ r) z = 0 := by
  classical
  let L := (bundle (𝟙 (projectiveSpace k d))).pull p
  let A := first L 0 hb
  let V := fun i : I d => p ⁻¹ᵁ patch (𝟙 (projectiveSpace k d)) i
  let nz := fun x : X => Finset.univ.filter fun i : I d => x ∈ V i
  have mem (x : X) (i : I d) : i ∈ nz x ↔ x ∈ V i := by simp [nz]
  let s : I d → L.Section := fun i => (sectionAt (𝟙 _) i).pull p
  have u (x : X) (i : I d) : IsUnit ((s i).eqn x) ↔ x ∈ V i := by
    dsimp only [s]
    rw [Frames.Section.pull_eqn,isUnit_map_iff,nonvanishing]
    rfl
  have step (l : ℕ) (x : X) (h : (nz x).card ≤ l) : (A ^ l) (prime 0 x) = 0 := by
    induction l generalizing x with
    | zero =>
      obtain ⟨i,hi⟩ := exists_chart (𝟙 (projectiveSpace k d)) (p x)
      exact False.elim ((Nat.not_lt_of_le h) (Finset.card_pos.mpr ⟨i,(mem x i).mpr hi⟩))
    | succ l ih =>
      obtain ⟨i,hi⟩ := exists_chart (𝟙 (projectiveSpace k d)) (p x)
      have hx := (u x i).mpr hi
      let D := (s i).data x hx
      have a : A (prime 0 x) = cl 0 D.cycle :=
        (first_prime hb L 0 x).trans (L.firstPrime_eq 0 (s i) hx).symm
      rw [pow_succ]
      change (A ^ l) (A (prime 0 x)) = 0
      rw [a,← Finsupp.sum_single D.cycle,Finsupp.sum,map_sum,map_sum]
      apply Finset.sum_eq_zero
      intro y hy
      have nh := Finsupp.mem_support_iff.mp hy
      have rel : y ⋖ x := Classical.byContradiction fun e => nh (D.away e)
      have sub : nz y ⊆ nz x := by
        intro t ht
        exact (mem x t).mpr (rel.1.le.mem_open (V t).isOpen ((mem y t).mp ht))
      have gone : i ∉ nz y := by
        intro hyi
        have one : Ideal.span {D.eqn y} = ⊤ :=
          Ideal.span_singleton_eq_top.mpr ((u y i).mpr ((mem y i).mp hyi))
        exact nh (by rw [D.atPoint rel]; simp [colength,one])
      have lt := Finset.card_lt_card (show nz y ⊂ nz x from
        ⟨sub,fun rev => gone (rev ((mem x i).mpr hi))⟩)
      rw [cl_single,map_zsmul,ih y (by omega),smul_zero]
  have ee : (A ^ r : AddMonoid.End (CH X 0)) = 0 := by
    apply ext_prime
    intro x
    apply step
    exact (Finset.card_le_univ _).trans (by simpa [I] using hr)
  exact DFunLike.congr_fun ee z
end

/-- 左右の次数の和が次元なら、規定の単項式以外は整数 Chow 群ですでに零。 -/
theorem off_diagonal (a b : ℕ) (h : a+b = m+n) (ne : a ≠ m) :
    (leftH k m n ^ a) ((rightH k m n ^ b) (prime 0 (genericPoint (prod k m n)))) = 0 := by
  by_cases hm : m < a
  · exact pulled_excess k (prod_qp k m n) (leftP k m n) a hm _
  · rw [rightH,pulled_excess k (prod_qp k m n) (rightP k m n) b (by omega),map_zero]

#print axioms off_diagonal

/-- 同次の式を実際の超平面作用で計算する。右因子の作用を先に行う。
残る係数は左右の次元が指定する一つだけ。 -/
theorem product_coefficient :
    ∃ x : prod k m n, residueDegree (baseP k m n) x = 1 ∧
      ∀ c : ℕ → ℤ, (∑ i ∈ Finset.range (m+n+1),
        c i • (leftH k m n ^ i) ((rightH k m n ^ (m+n-i))
          (prime 0 (genericPoint (prod k m n))))) = c m • prime 0 x := by
  obtain ⟨x,hx,hd⟩ := product_top k m n
  refine ⟨x,hd,fun c => ?_⟩
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega)),Nat.add_sub_cancel_left,hx]
  intro i hi ne
  rw [Finset.mem_range] at hi
  rw [off_diagonal k m n i (m+n-i) (by omega) ne,smul_zero]

#print axioms flat_power
#print axioms product_coefficient

/-- 上の Chow 類の具体的代表を Spec k にサイクルとして押した値。
任意の代表の順像が同じになるという降下定理とは区別する。 -/
theorem product_cycle (c : ℕ → ℤ) :
    ∃ z : H4.Generic.Cycles.Cycle (prod k m n),
      cl 0 z = (∑ i ∈ Finset.range (m+n+1),
        c i • (leftH k m n ^ i) ((rightH k m n ^ (m+n-i))
          (prime 0 (genericPoint (prod k m n))))) ∧
      ∀ t : Spec (.of k), pushCycle (baseP k m n) z = Finsupp.single t (c m) := by
  obtain ⟨x,hx,e⟩ := product_coefficient k m n
  refine ⟨Finsupp.single x (c m),by rw [cl_single,e],fun t => ?_⟩
  rw [pushCycle_single,hx,Nat.cast_one,one_mul,Subsingleton.elim (baseP k m n x) t]

#print axioms product_cycle

end H4.Work.FlagProbe.Plane
end
