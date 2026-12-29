import H4A3Projective

/-! # 第一 Chern 類の差と二つのグラフの係数の消去 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/- ## 射影のグラフ上の第一 Chern 類

二つの局所方程式の組がグラフの生成点で比例し、片方の基底点が
高々一つの余次元 1 の点に限られるとき、その点の係数だけを残す。
グラフを正規と仮定する必要はない。
-/
section
variable {T : Scheme.{0}} {x y : T}

abbrev atField (x : T) := IsLocalRing.residue (LocalRing x)

abbrev atGen (h : x ⤳ y) := (atField x).comp (germ h)

theorem order_eq [AlgebraicGeometry.IsNoetherian T] (h : y ⋖ x)
    {u v : LocalRing x} (hu : IsUnit u) (hv : IsUnit v)
    (e : atField x u = atField x v) : ordAt h hu = ordAt h hv := by
  apply order_unique h.1.le (ordAt_spec h hu)
  apply (order_iff_field _ _ _).2
  rw [show IsLocalRing.residue _ u = IsLocalRing.residue _ v from e]
  exact (order_iff_field _ _ _).1 (ordAt_spec h hv)

def RegularRatio (L M : Cycles.Frames T) (s : kappa x) (h : x ⤳ y) : Prop :=
  ∃ v : (LocalRing y)ˣ, atField x (L.ratioGerm h) * s =
    atField x (M.ratioGerm h) * atGen h v

theorem supported_difference [AlgebraicGeometry.IsNoetherian T]
    (L M : Cycles.Frames T) (m : ℤ) (z : T) {s : kappa x} (hs : s ≠ 0)
    (reg : ∀ y : T, ∀ h : y ⋖ x, y ≠ z → RegularRatio L M s h.1.le) :
    ∃ n : ℤ, L.firstPrime m x - M.firstPrime m x = n • prime m z := by
  classical
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective s
  have iu : IsUnit u := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (hu ▸ hs)
  obtain ⟨d,hd,ho⟩ := finiteDivisors_of_noetherian T x u iu
  have pd : Principal d := ⟨x,u,iu,hd,ho⟩
  let c := L.frameCycle x + d - M.frameCycle x
  have eq : c = Finsupp.single z (c z) := by
    ext y
    by_cases hy : y = z
    · subst y
      rw [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hy]
    dsimp only [c]
    rw [Finsupp.sub_apply,Finsupp.add_apply]
    by_cases h : y ⋖ x
    · obtain ⟨v,hv⟩ := reg y h hy
      have iv := v.isUnit.map (germ h.1.le)
      have e := order_eq h ((L.ratioUnit h.1.le).mul iu)
        ((M.ratioUnit h.1.le).mul iv) (by
          rw [map_mul,map_mul,show atField x u = s from hu]
          exact hv)
      rw [ordAt_mul h (L.ratioUnit h.1.le) iu,ordAt_mul h (M.ratioUnit h.1.le) iv,
        ordAt_zero h iv v v.isUnit rfl,add_zero] at e
      rw [L.frameAt h,M.frameAt h,order_unique _ (ho y h) (ordAt_spec h iu),e,sub_self]
    · rw [L.frameAway h,M.frameAway h,not_ne_iff.mp (mt (hd y) h),add_zero,sub_self]
  refine ⟨c z,?_⟩
  have ec := congrArg (cl m) eq
  rw [cl_single] at ec
  dsimp only [c] at ec
  rw [map_sub,map_add,cl_principal m pd,add_zero] at ec
  exact ec

/-- 生成点での消滅は特殊化で保たれる。 -/
theorem zero_of_gen (h : x ⤳ y) {u : LocalRing y} (hu : atGen h u = 0) :
    atField y u = 0 := by
  by_contra he
  exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp he |>.map (atGen h)).ne_zero hu

theorem eq_of_gen (h : x ⤳ y) {u v : LocalRing y} (e : atGen h u = atGen h v) :
    atField y u = atField y v := by
  rw [← sub_eq_zero,← map_sub]
  exact zero_of_gen h (by rw [map_sub,e,sub_self])

theorem ratio_ne (L : Cycles.Frames T) (h : x ⤳ y) :
    atField x (L.ratioGerm h) ≠ 0 :=
  (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (L.ratioUnit h)

def Matches (L M : Cycles.Frames T) (s : kappa x) (h : x ⤳ y)
    (a b : LocalRing y) : Prop :=
  atField x (M.ratioGerm h) * atGen h a =
    atField x (L.ratioGerm h) * s * atGen h b

/-- 二組の対応する成分のうち、左右の組がそれぞれ単元を持てばよい。 -/
theorem regular_of_matches {L M : Cycles.Frames T} {s : kappa x} {h : x ⤳ y}
    {a b c d : LocalRing y} (ha : IsUnit a) (hd : IsUnit d)
    (e : Matches L M s h a b) (f : Matches L M s h c d) :
    RegularRatio L M s h := by
  have ec : atGen h (a*d) = atGen h (c*b) := by
    apply mul_left_cancel₀ (ratio_ne M h)
    rw [map_mul,map_mul,← mul_assoc,e,← mul_assoc (atField x _),f,mul_right_comm]
  have ec' := eq_of_gen h ec
  rw [map_mul,map_mul] at ec'
  have hb : IsUnit b := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
    intro he
    exact (ha.mul hd |>.map (atField y)).ne_zero (by rw [map_mul,ec',he,mul_zero]))
  refine ⟨ha.unit * hb.unit⁻¹,?_⟩
  apply mul_right_cancel₀ (hb.map (atGen h)).ne_zero
  rw [← e,mul_assoc (atField x (M.ratioGerm h)) (atGen h _),← map_mul,
    Units.val_mul,mul_assoc,show (hb.unit⁻¹ : (LocalRing y)ˣ).val * b = 1 from
      hb.unit.inv_val,mul_one,ha.unit_spec]

end

/- ## 二つのグラフから Segre 作用を比較するための計算

例外因子の係数は、最高次の超平面交叉の順像で消去する。
Chow 群の元による除算や、ねじれがないという仮定は使わない。
-/
section
section
variable {E F : Type} [AddCommGroup E] [AddCommGroup F]

theorem power_difference (L M : AddMonoid.End E) (c : Commute L M) (n : ℕ) (x : E) :
    (L ^ n) x - (M ^ n) x =
      ∑ i ∈ Finset.range n, (M ^ i) ((L ^ (n-1-i)) (L x - M x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,AddMonoid.End.one_apply]
    have e : (L ^ (n+1)) x - (M ^ (n+1)) x =
        L ((L ^ n) x - (M ^ n) x) + (M ^ n) (L x - M x) := by
      have h : L ((M ^ n) x) = (M ^ n) (L x) :=
        DFunLike.congr_fun (c.pow_right n).eq x
      rw [map_sub,map_sub,h,sub_add_sub_cancel,pow_succ' L,pow_succ M]
      rfl
    rw [e,ih,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have h (a : E) : L ((M ^ i) a) = (M ^ i) (L a) := DFunLike.congr_fun (c.pow_right i).eq a
    rw [h,show n-i = n-1-i+1 by omega,pow_succ' L]
    rfl

/-- 一つ目の射影の順像。例外因子上で二つの作用を計算する。 -/
theorem graph_sum (L M : AddMonoid.End E) (c : Commute L M) (f : E →+ F)
    (x u : E) (k : ℤ) (div : L x - M x = k • u)
    (zero : ∀ n : ℕ, f ((M ^ n) x) = 0) (n : ℕ) :
    f ((L ^ n) x) = k • ∑ i ∈ Finset.range n, f ((M ^ i) ((L ^ (n-1-i)) u)) := by
  have e := congrArg f (power_difference L M c n x)
  rw [map_sub,zero,sub_zero,div,map_sum] at e
  simpa only [map_zsmul,Finset.smul_sum] using e

/-- 二つ目の射影では、対角上で差の作用が消える。 -/
theorem graph_last (L M : AddMonoid.End E) (c : Commute L M) (f : E →+ F)
    (x u : E) (k : ℤ) (div : L x - M x = k • u)
    (zero : ∀ n : ℕ, f ((M ^ n) x) = 0) (diag : L u = 0) (n : ℕ) :
    f ((L ^ (n+1)) x) = k • f ((M ^ n) u) := by
  rw [graph_sum L M c f x u k div zero,Finset.sum_range_succ,Nat.add_sub_cancel,
    Nat.sub_self,pow_zero,AddMonoid.End.one_apply,Finset.sum_eq_zero,zero_add]
  intro i hi
  have hi' := Finset.mem_range.1 hi
  rw [show n-i = n-1-i+1 by omega,pow_succ L]
  change f ((M ^ i) ((L ^ (n-1-i)) (L u))) = 0
  rw [diag,map_zero,map_zero,map_zero]

end

section
variable {E : Type} [AddCommGroup E]

def Normalized (A : ℕ → AddMonoid.End E) (m : ℕ) : Prop :=
  (∀ i, i < m → ∀ x, A i x = 0) ∧ (∀ x, A m x = x)

def convolution (A R : ℕ → AddMonoid.End E) (m r n : ℕ) : AddMonoid.End E :=
  ∑ i ∈ Finset.range (n+1), A (m+i) * R (r+(n-i))

theorem convolution_apply (A R : ℕ → AddMonoid.End E) (m r n : ℕ) (x : E) :
    convolution A R m r n x =
      ∑ i ∈ Finset.range (n+1), A (m+i) (R (r+(n-i)) x) := by
  unfold convolution
  induction Finset.range (n+1) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,AddMonoidHom.add_apply,ih]
    rfl

theorem trim_convolution {A R : ℕ → AddMonoid.End E} {m r : ℕ}
    (ha : Normalized A m) (hb : Normalized R r) (hr : 0 < r) (n : ℕ) (x : E) :
    (∑ i ∈ Finset.range (m+r+n), A i (R (m+r+n-1-i+1) x)) = convolution A R m r n x := by
  rw [convolution_apply,show m+r+n = m+(n+1+(r-1)) by omega,Finset.sum_range_add,
    Finset.sum_eq_zero,zero_add,Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range (r-1)),add_zero]
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.1 hi
    rw [show m+(n+1+(r-1))-1-(m+i)+1 = r+(n-i) by omega]
  · intro i hi
    have := Finset.mem_range.1 hi
    rw [hb.1 _ (by omega),map_zero]
  · intro i hi
    exact ha.1 i (Finset.mem_range.1 hi) _

/-- 係数の消去は各素サイクルごとに行える。 -/
theorem compare_graphs {A R D : ℕ → AddMonoid.End E} {m r : ℕ}
    (ha : Normalized A m) (hr' : Normalized R r) (hd : Normalized D (m+r)) (hr : 0 < r)
    (x : E) (w : ℕ → E) (a b : ℤ)
    (first : ∀ n, D n x = a • ∑ i ∈ Finset.range n, A i (w (n-1-i)))
    (second : ∀ n, R (n+1) x = b • w n)
    (top : ∃ c : ℤ, c • x = w (r-1)) (n : ℕ) :
    D (m+r+n) x = convolution A R m r n x := by
  have key (i : ℕ) : b • D (m+r+i) x = a • convolution A R m r i x := by
    rw [first,smul_comm,Finset.smul_sum,← trim_convolution ha hr' hr]
    simp only [← map_zsmul,← second]
  have ba := key 0
  rw [Nat.add_zero,hd.2,convolution_apply,Finset.sum_range_one,Nat.add_zero,ha.2,
    Nat.sub_zero,Nat.add_zero,hr'.2] at ba
  obtain ⟨c,hc⟩ := top
  have bc : b • c • x = x := by
    rw [hc,← second,Nat.sub_add_cancel hr,hr'.2]
  calc
    D (m+r+n) x = c • b • D (m+r+n) x := by
      rw [smul_comm c,← map_zsmul,← map_zsmul,bc]
    _ = c • a • convolution A R m r n x := by rw [key n]
    _ = convolution A R m r n x := by
      rw [← map_zsmul,← ba,← map_zsmul,smul_comm c,bc]

end

section
variable {k : Type} [Field k] {X Y : Scheme.{0}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p]

include p in
theorem finite_height (x : X) : Order.height x < ⊤ := by
  rw [ResidueHeight.tr_point p]
  simp

include p in
theorem same_height {x z : X} (le : x ≤ z) (he : Order.height z ≤ Order.height x) :
    x = z := by
  by_contra hn
  have lt : x < z :=
    ⟨le,fun back => hn (Specializes.antisymm (show x ⤳ z from back) le).eq⟩
  exact (Order.height_strictMono lt (finite_height p x)).not_ge he

variable [Infinite k] (f : Y ⟶ X) [IsProper f] [AlgebraicGeometry.IsNoetherian Y]

/-- 次元を指定して、閉包内での超平面切断の台を保つ。 -/
theorem cut_mem (q : QuasiProjective (f ≫ₘ p)) (L : Line Y) (m : ℤ)
    (S : AddSubgroup (CH Y m)) (j : ℕ) (b : Y)
    (h : ∀ y : Y, y ≤ b → Order.height y + j = Order.height b → prime m y ∈ S) :
    (first L q m ^ j) (prime m b) ∈ S := by
  induction j generalizing b with
  | zero => exact h b le_rfl (by simp)
  | succ j ih =>
    rw [pow_succ]
    change (first L q m ^ j) (Work.T04.first (frames L) m q (prime m b)) ∈ S
    rw [Work.T04.first_prime]
    apply Low.of_primes (S.comap (first L q m ^ j)) ((frames L).frameCycle b)
    intro y hy
    have cov : y ⋖ b := by
      by_contra hn
      exact hy ((frames L).frameAway hn)
    apply ih
    intro z le hz
    refine h z (le.trans cov.1.le) ?_
    rw [Nat.cast_succ,← add_assoc,hz,Work.T03.step_at (f ≫ₘ p) b y cov]

theorem push_at_height (q : QuasiProjective (f ≫ₘ p)) (L : Line Y) (m : ℤ)
    (d : DivisorCriterion f) (j : ℕ) (b : Y) (x : X)
    (e : f b = x) (ht : Order.height x + j ≤ Order.height b) :
    ∃ c : ℤ, c • prime m x = properPush f d m ((first L q m ^ j) (prime m b)) := by
  rw [← AddSubgroup.mem_zmultiples_iff]
  apply cut_mem p f q L m ((AddSubgroup.zmultiples (prime m x)).comap (properPush f d m))
  intro y le hy
  rw [AddSubgroup.mem_comap,show properPush f d m (prime m y) =
    (residueDegree f y : ℤ) • prime m (f y) from properPush_single _ _ _ _]
  by_cases hn : residueDegree f y = 0
  · simp [hn]
  have fy : f y ≤ x := e ▸ (show b ⤳ y from le).map f.continuous
  have fe := same_height p fy (by
    rw [ResidueHeight.height_image p f y hn]
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top j)).mp (ht.trans hy.ge))
  rw [fe,AddSubgroup.mem_zmultiples_iff]
  exact ⟨_,rfl⟩

end

end

end H4.Stacks433.EulerGeometry
