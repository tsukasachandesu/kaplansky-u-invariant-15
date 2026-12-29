import H4A3
import H4SurfaceRestriction

/-! # A3　閉点に限らないファイバー上での切断と次数

ファイバーの埋め込みは一般に平坦でも閉埋め込みでもない。
基底点の閉包上に台を持つサイクルについて、同じ基底点の上の成分のみを
取り出し、次元が許す回数まで第一 Chern 作用の順像を計算する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM (QuasiProjective)
open H4.Work.T04
namespace H4.Stacks433.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {X Y T : Scheme.{0}} {f : Y ⟶ X} {x : X} {j : T ⟶ Y}

/-- j の像が一点上のファイバー全体であることを使う。 -/
def Over (f : Y ⟶ X) (x : X) (j : T ⟶ Y) : Prop :=
  ∀ t : Y, t ∈ Set.range j ↔ f t = x

theorem Over.image (a : Over f x j) (t : T) : f (j t) = x :=
  (a _).mp ⟨t,rfl⟩

theorem Over.cov [IsPreimmersion j] (a : Over f x j) {t u : T} :
    j u ⋖ j t ↔ u ⋖ t := by
  have lt {v w : T} : j v < j w ↔ v < w :=
    and_congr j.isEmbedding.toIsInducing.specializes_iff
      (not_congr j.isEmbedding.toIsInducing.specializes_iff)
  constructor
  · exact fun h => ⟨lt.mp h.1,fun _ h₁ h₂ => h.2 (lt.mpr h₁) (lt.mpr h₂)⟩
  · intro h
    refine ⟨lt.mpr h.1,fun y hy ht => ?_⟩
    have e : f y = x := by
      have b : f y ⤳ f (j u) := hy.le.map f.continuous
      have c : f (j t) ⤳ f y := ht.le.map f.continuous
      rw [a.image] at b c
      exact (Specializes.antisymm b c).eq
    obtain ⟨v,rfl⟩ := (a y).mpr e
    exact h.2 (lt.mp hy) (lt.mp ht)

section
variable [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian T]
    [IsPreimmersion j] (a : Over f x j) (L : Frames Y)
include a

theorem on_fiber (t : T) :
    onOpen j (L.frameCycle (j t)) = (L.pull j).frameCycle t := by
  ext u
  change L.frameCycle (j t) (j u) = _
  by_cases h : u ⋖ t
  · rw [Frames.frameAt _ (a.cov.mpr h),Frames.frameAt _ h]
    refine order_unique h.1.le ?_ (ordAt_spec h _)
    rw [Frames.pull_ratio,← open_order]
    exact ordAt_spec (a.cov.mpr h) _
  rw [L.frameAway (mt a.cov.mp h),Frames.frameAway _ h]

omit [AlgebraicGeometry.IsNoetherian T] in
theorem outside (t : Y) (ht : f t ≤ x) (hn : t ∉ Set.range j) :
    onOpen j (L.frameCycle t) = 0 := by
  ext u
  apply L.frameAway
  intro c
  have b : f t ⤳ f (j u) := c.1.le.map f.continuous
  rw [a.image] at b
  exact hn ((a _).mpr (Specializes.antisymm b ht).eq)
end

section
variable {K : Type} [Field K] {s : T ⟶ Spec (.of K)}
    {b : Spec (.of K) ⟶ X} (sq : IsPullback j s f b)
include sq

theorem over_of_square (hb : ∀ u, b u = x) : Over f x j := by
  intro y
  constructor
  · rintro ⟨z,rfl⟩
    rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,hb]
  · intro e
    have hy : y ∈ Set.range (pullback.fst f b) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨genericPoint _,(hb _).trans e.symm⟩
    obtain ⟨z,rfl⟩ := hy
    exact ⟨sq.isoPullback.inv z,by rw [← Scheme.Hom.comp_apply,sq.isoPullback_inv_fst]⟩

theorem degree_of_square [IsPreimmersion b] (z : T) :
    residueDegree f (j z) = residueDegree s z := by
  have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have h := congrArg (fun g => residueDegree g z) sq.w
  rwa [residueDegree_comp,residueDegree_comp,residueDegree_one j,residueDegree_one b,
    one_mul,mul_one] at h
end

private theorem by_support {A : Type} [AddCommGroup A] (F G : H4.Generic.Cycles.Cycle Y →+ A) (z : H4.Generic.Cycles.Cycle Y)
    (h : ∀ y, z y ≠ 0 → F (Finsupp.single y 1) = G (Finsupp.single y 1)) : F z = G z := by
  have e : z = ∑ y ∈ z.support, Finsupp.single y (z y) := (Finsupp.sum_single z).symm
  rw [e,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have b : Finsupp.single y (z y) = z y • Finsupp.single y (1 : ℤ) := by
    rw [Finsupp.smul_single,zsmul_eq_mul,Int.cast_id,mul_one]
  rw [b,map_zsmul,map_zsmul,h y (Finsupp.mem_support_iff.mp hy)]

section
variable {k K : Type} [Field k] [Infinite k] [Field K] [Infinite K]
  {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [IsProper f] [QuasiCompact (f ≫ₘ p)]
  [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian T]
  {s : T ⟶ Spec (.of K)} [IsProper s] [IsPreimmersion j]
  (a : Over f x j) (deg : ∀ z, residueDegree f (j z) = residueDegree s z)
  (q : QuasiProjective (f ≫ₘ p)) (v : QuasiProjective s) (L : Frames Y)

def readDegree (s : T ⟶ Spec (.of K)) [IsProper s] (x : X) : CH T 0 →+ CH X 0 where
  toFun z := cycleDegree s (Work.T03.criterion (𝟙 _) s) z • prime 0 x
  map_zero' := by rw [map_zero,zero_zsmul]
  map_add' := by intros; rw [map_add]; exact add_smul _ _ (prime 0 x)

include a deg in
theorem compare (d : ℕ) (z : H4.Generic.Cycles.Cycle Y)
    (hz : ∀ t, z t ≠ 0 → f t ≤ x ∧ Order.height x + d ≤ Order.height t) :
    properPush f (Work.T03.criterion p f) 0 ((first L 0 q ^ d) (cl 0 z)) =
      readDegree s x ((first (L.pull j) 0 v ^ d) (cl 0 (onOpen j z))) := by
  induction d generalizing z with
  | zero =>
    rw [pow_zero,pow_zero]
    refine by_support ((properPush f (Work.T03.criterion p f) 0).comp (cl 0))
      ((readDegree s x).comp ((cl 0).comp (onOpen j))) z ?_
    intro t ht
    change properPush f (Work.T03.criterion p f) 0 (prime 0 t) = readDegree s x (cl 0 (onOpen j (Finsupp.single t 1)))
    have e : properPush f (Work.T03.criterion p f) 0 (prime 0 t) =
        (residueDegree f t : ℤ) • prime 0 (f t) := properPush_single ..
    rw [e]
    by_cases h : t ∈ Set.range j
    · obtain ⟨u,rfl⟩ := h
      have hdeg : cycleDegree s (Work.T03.criterion (𝟙 _) s) (prime 0 u) =
          (residueDegree s u : ℤ) := (cycleDegree_single s (Work.T03.criterion (𝟙 _) s) u 1).trans (mul_one _)
      rw [onOpen_single,deg,a.image]
      exact congrArg (fun n : ℤ => n • prime 0 x) hdeg.symm
    · have lt : f t < x := ⟨(hz _ ht).1,fun he =>
          h ((a _).mpr (Specializes.antisymm he (hz _ ht).1).eq)⟩
      have hd : residueDegree f t = 0 := by
        by_contra ne
        have hle := Order.height_add_one_le lt
        rw [ResidueHeight.height_image p f t ne] at hle
        have hge := (hz _ ht).2
        rw [Nat.cast_zero,add_zero] at hge
        have fin : Order.height t ≠ ⊤ := by rw [ResidueHeight.tr_point (f ≫ₘ p)]; simp
        exact ((ENat.lt_add_one_iff fin).mpr le_rfl).not_ge (hle.trans hge)
      rw [onOpen_outside j h,map_zero,map_zero,hd,Nat.cast_zero,zero_zsmul]
  | succ d ih =>
    let F := (properPush f (Work.T03.criterion p f) 0).comp ((first L 0 q ^ (d+1)).comp (cl 0))
    let G := (readDegree s x).comp
      ((first (L.pull j) 0 v ^ (d+1)).comp ((cl 0).comp (onOpen j)))
    refine by_support F G z ?_
    intro t ht
    change properPush f (Work.T03.criterion p f) 0 ((first L 0 q ^ (d+1)) (prime 0 t)) =
      readDegree s x ((first (L.pull j) 0 v ^ (d+1)) (cl 0 (onOpen j (Finsupp.single t 1))))
    rw [pow_succ,pow_succ]
    change properPush f (Work.T03.criterion p f) 0 ((first L 0 q ^ d) (first L 0 q (prime 0 t))) =
      readDegree s x ((first (L.pull j) 0 v ^ d) (first (L.pull j) 0 v (cl 0 (onOpen j (Finsupp.single t 1)))))
    rw [first_prime]
    have supp (y : Y) (hy : L.frameCycle t y ≠ 0) :
        f y ≤ x ∧ Order.height x + d ≤ Order.height y := by
      have c : y ⋖ t := by_contra fun e => hy (L.frameAway e)
      refine ⟨(show f y ≤ f t from c.1.le.map f.continuous).trans (hz _ ht).1,?_⟩
      have he := (hz _ ht).2
      rw [Nat.cast_succ,← add_assoc,← Work.T03.step_at (f ≫ₘ p) t y c] at he
      exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp he
    refine (ih _ supp).trans ?_
    by_cases h : t ∈ Set.range j
    · obtain ⟨u,rfl⟩ := h
      rw [on_fiber a,onOpen_single,show cl 0 (Finsupp.single u 1) = prime 0 u from rfl,first_prime]
      rfl
    · rw [outside a L t (hz _ ht).1 h,onOpen_outside j h]
      simp only [map_zero]

#print axioms compare
end
end H4.Stacks433.Fiber
end
