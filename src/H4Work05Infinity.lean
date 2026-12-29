import H4SeedPull

/-!
# 無限遠の射影束を各ファイバーの線形な旗で調べる

係数は整数。開セルの正余次元での消滅と主因子の持ち上げを用い、
各閉部分スキームの一般ファイバー上で指定した有限個の点に帰着する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Frame
namespace H4.Work.T05.Infinity
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {U X B E : Scheme.{0}}

/-- 開部分への制限が消えれば、境界での判定が全体へ延びる。 -/
theorem boundary [AlgebraicGeometry.IsNoetherian X] (j : U ⟶ X) [IsOpenImmersion j]
    (N : AddSubgroup (CH X 0)) (h : ∀ x : X, x ∉ Set.range j → prime 0 x ∈ N)
    (v : CH X 0) (hv : openChow j 0 v = 0) : v ∈ N := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨w,hw,e⟩ := lift_open_relation j 0 (onOpen j z) hv
  have eq : cl 0 (z-w) = cl 0 z := by rw [map_sub,hw,sub_zero]
  change cl 0 z ∈ N
  rw [← eq]
  refine of_primes _ _ fun x hx => h x ?_
  rintro ⟨a,rfl⟩
  exact hx (sub_eq_zero.mpr (DFunLike.congr_fun e a).symm)

/-- H は各セルの一般点を含む。射影 5 空間では 6 セルを取る。 -/
inductive Cells : (X : Scheme.{0}) → Set X → ℕ → Prop
  | empty (X : Scheme.{0}) (H : Set X) [IsEmpty X] : Cells X H 0
  | attach {X U B : Scheme.{0}} {H : Set X} {n : ℕ}
      [AlgebraicGeometry.IsNoetherian X] [IsIntegral U] [IsLocallyNoetherian U]
      (j : U ⟶ X) [IsOpenImmersion j] (b : B ⟶ X) [IsClosedImmersion b]
      (cover : ∀ x : X, x ∉ Set.range j → x ∈ Set.range b)
      (aff : PositiveZero U) (top : j (genericPoint U) ∈ H)
      (rest : Cells B (b ⁻¹' H) n) : Cells X H (n+1)

theorem Cells.primes {n : ℕ} {H : Set X} (cells : Cells X H n)
    (N : AddSubgroup (CH X 0)) (test : ∀ y ∈ H, prime 0 y ∈ N) :
    ∀ x : X, prime 0 x ∈ N := by
  induction cells with
  | empty => exact fun x => isEmptyElim x
  | @attach X U B H n _ _ _ j _ b _ cover aff top rest ih =>
    have edge : ∀ x : X, x ∉ Set.range j → prime 0 x ∈ N := by
      intro x hx
      obtain ⟨a,rfl⟩ := cover x hx
      have e (y : B) : closedPush b 0 (prime 0 y) = prime 0 (b y) :=
        closedPush_single _ _ _ _
      have l := ih (N.comap (closedPush b 0)) (fun y hy => by
        rw [AddSubgroup.mem_comap,e]
        exact test _ hy) a
      rw [AddSubgroup.mem_comap,e] at l
      exact l
    intro x
    by_cases hx : x ∈ Set.range j
    · obtain ⟨a,rfl⟩ := hx
      by_cases ha : a = genericPoint U
      · subst a; exact test _ top
      obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height U a)
      have pos := Order.coheight_pos_of_lt_top (strict_generic ha)
      rw [← hd] at pos
      apply boundary j N edge
      rw [openChow_prime,aff d (by exact_mod_cast pos) _ hd.symm]
    · exact edge x hx

/-- 許された類の、一般ファイバーへの制限。 -/
def reachable (p : E ⟶ X) (N : AddSubgroup (CH E 0)) {D : Scheme.{0}}
    [IsIntegral D] (i : D ⟶ X) [IsClosedImmersion i] :=
  (N.comap ((closedPush (pullback.snd i p) 0).comp (cl 0))).map
    ((cl 0).comp (restrict i p))

theorem from_fibers (p : E ⟶ X) [LocallyOfFiniteType p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian X]
    (N : AddSubgroup (CH E 0)) (n : ℕ)
    (cells : ∀ {D : Scheme.{0}} [IsIntegral D] (i : D ⟶ X) [IsClosedImmersion i],
      ∃ H, Cells (fiber i p) H n ∧ ∀ y ∈ H, prime 0 y ∈ reachable p N i)
    (t : E) : prime 0 t ∈ N := by
  let supp : E → Closeds X := fun y => Closeds.closure {p y}
  induction t using (InvImage.wf supp wellFounded_lt).induction with
  | h t ih =>
    obtain ⟨D,i,hD,hi,hx⟩ := H4.LM.existsIntegralClosure (p t)
    have : AlgebraicGeometry.IsNoetherian D := by
      have := LocallyOfFiniteType.isLocallyNoetherian i
      have := QuasiCompact.compactSpace_of_compactSpace i
      exact ⟨⟩
    let j := pullback.snd i p
    have : AlgebraicGeometry.IsNoetherian (total i p) := by
      have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst i p)
      have := QuasiCompact.compactSpace_of_compactSpace (pullback.fst i p)
      exact ⟨⟩
    have hr : t ∈ Set.range j := by
      unfold j; rw [Scheme.Pullback.range_snd]; exact ⟨_,hx⟩
    obtain ⟨v,hv⟩ := hr
    have hgen : pullback.fst i p v = genericPoint D := by
      apply i.isEmbedding.injective
      rw [← Scheme.Hom.comp_apply,pullback.condition,Scheme.Hom.comp_apply,hx]
      exact congrArg p hv
    obtain ⟨y,rfl⟩ := (mem_range_iff i p v).mpr hgen
    obtain ⟨H,flag,tests⟩ := cells i
    obtain ⟨c,hc,ec⟩ := flag.primes (reachable p N i) tests y
    have he : cl 0 (restrict i p (Finsupp.single (incl i p y) 1)) =
        cl 0 (restrict i p c) := by
      have es : restrict i p (Finsupp.single (incl i p y) 1) = Finsupp.single y (1:ℤ) :=
        onOpen_single (incl i p) y 1
      rw [es]; exact ec.symm
    obtain ⟨z,ez,hz⟩ := lift_relation i p 0 _ _ he
    have eq : prime 0 t = closedPush j 0 (cl 0 c + cl 0 z) := by
      rw [← ez,← hv]
      exact (closedPush_single j 0 _ _).symm
    rw [eq,map_add]
    apply N.add_mem hc
    change cl 0 z ∈ N.comap (closedPush j 0)
    refine of_primes _ _ fun a ha => ?_
    change closedPush j 0 (QuotientAddGroup.mk (Finsupp.single a 1)) ∈ N
    rw [closedPush_single]
    apply ih (j a)
    have sl : p (j a) < p t := by
      change p (pullback.snd i p a) < _
      rw [← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply,← hx]
      exact (closed_lt_iff i).mpr (strict_generic (hz _ ha))
    exact lt_of_le_not_ge (specializes_iff_closure_subset.mp sl.le)
      (fun h => sl.not_ge (specializes_iff_closure_subset.mpr h))

#print axioms from_fibers
end H4.Work.T05.Infinity
end
