import H4A3Projective

/-! # A3・A7　分裂束の Euler 関係

直線束の有限列に対して共通零点のない切断があれば、最高 Chern 作用は
全ての Chow 類を消す。相対超平面束でねじった場合の展開も同時に行う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM (Line Source QuasiProjective source_noetherian)
open H4.LM.Bertini H4.Work.T04.Surface H4.Work.T06
namespace H4.Stacks433.Euler
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] [Infinite k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p]

private theorem mul_apply {G : Type} [AddCommGroup G] (a b : AddMonoid.End G) (z : G) :
    (a*b) z = a (b z) := rfl

section
variable [AlgebraicGeometry.IsNoetherian X] (q : QuasiProjective p)
    {ι : Type} (L : ι → Line X) (s : ι → Values X) (hs : ∀ i, (L i).IsSection (s i))

def word (m : ℤ) (ls : List ι) : AddMonoid.End (CH X m) :=
  (ls.map fun i => first (L i) q m).prod

theorem word_cons (m : ℤ) (i : ι) (ls : List ι) :
    word q L m (i :: ls) = first (L i) q m * word q L m ls := rfl

theorem word_append (m : ℤ) (a b : List ι) :
    word q L m (a ++ b) = word q L m a * word q L m b := by
  rw [word,List.map_append,List.prod_append]; rfl

theorem word_commute (m : ℤ) (i : ι) (ls : List ι) : Commute (first (L i) q m) (word q L m ls) := by
  induction ls with
  | nil => exact Commute.one_right _
  | cons j ls ih =>
    rw [word_cons]
    exact (first_commute q m _ _).mul_right ih

include hs in
/-- 素サイクルの一般点で非零の因子を最初に使い、残る切断だけで帰納する。 -/
theorem empty_at (m : ℤ) (ls : List ι) (x : X)
    (cover : ∀ y : X, y ≤ x → ∃ i ∈ ls, IsUnit (s i y)) :
    word q L m ls (prime m x) = 0 := by
  suffices ∀ d : ℕ, ∀ (l : List ι), l.length ≤ d → ∀ t : X,
      (∀ y : X, y ≤ t → ∃ i ∈ l, IsUnit (s i y)) → word q L m l (prime m t) = 0 from
    this _ ls le_rfl x cover
  intro d
  induction d with
  | zero =>
    intro l hl t hc
    obtain ⟨i,hi,_⟩ := hc t le_rfl
    simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)] at hi
  | succ d ih =>
    intro l hl t hc
    obtain ⟨i,hi,hu⟩ := hc t le_rfl
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
    rw [word_append,word_cons,(word_commute q L m i b).eq,← mul_assoc,← word_append,
      mul_apply,cap_slice q m (hs i) hu]
    apply Low.of_primes (word q L m (a ++ b)).ker
    intro y hy
    have eqn : slice (hs i) t y = coefficient (s i y) t := by
      rw [slice,dif_pos hu,coefficient]
      split
      · exact CutData.atPoint _ ‹_›
      · exact CutData.away _ ‹_›
    have step : y ⋖ t := by
      by_contra hn
      exact hy (eqn.trans (dif_neg hn))
    have bad : ¬ IsUnit (s i y) := fun e => hy (eqn.trans (coefficient_unit e _))
    apply ih (a ++ b) (by simp only [List.length_append,List.length_cons] at hl ⊢; omega) y
    intro z hz
    obtain ⟨j,hj,unit⟩ := hc z (hz.trans step.1.le)
    refine ⟨j,?_,unit⟩
    rw [List.mem_append,List.mem_cons] at hj
    rw [List.mem_append]
    rcases hj with ha|he|hb
    · exact Or.inl ha
    · subst j
      refine (bad ?_).elim
      rw [← Ideal.span_singleton_eq_top,← span_germ (hs i) hz]
      exact Ideal.span_singleton_eq_top.mpr (unit.map (germ hz))
    · exact Or.inr hb

include hs in
theorem no_common_zero (m : ℤ) (ls : List ι)
    (cover : ∀ x : X, ∃ i ∈ ls, IsUnit (s i x)) : word q L m ls = 0 := by
  apply ext_prime
  exact fun x => empty_at q L s hs m ls x fun y _ => cover y
end

section
variable {G D : Type} [AddCommGroup G] [AddCommGroup D]
    (b : AddMonoid.End D) (t : G →+ D) (c : ℕ → AddMonoid.End G)

def evaluate (d : ℕ) (z : G) : D :=
  ∑ j ∈ Finset.range (d+1), (b ^ (d-j)) (t (c j z))

theorem evaluate_cons (u : AddMonoid.End G) (v : AddMonoid.End D)
    (pull : ∀ z, t (u z) = v (t z)) (comm : Commute v b)
    (d : ℕ) (c₀ : c 0 = 1) (top : c (d+1) = 0) (z : G) :
    evaluate b t (addLine c u) (d+1) z = (b+v) (evaluate b t c d z) := by
  have hv (j : ℕ) : (b ^ (d-j)) (t (u (c j z))) = v ((b ^ (d-j)) (t (c j z))) := by
    rw [pull]
    exact DFunLike.congr_fun (comm.pow_right _).eq.symm _
  have hb : (∑ j ∈ Finset.range (d+1), (b ^ (d+1-j)) (t (c j z))) =
      b (evaluate b t c d z) := by
    rw [evaluate,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [show d+1-j = d-j+1 by omega,pow_succ',mul_apply]
  rw [evaluate,Finset.sum_range_succ',AddMonoidHom.add_apply,← hb]
  have eval_add (a a' : AddMonoid.End G) : (a+a') z = a z + a' z := rfl
  simp only [Nat.add_sub_add_right,addLine,eval_add,mul_apply,map_add,
    hv,Finset.sum_add_distrib]
  have eq : ∑ j ∈ Finset.range (d+1), (b ^ (d-j)) (t (c (j+1) z)) +
      (b ^ (d+1)) (t z) = ∑ j ∈ Finset.range (d+1), (b ^ (d+1-j)) (t (c j z)) := by
    have e := Finset.sum_range_succ' (fun j => (b ^ (d+1-j)) (t (c j z))) (d+1)
    rw [Finset.sum_range_succ,top,AddMonoidHom.zero_apply,map_zero,map_zero,add_zero] at e
    simpa only [Nat.add_sub_add_right,Nat.sub_zero,c₀,AddMonoid.End.one_apply] using e.symm
  rw [← eq,evaluate,map_sum]
  simp only [Nat.sub_zero,AddMonoid.End.one_apply]
  abel
end

section
variable [QuasiCompact p] [AlgebraicGeometry.IsNoetherian X]
    (q : QuasiProjective p) (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]
    (h : Line B.Y) {ι : Type} (M : ι → Line X)

def factors (i : ι) := h.tensor ((M i).pull B.f)

omit [QuasiCompact p] [AlgebraicGeometry.IsNoetherian X] [GeometricallyIntegral B.f] in
private theorem line_pull (g : B.Y ⟶ Y) (l : Line Y) (m : ℤ) :
    letI := source_noetherian p B
    c₁ B m (l.pull g) = Work.T04.first ((frames l).pull g) m B.qp := by
  have := source_noetherian p B
  apply ext_prime
  intro z
  unfold c₁ Work.T06.first
  rw [Work.T04.first_prime,Work.T04.first_prime]
  refine Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ _ _
  intro y t hy
  rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,Frames.pull_ratio,ratio,ratio]
  exact congrArg Units.val (map_div (Units.map (g.stalkMap y).hom.toMonoidHom)
    (l.frame (g y) (g y)) (l.frame (g t) (g y)))

omit [QuasiCompact p] in
theorem pull_first (l : Line X) (m : ℤ) (x : CH X m) :
    pullB B m (first l q m x) = c₁ B m (l.pull B.f) (pullB B m x) := by
  have := source_noetherian p B
  rw [line_pull B B.f l m]
  exact Work.T04.flat_first B.f (frames l) m q B.qp x

theorem split_constant (ls : List ι) (m : ℤ) :
    A3.act p m (A3.splitSeries q (ls.map M)) 0 = 1 := by
  rw [← A3.act_one_zero p m]
  apply A3.ext_classes p
  intro d x
  rw [A3.act_on,A3.act_on,A3.split_zero]

theorem expansion (m : ℤ) (ls : List ι) (z : CH X m) :
    letI := source_noetherian p B
    evaluate (c₁ B m h) (pullB B m) (A3.act p m (A3.splitSeries q (ls.map M))) ls.length z =
      word B.qp (factors B h M) m ls (pullB B m z) := by
  have := source_noetherian p B
  induction ls with
  | nil =>
    rw [evaluate,List.length_nil,Finset.sum_range_one,split_constant]
    rfl
  | cons i ls ih =>
    have e : A3.act p m (A3.splitSeries q ((i :: ls).map M)) =
        addLine (A3.act p m (A3.splitSeries q (ls.map M))) (first (M i) q m) :=
      funext (A3.split_cons q (M i) (ls.map M) m)
    have high : A3.act p m (A3.splitSeries q (ls.map M)) (ls.length + 1) = 0 :=
      A3.split_vanish q _ _ (by simp)
    rw [List.length_cons,e,evaluate_cons _ _ _ _ _ (pull_first q B (M i) m)
        (show Commute (c₁ B m ((M i).pull B.f)) (c₁ B m h) from first_commute B.qp m _ _)
        _ (split_constant q M ls m) high,ih,word_cons,mul_apply,factors,first_tensor]
    rfl

/-- O(1) ⊗ π*Lᵢ の六切断に共通零点がなければ、EulerSix は定理になる。 -/
theorem six (ls : List ι) (len : ls.length = 6) (s : ι → Values B.Y)
    (sections : ∀ i, (factors B h M i).IsSection (s i))
    (cover : ∀ x : B.Y, ∃ i ∈ ls, IsUnit (s i x)) :
    EulerSix B h (A3.act p 0 (A3.splitSeries q (ls.map M))) := by
  have := source_noetherian p B
  intro z
  have e := expansion q B h M 0 ls z
  rw [no_common_zero B.qp _ s sections 0 ls cover,AddMonoidHom.zero_apply,evaluate,len] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro j hj
  rw [rankSix]
  split
  · subst j
    rw [split_constant]
    rfl
  · have ht : j ≤ 6 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [if_pos ht]

#print axioms no_common_zero
#print axioms expansion
#print axioms six

open H4.LM.Truncated H4.LM.LogModel

/-- A7 の幾何入力を局所座標、六つの切断、接束の二種類の完全列に帰着する。 -/
def operators [CharZero k] [IsIntegral X]
    (c : Fiber.Charts p B.f (frames h) 5)
    (ls : List ι) (len : ls.length = 6) (s : ι → Values B.Y)
    (sections : ∀ i, (factors B h M i).IsSection (s i))
    (cover : ∀ x : B.Y, ∃ i ∈ ls, IsUnit (s i x))
    (A : Models p) (cuts : CutWhitney A3.projections A) (bundle : BundleWhitney B A A3.projections) :
    Operators (A3.chernData A).terms
      (A3.act p 0 (Stacks.Chow.gradedRightInv (A3.six p (A3.splitSeries q (ls.map M))))) :=
  Fiber.from_charts B h c A _ (six q B h M ls len s sections cover) cuts bundle

#print axioms operators
end

section
open H4.Generic.Cycles.Frame (Op)
open H4.LM.BaseChange
variable [CharZero k] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian X]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (h : Line B.Y)
    (S : Source p) [Smooth S.f] [GeometricallyIntegral S.f]
    (D : Source (S.f ≫ₘ p)) [Smooth D.f] [GeometricallyIntegral D.f]
    {u : D.Y ⟶ B.Y} (sq : IsPullback u D.f B.f S.f)

include sq in
/-- 分裂を与える射影束 S の基底変換で上段も単射になる。 -/
theorem descend {n : ℕ} {l : Line S.Y} (charts : Fiber.Charts p S.f (frames l) n)
    {U : Op X} {V : Op S.Y}
    (move : ∀ i x, pullB S 0 (U i x) = V i (pullB S 0 x))
    (e : letI := source_noetherian p S
         EulerSix D (h.pull u) V) :
    EulerSix B h U := by
  have := source_noetherian p S
  have := source_noetherian p B
  have := source_noetherian (S.f ≫ₘ p) D
  have : IsProper u := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Smooth u := MorphismProperty.of_isPullback sq.flip inferInstance
  have : GeometricallyIntegral u := MorphismProperty.of_isPullback sq.flip inferInstance
  have q : QuasiProjective (u ≫ₘ B.f ≫ₘ p) := by
    rw [← Category.assoc,sq.w,Category.assoc]
    exact D.qp
  have inj : Function.Injective (flatPull u 0) := by
    have left : Function.LeftInverse
        ((properPush u (Work.T03.criterion (B.f ≫ₘ p) u) 0).comp
          (Work.T04.first ((frames l).pull D.f) 0 q ^ n)) (flatPull u 0) :=
      fun z => (Fiber.projection q (charts.base_change (B.f ≫ₘ p) sq.flip) 0 n le_rfl z).trans
        (if_pos rfl)
    exact left.injective
  have square (y : CH X 0) : flatPull u 0 (pullB B 0 y) = pullB D 0 (pullB S 0 y) := by
    obtain ⟨z,rfl⟩ := cl_surj 0 y
    unfold pullB
    simp only [Fiber.flatPull_cl]
    exact congrArg (cl 0) (Work.T10.pull_square u B.f D.f S.f sq.w z)
  intro x
  apply inj
  rw [map_zero,map_sum]
  refine Eq.trans ?_ (e (pullB S 0 x))
  apply Finset.sum_congr rfl
  intro j _
  have rank : pullB S 0 (rankSix U j x) = rankSix V j (pullB S 0 x) := by
    simp only [rankSix]
    split
    · rfl
    · split
      · exact move _ _
      · exact map_zero _
  rw [line_pull D u h 0,← rank]
  have power (r : ℕ) (z : CH B.Y 0) :
      flatPull u 0 ((c₁ B 0 h ^ r) z) =
        (Work.T04.first ((frames h).pull u) 0 D.qp ^ r) (flatPull u 0 z) :=
    Work.T04.flat_power u (frames h) 0 B.qp D.qp r z
  rw [power,square]

#print axioms descend

include sq in
/-- 分裂表示と六切断は S 上でだけ与えればよい。 -/
theorem of_splitting {n : ℕ} {l : Line S.Y} (charts : Fiber.Charts p S.f (frames l) n)
    (a : A3.Series p) {ι : Type} (M : ι → Line S.Y) (ls : List ι) (len : ls.length = 6)
    (split : A3.Splits S 0 a (ls.map M)) (s : ι → Values D.Y)
    (sections : ∀ i, (factors D (h.pull u) M i).IsSection (s i))
    (cover : ∀ x : D.Y, ∃ i ∈ ls, IsUnit (s i x)) :
    EulerSix B h (A3.act p 0 a) := by
  have := source_noetherian p S
  exact descend B h S D sq charts (V := A3.act (S.f ≫ₘ p) 0 (A3.splitSeries S.qp (ls.map M)))
    split (six S.qp D (h.pull u) M ls len s sections cover)

#print axioms of_splitting
end

end H4.Stacks433.Euler
end
