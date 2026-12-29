import H4Work04Chern
import H4LowCover

/-! # 幾何的整なファイバーを持つ平坦射に沿う第一 Chern 作用
余次元 1 の水平成分では茎での長さを保ち、同じ基底点上の成分では
遷移関数が単元となる。整数サイクル上で等式を得てから商へ降ろす。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag H4.LM.BaseChange
namespace H4.Work.T04
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
  (p : X ⟶ Y) [Flat p] [GeometricallyIntegral p] (L : Frames Y) (m : ℤ)

/-- 任意の素サイクル上での一致。局所有限表示を使わず、純超越拡大にも適用できる。 -/
theorem flat_frame (x : Y) :
    pullCycle p (L.frameCycle x) = (L.pull p).frameCycle (liftPoint p x) := by
  let c := conditions_of_geometricallyReduced p
  obtain ⟨s,rfl,hs⟩ : ∃ s, p s = x ∧ liftPoint p (p s) = s :=
    ⟨liftPoint p x,projection p x,by rw [projection]⟩
  rw [hs]
  ext t
  by_cases h : t ⋖ s
  · by_cases e : p s = p t
    · have zero : pullCycle p (L.frameCycle (p s)) t = 0 := by
        by_contra hn
        have ht := H4.Generic.Cycles.Flag.support p _ t hn
        rw [← e,hs] at ht
        exact h.1.ne ht.symm
      have mem : t ∈ (L.pull p).U s := by
        change p t ∈ L.U (p s)
        rw [e]; exact L.mem _
      rw [zero,Frames.frameAt _ h,Frames.transition_order_zero _ h mem]
    · obtain ⟨ht,hb⟩ := adjacent p hs h e
      rw [H4.Generic.Cycles.Flag.coeff p _ t ht,Frames.frameAt _ hb,Frames.frameAt _ h]
      refine order_unique h.1.le ?_ (ordAt_spec h _)
      rw [Frames.pull_ratio]
      exact order_flat p h.1.le (c.reduced hs ht _) (c.localFiber p ht) _ _
        (ordAt_spec hb _)
  · rw [Frames.frameAway _ h]
    by_contra hn
    have ht := H4.Generic.Cycles.Flag.support p _ t hn
    rw [H4.Generic.Cycles.Flag.coeff p _ t ht] at hn
    exact hn (L.frameAway (fun hh => h (by simpa only [ht,hs] using c.covers hh)))

abbrev flatCH : CH Y m →+ CH X m := pullCH p (conditions_of_geometricallyReduced p) m

theorem flat_prime (x : Y) : flatCH p m (prime m x) = prime m (liftPoint p x) := by
  change cl m (pullCycle p (Finsupp.single x 1)) = _
  rw [pull_eq]
  change cl m (Finsupp.mapDomain _ _) = _
  rw [Finsupp.mapDomain_single]
  rfl

theorem flat_firstPrime (x : Y) :
    flatCH p m (L.firstPrime m x) = (L.pull p).firstPrime m (liftPoint p x) :=
  congrArg (cl m) (flat_frame p L x)

variable {k : Type} [Field k] [Infinite k] {K : Type} [Field K] [Infinite K]
  {q : Y ⟶ Spec (.of k)} [LocallyOfFiniteType q] (b : H4.LM.QuasiProjective q)
  {r : X ⟶ Spec (.of K)} [LocallyOfFiniteType r] (a : H4.LM.QuasiProjective r)

theorem flat_first (z : CH Y m) :
    flatCH p m (first L m b z) = first (L.pull p) m a (flatCH p m z) := by
  have e : (flatCH p m).comp (first L m b) = (first (L.pull p) m a).comp (flatCH p m) := by
    apply ext_prime
    intro x
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,first_prime,flat_prime,first_prime,
      flat_firstPrime]
  exact DFunLike.congr_fun e z

theorem flat_power (d : ℕ) (z : CH Y m) :
    flatCH p m ((first L m b ^ d) z) = (first (L.pull p) m a ^ d) (flatCH p m z) := by
  induction d with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ d ih =>
    rw [pow_succ',pow_succ']
    exact (flat_first p L m b a _).trans (congrArg (first (L.pull p) m a) ih)

#print axioms flat_power
end H4.Work.T04
end
