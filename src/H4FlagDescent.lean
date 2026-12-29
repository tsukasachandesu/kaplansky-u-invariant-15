import H4FlatOrder
import H4PrincipalDrop
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! 入射の引き戻しを主因子の生成元上で計算し、固有押し出しと合成する。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.LM.BaseChange
namespace H4.Generic.Cycles.Flag
open Product

set_option maxHeartbeats 1050000
variable {Q F V : Scheme.{0}} (p : F ⟶ Q) [∀ x, IrreducibleSpace (p.fiber x)]

def liftPoint (x : Q) : F := p.fiberι x (genericPoint (p.fiber x))

@[simp] theorem projection (x : Q) : p (liftPoint p x) = x :=
  (p.range_fiberι x).le ⟨_,rfl⟩

theorem lift_inj : Function.Injective (liftPoint p) :=
  Function.LeftInverse.injective (projection p)

variable [Flat p]

theorem generic_preimage (x : Q) :
    IsGenericPoint (liftPoint p x) (p ⁻¹' closure ({x} : Set Q)) := by
  have h := (genericPoint_spec (p.fiber x)).image (p.fiberι x).continuous
  rw [Set.image_univ,p.range_fiberι] at h
  -- 超越的な体拡大にも使えるよう、開写像性を経由しない。
  apply isGenericPoint_iff_specializes.mpr
  intro t
  change liftPoint p x ⤳ t ↔ p t ∈ closure {x}
  rw [← specializes_iff_mem_closure]
  constructor
  · intro e
    simpa only [projection] using e.map p.continuous
  · intro e
    obtain ⟨w,hw,eq⟩ := Flat.generalizingMap p e
    exact (((isGenericPoint_iff_specializes.mp h) w).mpr (subset_closure eq)).trans hw

theorem le_lift (t : F) (x : Q) : t ≤ liftPoint p x ↔ p t ≤ x := by
  exact ((isGenericPoint_iff_specializes.mp (generic_preimage p x)) t).trans
    specializes_iff_mem_closure.symm

theorem lift_lt {y x : Q} (h : y < x) : liftPoint p y < liftPoint p x := by
  refine ⟨(le_lift p _ _).mpr (by rw [projection]; exact h.le), fun e => h.not_ge ?_⟩
  simpa only [projection] using (le_lift p _ _).mp e

theorem adjacent {s t : F} (hs : liftPoint p (p s) = s) (h : t ⋖ s)
    (hne : p s ≠ p t) : liftPoint p (p t) = t ∧ p t ⋖ p s := by
  have lt : p t < p s := ⟨h.1.le.map p.continuous,
    fun e => hne (Specializes.antisymm (h.1.le.map p.continuous) e).eq⟩
  have ht : t ≤ liftPoint p (p t) := (le_lift p _ _).mpr le_rfl
  have he : liftPoint p (p t) = t := by
    by_contra hn
    exact h.2 ⟨ht,fun e => hn (Specializes.antisymm ht e).eq⟩
      (by simpa only [hs] using lift_lt p lt)
  refine ⟨he,lt,?_⟩
  intro y hy hy'
  exact h.2 (show t < liftPoint p y by rw [← he]; exact lift_lt p hy)
    (show liftPoint p y < s by rw [← hs]; exact lift_lt p hy')

/-- 一般点での二つの幾何条件。第一条件は余次元 1 の保存、
第二条件は被約閉包の定義イデアルの平坦基底変換。 -/
structure FiberConditions : Prop where
  covers : ∀ {y x : Q}, y ⋖ x → liftPoint p y ⋖ liftPoint p x
  reduced : ∀ {s t : F}, liftPoint p (p s) = s → liftPoint p (p t) = t →
    ∀ h : s ⤳ t, Extends p h

omit [Flat p] in
theorem FiberConditions.localFiber (a : FiberConditions p)
    {t : F} (ht : liftPoint p (p t) = t) :
    (maximalIdeal _).map (p.stalkMap t).hom = maximalIdeal _ := by
  have e := a.reduced ht ht (specializes_refl t)
  change Ideal.map _ (vanishing (specializes_refl (p t))) = vanishing (specializes_refl t) at e
  simpa [vanishing,germ] using e

variable [AlgebraicGeometry.IsNoetherian F]

theorem pull_eq : pullCycle p = Finsupp.mapDomain.addMonoidHom (liftPoint p) := by
  apply Finsupp.addHom_ext
  intro x n
  rw [pull_single,components_of_generic (generic_preimage p x)]
  change _ = Finsupp.mapDomain _ _
  rw [Finsupp.mapDomain_single,Finsupp.smul_single,zsmul_eq_mul,Int.cast_id,mul_one]

theorem coeff (z : Cycle Q) (t : F) (ht : liftPoint p (p t) = t) :
    pullCycle p z t = z (p t) := by
  rw [pull_eq]
  exact (congrArg (Finsupp.mapDomain (liftPoint p) z) ht.symm).trans
    (Finsupp.mapDomain_apply (lift_inj p) z (p t))

theorem support (z : Cycle Q) (t : F) (h : pullCycle p z t ≠ 0) :
    liftPoint p (p t) = t := by
  rw [pull_eq] at h
  obtain ⟨x,rfl⟩ : t ∈ Set.range (liftPoint p) :=
    Classical.byContradiction fun h' => h (Finsupp.mapDomain_of_notMem_range z t h')
  rw [projection]

/-- 縦の余次元 1 点を含め、引き戻しサイクルそのものが主因子になる。 -/
theorem pull_principal (a : FiberConditions p) (z : Cycle Q) (hz : Principal z) :
    Principal (pullCycle p z) := by
  obtain ⟨x,u,hu,hz,ho⟩ := hz
  obtain ⟨s,rfl,hs⟩ : ∃ s, p s = x ∧ liftPoint p (p s) = s :=
    ⟨liftPoint p x,projection p x,by rw [projection]⟩
  refine ⟨s,(p.stalkMap s).hom u,hu.map _,?_,?_⟩
  · intro t ht
    have he := support p z t ht
    rw [coeff p z t he] at ht
    simpa only [he,hs] using a.covers (hz _ ht)
  · intro t h
    by_cases he : p s = p t
    · have zero : pullCycle p z t = 0 := by
        by_contra hn
        have eq := support p z t hn
        rw [← he, hs] at eq
        exact h.1.ne eq.symm
      rw [zero]
      exact order_vertical p h.1.le he _ hu
    · obtain ⟨ht,hpt⟩ := adjacent p hs h he
      rw [coeff p z t ht]
      exact order_flat p h.1.le (a.reduced hs ht _) (a.localFiber p ht) _ _ (ho _ hpt)

def pullCH (a : FiberConditions p) (c : ℤ) : CH Q c →+ CH F c :=
  QuotientAddGroup.map _ _ (pullCycle p) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z h
    change pullCycle p z ∈ relations F c
    rcases h with h|⟨w,rfl⟩
    · exact AddSubgroup.subset_closure (Or.inl (pull_principal p a z h))
    · exact AddSubgroup.subset_closure (Or.inr ⟨pullCycle p w,map_zsmul _ _ _⟩))

variable (r : F ⟶ V) [IsProper r]

def incidenceCH (a : FiberConditions p) (b : DivisorCriterion r) (c : ℤ) :
    CH Q c →+ CH V c := (properPush r b c).comp (pullCH p a c)

theorem incidence_cl (a : FiberConditions p) (b : DivisorCriterion r) (c : ℤ) (z : Cycle Q) :
    incidenceCH p r a b c (cl c z) = cl c (corr p r z) := rfl

theorem incidence_prime (a : FiberConditions p) (b : DivisorCriterion r) (c : ℤ) (x : Q) :
    incidenceCH p r a b c (prime c x) =
      (residueDegree r (liftPoint p x) : ℤ) • prime c (r (liftPoint p x)) := by
  change properPush r b c (QuotientAddGroup.mk (pullCycle p (Finsupp.single x 1))) = _
  rw [pull_single,components_of_generic (generic_preimage p x),one_smul,properPush_single]
  rfl

theorem incidence_reduce (a : FiberConditions p) (b : DivisorCriterion r) (c : ℤ)
    (w : CH Q 0) :
    incidenceCH p r a b c (reduce c w) = reduce c (incidenceCH p r a b 0 w) := by
  obtain ⟨z,rfl⟩ := cl_surj _ w
  rfl

end H4.Generic.Cycles.Flag
#print axioms H4.Generic.Cycles.Flag.pull_principal
#print axioms H4.Generic.Cycles.Flag.incidenceCH
#print axioms H4.Generic.Cycles.Flag.incidence_prime
end
