import H4PrincipalProjection
import H4CycleSquare

/-!
# 主因子のノルム公式を被約閉包の一般点に帰着する

閉埋め込みの像に台を持つ因子を茎の全射性で引き戻す。
次元差が 2 以上なら、順像の消滅は次数の比較だけで従う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM
open Generic Generic.Cycles Generic.Cycles.Product LogModel
variable {k : Type} [Field k] {P T D : Scheme.{0}} {p : P ⟶ Spec (.of k)}

theorem restrict_divisor (i : D ⟶ T) [IsClosedImmersion i] (x : D)
    (u : (LocalRing (i x))ˣ) (z : Z T) (h : DivOf (i x) u z) :
    ∃ w : Z D, DivOf x (pullUnit i x u) w ∧ directImage i w = z := by
  let w := Change.sliceCycles i z
  refine ⟨w, ⟨fun y hy => (H4.LM.closed_covBy_iff i).mp (h.1 (i y) hy), ?_⟩, ?_⟩
  · intro y hy
    exact (hasOrder_stalk_iff i hy.1.le u.val (z (i y))).mp
      (h.2 _ ((H4.LM.closed_covBy_iff i).mpr hy))
  · ext y
    by_cases hy : y ∈ Set.range i
    · obtain ⟨y,rfl⟩ := hy
      rw [directImage_closed_apply]
      rfl
    · rw [directImage_closed_outside i w hy]
      exact (not_ne_iff.mp fun hn => hy (closed_lower i (h.1 y hn).1.le)).symm

/-- 任意の点での検証を、整な閉部分スキームの一般点だけに限定する。 -/
def AtGeneric (f : T ⟶ P) [IsIntegral T] : Prop :=
  ∀ (u : (LocalRing (genericPoint T))ˣ) (z : Z T), DivOf (genericPoint T) u z →
    if Order.height (genericPoint T) = Order.height (f (genericPoint T)) then
      ∃ v : (LocalRing (f (genericPoint T)))ˣ,
        (P.residue _).hom v.val = unitResidueNorm f (genericPoint T) u ∧
        DivOf _ v (directImage f z)
    else directImage f z = 0

theorem principal_of_generic (f : T ⟶ P) [IsProper f]
    (H : ∀ {S : Scheme.{0}} [IsIntegral S] (i : S ⟶ T) [IsClosedImmersion i], AtGeneric (i ≫ f)) :
    PrincipalNorm f := by
  intro x u z hz
  obtain ⟨D,i,hD,hi,rfl⟩ := existsIntegralClosure x
  obtain ⟨w,hw,ew⟩ := restrict_divisor i (genericPoint D) u z hz
  have h := H i (pullUnit i _ u) w hw
  rw [height_closed i _, unitResidueNorm_precomp_closed, directImage_comp,
    AddMonoidHom.comp_apply, ew] at h
  exact h

variable [IsIntegral T]

/-- ノルムは等次元の場合だけ、次数零は相対次元 1 の場合だけを使う。 -/
structure GenericDivisors (f : T ⟶ P) : Prop where
  norm : ∀ (u : kappa (genericPoint T)) (z : Z T), DivisorAt (genericPoint T) u z →
    Order.height (genericPoint T) = Order.height (f (genericPoint T)) →
    DivisorAt (f (genericPoint T)) (residueNorm f (genericPoint T) u) (directImage f z)
  curve : ∀ (u : kappa (genericPoint T)) (z : Z T), DivisorAt (genericPoint T) u z →
    Order.height (f (genericPoint T)) + 1 = Order.height (genericPoint T) →
    fiberDegree f (f (genericPoint T)) z = 0

theorem generic_step (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s] :
    ∀ y : T, y ⋖ genericPoint T → Order.height y + 1 = Order.height (genericPoint T) := by
  intro y h
  have a := Low.height_add s y
  rw [Low.graded_of_finiteType s _ _ h, Curve.generic_height, zero_add] at a
  exact a

theorem GenericDivisors.generic (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    {f : T ⟶ P} [IsProper f] (H : GenericDivisors f) : AtGeneric f := by
  intro u z hz
  have hu := divOf_iff_at.mp hz
  split
  · rename_i e
    exact unit_lift (H.norm _ _ hu e)
  · rename_i ne
    have lt := lt_of_le_of_ne (height_proper_le f _) (Ne.symm ne)
    rw [directImage_of_height_drop f z hz.1 (generic_step s) lt]
    split
    · rename_i e
      rw [H.curve _ _ hu e, Finsupp.single_zero]
    · rfl

def ProjectiveDivisors (p : P ⟶ Spec (.of k)) : Prop :=
  ∀ (n : ℕ) {S : Scheme.{0}} [IsIntegral S] (i : S ⟶ pullback p (projectiveMap k n))
    [IsClosedImmersion i], GenericDivisors (i ≫ pullback.fst p (projectiveMap k n))

theorem ProjectiveDivisors.projection [LocallyOfFiniteType p] (H : ProjectiveDivisors p) :
    ProjectionNorm p := by
  intro n
  have := projectiveMap_proper k n
  apply principal_of_generic
  intro S _ i _
  exact (H n i).generic ((i ≫ pullback.fst p (projectiveMap k n)) ≫ p)

#print axioms restrict_divisor
#print axioms principal_of_generic
#print axioms ProjectiveDivisors.projection
end H4.LM
end
