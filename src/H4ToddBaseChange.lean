import H4CycleSquare
import H4OpenChow
import H4Truncated
import H4Todd

/-!
# 補正順像の t, t² 成分と一般ファイバー

TauCeti の flatPullback_properPushforward と StacksFrontier の
PowerSumBaseChange の分け方に従い、固有順像と Chern 作用を別々に扱う。
一般点への制限には有限型性を要求しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.Generic.Cycles.Change
open Low Product
variable {A B U V : Scheme.{0}} {i : U ⟶ A} {j : V ⟶ B}
    {f : A ⟶ B} {g : U ⟶ V} [IsPreimmersion i] [Flat i] [IsPreimmersion j] [Flat j]

/-- 上の空間での主因子の降下から、任意の平坦前埋め込み後の降下を得る。 -/
theorem divisor_baseChange [AlgebraicGeometry.IsNoetherian A]
    (sq : IsPullback i g f j) (hf : DivisorCriterion f) : DivisorCriterion g := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := lift_open_principal i z hz
  have he : onOpen j (pushCycle f w) = pushCycle g (onOpen i w) := cartesian sq w
  rw [← he]
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change openChow j 0 (cl 0 (pushCycle f w)) = 0
  rw [show cl 0 (pushCycle f w) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (hf w hw),
    map_zero]

theorem proper_open [IsProper f] [IsProper g] (sq : IsPullback i g f j)
    (hf : DivisorCriterion f) (hg : DivisorCriterion g) (m : ℤ) (z : CH A m) :
    openChow j m (properPush f hf m z) = properPush g hg m (openChow i m z) := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective z
  exact congrArg (cl m) (cartesian sq w)
end H4.Generic.Cycles.Change

namespace H4.LM.Truncated
open Generic Generic.Cycles Generic.Cycles.Product Corrected
variable {k : Type} [Field k] {P X V : Scheme.{0}} {p : P ⟶ Spec (.of k)}
set_option backward.isDefEq.respectTransparency false

/-- 入力は通常の固有順像の降下と T_f の Chern 作用。 -/
structure ChernData (p : P ⟶ Spec (.of k)) where
  descend : ∀ a : Source p, DivisorCriterion a.f
  cap : ∀ a : Source p, ℕ → AddMonoid.End (CH a.Y 8)

def ChernData.terms (D : ChernData p) : Terms p := fun a =>
  let z := prime 8 (genericPoint a.Y)
  let push := properPush a.f (D.descend a) 8
  (push (Todd.t (D.cap a) z),push (Todd.t2 (D.cap a) z))

theorem fundamental_open {U Y : Scheme.{0}} [IsIntegral U] [IsIntegral Y]
    (i : U ⟶ Y) [IsPreimmersion i] [Flat i] (m : ℤ) :
    Low.openChow i m (prime m (genericPoint Y)) = prime m (genericPoint U) := by
  have := flatDominant i
  simpa only [generic_image] using Low.openChow_prime i m (genericPoint U)

variable [IsIntegral X] (s : X ⟶ Spec (.of k)) (v : V ⟶ Spec (.of k))
    (D : ChernData (pullback.fst s v ≫ s)) (E : ChernData (pullback.fst (eta X ≫ s) v))

/-- 必要なのは c₁,…,c₆ の作用の素サイクル上での自然性だけ。 -/
def NaturalCap : Prop :=
  ∀ (a : Source (pullback.fst (eta X ≫ s) v)) (b : Source (pullback.fst s v ≫ s))
    (i : a.Y ⟶ b.Y) [IsPreimmersion i] [Flat i], IsPullback i a.f b.f (incl s v) →
    ∀ n, 1 ≤ n → n ≤ 6 → ∀ x : b.Y,
      Low.openChow i 8 (D.cap b n (prime 8 x)) = E.cap a n (Low.openChow i 8 (prime 8 x))

private theorem commute_six {U Y : Scheme.{0}} (r : CH Y 8 →+ CH U 8)
    (c : ℕ → AddMonoid.End (CH Y 8)) (e : ℕ → AddMonoid.End (CH U 8))
    (h : ∀ n, 1 ≤ n → n ≤ 6 → ∀ x : Y,
      r (c n (prime 8 x)) = e n (r (prime 8 x))) (z : CH Y 8) :
    r (Todd.t c z) = Todd.t e (r z) ∧ r (Todd.t2 c z) = Todd.t2 e (r z) := by
  let a (n : ℕ) := if 1 ≤ n ∧ n ≤ 6 then c n else 0
  let b (n : ℕ) := if 1 ≤ n ∧ n ≤ 6 then e n else 0
  have eq (n : ℕ) (x : CH Y 8) : r (a n x) = b n (r x) := by
    by_cases hn : 1 ≤ n ∧ n ≤ 6
    · have h' : r.comp (c n) = (e n).comp r := ext_prime (h n hn.1 hn.2)
      simp only [a,b,if_pos hn]
      exact DFunLike.congr_fun h' x
    · simp [a,b,hn]
  exact Todd.commute r a b eq z

theorem terms_baseChange (h : NaturalCap s v D E)
    (a : Source (pullback.fst (eta X ≫ s) v)) (b : Source (pullback.fst s v ≫ s))
    (i : a.Y ⟶ b.Y) (sq : IsPullback i a.f b.f (incl s v)) :
    (resCH s v 8 (D.terms b).1,resCH s v 8 (D.terms b).2) = E.terms a := by
  have hi := productSquare s v
  have : Flat (eta X) := flatStalk X (genericPoint X)
  have : Flat (incl s v) := by rw [← hi.isoPullback_hom_fst]; infer_instance
  have : Flat i := by rw [← sq.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion i := by rw [← sq.isoPullback_hom_fst]; infer_instance
  have e := commute_six (Low.openChow i 8) (D.cap b) (E.cap a) (h a b i sq)
    (prime 8 (genericPoint b.Y))
  rw [fundamental_open] at e
  have push (z : CH b.Y 8) :
      resCH s v 8 (properPush b.f (D.descend b) 8 z) =
        properPush a.f (E.descend a) 8 (Low.openChow i 8 z) :=
    Change.proper_open sq (D.descend b) (E.descend a) 8 z
  simp only [ChernData.terms,push,e.1,e.2]

theorem corrected_compatible [LocallyOfFiniteType s] [LocallyOfFiniteType v]
    [IsIntegral (total s v)] [IsIntegral (fiber s v)] (h : NaturalCap s v D E) :
    Compatible (corrected D.terms) (corrected E.terms) (incl s v)
      (restrictAll (resCH s v 8)) :=
  compatible s v D.terms E.terms (terms_baseChange s v D E h)

#print axioms Change.divisor_baseChange
#print axioms terms_baseChange
#print axioms corrected_compatible
end H4.LM.Truncated
end
