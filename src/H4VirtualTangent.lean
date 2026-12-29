import H4PrincipalProjection
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# 仮想接束 T_Y − f* T_P の Chern 作用

H4SeedInverse と同じ逆級数の構成を法 8 で使う。必要な係数は六次まで。
自然性を満たす作用素の部分環で商を計算する。作用素の可換性は不要。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM.Todd
open PowerSeries
variable {R S : Type*} [Ring R] [Ring S]

def totalSix (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun i => if i = 0 then 1 else if i ≤ 6 then a i else 0

theorem total_constant (a : ℕ → R) : constantCoeff (totalSix a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,totalSix,coeff_mk,if_pos rfl]

def virtualSeries (a b : ℕ → R) : PowerSeries R :=
  totalSix a * (totalSix b).invOfUnit 1

def virtual (a b : ℕ → R) (i : ℕ) : R := coeff i (virtualSeries a b)

theorem whitney (a b : ℕ → R) : virtualSeries a b * totalSix b = totalSix a := by
  rw [virtualSeries,mul_assoc,invOfUnit_mul _ _ (total_constant b),mul_one]

theorem virtual_zero (a b : ℕ → R) : virtual a b 0 = 1 := by
  have e := congrArg (constantCoeff (R := R)) (whitney a b)
  rw [map_mul,total_constant,total_constant,mul_one] at e
  rw [virtual,coeff_zero_eq_constantCoeff_apply]
  exact e

theorem map_totalSix (f : R →+* S) (a : ℕ → R) :
    PowerSeries.map f (totalSix a) = totalSix (f ∘ a) := by
  ext n
  simp only [coeff_map,totalSix,coeff_mk,Function.comp_apply]
  split
  · exact map_one f
  · split <;> simp

theorem map_virtual (f : R →+* S) (a b : ℕ → R) (n : ℕ) :
    f (virtual a b n) = virtual (f ∘ a) (f ∘ b) n := by
  have e := congrArg (PowerSeries.map f) (whitney a b)
  rw [map_mul,map_totalSix,map_totalSix] at e
  have eq : PowerSeries.map f (virtualSeries a b) = virtualSeries (f ∘ a) (f ∘ b) := by
    unfold virtualSeries
    rw [← e,mul_assoc,mul_invOfUnit _ _ (total_constant _),mul_one]
    rfl
  rw [virtual,virtual,← coeff_map,eq]

theorem virtual_natural {A B : Type*} [AddCommGroup A] [AddCommGroup B] (r : A →+ B)
    (a b : ℕ → AddMonoid.End A) (a' b' : ℕ → AddMonoid.End B)
    (ha : ∀ i x, r (a i x) = a' i (r x)) (hb : ∀ i x, r (b i x) = b' i (r x))
    (n : ℕ) (x : A) : r (virtual a b n x) = virtual a' b' n (r x) := by
  let D := compatibleOps r
  let u : ℕ → D := fun i => ⟨(a i,a' i),ha i⟩
  let v : ℕ → D := fun i => ⟨(b i,b' i),hb i⟩
  let f := (RingHom.fst (AddMonoid.End A) (AddMonoid.End B)).comp D.subtype
  let g := (RingHom.snd (AddMonoid.End A) (AddMonoid.End B)).comp D.subtype
  have e : r (f (virtual u v n) x) = g (virtual u v n) (r x) := (virtual u v n).property x
  rw [map_virtual,map_virtual] at e
  exact e

end H4.LM.Todd

namespace H4.LM.Truncated
open Generic Generic.Cycles Generic.Cycles.Product Corrected
variable {k : Type} [Field k] {P X V : Scheme.{0}} {p : P ⟶ Spec (.of k)}
set_option backward.isDefEq.respectTransparency false

/-- 二つの通常の束。添字 0 と 7 以上の作用は参照しない。 -/
structure Tangent (p : P ⟶ Spec (.of k)) where
  domain : ∀ a : Source p, ℕ → AddMonoid.End (CH a.Y 8)
  target : ∀ a : Source p, ℕ → AddMonoid.End (CH a.Y 8)

def Tangent.data [LocallyOfFiniteType p] (D : Tangent p) (N : ProjectionNorm p) :
    ChernData p := N.chern (fun a => Todd.virtual (D.domain a) (D.target a))

section Six
variable {Y U : Scheme.{0}}

def cutSix (a : ℕ → AddMonoid.End (CH Y 8)) (n : ℕ) :=
  if 1 ≤ n ∧ n ≤ 6 then a n else 0

theorem cut_eq (a : ℕ → AddMonoid.End (CH Y 8)) :
    Todd.totalSix (cutSix a) = Todd.totalSix a := by
  ext n
  simp only [Todd.totalSix,PowerSeries.coeff_mk,cutSix]
  split_ifs <;> first | rfl | omega

theorem commute_primes (r : CH Y 8 →+ CH U 8)
    (c : ℕ → AddMonoid.End (CH Y 8)) (e : ℕ → AddMonoid.End (CH U 8))
    (h : ∀ n, 1 ≤ n → n ≤ 6 → ∀ x : Y, r (c n (prime 8 x)) = e n (r (prime 8 x)))
    (n : ℕ) (x : CH Y 8) : r (cutSix c n x) = cutSix e n (r x) := by
  by_cases hn : 1 ≤ n ∧ n ≤ 6
  · have h' : r.comp (c n) = (e n).comp r := ext_prime (h n hn.1 hn.2)
    simp only [cutSix,if_pos hn]
    exact DFunLike.congr_fun h' x
  · simp [cutSix,hn]

end Six

variable [IsIntegral X] (s : X ⟶ Spec (.of k)) (v : V ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [LocallyOfFiniteType v]
    {D : Tangent (pullback.fst s v ≫ s)} {E : Tangent (pullback.fst (eta X ≫ s) v)}

def TangentNatural (D : Tangent (pullback.fst s v ≫ s))
    (E : Tangent (pullback.fst (eta X ≫ s) v)) : Prop :=
  ∀ (a : Source (pullback.fst (eta X ≫ s) v)) (b : Source (pullback.fst s v ≫ s))
    (i : a.Y ⟶ b.Y) [IsPreimmersion i] [Flat i], IsPullback i a.f b.f (incl s v) →
    ∀ n, 1 ≤ n → n ≤ 6 → ∀ x : b.Y,
      Low.openChow i 8 (D.domain b n (prime 8 x)) =
        E.domain a n (Low.openChow i 8 (prime 8 x)) ∧
      Low.openChow i 8 (D.target b n (prime 8 x)) =
        E.target a n (Low.openChow i 8 (prime 8 x))

theorem virtual_cap (N : ProjectionNorm (pullback.fst s v ≫ s))
    (M : ProjectionNorm (pullback.fst (eta X ≫ s) v)) (h : TangentNatural s v D E) :
    NaturalCap s v (D.data N) (E.data M) := by
  intro a b i _ _ sq n _ _ x
  let r := Low.openChow i 8
  have e := Todd.virtual_natural r _ _ _ _
    (commute_primes r (D.domain b) (E.domain a) fun j hj hk t => (h a b i sq j hj hk t).1)
    (commute_primes r (D.target b) (E.target a) fun j hj hk t => (h a b i sq j hj hk t).2)
    n (prime 8 x)
  simp only [Todd.virtual,Todd.virtualSeries,cut_eq] at e
  exact e

theorem virtual_compatible [IsIntegral (total s v)] [IsIntegral (fiber s v)]
    (N : ProjectionNorm (pullback.fst s v ≫ s)) (M : ProjectionNorm (pullback.fst (eta X ≫ s) v))
    (h : TangentNatural s v D E) :
    Compatible (corrected (D.data N).terms) (corrected (E.data M).terms) (incl s v)
      (restrictAll (resCH s v 8)) :=
  corrected_compatible s v _ _ (virtual_cap s v N M h)

#print axioms virtual_compatible
#print axioms Todd.whitney
#print axioms virtual_cap
end H4.LM.Truncated
end
