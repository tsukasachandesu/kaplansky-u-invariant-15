import H4Work09SplitRead
import H4Work10CoordinatesStep

/-! # 通常の基底で読む保存の一段
三成分を別々に仮定せず、通常の Chow 群上の可換な正方形を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Kaplansky
open H4.Generic.Cycles H4.LM H4.LM.Corrected H4.LM.Truncated
open Kap15.LowFlag H4.Initial
namespace H4.Work.T10
open H4.Work.T09
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {Y V P T : Scheme.{0}}

theorem restrict_v (g : CH V 8 →+ CH Y 8) (x : Carrier V) :
    restrictAll g (timesV V x) = timesV Y (restrictAll g x) := by
  change (g 0,g ((-2 : ℤ) • x.1),g ((-2 : ℤ) • x.2.1)) =
    (0,(-2 : ℤ) • g x.1,(-2 : ℤ) • g x.2.1)
  rw [map_zero,map_zsmul,map_zsmul]

theorem ordinary_square (d : Ordinary T) (s : CH Y 8 →+ CH T 8) (x : Carrier Y) :
    Valid (after d s (timesV Y (timesV Y x))) := by
  rw [after_v,restrict_v,probe_square]
  exact ⟨rfl,(show ∀ a : Z8, ((4 : Z8)*a).val % 4 = 0 by decide) _⟩

variable {k K : Type} [Field k] [Field K] [IsIntegral V] [IsIntegral Y]
    {p : V ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)}
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] {u : Terms p} {t : Terms q}

omit [LocallyOfFiniteType q] in
theorem flag_parity (d : Ordinary T) (s : CH Y 8 →+ CH T 8) (γ : (corrected t).M 5) :
    bit (down (T09.coeff d (factor 3) (s γ.val.1))) ≠ 0 ↔
      (tail t (after d s) γ).b % 2 ≠ 0 := by
  rw [tail,after_v]
  exact tail_odd d (restrictAll s γ.val)

omit [LocallyOfFiniteType p] [LocallyOfFiniteType q] in
/-- 既約な滑らかな源の像での条件から補正次数 2 の写像を得る。 -/
theorem maps_two (g : CH V 8 →+ CH Y 8)
    (src : ∀ a : Source p, codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll g ((corrected u).gen a) ∈ (corrected t).M (codim a)) :
    (corrected u).M 2 ≤ ((corrected t).M 2).comap (restrictAll g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,i,hi,h,rfl⟩
  have ha := src a (by omega)
  change restrictAll g (((corrected u).v ^ i) ((corrected u).gen a)) ∈ (corrected t).M 2
  have eq (x : Carrier V) : restrictAll g ((corrected u).v x) =
      (corrected t).v (restrictAll g x) := restrict_v g x
  interval_cases i
  · rw [pow_zero,Module.End.one_apply]
    rwa [show codim a = 2 by omega] at ha
  · rw [pow_one,eq]
    apply (corrected t).v_mem 2
    rwa [show codim a = 2+3 by omega] at ha
  · rw [pow_two,Module.End.mul_apply,eq,eq]
    apply (corrected t).v_mem 2
    apply (corrected t).v_mem (2+3)
    rwa [show codim a = 2+3+3 by omega] at ha

variable (b : Ordinary P) (d : Ordinary T)
    (s : CH V 8 →+ CH P 8) (s' : CH Y 8 →+ CH T 8)
    (g : CH V 8 →+ CH Y 8) (r : CH P 8 →+ CH T 8)

/-- 通常の基底の移送と可換な正方形で stable, coords, vread を同時に満たす。 -/
def ordinary_step (R : Resolution p) (S : Resolution q)
    (base : ∀ x : (corrected u).M 2, Valid (after b s x.val))
    (basis : ∀ i, r (b i) = d i) (square : ∀ y, s' (g y) = r (s y))
    (res : Two V →+ Two Y) (on_two : ∀ y : Two V, (res y).val = g y.val)
    (onto : Function.Surjective res)
    (src : ∀ a : Source p, codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll g ((corrected u).gen a) ∈ (corrected t).M (codim a))
    (ker : (corrected t).Formula S 2)
    (par : ∀ a : Source q, codim a = 5 →
      (T09.coeff d (factor 0) (s' (t a).1)).val % 2 =
      (T09.coeff d (factor 3) (s' (a.degree • Product.prime 8 a.image))).val % 2) :
    Kap15.LowFlag.Reduction (corrected t) (coord u (after b s))
      (twoMap (reduction u)) (coord t (after d s')) res := by
  let ext (x : (corrected u).M 2) : (corrected t).M 2 :=
    ⟨restrictAll g x.val,maps_two g src x.property⟩
  refine step (after d s') (twoMap (reduction u)) res (Equiv.refl _) ext (coord u (after b s))
    ?_ ?_ ?_ (ordinary_square _ _) ?_ (twoMap_onto (reduction u) R) onto ker
  · intro x
    exact (T09.compare b d s s' g r basis square x.val).trans ((valid_iff _).mp (base x)).symm
  · intro a ha
    rw [after_v,valid_v_iff]
    exact par a ha
  · intro x
    rw [after_v,probe_v]
  · intro x
    exact Subtype.ext (on_two (twoMap (reduction u) x)).symm

#print axioms maps_two
#print axioms flag_parity
#print axioms ordinary_step
end H4.Work.T10
end
