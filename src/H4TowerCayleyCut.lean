import H4TowerCayleySixteen
import H4SeedFrames

/-! # 動かした直線と全等方部分空間の直交条件で切った類の次数

直交条件の台への移動には開集合の関係式の持ち上げを一度だけ使う。
次数が零になる非閉点での条件は不要。
-/
noncomputable section
namespace H4.Tower.Cayley
open Kap15.Line Cardinal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

open Kap15 Kap15.Nine H4.Generic.Cycles H4.Generic.Cycles.Product
open AlgebraicGeometry CategoryTheory H4.Work.T09.IndexDegree
open Low

/-- 変換前の直線と枠が、超越次数 n 以下の同じ体で定義されている点。 -/
def Meets (n : ℕ) (s : Fin r → F) (g : FieldOf F r →+* L) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Algebra F L)
    (p : FieldOf F r →ₐ[F] L) (j : E →ₐ[F] L)
    (u : Fin n → Fin r → E) (x : Fin r → E),
    p.toRingHom = g ∧ Algebra.trdeg F E ≤ ↑n ∧ LinearIndependent E u ∧
    (∀ i k, Subform.B (algebraMap F E ∘ s) (u i) (u k) = 0) ∧
    x ≠ 0 ∧ Diag (algebraMap F E ∘ s) x = 0 ∧
    ∀ i, Subform.B (algebraMap F L ∘ s)
       (move (algebraMap F L ∘ s) (p ∘ parameter F r) (j ∘ x)) (j ∘ u i) = 0

theorem degree_off {X U : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Spec (.of F)) [IsProper f] (desc : DivisorCriterion f)
    (i : U ⟶ X) [IsOpenImmersion i] (m : ℤ)
    (hd : ∀ x : X, IsClosed ({x} : Set X) → x ∉ Set.range i →
      m ∣ (fieldDegree (atPoint f x) : ℤ)) (a : CH X 0) (ha : openChow i 0 a = 0) :
    m ∣ cycleDegree f desc a := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨w,hw,he⟩ := lift_open_relation i 0 (onOpen i z) ha
  change m ∣ cycleDegree f desc (cl 0 z)
  rw [← sub_zero (cl 0 z), ← hw, ← map_sub]
  change m ∣ cycleDegree f desc (QuotientAddGroup.mk (z-w))
  rw [cycleDegree_sum]
  apply Finset.dvd_sum
  intro x hx
  apply dvd_mul_of_dvd_left
  by_cases h : 0 < residueDegree f x
  · rw [← point_degree]
    apply hd x ((residueDegree_pos_iff_closed f x).mp h)
    rintro ⟨y,rfl⟩
    have eq : w (i y) = z (i y) := DFunLike.congr_fun he y
    exact (Finsupp.mem_support_iff.mp hx) (by rw [Finsupp.sub_apply, eq,sub_self])
  · rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero]
    exact dvd_zero _

theorem meets_degree [CharZero F] {a : Fin 9 → F} {b : Fin 10 → F}
    {q : Fin 15 → F} {s : Fin 16 → F}
    (hq : ∀ i, q i ≠ 0) (hs : ∀ i, s i ≠ 0) (ha : ∀ i, a i ≠ 0)
    (sq : SplitsThree (m := 8) q a) (ss : SplitsThree (m := 9) s b)
    (hd : IsSquare (-(∏ i, b i))) (h : NoZeroDivisors (NineAlg a))
    (e : (Diag a).Isometry (Diag b))
    {g : FieldOf F 16 →+* L} (hg : Meets 6 s g) : 16 ∣ fieldDegree g := by
  obtain ⟨E,_,_,_,p,j,u,x,rfl,htr,hi,ho,hx,hz,hp⟩ := hg
  exact sixteen hq hs ha sq ss hd h e p j (by simpa using htr) hi ho hx hz hp

#print axioms degree_off
#print axioms meets_degree
end H4.Tower.Cayley
end
