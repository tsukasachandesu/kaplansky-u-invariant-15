import H4Work06ToddBase
import H4Work06ToddProjection
import H4FlagFlatChern

/-!
# 接束の射影化と Segre 作用

標的 X の微分形式を g に沿って引き戻す。O ⊕ g*Ωₓ から直線束への
全射を表す模型があれば、その O(1) だけで g*Tₓ の Chern 作用を定義する。
自明な直線を加えるので X が零次元でも同じ定義を使える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM (source_noetherian)
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
  {W : Source p} {l : Line W.Y} {ds : Pieces p W}

open H4.LM H4.LM.Truncated H4.LM.Corrected
open _root_.Kaplansky.Twist

open Hironaka
set_option backward.isDefEq.respectTransparency.types false

section
variable {X T Z : Scheme.{0}} (s : X ⟶ Spec (.of k)) (g : T ⟶ X)

/-- g*Tₓ の t における茎。 -/
abbrev vector (t : T) :=
  letI := stalkAlgebra k s (g t)
  letI := (g.stalkMap t).hom.toAlgebra
  Module.Dual (LocalRing t) (Forms k (LocalRing (g t)) (LocalRing t))

def evaluate (d : ∀ t : T, vector s g t) (U : X.Opens) (a : Γ(X,U))
    (t : T) (ht : g t ∈ U) : LocalRing t :=
  letI := stalkAlgebra k s (g t)
  letI := (g.stalkMap t).hom.toAlgebra
  d t (df k (LocalRing t) (X.presheaf.germ U (g t) ht a))

/-- O ⊕ g*Ωₓ ↠ L。d の正則性は局所関数の微分を評価して調べる。 -/
structure Direction (L : Line T) where
  scalar : ∀ t : T, LocalRing t
  regular : L.IsSection scalar
  d : ∀ t : T, vector s g t
  localForm : ∀ (U : X.Opens) (a : Γ(X,U)) (t : T) (_ : g t ∈ U),
    ∃ (V : T.Opens) (_ : t ∈ V) (e : V ≤ g ⁻¹ᵁ U) (b : Γ(T,V)),
      ∀ z (hz : z ∈ V), T.presheaf.germ V z hz b =
        evaluate s g d U a z (e hz) * ((L.frame t z)⁻¹).val
  onto : ∀ t : T, IsUnit (scalar t) ∨
    ∃ (U : X.Opens) (a : Γ(X,U)) (ht : g t ∈ U), IsUnit (evaluate s g d U a t ht)

/-- 同じ商直線を表す条件。局所座標の取替えは単元倍だけ許す。 -/
def represents (i : P ⟶ X) (π : Z ⟶ P) (H : Line Z)
    (q : Direction s (π ≫ i) H) : Prop :=
  ∀ (Y : Scheme.{0}) (f : Y ⟶ P) (L : Line Y) (v : Direction s (f ≫ i) L),
    ∃! u : Y ⟶ Z, (u ≫ π) = f ∧ ∀ y : Y, ∃ c : (LocalRing y)ˣ,
      v.scalar y = c.val * u.stalkMap y (q.scalar (u y)) ∧
      ∀ (U : X.Opens) (a : Γ(X,U)) (hy : (f ≫ i) y ∈ U) (hu : (π ≫ i) (u y) ∈ U),
        evaluate s _ v.d U a y hy =
          c.val * u.stalkMap y (evaluate s _ q.d U a (u y) hu)

/-- 幾何データのみ。Chow 作用は指定しない。 -/
structure Projectivization (p : P ⟶ Spec (.of k)) (i : P ⟶ X) where
  space : Source p
  [smooth : Smooth space.f]
  [integral : GeometricallyIntegral space.f]
  hyperplane : Line space.Y
  quotient : Direction s (space.f ≫ i) hyperplane
  universal : represents s i space.f hyperplane quotient

attribute [instance] Projectivization.smooth Projectivization.integral
end

variable [Infinite k]

section
variable [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian P] (B : Source p) [Smooth B.f]
  [GeometricallyIntegral B.f] (n : PrincipalNorm B.f) (h : Line B.Y)

def moment (d : ℕ) : AddMonoid.End (CH P 8) :=
  (properPush B.f (proper_criterion B n.norm n.curve) 8).comp
    ((c₁ B 8 h ^ d).comp (pullB B 8))

variable (qp : QuasiProjective p)

theorem pull_line (l : Line P) (x : CH P 8) :
    pullB B 8 (first l qp 8 x) = c₁ B 8 (l.pull B.f) (pullB B 8 x) := by
  have := source_noetherian p B
  have e : c₁ B 8 (l.pull B.f) = T04.first ((frames l).pull B.f) 8 B.qp := by
    apply ext_prime
    intro z
    unfold c₁ first
    rw [T04.first_prime,T04.first_prime]
    refine Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ _ _
    intro y t hy
    rw [Units.val_one,Units.val_one,map_one,mul_one,mul_one,Frames.pull_ratio,ratio,ratio]
    exact congrArg Units.val (map_div (Units.map (B.f.stalkMap y).hom.toMonoidHom)
      (l.frame (B.f y) (B.f y)) (l.frame (B.f t) (B.f y)))
  rw [e]
  exact T04.flat_first B.f (frames l) 8 qp B.qp x

theorem moment_line (d : ℕ) (l : Line P) : Commute (first l qp 8) (moment B n h d) := by
  have := source_noetherian p B
  let r := properPush B.f (proper_criterion B n.norm n.curve) 8
  let b := c₁ B 8 (l.pull B.f)
  have e : Commute b (c₁ B 8 h ^ d) := (first_commute B.qp 8 _ _).pow_right _
  apply AddMonoidHom.ext
  intro x
  change first l qp 8 (r ((c₁ B 8 h ^ d) (pullB B 8 x))) =
    r ((c₁ B 8 h ^ d) (pullB B 8 (first l qp 8 x)))
  rw [pull_line B qp,← projection qp B n]
  exact congrArg r (DFunLike.congr_fun e.eq _)
end

section
variable {X : Scheme.{0}} [IsIntegral X] {s : X ⟶ Spec (.of k)} {i : P ⟶ X}
    [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian P] (A : Projectivization s p i)
    (n : PrincipalNorm A.space.f)

def segreT (j : ℕ) := moment A.space n A.hyperplane
  ((Order.height (genericPoint X)).toNat + j)

def chernT := Todd.virtual (fun _ => 0) (segreT A n)

theorem chernT_line (qp : QuasiProjective p)
    (j : ℕ) (l : Line P) : Commute (first l qp 8) (chernT A n j) := by
  apply AddMonoidHom.ext
  intro z
  exact Todd.virtual_natural (first l qp 8) (fun _ => 0) (segreT A n)
    (fun _ => 0) (segreT A n) (by intros; exact map_zero _)
    (fun _ x => DFunLike.congr_fun (moment_line A.space n A.hyperplane qp _ l).eq x) j z
end

#print axioms moment_line
#print axioms chernT_line
end H4.Work.T06
end
