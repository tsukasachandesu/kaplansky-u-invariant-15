import H4Work06ToddMoments

/-!
# 二つの接束の射影化から仮想接束の Chern 作用を作る

各 W に対し、W 自身の接束と P の接束の W への引き戻しを区別する。
通常の射影束順像と逆級数だけを使う。可換性は二つの射影化の積から従う。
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

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

theorem central {X : Scheme.{0}} (r : AddMonoid.End (CH X 8))
    (a b : ℕ → AddMonoid.End (CH X 8))
    (ha : ∀ i, Commute r (a i)) (hb : ∀ i, Commute r (b i)) (j : ℕ) :
    Commute r (Todd.virtual a b j) := by
  apply AddMonoidHom.ext
  exact Todd.virtual_natural r a b a b
    (fun i x => DFunLike.congr_fun (ha i).eq x)
    (fun i x => DFunLike.congr_fun (hb i).eq x) j

section
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {s : X ⟶ Spec (.of k)} {t : Y ⟶ Spec (.of k)} {i : P ⟶ X} {j : P ⟶ Y}
    [Infinite k] [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian P]
    (A : Projectivization s p i) (B : Projectivization t p j)
    (m : PrincipalNorm A.space.f) (n : PrincipalNorm B.space.f)

theorem chernT_commute (a : ProjectionNorm (A.space.f ≫ p))
    (b : ProjectionNorm (B.space.f ≫ p)) (d e : ℕ) :
    Commute (chernT A m d) (chernT B n e) := by
  refine central _ _ _ (fun _ => Commute.zero_right _) (fun v => ?_) e
  apply Commute.symm
  refine central _ _ _ (fun _ => Commute.zero_right _) (fun u => ?_) d
  exact (moment_commute A.space B.space m n A.hyperplane B.hyperplane _ _ a b).symm
end

/-- P と各始域上で実現すべき射影化。 -/
def Models (p : P ⟶ Spec (.of k)) :=
  ∀ W : Source p, Projectivization (W.f ≫ p) (W.f ≫ p) (𝟙 W.Y) ×
    Projectivization p (W.f ≫ p) W.f

variable [Infinite k] [IsIntegral P] [LocallyOfFiniteType p]
    (M : Models p) (N : ∀ W : Source p, ProjectionNorm (W.f ≫ p))

def tangentData : Tangent p where
  domain W :=
    letI := source_noetherian p W
    chernT (M W).1 ((N W).source _)
  target W :=
    letI := source_noetherian p W
    chernT (M W).2 ((N W).source _)

def cap (W : Source p) :=
  Todd.virtual ((tangentData M N).domain W) ((tangentData M N).target W)

theorem cap_line (W : Source p) (l : Line W.Y) (i : ℕ) :
    Commute (c₁ W 8 l) (cap M N W i) := by
  have := source_noetherian p W
  exact central _ _ _ (fun j => chernT_line (M W).1 ((N W).source _) W.qp j l)
    (fun j => chernT_line (M W).2 ((N W).source _) W.qp j l) i

omit [Infinite k] [IsIntegral P] [LocallyOfFiniteType p] in
include N in
theorem over_norm (W : Source p) (Z : Source (W.f ≫ p)) :
    ProjectionNorm (Z.f ≫ W.f ≫ p) := by
  rw [← Category.assoc]
  exact N (composite W Z)

theorem cap_commute (W : Source p) (i j : ℕ) : Commute (cap M N W i) (cap M N W j) := by
  have := source_noetherian p W
  let a := (tangentData M N).domain W
  let b := (tangentData M N).target W
  have h (u v) : Commute (a u) (a v) := chernT_commute (M W).1 (M W).1
    ((N W).source _) ((N W).source _) (over_norm N _ _) (over_norm N _ _) u v
  have g (u v) : Commute (a u) (b v) := chernT_commute (M W).1 (M W).2
    ((N W).source _) ((N W).source _) (over_norm N _ _) (over_norm N _ _) u v
  have f (u v) : Commute (b u) (b v) := chernT_commute (M W).2 (M W).2
    ((N W).source _) ((N W).source _) (over_norm N _ _) (over_norm N _ _) u v
  exact central _ a b (fun u => (central _ a b (h u) (g u) i).symm)
    (fun u => (central _ a b (fun v => (g v u).symm) (f u) i).symm) j

/-- 必要な通常の Whitney 公式を法束の接完全列に限定する。 -/
def NormalWhitney : Prop :=
  ∀ {W : Source p} {l : Line W.Y} (c : Component p W), Normal l c →
    letI := c.closed
    ∀ n, 1 ≤ n → n ≤ 6 → ∀ z, closedPush c.i 8
      (addLine (cap M N c.D) (c₁ c.D 8 (l.pull c.i)) n z) =
        cap M N W n (closedPush c.i 8 z)

def data (norm : ∀ W : Source p, NormFormula W.f) (curve : ∀ W : Source p, CurveDegree W) :=
  fromCycles norm curve (cap M N)

theorem whitney (norm : ∀ W : Source p, NormFormula W.f) (curve : ∀ W : Source p, CurveDegree W)
    (h : NormalWhitney M N) : Whitney (data M N norm curve) :=
  ⟨fun _ => Todd.virtual_zero _ _,cap_commute M N,cap_line M N,h⟩

#check @data
#print axioms cap_commute
#print axioms whitney
end H4.Work.T06
end
