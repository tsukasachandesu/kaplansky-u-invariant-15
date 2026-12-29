import H4Work06ToddNormal
import H4VirtualTangent

/-!
# 接完全列の Whitney 公式から三成分の比較へ

i* T_W = T_D + L|D なので、T_D − f_D* T_P の Todd 作用を閉順像で
移すときは T_W − f_W* T_P に θ(c₁ L) を掛ける。作用はすべて CH(−; ℤ/8) 上。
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

open scoped IsMulCommutative

/-- Whitney の直線因子。全自己準同型環は非可換なので積の順序を決めておく。 -/
def addLine {R : Type} [Ring R] (c : ℕ → R) (x : R) : ℕ → R
  | 0 => 1
  | n+1 => c (n+1) + x * c n

private theorem root {R : Type} [Ring R] (c : ℕ → R) (x : R) (hc : c 0 = 1)
    (pair : ∀ i j, Commute (c i) (c j)) (cent : ∀ i, Commute x (c i)) :
    Todd.t (addLine c x) = Todd.t c - x^3 ∧
    Todd.t2 (addLine c x) = Todd.t2 c - x^3 * Todd.t c - 3*x^6 := by
  let S := insert x (Set.range c)
  let B := Subring.closure S
  have com : IsMulCommutative B := by
    apply Subring.isMulCommutative_closure
    rintro _ (rfl | ⟨i,rfl⟩) _ (rfl | ⟨j,rfl⟩)
    · rfl
    · exact cent _
    · exact (cent _).symm
    · exact pair _ _
  let b : ℕ → B := fun n => ⟨c n,Subring.subset_closure (Set.mem_insert_of_mem _ ⟨n,rfl⟩)⟩
  let y : B := ⟨x,Subring.subset_closure (Set.mem_insert _ _)⟩
  obtain ⟨a,d⟩ := Todd.add_root b (Subtype.ext hc) y
  rw [mul_comm (Todd.t b)] at d
  have e : (fun i => B.subtype (Todd.appendRoot b y i)) = addLine c x := by
    funext i; cases i <;> rfl
  have a' := congrArg B.subtype a
  have d' := congrArg B.subtype d
  rw [Todd.map_t,e,map_sub,Todd.map_t,map_pow] at a'
  rw [Todd.map_t2,e,map_sub,map_sub,Todd.map_t2,map_mul,map_mul,map_pow,map_pow,
    Todd.map_t,map_ofNat] at d'
  exact ⟨a',d'⟩

/-- 六次の打切りを越える係数の Whitney 公式は不要。 -/
theorem commute_six {X Y : Scheme.{0}} (r : CH X 8 →+ CH Y 8)
    (a : ℕ → AddMonoid.End (CH X 8)) (b : ℕ → AddMonoid.End (CH Y 8))
    (h : ∀ i, 1 ≤ i → i ≤ 6 → ∀ z, r (a i z) = b i (r z)) (z : CH X 8) :
    r (Todd.t a z) = Todd.t b (r z) ∧ r (Todd.t2 a z) = Todd.t2 b (r z) := by
  exact Todd.commute r (cutSix a) (cutSix b)
    (commute_primes r a b (fun i hi hj x => h i hi hj (prime 8 x))) z

variable [Infinite k] (D : ChernData p)

/-- 必要な通常の交叉理論。零次、可換性、接完全列に対する Whitney の三条件。
    補正した作用、切断の類、補正群への所属は仮定しない。 -/
def Whitney : Prop :=
  (∀ W, D.cap W 0 = 1) ∧
  (∀ W i j, Commute (D.cap W i) (D.cap W j)) ∧
  (∀ W (a : Line W.Y) i, Commute (c₁ W 8 a) (D.cap W i)) ∧
  ∀ {W : Source p} {l : Line W.Y} (c : Component p W), Normal l c →
    letI := c.closed
    ∀ n, 1 ≤ n → n ≤ 6 → ∀ z, closedPush c.i 8 (addLine (D.cap c.D) (c₁ c.D 8 (l.pull c.i)) n z) =
      D.cap W n (closedPush c.i 8 z)

def thetaCap (b : AddMonoid.End (CH W.Y 8)) (z : Carrier W.Y) : Carrier W.Y :=
  (z.1,z.2.1 + (b^3) z.1,z.2.2 + (b^3) z.2.1 + (4 : ℕ) • (b^6) z.1)

def twist (W : Source p) (b : AddMonoid.End (CH W.Y 8)) : CH W.Y 8 →+ Carrier W.Y :=
  AddMonoidHom.mk' (fun z => thetaCap (W:=W) b (z,Todd.t (D.cap W) z,Todd.t2 (D.cap W) z))
    (by
      intro x y
      simp only [thetaCap,map_add,Prod.mk_add_mk]
      exact Prod.ext rfl (Prod.ext (by dsimp; abel) (by dsimp; abel)))

theorem proj_pow (c : Component p W) (l : Line W.Y) (j : ℕ) (x : CH c.D.Y 8) :
    letI := c.closed
    closedPush c.i 8 (((c₁ c.D 8 (l.pull c.i))^j) x) = ((c₁ W 8 l)^j) (closedPush c.i 8 x) := by
  have := c.closed
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ']
    exact (project 8 c l _).trans (congrArg (c₁ W 8 l) ih)

theorem whitney_push (H : Whitney D) (c : Component p W) (h : Normal l c) (z : CH c.D.Y 8) :
    letI := c.closed
    twist D W (c₁ W 8 l) (closedPush c.i 8 z) =
      (closedPush c.i 8 z,closedPush c.i 8 (Todd.t (D.cap c.D) z),
        closedPush c.i 8 (Todd.t2 (D.cap c.D) z)) := by
  have := c.closed
  let a := c₁ c.D 8 (l.pull c.i)
  let b := c₁ W 8 l
  let r := closedPush c.i 8
  let t := Todd.t (D.cap c.D)
  let u := Todd.t2 (D.cap c.D)
  obtain ⟨e,f⟩ := commute_six r _ _ (H.2.2.2 c h) z
  obtain ⟨e',f'⟩ := root _ a (H.1 c.D) (H.2.1 c.D) (H.2.2.1 c.D _)
  change r (Todd.t (addLine (D.cap c.D) a) z) = _ at e
  change r (Todd.t2 (addLine (D.cap c.D) a) z) = _ at f
  rw [e'] at e
  rw [f'] at f
  change r (t z - (a^3) z) = _ at e
  have three (x : CH c.D.Y 8) : (3 * a^6 : AddMonoid.End _) x = (3 : ℕ) • (a^6) x := by
    rw [show (3 : AddMonoid.End (CH c.D.Y 8)) = 1+1+1 by norm_num]
    change (a^6) x + (a^6) x + (a^6) x = _
    abel
  change r (u z - (a^3) (t z) - (3 * a^6 : AddMonoid.End _) z) = _ at f
  rw [three] at f
  change (r z,Todd.t (D.cap W) (r z) + (b^3) (r z),
    Todd.t2 (D.cap W) (r z) + (b^3) (Todd.t (D.cap W) (r z)) + (4 : ℕ) • (b^6) (r z)) = _
  have tr (j : ℕ) (y) : (b^j) (r y) = r ((a^j) y) := (proj_pow c l j y).symm
  rw [← e,← f,tr,tr,tr,← map_add,← map_add,← map_nsmul r 4,← map_add r,map_sub (a^3)]
  have eq : (a^3) ((a^3) z) = (a^6) z := by
    rw [show (6:ℕ) = 3+3 by decide,pow_add]
    rfl
  rw [eq,sub_add_cancel,show u z - (a^3) (t z) - (3 : ℕ) • (a^6) z +
    ((a^3) (t z) - (a^6) z) + (4 : ℕ) • (a^6) z = u z by abel]

#print axioms whitney_push
end H4.Work.T06
end
