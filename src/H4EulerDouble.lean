import H4EulerFormula
import H4EulerChange

/-!
# 相対次元 1 の射影束で補正された超平面を二回作用させる

射影公式から定数項は第一 Segre 作用になる。一次の余分な項は
超平面の順像だけからなり、同じ射影束の基底変換と可換である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def extra (a : ℕ → AddMonoid.End G) (x : G) : G :=
  -a 1 (Todd.t a x) + 3 • a 3 (a 1 x) + 3 • a 2 (a 1 (a 1 x)) - 6 • a 2 (a 2 x)

theorem extra_natural (u : G →+ H) (a : ℕ → AddMonoid.End G) (b : ℕ → AddMonoid.End H)
    (e : ∀ i y, u (a i y) = b i (u y)) (x : G) : u (extra a x) = extra b (u x) := by
  simp only [extra,map_sub,map_add,map_neg,map_nsmul,e,(Todd.commute u a b e x).1]

theorem commute_t (a : AddMonoid.End G) (b : ℕ → AddMonoid.End G)
    (e : ∀ i, Commute a (b i)) : Commute a (Todd.t b) :=
  DFunLike.ext _ _ fun z =>
    (Todd.commute a b b (fun i y => DFunLike.congr_fun (e i).eq y) z).1
end

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
variable (W : Source p) (V : Source (W.f ≫ₘ p)) [Smooth V.f] [GeometricallyIntegral V.f]
    (l : Line V.Y)

theorem moment_t (r i : ℕ) :
    Commute (baseSeries W V l r i) (Todd.t (cap M projections W)) := by
  have := source_noetherian p W
  let D := (M W).1
  let T := (M W).2
  change Commute _ (Todd.t (A7.relativeSeries (seg D) (seg T)))
  rw [seg_relative]
  exact (commute_t _ _ (series_commute V T.space l T.hyperplane _ _ i)).sub_right
    (commute_t _ _ (series_commute V D.space l D.hyperplane _ _ i))

omit [IsIntegral P] [Smooth V.f] [GeometricallyIntegral V.f] in
theorem hyper_same :
    c₁ (composite W V) 8 l = c₁ V 8 l := by
  have := source_noetherian _ V
  have := source_noetherian p (composite W V)
  exact same_first (composite W V).qp V.qp l

def twice : Carrier V.Y →+ Carrier W.Y :=
  (Work.T06.lift (send V)).comp ((H (c₁ V 8 l)) * (H (c₁ V 8 l)))

omit [IsIntegral P] [Smooth V.f] [GeometricallyIntegral V.f] in
theorem twice_snd (z : Carrier V.Y) :
    let h := c₁ V 8 l
    (twice W V l z).2.1 = send V ((h^2) z.2.1) + 2 • send V ((h^5) z.1) := by
  let h := c₁ V 8 l
  change send V (h (h z.2.1 + (h^4) z.1) + (h^4) (h z.1)) = _
  rw [map_add,map_add,map_add,two_nsmul,add_assoc]
  rfl

theorem twice_fundamental (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) 1) :
    let z := twice W V l (fundamental (chernData M) (composite W V))
    let x := prime 8 (genericPoint W.Y)
    let a := baseSeries W V l 1
    z.1 = a 1 x ∧ z.2.1 = a 1 (Todd.t (cap M projections W) x) + extra a x := by
  have := source_noetherian p W
  have := source_noetherian _ V
  let x := prime 8 (genericPoint W.Y)
  let a := baseSeries W V l 1
  let h := c₁ V 8 l
  let u := pullB V 8
  let d := cap M projections (composite W V)
  have ht : prime 8 (genericPoint V.Y) = u x := (flatPull_top V.f 8).symm
  constructor
  · change send V ((h^2) (prime 8 (genericPoint V.Y))) = a 1 x
    rw [ht]
    rfl
  rw [twice_snd]
  change send V ((h^2) (Todd.t d (prime 8 (genericPoint V.Y)))) +
    2 • send V ((h^5) (prime 8 (genericPoint V.Y))) = _
  have e := euler_eight M W V l 1 c x
  dsimp only at e
  rw [ht,e]
  simp only [map_add,map_sub,map_neg,map_nsmul]
  change a 1 (Todd.t (cap M projections W) x) +
      (-a 1 (Todd.t a x) - (1+1) • a 4 x + 3 • a 3 (a 1 x) +
        3 • a 2 (a 1 (a 1 x)) - 6 • a 2 (a 2 x)) + 2 • a 4 x =
    a 1 (Todd.t (cap M projections W) x) + extra a x
  unfold extra
  abel

end H4.Stacks433.EulerGeometry
