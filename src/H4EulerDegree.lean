import H4EulerLift

/-!
# 超平面の二度の作用と順像における余次元

射影束の全空間から底へ戻るときにも一次項と二次項を別々の
正しい余次元で扱う。四倍の項の持ち上げに使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 890000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open B Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]
    (W : Source p)

theorem first_basic :
    (fundamental (data p) W).2.1 ∈ chow W.Y 3 := by
  have := source_noetherian p W
  rw [chow_range (W.f ≫ₘ p)]
  exact (source_degrees (models p) W).1

theorem second_basic :
    (fundamental (data p) W).2.2 ∈ chow W.Y 6 := by
  have := source_noetherian p W
  rw [chow_range (W.f ≫ₘ p)]
  exact (source_degrees (models p) W).2

omit [IsIntegral P] in
theorem line_chow (l : Line W.Y) (n : ℕ) {i : ℤ} {x : CH W.Y 8}
    (hx : x ∈ chow W.Y i) : (c₁ W 8 l ^ n) x ∈ chow W.Y (i+n) := by
  have := source_noetherian p W
  let q := W.f ≫ₘ p
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,add_zero]; exact hx
  | succ n ih =>
    rw [pow_succ',chow_range q]
    rw [chow_range q] at ih
    obtain ⟨a,e⟩ := ih
    have h := act_on q 8 (line W.qp (frames l)) 1 (level W.Y (i+n)) a
    rw [line_first,e] at h
    rw [show level W.Y (i+↑(n+1 : ℕ)) = level W.Y (i+n) - (↑(1 : ℕ) : ℤ) by
      unfold level; omega]
    exact ⟨_,h.symm⟩

variable (V : Source (W.f ≫ₘ p)) (l : Line V.Y)

omit [IsIntegral P] in
theorem send_chow {i : ℤ} {x : CH V.Y 8} (hx : x ∈ chow V.Y i) :
    send V x ∈ chow W.Y (Corrected.codim V + i) := by
  have := source_noetherian p W
  have := source_noetherian _ V
  let q := W.f ≫ₘ p
  rw [chow_range (V.f ≫ₘ q)] at hx
  rw [chow_range q,show level W.Y (Corrected.codim V + i) = level V.Y i by
    unfold Corrected.codim level Source.dim; omega]
  exact push_degree V _ (Work.T03.descend _ V) _ hx

omit [IsIntegral P] [CharZero k] [Smooth p] in
theorem fiber_codim {r : ℕ} (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) :
    Corrected.codim V = -(r : ℤ) := by
  have h : V.dim = W.dim + r := total_dimension c
  change (W.dim : ℤ) - V.dim = _
  omega

/-- 余次元 i の定数項と余次元 i+3 の一次項をもつ、補正後の代表元。 -/
structure Representative (i : ℤ) (z : Carrier W.Y) : Prop where
  mem : z ∈ localM W i
  top : z.1 ∈ chow W.Y i
  linear : z.2.1 ∈ chow W.Y (i+3)

theorem rep_basic : Representative W 0 (fundamental (data p) W) := by
  refine ⟨local_basic W,AddSubgroup.subset_closure ⟨genericPoint W.Y,?_,rfl⟩,first_basic W⟩
  unfold pointCodim
  omega

theorem rep_twice (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) 1)
    {i : ℤ} {z : Carrier V.Y} (h : Representative (composite W V) i z) :
    Representative W (i+1) (twice W V l z) := by
  have hc : Corrected.codim V = -1 := fiber_codim W V l c
  constructor
  · have m := local_line _ (local_line _ h.mem l) l
    rw [hyper_same] at m
    have a := local_push W V m
    rw [show Corrected.codim V + (i+1+1) = i+1 by omega] at a
    exact a
  · have a := send_chow W V (line_chow V l 2 h.top)
    rw [show Corrected.codim V + (i+↑(2 : ℕ)) = i+1 by omega] at a
    exact a
  rw [twice_snd]
  have a := send_chow W V (line_chow V l 2 h.linear)
  have b := send_chow W V (line_chow V l 5 h.top)
  rw [show Corrected.codim V + (i+3+↑(2 : ℕ)) = i+1+3 by omega] at a
  rw [show Corrected.codim V + (i+↑(5 : ℕ)) = i+1+3 by omega] at b
  exact (chow W.Y _).add_mem a ((chow W.Y _).nsmul_mem b _)

theorem rep_double [Smooth V.f] [GeometricallyIntegral V.f]
    (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) 1) :
    Representative W 2 (doublePoint (models p) W V l) := by
  let Y := composite W V
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  let v := pullback.snd V.f V.f
  let L := l.pull v
  have sq : IsPullback v R.f V.f V.f := (IsPullback.of_hasPullback V.f V.f).flip
  have eq : (V.f ≫ₘ W.f ≫ₘ p) = Y.f ≫ₘ p := (Category.assoc ..).symm
  exact rep_twice W V l c (rep_twice Y R L (c.pull_line sq eq) (rep_basic (composite Y R)))

#print axioms rep_double
end H4.Stacks433.EulerGeometry
