import H4EulerSource
import H4TwoMoments
import H4EulerIntegration
import H4EulerRelative

/-!
# 補正された Segre 作用の一次・二次係数

相対次元 r に依存する項は、超平面を r+i 回切る際の一次補正と
相殺し、第 i 項には i−1 だけが残る。等式は法 8 の作用素環で成り立つ。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
section
variable {R S : Type} [Ring R] [Ring S]

def firstPolynomial (a : ℕ → R) (i : ℕ) : R :=
  -(a i * Todd.t a) + i • a (i+3) - a (i+3) + 3 * (a (i+2) * a 1) +
    3 * (a (i+1) * a 1 * a 1) - 6 * (a (i+1) * a 2)

theorem first_map (φ : R →+* S) (a : ℕ → R) (i : ℕ) :
    φ (firstPolynomial a i) = firstPolynomial (φ ∘ a) i := by
  simp only [firstPolynomial,Todd.t,Todd.s3,map_sub,map_add,map_nsmul,map_mul,map_neg,
    map_pow,map_ofNat,Function.comp_apply]

theorem first_commutes (a : ℕ → R) (ha : ∀ i j, Commute (a i) (a j)) (i j : ℕ) :
    Commute (firstPolynomial a i) (a j) := by
  have := generated_comm a a ha ha ha
  let φ := (generated a a).subtype
  have h : Commute (firstPolynomial (genLeft a a) i) (genLeft a a j) := by
    exact IsMulCommutative.is_comm.comm _ _
  have h' := h.map φ
  rw [first_map] at h'
  exact h'
end

section
open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r)

include c in
theorem cuts_linear (M : Models p) (i : ℕ) :
    Work.T06.linear (cuts B l (chernData M) (r+i)) = firstPolynomial (series B l r) i := by
  apply DFunLike.ext
  intro x
  let h := c₁ B 8 l
  let u := pullB B 8
  let a := series B l r
  let t := Todd.t (cap M projections B)
  let z := tau (cap M projections B) (Work.T06.lift u (constTerm P x))
  have e : z.2.1 = t (u x) := by
    change u 0 + t (u x) = _
    rw [map_zero,zero_add]
  have g (j : ℕ) (y : CH P 8) : send B ((h^(r+i)) ((h^j) (u y))) = a (i+j) y := by
    change send B (((h^(r+i)) * (h^j)) (u y)) = _
    rw [← pow_add,Nat.add_assoc]
    rfl
  have g₁ (y : CH P 8) : send B ((h^(r+i)) (h (u y))) = a (i+1) y := g 1 y
  have g₀ (y : CH P 8) : send B ((h^(r+i)) (u y)) = a i y := rfl
  have g₃ : send B ((h^(r+i+3)) (u x)) = a (i+3) x := by rw [Nat.add_assoc]; rfl
  change send B (((H h ^ (r+i)) z).2.1) = _
  rw [Two.Cuts.cut_power]
  change send B ((h^(r+i)) z.2.1 + (r+i) • (h^(r+i+3)) (u x)) = _
  have he := source_euler B l c M x
  dsimp only at he
  rw [e,he]
  simp only [map_add,map_neg,map_sub,map_nsmul]
  change -send B ((h^(r+i)) (u (Todd.t a x))) -
    (r+1) • send B ((h^(r+i)) ((h^3) (u x))) +
    3 • send B ((h^(r+i)) ((h^2) (u (a 1 x)))) +
    3 • send B ((h^(r+i)) (h (u (a 1 (a 1 x))))) -
    6 • send B ((h^(r+i)) (h (u (a 2 x)))) +
    (r+i) • send B ((h^(r+i+3)) (u x)) = _
  rw [g₀,g,g,g₁,g₁,g₃,add_smul,add_smul,one_smul]
  change _ = -a i (Todd.t a x) + i • a (i+3) x - a (i+3) x +
    3 • a (i+2) (a 1 x) + 3 • a (i+1) (a 1 (a 1 x)) - 6 • a (i+1) (a 2 x)
  abel

#print axioms cuts_linear
end

/-
## 超平面の冪を挿入した三乗の対の和

相対次元が正のときの順像に用いた再帰を、最初から j 乗の
超平面類を挿入した場合にも用いる。負号は最初の j 乗で補う。
-/

section
variable {R S : Type} [Ring R] [Ring S]

def pairAt (r : ℕ) (a : ℕ → R) (j : ℕ) : R :=
  let t := fun l => evalPowers r a l j
  (-1)^j * (t [2,2,2] - 3*t [3,2,1] + 3*t [3,3] + 3*t [4,1,1] -
    3*t [4,2] - 3*t [5,1] + 3*t [6])

theorem map_pairAt (φ : R →+* S) (r : ℕ) (a : ℕ → R) (j : ℕ) :
    φ (pairAt r a j) = pairAt r (φ ∘ a) j := by
  simp only [pairAt,map_evalPowers,map_mul,map_add,map_sub,map_ofNat,map_neg,map_pow,map_one]

end

section
variable {G K : Type} [AddCommGroup G] [AddCommGroup K]

theorem signed_action (g : K →+ G) (h : AddMonoid.End K) (j : ℕ) (z : K) :
    g ((h^j) z) = ((-1 : AddMonoid.End G)^j) (g (((-h)^j) z)) := by
  rcases Nat.even_or_odd j with e|e
  · rw [e.neg_pow,e.neg_pow,one_pow]; rfl
  · rw [e.neg_pow,e.neg_pow,one_pow]
    change _ = -g (-((h^j) z))
    rw [map_neg,neg_neg]

theorem shifted_action (r : ℕ) (a : ℕ → AddMonoid.End G) (b : ℕ → AddMonoid.End K)
    (h : AddMonoid.End K) (u : G →+ K) (f : K →+ G)
    (move : ∀ i y, u (a i y) = b i (u y))
    (hc : ∀ i, Commute h (b i))
    (push : ∀ j y, f ((h^j) (u y)) = if r ≤ j then a (j-r) y else 0)
    (j : ℕ) (y : G) :
    f (Todd.pairCubes (twisted r h b) ((h^j) (u y))) = pairAt r a j y := by
  have e (l : List ℕ) := eval_successive r a b h u f move hc push l j y
  let z := ((-h)^j) (u y)
  let L (l : List ℕ) := successive (twisted r h b) l z
  let D (l : List ℕ) := evalPowers r a l j y
  refine (signed_action (f.comp (Todd.pairCubes (twisted r h b) : AddMonoid.End K)) h j (u y)).trans ?_
  unfold pairAt
  apply congrArg ((-1 : AddMonoid.End G)^j)
  rw [AddMonoidHom.comp_apply,pair_expansion]
  change f (L [2,2,2] - 3 • L [3,2,1] + 3 • L [3,3] + 3 • L [4,1,1] -
    3 • L [4,2] - 3 • L [5,1] + 3 • L [6]) =
      D [2,2,2] - 3 • D [3,2,1] + 3 • D [3,3] + 3 • D [4,1,1] -
        3 • D [4,2] - 3 • D [5,1] + 3 • D [6]
  simp only [L,D,z,map_add,map_sub,map_nsmul,e]

end

#print axioms shifted_action

/- ## 射影束自身の二次項を、挿入された超平面類も含めて積分する -/
section

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r)

abbrev twistSeries {r : ℕ} : ℕ → AddMonoid.End (CH B.Y 8) :=
  letI := source_noetherian p B
  twisted r (c₁ B 8 l) (series (secondCopy B) (l.pull (other B)) r)

omit [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P] in
include c in
theorem source_pair (M : Models p) :
    let d := cap M projections B
    Todd.t2 d = 4 * Todd.t d ^ 2 - 7 * Todd.pairCubes (twistSeries B l (r:=r)) := by
  have e := source_terms M B l c
  dsimp only at e ⊢
  have sq (a : AddMonoid.End (CH B.Y 8)) : (-a)^2 = a^2 := by
    apply AddMonoidHom.ext
    intro x
    change -(a (-a x)) = a (a x)
    rw [map_neg,neg_neg]
  rw [e.1,sq]
  exact e.2

omit [IsIntegral P] in
include c in
theorem pair_image (j : ℕ) (x : CH P 8) :
    send B (Todd.pairCubes (twistSeries B l (r:=r)) ((c₁ B 8 l ^ j) (pullB B 8 x))) =
      pairAt r (series B l r) j x := by
  have := source_noetherian p B
  let R := secondCopy B
  let L := l.pull (other B)
  let h := c₁ B 8 l
  let a := series B l r
  let b := series R L r
  let u := pullB B 8
  have move (i : ℕ) (y : CH P 8) : u (a i y) = b i (u y) := series_pull B l (r+i) y
  have hb (i : ℕ) : Commute h (b i) :=
    moment_line R ((projections B).source R) L B.qp (r+i) l
  have push (n : ℕ) (y : CH P 8) :
      send B ((h^n) (u y)) = if r ≤ n then a (n-r) y else 0 := by
    split
    · rename_i ge
      have e : a (n-r) y = send B ((h^(r+(n-r))) (u y)) := rfl
      rw [e,Nat.add_sub_of_le ge]
    · rename_i lt
      have lt' := Nat.lt_of_not_ge lt
      exact (c.projection B.qp 8 n lt'.le y).trans (if_neg lt'.ne)
  exact shifted_action r a b h u (send B) move hb push j x

omit [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P] [Smooth B.f] [GeometricallyIntegral B.f] in
theorem cap_move (M : Models p) (j : ℕ) (x : CH B.Y 8) :
    let d := cap M projections B
    let h := c₁ B 8 l ^ j
    h (Todd.t d x) = Todd.t d (h x) ∧ h (Todd.t2 d x) = Todd.t2 d (h x) :=
  Todd.commute (c₁ B 8 l ^ j) _ _
    (fun i y => DFunLike.congr_fun ((cap_line M projections B l i).pow_left j).eq y) x

include c in
theorem second_image (M : Models p) (j : ℕ) (x : CH P 8) :
    let d := cap M projections B
    let h := c₁ B 8 l ^ j
    let y := pullB B 8 x
    send B (h (Todd.t2 d y)) =
      4 • send B (h (Todd.t d (Todd.t d y))) - 7 • pairAt r (series B l r) j x := by
  dsimp only
  rw [(cap_move B l M _ _).2,source_pair B l c M]
  let d := cap M projections B
  let z := (c₁ B 8 l ^ j) (pullB B 8 x)
  change send B (4 • ((Todd.t d)^2) z - 7 • Todd.pairCubes (twistSeries B l (r:=r)) z) = _
  rw [map_sub,map_nsmul,map_nsmul,pair_image B l c j x,
    (cap_move B l M j _).1,(cap_move B l M j _).1,pow_two]
  rfl

#print axioms source_pair
#print axioms second_image
end

/-
## 補正付き Segre 作用の二次係数

一次作用を二回合成した項、三乗の対の和、切断の二次寄与を
同一のモーメント列で表す。次数 i は任意の自然数でよい。
-/

section
variable {R S : Type} [Ring R] [Ring S]

def tangentTerm (r : ℕ) (a : ℕ → R) (i : ℕ) : R :=
  firstPolynomial a i - (r+i) • a (i+3)

def tangentSquare (r : ℕ) (a : ℕ → R) (i : ℕ) : R :=
  -(tangentTerm r a i * Todd.t a) - (r+1) • tangentTerm r a (i+3) +
    3 * (tangentTerm r a (i+2) * a 1) + 3 * (tangentTerm r a (i+1) * a 1 * a 1) -
    6 * (tangentTerm r a (i+1) * a 2)

def secondPolynomial (r : ℕ) (a : ℕ → R) (i : ℕ) : R :=
  4 * tangentSquare r a i - 7 * pairAt r a (r+i) + (r+i) • tangentTerm r a (i+3) +
    (4*(r+i)+(r+i).choose 2) • a (i+6)

theorem second_map (φ : R →+* S) (r : ℕ) (a : ℕ → R) (i : ℕ) :
    φ (secondPolynomial r a i) = secondPolynomial r (φ ∘ a) i := by
  simp only [secondPolynomial,tangentSquare,tangentTerm,map_pairAt,map_sub,map_add,map_nsmul,map_mul,
    map_ofNat,map_neg,first_map,Todd.map_t,Function.comp_apply]
  rfl

end

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y) {r : ℕ}
    (c : Fiber.Charts p B.f (frames l) r)

section
include c
theorem slope_image (M : Models p) (i : ℕ) (x : CH P 8) :
    send B ((c₁ B 8 l ^ (r+i)) (Todd.t (cap M projections B) (pullB B 8 x))) =
      tangentTerm r (series B l r) i x := by
  let h := c₁ B 8 l
  let u := pullB B 8
  let a := series B l r
  let t := Todd.t (cap M projections B)
  let z := tau (cap M projections B) (Work.T06.lift u (constTerm P x))
  have e : z.2.1 = t (u x) := by
    change u 0 + t (u x) = _
    rw [map_zero,zero_add]
  have w := DFunLike.congr_fun (cuts_linear B l c M i) x
  change send B (((H h ^ (r+i)) z).2.1) = _ at w
  rw [Two.Cuts.cut_power] at w
  change send B ((h^(r+i)) z.2.1 + (r+i) • (h^(r+i+3)) (u x)) = _ at w
  rw [e,map_add,map_nsmul,Nat.add_assoc] at w
  exact eq_sub_of_add_eq w

theorem square_image (M : Models p) (i : ℕ) (x : CH P 8) :
    let t := Todd.t (cap M projections B)
    send B ((c₁ B 8 l ^ (r+i)) (t (t (pullB B 8 x)))) = tangentSquare r (series B l r) i x := by
  let h := c₁ B 8 l
  let u := pullB B 8
  let a := series B l r
  let t := Todd.t (cap M projections B)
  have g (j : ℕ) (y : CH P 8) :
      send B ((h^(r+i)) (t ((h^j) (u y)))) = tangentTerm r a (i+j) y := by
    have ht : (h^j) (t (u y)) = t ((h^j) (u y)) := (cap_move B l M j (u y)).1
    rw [← ht]
    change send B (((h^(r+i)) * (h^j)) (t (u y))) = _
    rw [← pow_add,Nat.add_assoc]
    exact slope_image B l c M _ _
  have g₀ (y : CH P 8) : send B ((h^(r+i)) (t (u y))) = tangentTerm r a i y :=
    slope_image B l c M _ _
  have g₁ (y : CH P 8) : send B ((h^(r+i)) (t (h (u y)))) = tangentTerm r a (i+1) y := g 1 y
  have he := source_euler B l c M x
  dsimp only at he
  change send B ((h^(r+i)) (t (t (u x)))) = _
  rw [he]
  simp only [map_add,map_neg,map_sub,map_nsmul]
  change -send B ((h^(r+i)) (t (u (Todd.t a x)))) -
    (r+1) • send B ((h^(r+i)) (t ((h^3) (u x)))) +
    3 • send B ((h^(r+i)) (t ((h^2) (u (a 1 x))))) +
    3 • send B ((h^(r+i)) (t (h (u (a 1 (a 1 x)))))) -
    6 • send B ((h^(r+i)) (t (h (u (a 2 x))))) = _
  rw [g₀,g,g,g₁,g₁]
  rfl

theorem cuts_quadratic (M : Models p) (i : ℕ) :
    Work.T06.quadratic (cuts B l (chernData M) (r+i)) = secondPolynomial r (series B l r) i := by
  apply DFunLike.ext
  intro x
  let h := c₁ B 8 l
  let u := pullB B 8
  let a := series B l r
  let d := cap M projections B
  let z := tau d (Work.T06.lift u (constTerm P x))
  have e : z.2.1 = Todd.t d (u x) := by
    change u 0 + Todd.t d (u x) = _
    rw [map_zero,zero_add]
  have f : z.2.2 = Todd.t2 d (u x) := by
    change u 0 + Todd.t d (u 0) + Todd.t2 d (u x) = _
    rw [map_zero,map_zero,zero_add,zero_add]
  change send B (((H h ^ (r+i)) z).2.2) = _
  rw [Two.Cuts.cut_power]
  change send B ((h^(r+i)) z.2.2 + (r+i) • (h^(r+i+3)) z.2.1 +
    (4*(r+i)+(r+i).choose 2) • (h^(r+i+6)) (u x)) = _
  have s := second_image B l c M (r+i) x
  dsimp only at s
  rw [f,e,map_add,map_add,map_nsmul,map_nsmul,s,square_image B l c M,
    Nat.add_assoc r i 3,slope_image B l c M,Nat.add_assoc r i 6]
  rfl

#print axioms slope_image
#print axioms square_image
#print axioms cuts_quadratic

end
section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  (r : A →+ B) (a : ℕ → AddMonoid.End A) (b : ℕ → AddMonoid.End B)

/-- 標的の制限と係数の還元に共通な、二つの補正多項式の自然性。 -/
theorem transport_polynomials (h : ∀ i z, r (a i z) = b i (r z)) (n i : ℕ) (z : A) :
    r (firstPolynomial a i z) = firstPolynomial b i (r z) ∧
    r (secondPolynomial n a i z) = secondPolynomial n b i (r z) := by
  let D := Todd.compatibleOps r
  let c : ℕ → D := fun j => ⟨(a j,b j),h j⟩
  let f := (RingHom.fst (AddMonoid.End A) (AddMonoid.End B)).comp D.subtype
  let g := (RingHom.snd (AddMonoid.End A) (AddMonoid.End B)).comp D.subtype
  have eq : ∀ u : D, r (f u z) = g u (r z) := fun u => u.property z
  have e := eq (firstPolynomial c i)
  have e' := eq (secondPolynomial n c i)
  rw [first_map,first_map] at e
  rw [second_map,second_map] at e'
  exact ⟨e,e'⟩
#print axioms transport_polynomials
end

end H4.Stacks433.EulerGeometry
end
