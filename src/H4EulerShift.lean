import H4EulerSource
import H4EulerCompute

/-!
# 超平面を切るたびに相対次元を一つ下げる

ひねった Segre 作用の隣接する二つの次数を Pascal の公式で結ぶ。
この関係を二次補正まで移せば、超平面切断を任意の回数施した後にも
切らないときと同じ順像計算を使える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

namespace Hyperplane

section
variable {R : Type} [Ring R] (h : R) (a : ℕ → R)

theorem twist_zero (ha : a 0 = 1) (r : ℕ) : twisted r h a 0 = 1 := by
  simp [twisted,ha]

theorem pascal (ha : a 0 = 1) (r : ℕ) :
    twisted r h a = addLine (twisted (r+1) h a) h := by
  funext n
  cases n with
  | zero => exact twist_zero h a ha r
  | succ n =>
    rw [addLine,twisted,twisted,twisted,Finset.sum_range_succ,Finset.sum_range_succ _ (n+1)]
    rw [show r+1+n = r+(n+1) by omega,show r+1+(n+1) = r+(n+1)+1 by omega]
    simp only [Nat.sub_self,Nat.choose_zero_right,one_smul,pow_zero,one_mul]
    rw [add_right_comm _ (a (n+1)),Finset.mul_sum,← Finset.sum_add_distrib]
    apply congrArg (· + a (n+1))
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [show n+1-i = n-i+1 by omega,Nat.choose_succ_succ,add_smul,pow_succ',neg_mul,neg_mul]
    simp only [mul_smul_comm,smul_neg,mul_assoc]
    abel

def linearTerm (s : ℕ → R) := -Todd.t s
def squareTerm (s : ℕ → R) := Todd.t s ^ 2 - Todd.t2 s

theorem square_eq (s : ℕ → R) :
    squareTerm s = 4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s := by
  rw [squareTerm,Todd.t2,Todd.t]
  noncomm_ring

end

private theorem step_comm {R : Type} [CommRing R] (h : R) (a : ℕ → R) (ha : a 0 = 1)
    (r : ℕ) :
    let u := twisted (r+1) h a
    let v := twisted r h a
    linearTerm v = linearTerm u + h^3 ∧
    squareTerm v = squareTerm u + h^3 * linearTerm u + 4*h^6 := by
  let u := twisted (r+1) h a
  obtain ⟨x,y⟩ := Todd.add_root u (twist_zero h a ha _) h
  have e : twisted r h a = Todd.appendRoot u h := by
    rw [pascal h a ha]
    funext i
    cases i <;> rfl
  dsimp only [linearTerm,squareTerm]
  rw [e,x,y]
  constructor <;> unfold u <;> ring

section
variable {R S : Type} [Ring R] [Ring S]

theorem map_linear (φ : R →+* S) (r : ℕ) (h : R) (a : ℕ → R) :
    φ (linearTerm (twisted r h a)) = linearTerm (twisted r (φ h) (φ ∘ a)) := by
  rw [linearTerm,map_neg,Todd.map_t,map_twisted]
  rfl

theorem map_square (φ : R →+* S) (r : ℕ) (h : R) (a : ℕ → R) :
    φ (squareTerm (twisted r h a)) = squareTerm (twisted r (φ h) (φ ∘ a)) := by
  rw [squareTerm,map_sub,map_pow,Todd.map_t,Todd.map_t2,map_twisted]
  rfl

open scoped IsMulCommutative in
theorem step (h : R) (a : ℕ → R) (ha : a 0 = 1) (hc : ∀ i, Commute h (a i))
    (aa : ∀ i j, Commute (a i) (a j)) (r : ℕ) :
    let u := twisted (r+1) h a
    let v := twisted r h a
    linearTerm v = linearTerm u + h^3 ∧
    squareTerm v = squareTerm u + h^3 * linearTerm u + 4*h^6 := by
  let b : ℕ → R := fun _ => h
  have := generated_comm b a (fun _ _ => Commute.refl h) (fun _ => hc) aa
  let φ := (generated b a).subtype
  have e := step_comm (genLeft b a 0) (genRight b a) (Subtype.ext ha) r
  have u := congrArg φ e.1
  have v := congrArg φ e.2
  simp only [map_linear,map_square,map_add,map_pow,map_mul,map_ofNat] at u v
  exact ⟨u,v⟩

end
section
variable {X : Scheme.{0}} (h : AddMonoid.End (CH X 8)) (a : ℕ → AddMonoid.End (CH X 8))
    (ha : a 0 = 1) (hc : ∀ i, Commute h (a i)) (aa : ∀ i j, Commute (a i) (a j))

def relative (r : ℕ) (z : Carrier X) : Carrier X :=
  let s := twisted r h a
  (z.1,z.2.1 + linearTerm s z.1,z.2.2 + linearTerm s z.2.1 + squareTerm s z.1)

include ha hc aa in
theorem lower (r : ℕ) (z : Carrier X) :
    H h (relative h a (r+1) z) = Work.T06.lift h (relative h a r z) := by
  let s := twisted (r+1) h a
  let t := linearTerm s
  let u := squareTerm s
  have e := step h a ha hc aa r
  unfold relative
  dsimp only
  rw [e.1,e.2]
  have four (x : CH X 8) : (h^4) x = h ((h^3) x) := by rw [pow_succ' h 3]; rfl
  have seven (x : CH X 8) : (h^7) x = h ((h^6) x) := by rw [pow_succ' h 6]; rfl
  change (h z.1,h (z.2.1 + t z.1) + (h^4) z.1,
      h (z.2.2 + t z.2.1 + u z.1) + (h^4) (z.2.1 + t z.1) + 4 • (h^7) z.1) =
    (h z.1,h (z.2.1 + (t z.1 + (h^3) z.1)),
      h (z.2.2 + (t z.2.1 + (h^3) z.2.1) + (u z.1 + (h^3) (t z.1) + 4 • (h^6) z.1)))
  rw [four,seven,four]
  simp only [map_add,map_nsmul]
  exact Prod.ext rfl (Prod.ext (by dsimp; abel) (by dsimp; abel))

theorem commute (n : ℕ) (z : Carrier X) :
    H h (Work.T06.lift (h^n) z) = Work.T06.lift (h^n) (H h z) := by
  let t := h^n
  have cm (i : ℕ) (x : CH X 8) : (h^i) (t x) = t ((h^i) x) :=
    DFunLike.congr_fun (Commute.pow_pow (Commute.refl h) _ _).eq _
  have one (x : CH X 8) : h (t x) = t (h x) := by simpa only [pow_one] using cm 1 x
  change (h (t z.1),h (t z.2.1) + (h^4) (t z.1),
      h (t z.2.2) + (h^4) (t z.2.1) + 4 • (h^7) (t z.1)) =
    (t (h z.1),t (h z.2.1 + (h^4) z.1),t (h z.2.2 + (h^4) z.2.1 + 4 • (h^7) z.1))
  simp only [one,cm,map_add,map_nsmul]

include ha hc aa in
/-- j 個の補正切断は、相対次元の指標を j だけ下げた補正と通常の j 切断に等しい。 -/
theorem lower_many (r j : ℕ) (z : Carrier X) :
    (H h ^ j) (relative h a (r+j) z) =
      Work.T06.lift (h^j) (relative h a r z) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [show r+(j+1) = r+1+j by omega,pow_succ' (H h)]
    change H h ((H h ^ j) _) = _
    rw [ih,commute,lower h a ha hc aa,pow_succ h j]
    rfl

#print axioms pascal
#print axioms lower_many
end

section
open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian P]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

omit [QuasiCompact p] in
include c in
theorem cut_formula (M : Models p) {m j : ℕ} (e : r = m+j) (z : Carrier P) :
    let a := onSource B B l r
    let h := c₁ B 8 l
    cuts B l (chernData M) j z =
      Work.T06.lift ((send B).comp (h^j))
        (relative h a m (Work.T06.lift (pullB B 8) z)) := by
  have := source_noetherian p B
  let h := c₁ B 8 l
  let b := onSource B B l r
  let C := crossed B B
  let L := l.pull (across B B)
  let s := twisted r h b
  have hb : b 0 = 1 := DFunLike.ext _ _ (normalized C L (across_charts B B l c).fibers).2
  have hh (i : ℕ) : Commute h (b i) := moment_line C ((projections B).source C) L B.qp (r+i) l
  have stage (y : Carrier B.Y) : tau (cap M projections B) y = relative h b r y := by
    have p := source_terms M B l c
    have t : Todd.t (cap M projections B) = linearTerm s := p.1
    have u : Todd.t2 (cap M projections B) = squareTerm s := p.2.trans (square_eq s).symm
    change (y.1,y.2.1 + Todd.t (cap M projections B) y.1,
      y.2.2 + Todd.t (cap M projections B) y.2.1 + Todd.t2 (cap M projections B) y.1) = _
    rw [t,u]
    rfl
  let y := Work.T06.lift (pullB B 8) z
  have hs : (H h ^ j) (relative h b r y) = Work.T06.lift (h^j) (relative h b m y) := by
    have hm := lower_many h b hb hh (series_commute C C L L r r) m j y
    rw [← e] at hm
    exact hm
  change Work.T06.lift (send B) ((H h ^ j) (tau (cap M projections B) y)) = _
  rw [stage,hs]
  rfl

omit [IsIntegral P] [QuasiCompact p] in
include c in
/-- f_* h^j を順像として見ると残る相対次元は m = r-j。 -/
theorem images_at (d : ℤ) {m j : ℕ} (e : r = m+j) (x : CH P d) :
    letI := source_noetherian p B
    let a := seriesAt d B l r
    let s := twisted m (c₁ B d l) (seriesAt d (crossed B B) (l.pull (across B B)) r)
    let f := (properPush B.f (Work.T03.descend p B) d).comp (c₁ B d l ^ j)
    let y := pullB B d x
    f y = powerImage m a 0 x ∧ f (linearTerm s y) = cubicImage m a (powerImage m a) 0 x ∧
      f (squareTerm s y) = relativeImage m a x := by
  have := source_noetherian p B
  let C := crossed B B
  let L := l.pull (across B B)
  let h := c₁ B d l
  let a := seriesAt d B l r
  let b := seriesAt d (crossed B B) (l.pull (across B B)) r
  let u := pullB B d
  let f := (properPush B.f (Work.T03.descend p B) d).comp (h^j)
  have hb : b 0 = 1 := DFunLike.ext _ _ (normalized_at d C L (across_charts B B l c).fibers).2
  have bb : ∀ i j, Commute (b i) (b j) := series_commute_at d C C L L r r
  have move (i : ℕ) (y : CH P d) : u (a i y) = b i (u y) :=
    moment_pull_at d rfl B C l (across_square B B) (r+i) y
  have hc (i : ℕ) : Commute h (b i) := moment_line_at d C L B.qp l (r+i)
  have push (n : ℕ) (y : CH P d) : f ((h^n) (u y)) = if m ≤ n then a (n-m) y else 0 := by
    change properPush B.f (Work.T03.descend p B) d (((h^j)*(h^n)) (u y)) = _
    rw [← pow_add]
    split
    · rename_i ge
      rw [show j+n = r+(n-m) by omega]
      rfl
    · rename_i lt
      exact (c.projection B.qp d (j+n) (by omega) y).trans (if_neg (by omega))
  have start (n : ℕ) (y : CH P d) : f ((h^n) (u y)) = powerImage m a n y := by
    rw [push,powerImage]
    split <;> rfl
  refine ⟨start 0 x,
    push_cubic m a b h u f move hc hb bb _ start 0 x,?_⟩
  have v := push_relative m a b h u f move hc hb bb push x
  rw [square_eq]
  exact v

#print axioms images_at

omit [IsIntegral P] in
include c in
/-- f_* h^j を順像として見ると残る相対次元は m = r-j。 -/
theorem images {m j : ℕ} (e : r = m+j) (x : CH P 8) :
    let a := series B l r
    let s := twisted m (c₁ B 8 l) (onSource B B l r)
    let f := (send B).comp (c₁ B 8 l ^ j)
    let y := pullB B 8 x
    f y = powerImage m a 0 x ∧ f (linearTerm s y) = cubicImage m a (powerImage m a) 0 x ∧
      f (squareTerm s y) = relativeImage m a x :=
  images_at B l c 8 e x

omit [IsIntegral P] in
include c in
theorem below_images {m j : ℕ} (e : r = m+j) (hm : 0 < m) (x : CH P 8) :
    let a := series B l r
    let s := twisted m (c₁ B 8 l) (onSource B B l r)
    let f := (send B).comp (c₁ B 8 l ^ j)
    let y := pullB B 8 x
    f y = 0 ∧ f (linearTerm s y) = cubicImage m a (powerImage m a) 0 x ∧
      f (squareTerm s y) = remainder m a x := by
  have h := images B l c e x
  have ha : series B l r 0 = 1 := DFunLike.ext _ _ (normalized B l c.fibers).2
  dsimp only at h ⊢
  rw [relative_image m (series B l r) ha (series_commute B B l l r r) (eight_end P) hm,
    powerImage,if_neg hm.not_ge] at h
  exact h

include c in
theorem below_components (M : Models p) {m j : ℕ} (e : r = m+j) (hm : 0 < m)
    (z : Carrier P) :
    let a := series B l r
    let t := cubicImage m a (powerImage m a) 0
    cuts B l (chernData M) j z = (0,t z.1,t z.2.1 + remainder m a z.1) := by
  let f := (send B).comp (c₁ B 8 l ^ j)
  let u := pullB B 8
  let s := twisted m (c₁ B 8 l) (onSource B B l r)
  have h (x : CH P 8) := below_images B l c e hm x
  rw [cut_formula B l c M e]
  change (f (u z.1),f (u z.2.1 + linearTerm s (u z.1)),
    f (u z.2.2 + linearTerm s (u z.2.1) + squareTerm s (u z.1))) = _
  rw [map_add,map_add,map_add,(h _).1,(h _).1,(h _).1,(h _).2.1,(h _).2.1,(h _).2.2,
    zero_add,zero_add]

include c in
theorem below_zero (M : Models p) {j : ℕ} (h : j+4 ≤ r) :
    cuts B l (chernData M) j = 0 := by
  apply AddMonoidHom.ext
  intro z
  rw [below_components B l c M (show r = r-j+j by omega) (by omega)]
  simp only [cubicImage,powerImage,remainder,Nat.reduceAdd,if_neg (show ¬r-j≤0 by omega),
    if_neg (show ¬r-j≤1 by omega),if_neg (show ¬r-j≤2 by omega),if_neg (show ¬r-j≤3 by omega),
    if_neg (show r-j ≠ 1 by omega),if_neg (show r-j ≠ 2 by omega),zero_mul,smul_zero,mul_zero]
  rfl

#print axioms below_zero
#check below_components
#print axioms cut_formula
#print axioms below_components
end

end Hyperplane
end H4.Stacks433.EulerGeometry
end
