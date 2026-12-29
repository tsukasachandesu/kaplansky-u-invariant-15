import H4EulerDivisor
import H4A3Euler

/-! # グラフに沿う順像と射影束のひねり -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/- ## 二つの射影束の積での順像

両方の射影の公式を同じ Chow 群に書く。係数 m は任意で、m = 0 が整数係数。
-/
variable (m : ℤ)
section
variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)}
  [LocallyOfFiniteType p] [QuasiCompact p]

abbrev sendAt (B : Source p) := properPush B.f (Work.T03.descend p B) m
abbrev send (B : Source p) := properPush B.f (Work.T03.descend p B) 8

abbrev prod₁ (D A : Source p) := pullback.fst D.f A.f
abbrev prod₂ (D A : Source p) := pullback.snd D.f A.f

variable (D A : Source p) [Smooth D.f] [GeometricallyIntegral D.f]
    [Smooth A.f] [GeometricallyIntegral A.f]

abbrev front : Source (D.f ≫ₘ p) :=
  letI : AlgebraicGeometry.IsNoetherian (pullback D.f A.f) :=
    source_noetherian p (totalSpace A D)
  letI : IsIntegral (pullback D.f A.f) := (totalSpace A D).integral
  letI : Smooth (prod₁ D A ≫ₘ D.f ≫ₘ p) := by
    unfold prod₁
    rw [← Category.assoc,pullback.condition,Category.assoc]
    exact (totalSpace A D).smooth
  ⟨_,prod₁ D A,by
    unfold prod₁
    rw [← Category.assoc,pullback.condition,Category.assoc]
    exact square_qp A D⟩

abbrev back := Work.T06.square A D

omit [QuasiCompact p] [GeometricallyIntegral D.f] in
theorem product_send (z : CH (pullback D.f A.f) m) :
    sendAt m D (sendAt m (front D A) z) = sendAt m A (sendAt m (back D A) z) := by
  have e : (prod₁ D A ≫ₘ D.f) = (prod₂ D A ≫ₘ A.f) := pullback.condition
  have a := properPush_comp (prod₁ D A) D.f (Work.T03.descend _ (front D A))
    (Work.T03.descend p D) m
  have b := properPush_comp (prod₂ D A) A.f (Work.T03.descend _ (back D A))
    (Work.T03.descend p A) m
  change ((sendAt m D).comp (sendAt m (front D A))) z = ((sendAt m A).comp (sendAt m (back D A))) z
  apply DFunLike.congr_fun
  refine a.symm.trans (Eq.trans ?_ b)
  simp only [e]

variable [Infinite k]

omit [Smooth D.f] [GeometricallyIntegral D.f] in
theorem send_power (q : QuasiProjective p) [AlgebraicGeometry.IsNoetherian X]
    (L : Line X) (i : ℕ) (z : CH D.Y m) :
    sendAt m D ((c₁ D m (L.pull D.f) ^ i) z) = (first L q m ^ i) (sendAt m D z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',pow_succ']
    change sendAt m D (c₁ D m _ ((c₁ D m _ ^ i) z)) = first L q m ((first L q m ^ i) (sendAt m D z))
    rw [← ih]
    exact projection q D ((Work.T03.projection_norm p).source D) _ _ _ _

variable [AlgebraicGeometry.IsNoetherian X]
abbrev momAt (l : Line D.Y) (i : ℕ) : AddMonoid.End (CH X m) :=
  (sendAt m D).comp ((c₁ D m l ^ i).comp (pullB D m))
abbrev mom (l : Line D.Y) := moment D ((Work.T03.projection_norm p).source D) l

omit [QuasiCompact p] in
theorem pull_power (q : QuasiProjective p) (L : Line X) (i : ℕ) (z : CH X m) :
    pullB D m ((first L q m ^ i) z) = (c₁ D m (L.pull D.f) ^ i) (pullB D m z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',pow_succ']
    change pullB D m (first L q m ((first L q m ^ i) z)) = c₁ D m _ ((c₁ D m _ ^ i) (pullB D m z))
    rw [Euler.pull_first q D,ih]

abbrev both := (sendAt m D).comp (sendAt m (front D A))

abbrev leftOp (l : Line D.Y) : AddMonoid.End (CH (pullback D.f A.f) m) :=
  c₁ (front D A) m (l.pull (prod₁ D A))
abbrev rightOp (h : Line A.Y) : AddMonoid.End (CH (pullback D.f A.f) m) :=
  c₁ (back D A) m (h.pull (prod₂ D A))

theorem same_first_at {Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Z]
    {q t : Z ⟶ Spec (.of k)} [LocallyOfFiniteType q] [LocallyOfFiniteType t]
    (u : QuasiProjective q) (v : QuasiProjective t) (l : Line Z) :
    first l u m = first l v m := by
  apply ext_prime
  intro z
  unfold first
  rw [Work.T04.first_prime,Work.T04.first_prime]

omit [QuasiCompact p] [GeometricallyIntegral D.f] [AlgebraicGeometry.IsNoetherian X] in
theorem lr_commute (l : Line D.Y) (h : Line A.Y) :
    Commute (leftOp m D A l) (rightOp m D A h) := by
  have : AlgebraicGeometry.IsNoetherian (pullback D.f A.f) := source_noetherian p (totalSpace A D)
  have e : leftOp m D A l = first (l.pull (prod₁ D A)) (square_qp A D) m :=
    same_first_at m (front D A).qp (square_qp A D) _
  rw [e]
  exact first_commute (square_qp A D) _ _ _

omit [QuasiCompact p] [GeometricallyIntegral D.f] [AlgebraicGeometry.IsNoetherian X] in
theorem front_power (l : Line D.Y) (i : ℕ) (z : CH (pullback D.f A.f) m) :
    both m D A ((leftOp m D A l ^ i) z) = sendAt m D ((c₁ D m l ^ i) (sendAt m (front D A) z)) := by
  have := source_noetherian p D
  exact congrArg (sendAt m D) (send_power m (front D A) D.qp l i z)

omit [QuasiCompact p] [GeometricallyIntegral D.f] [AlgebraicGeometry.IsNoetherian X] in
theorem back_power (h : Line A.Y) (i : ℕ) (z : CH (pullback D.f A.f) m) :
    both m D A ((rightOp m D A h ^ i) z) = sendAt m A ((c₁ A m h ^ i) (sendAt m (back D A) z)) := by
  have := source_noetherian p A
  exact (product_send m D A _).trans (congrArg (sendAt m A) (send_power m (back D A) A.qp h i z))

omit [QuasiCompact p] [GeometricallyIntegral D.f] in
theorem product_moment (l : Line D.Y) (h : Line A.Y) (i j : ℕ) (b : D.Y) :
    both m D A ((rightOp m D A h ^ i)
      ((leftOp m D A l ^ j) (prime m (Flag.liftPoint (prod₁ D A) b)))) =
    momAt m A h i (sendAt m D ((c₁ D m l ^ j) (prime m b))) := by
  have := source_noetherian p D
  have := source_noetherian p A
  have : AlgebraicGeometry.IsNoetherian (pullback D.f A.f) := source_noetherian p (totalSpace A D)
  have pull : (leftOp m D A l ^ j) (prime m (Flag.liftPoint (prod₁ D A) b)) =
      flatPull (prod₁ D A) m ((c₁ D m l ^ j) (prime m b)) := by
    rw [← flatPull_prime]
    exact (pull_power m (front D A) D.qp l j _).symm
  rw [pull,back_power m]
  change sendAt m A ((c₁ A m h ^ i) (properPush (prod₂ D A) _ m _)) =
    sendAt m A ((c₁ A m h ^ i) (flatPull A.f m (properPush D.f _ m _)))
  rw [base_change (IsPullback.of_hasPullback D.f A.f) _ (Work.T03.descend _ (back D A))]

end

/- ## 射影のグラフ

第一射影のファイバーの生成点の剰余体上でグラフを作る。
第二射影の像が低次元なら、第二射影に沿う順像は消える。
-/
section
variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)}
  [LocallyOfFiniteType p]
variable (D A : Source p) [Smooth D.f] [GeometricallyIntegral D.f]
    [Smooth A.f] [GeometricallyIntegral A.f]

def Graph (l : Line D.Y) (h : Line A.Y) (x : X) (z : ↥(pullback D.f A.f)) : Prop :=
  ∃ g : ↥(pullback D.f A.f), prod₁ D A g = Flag.liftPoint D.f x ∧
    residueDegree (prod₁ D A) g = 1 ∧ Order.height (prod₂ D A g) < Order.height g ∧
    ∃ s : kappa g, s ≠ 0 ∧ ∀ y : ↥(pullback D.f A.f), ∀ hy : y ⋖ g, y ≠ z →
      RegularRatio (frames (l.pull (prod₁ D A))) (frames (h.pull (prod₂ D A))) s hy.1.le

section
variable {P Q : Scheme.{0}} {Z : Scheme.{0}}

theorem degree_one (f : P ⟶ Q) (i : Z ⟶ P) [SurjectiveOnStalks (i ≫ₘ f)] (z : Z) :
    residueDegree f (i z) = 1 := by
  apply Nat.eq_one_of_dvd_one
  refine ⟨residueDegree i z,?_⟩
  rw [← Cycles.residueDegree_comp,residueDegree_one]

theorem push_one_at (f : P ⟶ Q) [IsProper f] (d : DivisorCriterion f) (x : P)
    (h : residueDegree f x = 1) :
    properPush f d m (prime m x) = prime m (f x) := by
  have e : properPush f d m (prime m x) =
      (residueDegree f x : ℤ) • prime m (f x) := properPush_single _ _ _ _
  rw [e,h,Nat.cast_one,one_zsmul]

theorem push_drop (q : Q ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (f : P ⟶ Q) [IsProper f] (d : DivisorCriterion f) (x : P)
    (h : Order.height (f x) < Order.height x) :
    properPush f d m (prime m x) = 0 := by
  have e : properPush f d m (prime m x) =
      (residueDegree f x : ℤ) • prime m (f x) := properPush_single _ _ _ _
  have z : residueDegree f x = 0 := by
    by_contra hn
    exact h.ne (ResidueHeight.height_image q f x hn)
  rw [e,z,Nat.cast_zero,zero_zsmul]
end

variable [Infinite k] [AlgebraicGeometry.IsNoetherian X]
variable {D A} {l : Line D.Y} {h : Line A.Y} {x : X} {z : ↥(pullback D.f A.f)}

theorem Graph.eliminate (G : Graph D A l h x z) :
    ∃ (g : ↥(pullback D.f A.f)) (a : ℤ),
      (∀ n : ℕ, momAt m D l n (prime m x) = both m D A ((leftOp m D A l ^ n) (prime m g))) ∧
      (∀ n : ℕ, both m D A ((rightOp m D A h ^ n) (prime m g)) = 0) ∧
      leftOp m D A l (prime m g) - rightOp m D A h (prime m g) = a • prime m z := by
  have : AlgebraicGeometry.IsNoetherian (pullback D.f A.f) := source_noetherian p (totalSpace A D)
  obtain ⟨g,ef,deg,lt,s,hs,reg⟩ := G
  obtain ⟨a,div⟩ := supported_difference _ _ m z hs reg
  refine ⟨g,a,?_,?_,?_⟩
  · intro n
    have hg : sendAt m (front D A) (prime m g) = prime m (Flag.liftPoint D.f x) :=
      (push_one_at m _ _ _ deg).trans (congrArg (prime m) ef)
    have := source_noetherian p D
    rw [front_power m,hg,← flatPull_prime]
    rfl
  · intro n
    have hg : sendAt m (back D A) (prime m g) = 0 :=
      push_drop m (A.f ≫ₘ p) _ _ _ lt
    rw [back_power m,hg,map_zero,map_zero]
  · change Work.T04.first (frames (l.pull (prod₁ D A))) m (front D A).qp (prime m g) -
      Work.T04.first (frames (h.pull (prod₂ D A))) m (square_qp A D) (prime m g) = _
    rw [Work.T04.first_prime,Work.T04.first_prime]
    exact div

theorem Graph.first_formula {b : D.Y}
    (G : Graph D A l h x (Flag.liftPoint (prod₁ D A) b)) :
    ∃ a : ℤ, ∀ n : ℕ, momAt m D l n (prime m x) =
      a • ∑ i ∈ Finset.range n, momAt m A h i (sendAt m D ((c₁ D m l ^ (n-1-i)) (prime m b))) := by
  obtain ⟨g,a,eg,hg,div⟩ := G.eliminate m
  refine ⟨a,fun n => ?_⟩
  rw [eg,graph_sum _ _ (lr_commute m D A l h) _ _ _ a div hg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact product_moment m D A l h i (n-1-i) b

theorem Graph.second_formula {b : A.Y}
    (G : Graph D A l h x z) (sec : prod₂ D A z = b) (unit : residueDegree (prod₂ D A) z = 1)
    (van : leftOp m D A l (prime m z) = 0) :
    ∃ a : ℤ, ∀ n : ℕ, momAt m D l (n+1) (prime m x) =
      a • sendAt m A ((c₁ A m h ^ n) (prime m b)) := by
  obtain ⟨g,a,eg,hg,div⟩ := G.eliminate m
  refine ⟨a,fun n => ?_⟩
  have hz : sendAt m (back D A) (prime m z) = prime m b :=
    (push_one_at m _ _ _ unit).trans (congrArg (prime m) sec)
  rw [eg,graph_last _ _ (lr_commute m D A l h) _ _ _ a div hg van,back_power m,hz]

end

/- ## 対角上での相対超平面束

二つの射影による超平面束の差は、対角から来る任意の素サイクルを消す。
-/
section
section
variable {P Q S : Scheme.{0}}

def difference (L M : Line P) := L.tensor M.dual

theorem pull_difference (f : Q ⟶ P) (L M : Line P) :
    (difference L M).pull f = difference (L.pull f) (M.pull f) := by
  unfold difference Line.tensor Line.dual Line.pull
  congr 1
  funext z
  exact (map_mul (framePull f) _ _).trans (congrArg (_ * ·) (map_inv (framePull f) _))

theorem difference_first {k : Type} [Field k] [Infinite k]
    {p : P ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian P]
    (q : QuasiProjective p) (L M : Line P) (m : ℤ) :
    first (difference L M) q m = first L q m - first M q m := by
  rw [difference,first_tensor,sub_eq_add_neg]
  exact congrArg (_ + ·) (A3.first_dual q M m)

theorem section_closed (g : Q ⟶ P) [IsSeparated g] (i : P ⟶ Q) (e : (i ≫ₘ g) = 𝟙 P) :
    IsClosedImmersion i := by
  have : IsClosedImmersion (i ≫ₘ g) := by rw [e]; infer_instance
  exact IsClosedImmersion.of_comp _ g

theorem section_point (g : Q ⟶ P) [IsSeparated g] (i : P ⟶ Q) (e : (i ≫ₘ g) = 𝟙 P) (x : P) :
    g (i x) = x ∧ residueDegree g (i x) = 1 := by
  have : SurjectiveOnStalks (i ≫ₘ g) := by rw [e]; infer_instance
  exact ⟨by rw [← Scheme.Hom.comp_apply,e]; rfl,degree_one g i x⟩
end

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)}
variable (D A : Source p)

variable (δ : X ⟶ D.Y) (e : (δ ≫ₘ D.f) = 𝟙 X)

def diagonal (e : (δ ≫ₘ D.f) = 𝟙 X) : A.Y ⟶ pullback D.f A.f :=
  pullback.lift (A.f ≫ₘ δ) (𝟙 A.Y) (by rw [Category.assoc,e,Category.comp_id,Category.id_comp])

theorem diagonal_front : (diagonal D A δ e ≫ₘ prod₁ D A) = A.f ≫ₘ δ := pullback.lift_fst ..
theorem diagonal_back : (diagonal D A δ e ≫ₘ prod₂ D A) = 𝟙 A.Y := pullback.lift_snd ..

instance diagonal_closed : IsClosedImmersion (diagonal D A δ e) :=
  section_closed (prod₂ D A) _ (diagonal_back D A δ e)

variable [LocallyOfFiniteType p] [QuasiCompact p] [Infinite k]
    [Smooth D.f] [GeometricallyIntegral D.f] [Smooth A.f] [GeometricallyIntegral A.f]

omit [QuasiCompact p] [GeometricallyIntegral D.f] in
theorem diagonal_vanish {S : Scheme.{0}} (u v : D.Y ⟶ S) (L : Line S)
    (same : (δ ≫ₘ u) = (δ ≫ₘ v)) (b : A.Y) :
    leftOp m D A (difference (L.pull u) (L.pull v)) (prime m (diagonal D A δ e b)) = 0 := by
  let i := diagonal D A δ e
  let t := prod₂ D A ≫ₘ A.f ≫ₘ p
  have it : (i ≫ₘ t) = A.f ≫ₘ p := by
    unfold i t
    rw [← Category.assoc,diagonal_back,Category.id_comp]
  have : Smooth (i ≫ₘ t) := by rw [it]; infer_instance
  let B : Source t := ⟨A.Y,i,by rw [it]; exact A.qp⟩
  let L' := (difference (L.pull u) (L.pull v)).pull (prod₁ D A)
  have : AlgebraicGeometry.IsNoetherian (pullback D.f A.f) := source_noetherian p (totalSpace A D)
  have := source_noetherian p A
  have hi : sendAt m B (prime m b) = prime m (i b) := push_one_at m i _ b (residueDegree_one i b)
  have eq : (i ≫ₘ prod₁ D A ≫ₘ u) = (i ≫ₘ prod₁ D A ≫ₘ v) := by
    unfold i
    rw [← Category.assoc,diagonal_front,Category.assoc,same,
      ← Category.assoc (diagonal D A δ e),diagonal_front,Category.assoc]
  have zero : c₁ B m (L'.pull i) = 0 := by
    have : AlgebraicGeometry.IsNoetherian B.Y := source_noetherian _ B
    change first _ B.qp m = 0
    unfold L'
    rw [pull_difference,pull_difference,difference_first,← Line.pull_comp,← Line.pull_comp,
      ← Line.pull_comp,← Line.pull_comp,Category.assoc,Category.assoc,eq,sub_self]
  change first L' (front D A).qp m (prime m (i b)) = 0
  rw [same_first_at m (front D A).qp (square_qp A D),← hi]
  refine (projection (square_qp A D) B ((Work.T03.projection_norm t).source B)
    (Work.T03.descend _ B) m L' (prime m b)).symm.trans ?_
  rw [zero,AddMonoidHom.zero_apply,map_zero]

end

/- ## 超平面束を底の直線束でひねったときの順像
-/
section
variable {k : Type} [Field k] [Infinite k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian X]
    (D : Source p) [Smooth D.f] [GeometricallyIntegral D.f]
    (q : QuasiProjective p) (L : Line D.Y) (h : Line X) {r : ℕ}

omit [QuasiCompact p] in
theorem normalized_at (chart : Fiber.Fibers p D.f (frames L) r) :
    Normalized (momAt m D L) r := by
  have := source_noetherian p D
  exact ⟨fun i hi x => (Fiber.projection D.qp chart m i hi.le x).trans (if_neg hi.ne),
    fun x => (Fiber.projection D.qp chart m r le_rfl x).trans (if_pos rfl)⟩

def integrate : AddMonoid.End (CH D.Y m) →+ AddMonoid.End (CH X m) where
  toFun A := (sendAt m D).comp (A.comp (pullB D m))
  map_zero' := by ext; simp
  map_add' _ _ := by rw [AddMonoidHom.add_comp,AddMonoidHom.comp_add]

omit [Smooth D.f] [GeometricallyIntegral D.f] in
theorem send_neg_power (i : ℕ) (z : CH D.Y m) :
    sendAt m D (((-c₁ D m (h.pull D.f)) ^ i) z) = ((-first h q m) ^ i) (sendAt m D z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',pow_succ']
    change sendAt m D (-(c₁ D m _ (((-c₁ D m _) ^ i) z))) =
      -(first h q m (((-first h q m) ^ i) (sendAt m D z)))
    rw [map_neg,← ih]
    exact congrArg Neg.neg (projection q D ((Work.T03.projection_norm p).source D) _ _ _ _)

theorem twist_all (n : ℕ) :
    momAt m D (difference L (h.pull D.f)) n =
      ∑ i ∈ Finset.range (n+1), n.choose i • ((-first h q m)^(n-i) * momAt m D L i) := by
  have := source_noetherian p D
  let A := c₁ D m L
  let B := -c₁ D m (h.pull D.f)
  have c : Commute A B := by
    have k : Commute A (c₁ D m (h.pull D.f)) := first_commute D.qp m L (h.pull D.f)
    apply DFunLike.ext
    intro x
    change A (-(c₁ D m _ x)) = -(c₁ D m _ (A x))
    rw [map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun k.eq x)
  have e : c₁ D m (difference L (h.pull D.f)) = A+B :=
    (difference_first D.qp L _ _).trans (sub_eq_add_neg _ _)
  change integrate m D (c₁ D m _ ^ n) = _
  rw [e,c.add_pow,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_comm,← nsmul_eq_mul,map_nsmul,(c.pow_pow i (n-i)).eq]
  congr 1
  apply DFunLike.ext
  intro x
  exact send_neg_power m D q h (n-i) ((A^i) (pullB D m x))

theorem twist_at (chart : Fiber.Fibers p D.f (frames L) r) (n : ℕ) :
    momAt m D (difference L (h.pull D.f)) (r+n) =
      ∑ i ∈ Finset.range (n+1), (r+n).choose (n-i) • ((-first h q m)^(n-i) * momAt m D L (r+i)) := by
  rw [twist_all m D q,add_assoc,Finset.sum_range_add,Finset.sum_eq_zero,zero_add]
  · apply Finset.sum_congr rfl
    intro i hi
    have he := Finset.mem_range.1 hi
    rw [← Nat.choose_symm (show r+i ≤ r+n by omega),Nat.add_sub_add_left]
  · intro i hi
    have e : momAt m D L i = 0 := DFunLike.ext _ _ ((normalized_at m D L chart).1 i (Finset.mem_range.1 hi))
    rw [e,mul_zero,smul_zero]

include q in
theorem twist_normalized_at (chart : Fiber.Fibers p D.f (frames L) r) :
    Normalized (momAt m D (difference L (h.pull D.f))) r := by
  constructor
  · intro n hn x
    rw [twist_all m D q,Finset.sum_eq_zero]
    · rfl
    intro i hi
    have := Finset.mem_range.1 hi
    have e : momAt m D L i = 0 := DFunLike.ext _ _ ((normalized_at m D L chart).1 i (by omega))
    rw [e,mul_zero,smul_zero]
  · intro x
    have e := twist_at m D q L h chart 0
    rw [Nat.add_zero,Finset.sum_range_one,Nat.sub_zero,Nat.choose_zero_right,one_nsmul,pow_zero,
      one_mul,Nat.add_zero] at e
    rw [e]
    exact (normalized_at m D L chart).2 x

/- 既存の法 8 の補正作用に対する特殊化。 -/
theorem normalized (chart : Fiber.Fibers p D.f (frames L) r) :
    Normalized (mom D L) r :=
  normalized_at 8 D L chart

theorem twist (chart : Fiber.Fibers p D.f (frames L) r) (n : ℕ) :
    mom D (difference L (h.pull D.f)) (r+n) =
      ∑ i ∈ Finset.range (n+1), (r+n).choose (n-i) • ((-first h q 8)^(n-i) * mom D L (r+i)) :=
  twist_at 8 D q L h chart n

include q in
theorem twist_normalized (chart : Fiber.Fibers p D.f (frames L) r) :
    Normalized (mom D (difference L (h.pull D.f))) r :=
  twist_normalized_at 8 D q L h chart
end

section
variable {k : Type} [Field k] [Infinite k]
theorem same_first {Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Z]
    {q t : Z ⟶ Spec (.of k)} [LocallyOfFiniteType q] [LocallyOfFiniteType t]
    (u : QuasiProjective q) (v : QuasiProjective t) (l : Line Z) :
    first l u 8 = first l v 8 :=
  same_first_at 8 u v l

variable {P Q : Scheme.{0}}
theorem push_one (f : P ⟶ Q) [IsProper f] (d : DivisorCriterion f) (x : P)
    (h : residueDegree f x = 1) :
    properPush f d 8 (prime 8 x) = prime 8 (f x) :=
  push_one_at 8 f d x h
end

end H4.Stacks433.EulerGeometry
