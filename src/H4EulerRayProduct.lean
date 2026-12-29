import H4EulerGraph
import H4SeedMultiplication

/-!
# 同じ底上の射影束の反復ファイバー積

線束の切断を後で同時に選べるよう、射とその普遍性を保ったまま
各因子でのモーメントの積を一つの基本類の順像で表す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Rays
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    (B : Source p) {n : ℕ} (D : Source p) (r : Fin n → (D.Y ⟶ B.Y))

structure ProductOver : Prop where
  base : ∀ i, r i ≫ₘ B.f = D.f
  build : ∀ {T : Scheme.{0}} (u : T ⟶ X) (v : Fin n → (T ⟶ B.Y)),
    (∀ i, v i ≫ₘ B.f = u) → ∃ g : T ⟶ D.Y, g ≫ₘ D.f = u ∧ ∀ i, g ≫ₘ r i = v i
  ext : ∀ {T : Scheme.{0}} (a b : T ⟶ D.Y), a ≫ₘ D.f = b ≫ₘ D.f →
    (∀ i, a ≫ₘ r i = b ≫ₘ r i) → a = b

variable [Smooth B.f] [GeometricallyIntegral B.f]

def extend : Fin (n+1) → ((totalSpace B D).Y ⟶ B.Y) :=
  Fin.cons (prod₂ D B) fun i => prod₁ D B ≫ₘ r i

theorem head : extend B D r 0 = prod₂ D B := rfl
theorem tail (i : Fin n) : extend B D r i.succ = prod₁ D B ≫ₘ r i := Fin.cons_succ ..

theorem extend_product (h : ProductOver B D r) : ProductOver B (totalSpace B D) (extend B D r) := by
  have e : prod₁ D B ≫ₘ D.f = (totalSpace B D).f := pullback.condition
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [tail,Category.assoc,h.base,e]
  · intro T u v hv
    obtain ⟨a,ha,t⟩ := h.build u (fun i => v i.succ) fun i => hv _
    let g := pullback.lift a (v 0) (ha.trans (hv 0).symm)
    refine ⟨g,?_,?_⟩
    · rw [← e,← Category.assoc]
      exact (congrArg (· ≫ₘ D.f) (pullback.lift_fst ..)).trans ha
    intro i
    cases i using Fin.cases with
    | zero => exact pullback.lift_snd ..
    | succ i =>
      rw [tail,← Category.assoc]
      exact (congrArg (· ≫ₘ r i) (pullback.lift_fst ..)).trans (t i)
  · intro T a b h₀ h₁
    apply pullback.hom_ext _ (h₁ 0)
    apply h.ext
    · rw [Category.assoc,Category.assoc]
      exact (congrArg (a ≫ₘ ·) e).trans (h₀.trans (congrArg (b ≫ₘ ·) e.symm))
    intro i
    simpa only [tail,Category.assoc,prod₁] using h₁ i.succ

#print axioms extend_product

variable [LocallyOfFiniteType p] [Infinite k] [AlgebraicGeometry.IsNoetherian X]
    (m : ℤ) (H : Line B.Y)

def powers (d : Fin n → ℕ) : AddMonoid.End (CH D.Y m) :=
  (List.ofFn fun i => c₁ D m (H.pull (r i)) ^ d i).prod

def moments (d : Fin n → ℕ) : AddMonoid.End (CH X m) :=
  (List.ofFn fun i => momAt m B H (d i)).prod

private theorem mul_eval {G : Type} [AddCommGroup G] (f g : AddMonoid.End G) (x : G) :
    (f*g) x = f (g x) := rfl

omit [AlgebraicGeometry.IsNoetherian X] in
theorem pull_one (l : Line D.Y) (j : ℕ) (z : CH D.Y m) :
    pullW B D m ((c₁ D m l ^ j) z) =
      (c₁ (totalSpace B D) m (l.pull (prod₁ D B)) ^ j) (pullW B D m z) := by
  have := source_noetherian p D
  have : AlgebraicGeometry.IsNoetherian (pullback D.f B.f) := source_noetherian p (totalSpace B D)
  have he : c₁ (front D B) m (l.pull (prod₁ D B)) =
      c₁ (totalSpace B D) m (l.pull (prod₁ D B)) :=
    same_first_at m (front D B).qp (totalSpace B D).qp _
  rw [← he]
  exact pull_power m (front D B) D.qp l j z

omit [AlgebraicGeometry.IsNoetherian X] in
theorem pull_powers (d : Fin n → ℕ) (z : CH D.Y m) :
    pullW B D m (powers B D r m H d z) =
      powers B (totalSpace B D) (fun i => prod₁ D B ≫ₘ r i) m H d (pullW B D m z) := by
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    simp only [powers,List.ofFn_succ,List.prod_cons,Line.pull_comp] at *
    rw [mul_eval,mul_eval,pull_one,ih]

variable [Smooth D.f]

theorem send_one (i : ℕ) (z : CH D.Y m) :
    sendAt m (totalSpace B D) ((c₁ (totalSpace B D) m (H.pull (prod₂ D B)) ^ i)
      (pullW B D m z)) = momAt m B H i (sendAt m D z) := by
  have := source_noetherian p D
  have := source_noetherian p B
  have : AlgebraicGeometry.IsNoetherian (pullback D.f B.f) := source_noetherian p (totalSpace B D)
  have send_eq (t : CH (pullback D.f B.f) m) :
      sendAt m (totalSpace B D) t = both m D B t := by
    rw [AddMonoidHom.comp_apply,product_send]
    exact DFunLike.congr_fun (properPush_comp (prod₂ D B) B.f
      (Work.T03.descend _ (back D B)) (Work.T03.descend _ B) m) t
  have he : c₁ (totalSpace B D) m (H.pull (prod₂ D B)) = rightOp m D B H :=
    same_first_at m (Z := pullback D.f B.f) (totalSpace B D).qp (back D B).qp _
  rw [send_eq,he]
  refine (back_power m D B H i (pullW B D m z)).trans ?_
  change sendAt m B ((c₁ B m H ^ i) (properPush (prod₂ D B) _ m (flatPull (prod₁ D B) m z))) =
    sendAt m B ((c₁ B m H ^ i) (flatPull B.f m (properPush D.f _ m z)))
  rw [base_change (IsPullback.of_hasPullback D.f B.f) _ (Work.T03.descend _ (back D B))]

#print axioms pull_powers
#print axioms send_one

theorem reduce (d : Fin (n+1) → ℕ) :
    sendAt m (totalSpace B D)
      (powers B (totalSpace B D) (extend B D r) m H d (prime m (genericPoint _))) =
    momAt m B H (d 0)
      (sendAt m D (powers B D r m H (fun i => d i.succ) (prime m (genericPoint _)))) := by
  rw [← send_one,pull_powers,pullW_top]
  unfold powers
  rw [List.ofFn_succ,List.prod_cons,mul_eval]
  simp only [head,tail]

variable [IsIntegral X] [Smooth p] [QuasiCompact p]

/-- 指定された本数の直線を同時に取る。モーメントの指数は自由。 -/
theorem product (q : QuasiProjective p) (n : ℕ) :
    ∃ D : Source p, ∃ r : Fin n → (D.Y ⟶ B.Y), Smooth D.f ∧ ProductOver B D r ∧
      ∀ (m : ℤ) (H : Line B.Y) (d : Fin n → ℕ),
        sendAt m D (powers B D r m H d (prime m (genericPoint _))) =
          moments B m H d (prime m (genericPoint X)) := by
  induction n with
  | zero =>
    refine ⟨baseSource q,Fin.elim0,?_,⟨fun i => i.elim0,?_,?_⟩,?_⟩
    · exact inferInstanceAs (Smooth (𝟙 X))
    · intro T u v _
      exact ⟨u,Category.comp_id _,fun i => i.elim0⟩
    · intro T a b e _
      simpa only [baseSource,Category.comp_id] using e
    intro m H d
    simp only [moments,powers,List.ofFn_zero,List.prod_nil]
    change properPush (𝟙 X) _ m (prime m (genericPoint X)) = prime m (genericPoint X)
    rw [properPush_id]
    rfl
  | succ n ih =>
    obtain ⟨A,r,sm,h,u⟩ := ih
    refine ⟨totalSpace B A,extend B A r,?_,extend_product B A r h,?_⟩
    · change Smooth (pullback.snd A.f B.f ≫ₘ B.f)
      infer_instance
    intro m H d
    rw [reduce,u]
    unfold moments
    rw [List.ofFn_succ (f := fun i => momAt m B H (d i))]
    rfl

#print axioms product

end H4.Stacks433.EulerGeometry.Rays
end
