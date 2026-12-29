import H4TwoOperators

/-! # 法 2 の商束作用と可換な作用素の環 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T10 H4.Work.T10.Family
open H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Stacks433.A3 H4.Stacks433.B
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Work.T05.Weight
open H4.Work.T09 H4.Work.T17 H4.CommonField H4.CommonField.Eighth
open H4.CommonField.Eighth.Sweeps H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

local notation "π₀" => IAS.genericMap Gr.π
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber :=
  H4.Generic.Cycles.Diagonal.noeth (IAS.genericMap Gr.π)


variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {U : ℕ → AddMonoid.End G}

open H4.Work.T09.Direct (applyList)
abbrev ρ₂ : CH Gr.fiber 8 →+ CH Gr.fiber 2 := residue 2 (by decide)

section
variable {P : Scheme.{0}}

/-- 法 8 の任意の加法的作用を法 2 に降ろす。 -/
private theorem congr_two (g : AddMonoid.End (CH P 8)) {x y : CH P 0}
    (h : reduce 2 x = reduce 2 y) :
    residue 2 (by decide) (g (reduce 8 x)) = residue 2 (by decide) (g (reduce 8 y)) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,← map_sub]
  obtain ⟨z,hz⟩ := (reduce_exact 2 (x-y)).mp (by rw [map_sub,h,sub_self])
  rw [hz,map_zsmul,map_zsmul,residue_zero]

def onTwo (g : AddMonoid.End (CH P 8)) : AddMonoid.End (CH P 2) :=
  let f := Function.surjInv (reduce_surjective (T:=P) 2)
  have e : ∀ y, reduce 2 (f y) = y := Function.surjInv_eq _
  AddMonoidHom.mk' (fun y => residue 2 (by decide) (g (reduce 8 (f y)))) (by
    intro x y
    rw [← map_add,← map_add,← map_add]
    exact congr_two g (by rw [map_add,e,e,e]))

theorem onTwo_reduce (g : AddMonoid.End (CH P 8)) (x : CH P 0) :
    onTwo g (reduce 2 x) = residue 2 (by decide) (g (reduce 8 x)) :=
  congr_two g (Function.surjInv_eq (reduce_surjective (T:=P) 2) _)

theorem onTwo_residue (g : AddMonoid.End (CH P 8)) (x : CH P 8) :
    onTwo g (residue 2 (by decide) x) = residue 2 (by decide) (g x) := by
  obtain ⟨x,rfl⟩ := reduce_surjective 8 x
  rw [residue_reduce,onTwo_reduce]
end

def ordinary (i : ℕ) := onTwo (mod8End (Q i))

theorem ordinary_reduce (i : ℕ) (x : CH Gr.fiber 0) :
    ordinary i (reduce 2 x) = reduce 2 (Q i x) := by
  rw [ordinary,onTwo_reduce,mod8End_reduce,residue_reduce]

def CommutesTwo : Prop :=
  ∀ i j : ℕ, 0 < i → i < j → j ≤ 8 → ∀ x : Gr.fiber,
    reduce 2 (Q i (Q j (prime 0 x))) = reduce 2 (Q j (Q i (prime 0 x)))

theorem CommutesTwo.mul (h : CommutesTwo) {i j : ℕ} (hi : 0 < i) (hj : i < j) (bd : j ≤ 8) :
    ordinary i * ordinary j = ordinary j * ordinary i := by
  apply ext_prime
  intro x
  change ordinary i (ordinary j (reduce 2 (prime 0 x))) =
    ordinary j (ordinary i (reduce 2 (prime 0 x)))
  simp only [ordinary_reduce]
  exact h i j hi hj bd x

variable {A : Type*} [CommRing A] {q : ℕ → A} {v : A →+ CH Gr.fiber 2}

structure Action (q : ℕ → A) (v : A →+ CH Gr.fiber 2) : Prop where
  unit : v 1 = reduce 2 (prime 0 (genericPoint Gr.fiber))
  mul : ∀ i, 0 < i → i ≤ 8 → ∀ z, ordinary i (v z) = v (q i * z)

open scoped IsMulCommutative in
/-- 可換環は作用素環の中で生成する。Chow 群に積を仮定しない。 -/
theorem CommutesTwo.action (h : CommutesTwo) :
    ∃ (A : Type) (_ : CommRing A) (q : ℕ → A) (v : A →+ CH Gr.fiber 2), Action q v := by
  let s : Set (AddMonoid.End (CH Gr.fiber 2)) := {x | ∃ i, 0 < i ∧ i ≤ 8 ∧ x = ordinary i}
  have c : ∀ x ∈ s, ∀ y ∈ s, x*y = y*x := by
    rintro _ ⟨i,hi,bi,rfl⟩ _ ⟨j,hj,bj,rfl⟩
    rcases lt_trichotomy i j with e|e|e
    · exact h.mul hi e bj
    · rw [e]
    · exact (h.mul hj e bi).symm
  let B := Subring.closure s
  letI : IsMulCommutative B := Subring.isMulCommutative_closure c
  let q : ℕ → B := fun i => if a : 0 < i ∧ i ≤ 8 then
    ⟨ordinary i,Subring.subset_closure ⟨i,a.1,a.2,rfl⟩⟩ else 0
  let v : B →+ CH Gr.fiber 2 := AddMonoidHom.mk'
    (fun b : B => b.val (reduce 2 (prime 0 (genericPoint Gr.fiber)))) (by intros; rfl)
  refine ⟨B,inferInstance,q,v,rfl,?_⟩
  intro i hi bd z
  dsimp only [q]
  rw [dif_pos (And.intro hi bd)]
  rfl

/-- 添字のリストの最後に正次数の作用を一つ足す。 -/
theorem append_factor {B : Type} [AddCommGroup B] (b : ℕ → AddMonoid.End B)
    (l : List ℕ) (i : ℕ) (hi : 0 < i) (x : B) :
    applyList b (indices (l ++ [i])) x = b i (applyList b (indices l) x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rfl
  | cons j l ih => exact ih (b (j-1+1) x)

def RestrictsTwo (U : ℕ → AddMonoid.End G) : Prop :=
  ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x ∈ degree Gr.scheme 0 n,
    reduce 2 (Gr.restrictCH (shift grGrading U i x)) =
      reduce 2 (Q i (Gr.restrictCH x))

theorem index_weight (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) :
    (indices l).sum + (indices l).length = l.sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h := hl i (by simp)
    have a := ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
    change ((i-1) :: indices l).sum + ((i-1) :: indices l).length = _
    rw [List.sum_cons,List.length_cons,List.sum_cons]
    omega

theorem Action.value (b : Action q v) (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) (wt : l.sum ≤ 8) :
    reduce 2 (fiberWord l) = v (l.map q).prod := by
  induction l using List.reverseRecOn with
  | nil => exact b.unit.symm
  | append_singleton l i ih =>
    have p := hl i (by simp)
    have pos : ∀ j ∈ l, 0 < j := fun j hj => hl j (by simp [hj])
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at wt
    have eq : fiberWord (l ++ [i]) = Q i (fiberWord l) := append_factor Q l i p _
    rw [eq,← ordinary_reduce,ih pos (by omega),b.mul i p (by omega),
      List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,mul_comm]

theorem RestrictsTwo.value (h : RestrictsTwo U) (l : List ℕ)
    (hl : ∀ i ∈ l, 0 < i) (wt : l.sum ≤ 8) :
    topWord U l = reduce 2 (fiberWord l) := by
  induction l using List.reverseRecOn with
  | nil =>
    change reduce 2 (Gr.restrictCH (prime 0 (genericPoint Gr.scheme))) = _
    rw [Gr.restrict_unit]
    rfl
  | append_singleton l i ih =>
    have p := hl i (by simp)
    have pos : ∀ j ∈ l, 0 < j := fun j hj => hl j (by simp [hj])
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at wt
    have degree := listWord_degree U (indices l)
    rw [index_weight l pos] at degree
    have eq : fiberWord (l ++ [i]) = Q i (fiberWord l) := append_factor Q l i p _
    have e : listWord U (indices (l ++ [i])) =
        shift grGrading U i (listWord U (indices l)) := append_factor _ l i p _
    rw [topWord,e,h _ _ p wt _ degree,eq,← ordinary_reduce,← ordinary_reduce]
    exact congrArg (ordinary i) (ih pos (by omega))

#print axioms CommutesTwo.action
#print axioms Action.value
#print axioms RestrictsTwo.value
end H4.Stacks433.Two
end
