import H4A5Whitney
import H4A3Euler

/-! # A6　過剰な直線束列の次元消滅
各交叉で、直線束の由来するスキーム上の像の次元が少なくとも一つ下がる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A6
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [CompactSpace P]

open scoped IsMulCommutative
open _root_.Kaplansky.Twist

variable (W : Source p)

section
variable {Z : Scheme.{0}} (π : W.Y ⟶ Z)

/-- 交叉の非零項では像が真に特殊化する。 -/
theorem drop [AlgebraicGeometry.IsNoetherian W.Y] (l : Line W.Y) (e : ∀ x y : W.Y, π y = π x → y ∈ l.chart x)
    (x y : W.Y) (ne : (frames l).frameCycle x y ≠ 0) : π y < π x := by
  have h : y ⋖ x := by
    by_contra bad
    exact ne ((frames l).frameAway bad)
  have le : π y ≤ π x := Specializes.map h.1.le π.continuous
  refine lt_of_le_not_ge le fun back => ne ?_
  have he : π y = π x := (Specializes.antisymm back le).eq
  rw [Frames.frameAt _ h,Frames.transition_order_zero _ h (e x y he)]

theorem ordinary_zero (ls : List (Line W.Y))
    (reg : ∀ l ∈ ls, ∀ x y : W.Y, π y = π x → y ∈ l.chart x)
    (x : W.Y) (low : Order.height (π x) < (ls.length : ℕ∞)) (m : ℤ) :
    (ls.map (c₁ W m)).prod (prime m x) = 0 := by
  have := source_noetherian p W
  induction ls generalizing x with
  | nil => simp at low
  | cons l ls ih =>
    have c : Commute (c₁ W m l) (ls.map (c₁ W m)).prod :=
      Euler.word_commute W.qp id m l ls
    rw [List.map_cons,List.prod_cons,c.eq]
    change (ls.map (c₁ W m)).prod (c₁ W m l (prime m x)) = 0
    rw [c₁,Work.T06.first,Work.T04.first_prime]
    apply Low.of_primes (ls.map (c₁ W m)).prod.ker ((frames l).frameCycle x)
    intro y hy
    apply ih (fun a ha => reg a (List.mem_cons_of_mem _ ha)) y
    have h := Order.height_add_one_le (drop W π l (reg l (by simp)) x y hy)
    rw [List.length_cons,Nat.cast_succ] at low
    exact lt_of_not_ge fun bad => low.not_ge ((add_le_add_left bad _).trans h)

omit [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] in
private theorem steps (ls : List (Line W.Y)) (z : Graded W.Y) (d : ℤ) :
    (ls.map (C W)).prod.val z d = Work.T06.lift (ls.map (c₁ W 8)).prod (z (d-ls.length)) := by
  induction ls generalizing d with
  | nil => rw [List.length_nil,Nat.cast_zero,sub_zero]; rfl
  | cons a ls ih =>
    change Work.T06.lift (c₁ W 8 a) ((ls.map (C W)).prod.val z (d-1)) = _
    rw [ih,List.length_cons,show d-1-ls.length = d-↑(ls.length+1 : ℕ) by omega]
    rfl

omit [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] in
private theorem divides (ls : List (Line W.Y)) :
    (ls.map (C W)).prod ∣ Work.T06.word W ls := by
  induction ls with
  | nil => exact dvd_refl _
  | cons l ls ih =>
    change C W l * _ ∣ f 4 (U W) (C W l) * Work.T06.word W ls
    apply mul_dvd_mul _ ih
    exact ⟨1 + U W * C W l ^ 3 + 4 * U W ^ 2 * C W l ^ 6,by rw [fourth_coordinate]; ring⟩

theorem pulled_zero (ls : List (Line W.Y))
    (reg : ∀ l ∈ ls, ∀ x y : W.Y, π y = π x → y ∈ l.chart x)
    (low : ∀ x : W.Y, Order.height (π x) < (ls.length : ℕ∞)) :
    Work.T06.word W ls = 0 := by
  have h : (ls.map (c₁ W 8)).prod = 0 := by
    apply ext_prime
    exact fun x => ordinary_zero W π ls reg x (low x) 8
  have zero : (ls.map (C W)).prod = 0 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    funext d
    rw [steps,h]
    rfl
  exact zero_dvd_iff.mp (zero ▸ divides W ls)

end

theorem dimension (ls : List (Line W.Y)) (h : W.dim < ls.length ∨ Excess p W ls) :
    Work.T06.word W ls = 0 := by
  rcases h with h|⟨Z,q,π,ls,ts,_,_,_,_,low,rfl⟩
  · apply pulled_zero W (𝟙 W.Y) ls (fun l _ x y e => by
      change y = x at e
      subst y
      exact l.mem x)
    intro x
    have a : Order.height (genericPoint W.Y) < (ls.length : ℕ∞) := by
      rw [← ENat.natCast_toNat W.finiteDim]
      exact_mod_cast h
    exact lt_of_le_of_lt (Order.height_mono (show x ≤ genericPoint W.Y from genericPoint_specializes x)) a
  · have z : Work.T06.word W (ls.map (Line.pull π)) = 0 := by
      apply pulled_zero W π
      · intro l hl x y e
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
        change π y ∈ a.chart (π x)
        rw [e]
        exact a.mem _
      · intro x
        rw [List.length_map]
        exact low _
    unfold Work.T06.word at *
    rw [List.map_append,List.prod_append,z,zero_mul]

def charts : ∀ Y : Source p, Chart (corrected (chernData (models p)).terms) Y :=
  Raw.chart _ (sections _ A5.smooth_whitney)

theorem dim_eval (d : ℤ) (ls : List (Line W.Y)) (h : W.dim < ls.length ∨ Excess p W ls) :
    Raw.eval (raw (chernData (models p))) d ⟨W,ls⟩ = 0 := by
  change push (chernData (models p)) W d (Work.T06.word W ls) = 0
  rw [dimension W ls h,map_zero]

#print axioms charts
#print axioms dim_eval
end H4.Stacks433.A6
end
