import H4SeedColumns
import H4SeedOGr

/-!
# 一般対角形式の直交 Grassmann 多様体の基底選択

先頭六段の余次元は 6 から 1、後続九段の余次元は 9 から 1 まで減少する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.LM.Corrected
variable {P X : Scheme.{0}} {p : P ⟶ Spec (.of K₀)}
  {U Q : Op P} {D : Planes p} {n : ℕ} {s : Stage X P}
  {ρ : CH P 0 →+ CH X 0}

def codim (i : I) : ℕ := if i.val < 6 then 6-i.val else 15-i.val

theorem codim_pos (i : I) : 0 < codim i := by unfold codim; split <;> omega

def action (U Q : Op P) (i : I) := (if i.val < 6 then U else Q) (codim i)

/-- 幾何学的な各段のデータ。次の開集合は Chow 計算の開集合と同じものを使う。
    各段の Cut は Frame.bundleCut によって部分束の幾何から作れる。 -/
inductive Chain (D : Planes p) (U Q : Op P) :
    ℕ → ∀ {X : Scheme.{0}}, Stage X P → (CH P 0 →+ CH X 0) → Prop
  | start {X : Scheme.{0}} {s : Stage X P} (base : Pull P X) (h : Good D s 0) :
      Chain D U Q 0 s base.hom
  | step {X Y : Scheme.{0}} {s : Stage X P} {ρ : CH P 0 →+ CH X 0} (i : I)
      (prev : Chain D U Q i.val s ρ)
      (cut : Cut ρ Y (codim i) (action U Q i)) (r : Selection D s i cut.j) :
      Chain D U Q (i.val+1) r.next cut.next

theorem Chain.geometry (a : Chain D U Q n s ρ) :
    Good D s n ∧ H4.Generic.Cycles.Frame.Tower U Q ρ := by
  induction a with
  | start b h => exact ⟨h,.start b⟩
  | step i _ cut r ih =>
    refine ⟨r.good ih.1,.step ih.2 (codim_pos i) ?_ cut⟩
    unfold action; split <;> simp

theorem Chain.acyclic (a : Chain D U Q 15 s ρ) : Low.PositiveZero X :=
  a.geometry.1.terminal

theorem Chain.generation [IsIntegral P] (a : Chain D U Q 15 s ρ)
    (wh : Whitney U Q) (d : ℕ) : degree P 0 d ≤ words Q d :=
  a.geometry.2.generated wh a.acyclic d

theorem Chain.initial_degrees [IsIntegral P] [LocallyOfFiniteType p]
    (a : Chain D U Q 15 s ρ) (wh : Whitney U Q) :
    chow P 2 ≤ (words Q 2).map (reduce 8) ∧
    chow P 5 ≤ (words Q 5).map (reduce 8) ∧
    chow P 8 ≤ (words Q 8).map (reduce 8) := by
  have h := a.geometry.2.chow_span p wh a.acyclic
  exact ⟨h 2,h 5,h 8⟩

#print axioms Chain.acyclic
#print axioms Chain.generation
#print axioms Chain.initial_degrees
end H4.Generic.Cycles.Diagonal
end
