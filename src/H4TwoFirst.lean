import H4TwoFirstWord

/-! # TwoTests の第一合同式を通常の商束の二つの補正多項式で計算する

Q₂ に根の変換 x ↦ x+t x⁴ を作用させた一次係数は c s₄−s₅、
c² に H(c)² を使ったときは 2c⁵ となる。試験束での重複因子の 4 倍性により
cQ₂² を 20 列の基底に書き換える必要がない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T05.Weight H4.Work.FlagProbe.Plane
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T17
open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
attribute [local instance] integral_model model_noetherian
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {U : ℕ → AddMonoid.End G}

def firstQ (U : ℕ → AddMonoid.End G) : G :=
  grWord U 6 - (3 : ℤ) • listWord U [0,1,1] - grWord U 5 +
    (5 : ℤ) • grWord U 4 + grWord U 3 - (5 : ℤ) • grWord U 2

def firstSquare (U : ℕ → AddMonoid.End G) : G := (2 : ℤ) • grWord U 7

theorem firstQ_degree (U : ℕ → AddMonoid.End G) :
    firstQ U ∈ degree Gr.scheme 0 5 := by
  let D := degree Gr.scheme 0 5
  exact D.sub_mem (D.add_mem (D.add_mem
    (D.sub_mem (D.sub_mem (column_degree grGrading U 6)
      (D.zsmul_mem (listWord_degree U [0,1,1]) _)) (column_degree grGrading U 5))
      (D.zsmul_mem (column_degree grGrading U 4) _)) (column_degree grGrading U 3))
    (D.zsmul_mem (column_degree grGrading U 2) _)

theorem firstSquare_degree (U : ℕ → AddMonoid.End G) :
    firstSquare U ∈ degree Gr.scheme 0 5 :=
  (degree Gr.scheme 0 5).zsmul_mem (column_degree grGrading U 7) _

open H4.Work.T09.Seed H4.FlagTests H4.LM.Truncated

private theorem first_of_samples (b : Direct.Tests (Target τ)) (e : EvenReads b) {x y : G}
    (hx : x ∈ degree Gr.scheme 0 2) (hy : y ∈ degree Gr.scheme 0 5)
    (h : 2 * ((sample b 2 y : ZMod 8) - (sample b 0 x : ZMod 8)) = 0) :
    let m := readTests b e
    2 ∣ m.p11 x + sum5 (fun i => m.p5 i y) := by
  have eq := read_table b e x hx y hy 0 (zero_mem _)
  change obstruction (row (Direct.read b 0 (fromGeneric τ 8 (toFiber x)))
    (Direct.read b 1 (fromGeneric τ 8 (toFiber x)))
    (Direct.read b 2 (fromGeneric τ 8 (toFiber y)))
    (Direct.read b 8 (fromGeneric τ 8 (toFiber 0)))) = _ at eq
  rw [obstruction_row,obstruction_degrees] at eq
  have hm := congrArg (fun z : ZMod 8 × ZMod 8 × ZMod 8 => z.2.1) eq
  dsimp only at hm
  rw [sample_cast,sample_cast,h] at hm
  exact even_of_four _ hm.symm

theorem sample_column (s : Sweeps.Step U S) (i j : Fin 20) :
    (sample S.moments.tests i (grWord U j) : ZMod 8) =
      scale (factors j) • (if i = j then 1 else 0 : ZMod 8) := by
  rw [← sample_cast,s.read_word,map_zsmul,read_col]

theorem firstQ_test (s : Sweeps.Step U S) (e : EvenReads S.moments.tests) :
    let m := readTests _ e
    2 ∣ m.p11 (grWord U 0) + sum5 (fun i => m.p5 i (firstQ U)) := by
  refine first_of_samples _ e (x:=grWord U 0) (y:=firstQ U) (column_degree grGrading U 0) (firstQ_degree U) ?_
  obtain ⟨z,h⟩ := sample_list s [0,1,1] (by simp) (by decide) 2
  simp only [firstQ,map_sub,map_add,map_zsmul,zsmul_eq_mul,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sample_column s,h]
  clear h
  revert z
  decide

theorem firstSquare_test (s : Sweeps.Step U S) (e : EvenReads S.moments.tests) :
    let m := readTests _ e
    2 ∣ m.p11 (grWord U 1) + sum5 (fun i => m.p5 i (firstSquare U)) := by
  refine first_of_samples _ e (x:=grWord U 1) (y:=firstSquare U) (column_degree grGrading U 1) (firstSquare_degree U) ?_
  simp only [firstSquare,map_zsmul,zsmul_eq_mul,Int.cast_mul,
    Int.cast_ofNat,sample_column s]
  decide

#print axioms firstQ_test
#print axioms firstSquare_test
end H4.Stacks433.Two
end
