import H4TwoFirstWord

/-! # 余次元二の二つの生成元に対する第二合同式

Q₂ の補正には H(x) = x + tx⁴ + 4t²x⁷ を各根に施した二次係数を使う。
c² では H(c)² の二次係数 9c⁸ の Whitney 展開を使う。
試験束での交点は通常の Gr の整数 Chow 群に対する加法写像で読む。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T05.Weight H4.Work.FlagProbe.Plane
open H4.LM.Truncated H4.FlagTests H4.Work.T09.Seed
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T17
open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
attribute [local instance] integral_model model_noetherian
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {U : ℕ → AddMonoid.End G}

/-- Q₈ の係数 36 を除く Newton 展開。各添字は Chern 次数から 1 を引く。 -/
def secondTerms : List (ℤ × List ℕ) :=
  [(4,[0,0,0,0,0,0,1]),(-4,[0,0,0,0,0,2]),(-24,[0,0,0,0,1,1]),(4,[0,0,0,0,3]),
   (44,[0,0,0,1,2]),(-8,[0,0,0,4]),(36,[0,0,1,1,1]),(-36,[0,0,1,3]),
   (-18,[0,0,2,2]),(8,[0,0,5]),(-72,[0,1,1,2]),(44,[0,1,4]),(28,[0,2,3]),
   (-8,[0,6]),(-7,[1,1,1,1]),(28,[1,1,3]),(36,[1,2,2]),(-36,[1,5]),
   (-36,[2,4]),(-10,[3,3])]

theorem secondTerms_ok : ∀ t ∈ secondTerms, (∀ u ∈ t.2, u < 7) ∧
    t.2.sum + t.2.length = 8 ∧ 8 ∣ t.1 * scale t.2 := by decide

def secondQ (U : ℕ → AddMonoid.End G) : G :=
  (secondTerms.map fun t => t.1 • listWord U t.2).sum + (36 : ℤ) • grWord U 8

def secondSquare (U : ℕ → AddMonoid.End G) : G :=
  (9 : ℤ) • (grWord U 19 + grWord U 15 + grWord U 9 +
    (2 : ℤ) • (grWord U 17 + grWord U 12 + grWord U 8))

private theorem sum_mem {α : Type} (B : AddSubgroup G) (f : α → G) (l : List α)
    (h : ∀ a ∈ l, f a ∈ B) : (l.map f).sum ∈ B := by
  induction l with
  | nil => exact B.zero_mem
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    exact B.add_mem (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem secondQ_degree (U : ℕ → AddMonoid.End G) :
    secondQ U ∈ degree Gr.scheme 0 8 := by
  let B := degree Gr.scheme 0 8
  refine B.add_mem (sum_mem B _ _ ?_) (B.zsmul_mem (column_degree grGrading U 8) _)
  intro t ht
  have w := listWord_degree U t.2
  rw [(secondTerms_ok t ht).2.1] at w
  exact B.zsmul_mem w _

theorem secondSquare_degree (U : ℕ → AddMonoid.End G) :
    secondSquare U ∈ degree Gr.scheme 0 8 := by
  let B := degree Gr.scheme 0 8
  exact B.zsmul_mem (B.add_mem
    (B.add_mem (B.add_mem (column_degree grGrading U 19) (column_degree grGrading U 15))
      (column_degree grGrading U 9))
    (B.zsmul_mem (B.add_mem (B.add_mem (column_degree grGrading U 17)
      (column_degree grGrading U 12)) (column_degree grGrading U 8)) _)) _

private def testRead (b : Direct.Tests (Target τ)) (i : Fin 20) : G →+ ZMod 8 :=
  (Int.castRingHom (ZMod 8)).toAddMonoidHom.comp (sample b i)

private theorem testRead_word (s : Sweeps.Step U S) (i j : Fin 20) :
    testRead S.moments.tests i (grWord U j) =
      scale (factors j) • (if i = j then (1 : ZMod 8) else 0) := by
  change (sample S.moments.tests i (grWord U j) : ZMod 8) = _
  rw [← sample_cast,s.read_word,map_zsmul,read_col]

private theorem second_of_read (b : Direct.Tests (Target τ)) (e : EvenReads b) {x z : G}
    (hx : x ∈ degree Gr.scheme 0 2) (hz : z ∈ degree Gr.scheme 0 8)
    (h : testRead b 8 z + 4 * testRead b 1 x = 0) :
    let m := readTests b e
    8 ∣ GrNumbers.Z (fun i => m.p8 i z) + 4 * (m.p11 x - m.p2 x) := by
  let m := readTests b e
  have w := read_table b e x hx 0 (zero_mem _) z hz
  change obstruction (row (Direct.read b 0 (fromGeneric τ 8 (toFiber x)))
    (Direct.read b 1 (fromGeneric τ 8 (toFiber x)))
    (Direct.read b 2 (fromGeneric τ 8 (toFiber 0)))
    (Direct.read b 8 (fromGeneric τ 8 (toFiber z)))) = obstruction (degrees m x 0 z) at w
  rw [obstruction_row,obstruction_degrees] at w
  simp only [sample_cast,Prod.mk.injEq] at w
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (w.2.2.symm.trans h)

private theorem sum_zero (s : Sweeps.Step U S) (i : Fin 20) :
    testRead S.moments.tests i (secondTerms.map fun t => t.1 • listWord U t.2).sum = 0 := by
  apply (sum_mem (testRead S.moments.tests i).ker (fun t : ℤ × List ℕ =>
    t.1 • listWord U t.2) secondTerms)
  intro t ht
  obtain ⟨ok,wt,dvd⟩ := secondTerms_ok t ht
  obtain ⟨v,hv⟩ := sample_list s t.2 ok wt.le i
  rw [AddMonoidHom.mem_ker,map_zsmul]
  change t.1 • (sample S.moments.tests i (listWord U t.2) : ZMod 8) = 0
  rw [hv,← mul_smul,zsmul_eq_mul,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr dvd,zero_mul]

/-- 二次補正は Q₂ の場合、8 番の試験に限らず全ての試験で消える。 -/
theorem secondQ_read (s : Sweeps.Step U S) (i : Fin 20) :
    (sample S.moments.tests i (secondQ U) : ZMod 8) = 0 := by
  change testRead S.moments.tests i (secondQ U) = 0
  rw [secondQ,map_add,map_zsmul,sum_zero s,testRead_word s]
  by_cases hi : i = 8
  · rw [if_pos hi]
    decide
  · rw [if_neg hi]
    simp

theorem secondQ_test (s : Sweeps.Step U S) (e : EvenReads S.moments.tests) :
    let m := readTests _ e
    8 ∣ GrNumbers.Z (fun i => m.p8 i (secondQ U)) +
      4 * (m.p11 (grWord U 0) - m.p2 (grWord U 0)) := by
  apply second_of_read _ e (column_degree grGrading U 0) (secondQ_degree U)
  have hz : testRead S.moments.tests 8 (secondQ U) = 0 := secondQ_read s 8
  rw [hz,testRead_word s]
  decide

theorem secondSquare_test (s : Sweeps.Step U S) (e : EvenReads S.moments.tests) :
    let m := readTests _ e
    8 ∣ GrNumbers.Z (fun i => m.p8 i (secondSquare U)) +
      4 * (m.p11 (grWord U 1) - m.p2 (grWord U 1)) := by
  apply second_of_read _ e (column_degree grGrading U 1) (secondSquare_degree U)
  simp only [secondSquare,map_add,map_zsmul,testRead_word s]
  decide

#print axioms secondQ_test
#print axioms secondSquare_test
end H4.Stacks433.Two
end
