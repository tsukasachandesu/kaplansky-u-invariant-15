import H4EighthTransfer

/-! # 初期表を満たす整数値写像の存在判定

共通模型で読み取る 0, 2, 8 の三行の偶性が必要十分。
ここで構成する写像は合同式用の補助写像であり、通常の Gr の
指定された 23 個の交点次数との同定は主張しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM.Truncated H4.FlagTests H4.Work.T09.Seed
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T17
namespace H4.CommonField.Eighth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {τ : Symmetric.F →+* ℂ} (b : Direct.Tests (Target τ))

def sample (i : Fin 20) : G →+ ℤ :=
  (extract b.D b.word i).comp (specializeGr τ)

def EvenReads : Prop :=
  ∀ i : Fin 20, i = 0 ∨ i = 2 ∨ i = 8 →
    ∀ x ∈ degree Gr.scheme 0 (index i).1, 2 ∣ sample b i x

theorem sample_cast (i : Fin 20) (x : G) :
    Direct.read b i (fromGeneric τ 8 (toFiber x)) = (sample b i x : ZMod 8) := by
  rw [specialize_reduce,Direct.read,modEight_reduce]
  rfl

private def halve (a : G →+ ℤ) (h : ∀ x, 2 ∣ a x) : G →+ ℤ where
  toFun x := a x / 2
  map_zero' := by simp
  map_add' x y := by rw [map_add]; have := h x; omega

private def halfRow (e : EvenReads b) (i : Fin 20) (hi : i = 0 ∨ i = 2 ∨ i = 8) :
    G →+ ℤ :=
  halve ((sample b i).comp (projectCH grGrading 0 (index i).1))
    (fun x => e i hi _ (projectCH_mem _ _ _ x))

private theorem twice (e : EvenReads b) (i : Fin 20) (hi : i = 0 ∨ i = 2 ∨ i = 8)
    {x : G} (hx : x ∈ degree Gr.scheme 0 (index i).1) :
    sample b i x = 2 * halfRow b e i hi x := by
  change sample b i x = 2 * (sample b i (projectCH grGrading 0 (index i).1 x) / 2)
  rw [projectCH_fix _ hx]
  have := e i hi x hx
  omega

def readTests (e : EvenReads b) : GrNumbers.Tests where
  p11 := halfRow b e 0 (by decide)
  p2 := halfRow b e 0 (by decide) - sample b 1
  p5 i := if i = 0 then halfRow b e 2 (by decide) else 0
  p8 i := if i = 0 then halfRow b e 8 (by decide) else 0

private theorem table_eq (m : GrNumbers.Tests) (x y z : G) :
    obstruction (after b (fromGeneric τ 8) (toFiber x,toFiber y,toFiber z)) =
      obstruction (degrees m x y z) ↔
    4 * (sample b 0 x : ZMod 8) = 0 ∧
    2 * ((sample b 2 y : ZMod 8) - sample b 0 x) =
      4 * ((m.p11 x + sum5 (fun i => m.p5 i y) : ℤ) : ZMod 8) ∧
    (sample b 8 z : ZMod 8) + 4 * sample b 1 x =
      ↑(Z (fun i => m.p8 i z) + 4 * (m.p11 x - m.p2 x)) := by
  change obstruction (row (Direct.read b 0 (fromGeneric τ 8 (toFiber x)))
    (Direct.read b 1 (fromGeneric τ 8 (toFiber x)))
    (Direct.read b 2 (fromGeneric τ 8 (toFiber y)))
    (Direct.read b 8 (fromGeneric τ 8 (toFiber z)))) = _ ↔ _
  rw [obstruction_row,obstruction_degrees]
  simp only [sample_cast,Prod.mk.injEq]

theorem read_table (e : EvenReads b) :
    TableMod (readTests b e) (after b (fromGeneric τ 8)) := by
  intro x hx y hy z hz
  rw [table_eq,twice b e 0 (by decide) hx,twice b e 2 (by decide) hy,twice b e 8 (by decide) hz]
  have h : (8 : ZMod 8) = 0 := by decide
  simp [readTests,sum5,Z]
  constructor
  · linear_combination (halfRow b e 0 (by decide) x : ZMod 8) * h
  · linear_combination -(halfRow b e 0 (by decide) x : ZMod 8) * h

theorem even_of_four (a : ℤ) (ha : 4 * (a : ZMod 8) = 0) : 2 ∣ a := by
  have h : ((4*a : ℤ) : ZMod 8) = 0 := by push_cast; exact ha
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  change (8 : ℤ) ∣ 4*a at h
  omega

theorem table_iff_even :
    (∃ m, TableMod m (after b (fromGeneric τ 8))) ↔ EvenReads b := by
  refine ⟨?_,fun e => ⟨_,read_table b e⟩⟩
  rintro ⟨m,t⟩ i (rfl|rfl|rfl) x hx
  · exact even_of_four _ ((table_eq b m x 0 0).mp
      (t x hx 0 (zero_mem _) 0 (zero_mem _))).1
  · have h := ((table_eq b m 0 x 0).mp (t 0 (zero_mem _) x hx 0 (zero_mem _))).2.1
    simp only [map_zero,Int.cast_zero,sub_zero,zero_add] at h
    apply even_of_four
    have eight : (8 : ZMod 8) = 0 := by decide
    linear_combination 2 * h + (sum5 (fun i => m.p5 i x) : ZMod 8) * eight
  · have h := ((table_eq b m 0 0 x).mp (t 0 (zero_mem _) 0 (zero_mem _) x hx)).2.2
    simp only [map_zero,Int.cast_zero,mul_zero,add_zero,sub_zero] at h
    have hz : 2 ∣ Z (fun i => m.p8 i x) := by unfold Z; omega
    obtain ⟨k,hk⟩ := hz
    apply even_of_four
    rw [h,hk,Int.cast_mul,Int.cast_ofNat,← mul_assoc,show (4 : ZMod 8)*2 = 0 by decide,zero_mul]

#print axioms read_table
#print axioms table_iff_even
end H4.CommonField.Eighth
end
