import H4Work09GrCongruences
import H4FlagMomentExpansion

/-! # E1 の比較を既存の 20 列と制限で消える類に分ける

分裂側の試験行列は対角とその下だけを使う。普通の Gr 側の生成と
交点数、指定列との比較、残りの類の消滅は幾何入力。
-/
noncomputable section
open AlgebraicGeometry Kaplansky H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.Corrected H4.LM.Truncated
namespace H4.Work.T09.GrNumbers
open Direct (index scale factors col)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def place {A : Type*} [Zero A] (d : ℕ) (x : A) : A × A × A :=
  (if d = 2 then x else 0, if d = 5 then x else 0, if d = 8 then x else 0)

/-- 非零なのは Q₂, c², Q₅, Q₈ の列。 -/
def score (i : Fin 20) : Triple :=
  if i = 0 ∨ i = 2 then (0,4,0) else if i = 1 then (0,0,4) else
    if i = 8 then (0,0,2) else 0

variable {T : Scheme.{0}} (b : Direct.Tests T)

theorem scaled_column (i : Fin 20) :
    obstruction (Direct.probe b (place (index i).1 (scale (factors i) • col b i))) =
      score i := by
  have part (j : Fin 20) (d : ℕ) :
      Direct.read b j (if (index i).1 = d then scale (factors i) • col b i else 0) =
        if (index i).1 = d then scale (factors i) • (if j = i then 1 else 0 : ZMod 8)
        else 0 := by split <;> simp [Direct.read_col]
  simp only [place,Direct.probe,AddMonoidHom.coe_mk,ZeroHom.coe_mk,part,obstruction_row]
  clear part
  revert i
  decide

abbrev Three := G × G × G

def profile (m : Tests) : Three →+ Triple where
  toFun v := obstruction (degrees m v.1 v.2.1 v.2.2)
  map_zero' := by simp [obstruction_degrees,sum5,Z]
  map_add' := by
    intros
    simp only [obstruction_degrees,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,
      Prod.mk.injEq,sum5,Z,map_add,Int.cast_add,Int.cast_sub,Int.cast_mul]
    exact ⟨(zero_add _).symm,by ring,by ring⟩

def specialize (s : CH Gr.fiber 8 →+ CH T 8) : Three →+ Carrier T where
  toFun v := (s (toFiber v.1),s (toFiber v.2.1),s (toFiber v.2.2))
  map_zero' := by simp [toFiber]
  map_add' := by intros; simp [toFiber]

/-- K には直交束の階数関係と、高次因子を三つ以上持つ語を入れられる。
    生成は通常の Gr 上で十分で、独立性は不要。 -/
theorem table_of_columns (m : Tests) (s : CH Gr.fiber 8 →+ CH T 8)
    (X : Fin 20 → G) (K : Set Three)
    (span : ∀ x ∈ degree Gr.scheme 0 2, ∀ y ∈ degree Gr.scheme 0 5,
      ∀ z ∈ degree Gr.scheme 0 8, (x,y,z) ∈ AddSubgroup.closure
        (Set.range (fun i => place (index i).1 (X i)) ∪ K))
    (cols : ∀ i, s (toFiber (X i)) = scale (factors i) • col b i)
    (values : ∀ i, profile m (place (index i).1 (X i)) = score i)
    (vanish : ∀ v ∈ K, specialize s v = 0 ∧ profile m v = 0) :
    TableMod m (Direct.after b s) := by
  let f := (obstruction.comp (Direct.probe b)).comp (specialize s)
  have h : AddSubgroup.closure (Set.range (fun i => place (index i).1 (X i)) ∪ K) ≤
      (f - profile m).ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro v hv
    change f v - profile m v = 0
    apply sub_eq_zero.mpr
    rcases hv with ⟨i,rfl⟩ | hv
    · have e : specialize s (place (index i).1 (X i)) =
          place (index i).1 (scale (factors i) • col b i) := by
        rw [← cols]
        have part (d : ℕ) : s (toFiber (if (index i).1 = d then X i else 0)) =
            if (index i).1 = d then s (toFiber (X i)) else 0 := by split <;> simp [toFiber]
        simp only [place,specialize,AddMonoidHom.coe_mk,ZeroHom.coe_mk,part]
      rw [values,← scaled_column b i,← e]
      rfl
    · simp [f,(vanish v hv).1,(vanish v hv).2]
  intro x hx y hy z hz
  exact sub_eq_zero.mp (show f (x,y,z) - profile m (x,y,z) = 0 from
    h (span x hx y hy z hz))

#print axioms scaled_column
#print axioms table_of_columns
end H4.Work.T09.GrNumbers
end
