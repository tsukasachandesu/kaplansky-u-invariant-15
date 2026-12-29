import H4Work09SplitRead
import H4SeedMultiplication

/-! # 整数 Chow 基底を一度移し、法 8 の全ての列を得る -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Frame
open H4.LM.Truncated H4.Initial H4.Work.T09
namespace H4.Work.T10
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {P T : Scheme.{0}}
abbrev IntegralBasis (P : Scheme.{0}) := Basis Label ℤ (CH P 0)

variable (b : IntegralBasis P) (d : IntegralBasis T)

theorem independent8 : LinearIndependent Z8 (fun i => reduce 8 (b i)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g h i
  let a : Label → ℤ := fun k => (g k).val
  have red : reduce 8 (b.equivFun.symm a) = 0 := by
    rw [Basis.equivFun_symm_apply,map_sum]
    simp only [a,map_zsmul,← Int.cast_smul_eq_zsmul Z8,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact h
  obtain ⟨y,hy⟩ := (reduce_exact 8 _).mp red
  have e := congrArg b.equivFun hy
  rw [LinearEquiv.apply_symm_apply,map_zsmul] at e
  have m := congrArg (fun z : ℤ => (z : Z8)) (congrFun e i)
  simpa [a,zsmul_eq_mul,show (8 : Z8) = 0 by decide] using m

theorem span8 : ⊤ ≤ Submodule.span Z8 (Set.range fun i => reduce 8 (b i)) := by
  intro x _
  obtain ⟨y,rfl⟩ := reduce_surjective 8 x
  have h := b.equivFun.symm_apply_apply y
  rw [Basis.equivFun_symm_apply] at h
  rw [← h,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul,← Int.cast_smul_eq_zsmul Z8]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

def ordinary : Ordinary P := Basis.mk (independent8 b) (span8 b)

@[simp] theorem ordinary_apply (i : Label) : ordinary b i = reduce 8 (b i) :=
  Basis.mk_apply _ _ _

/-- 整数 Chow 群の準同型を異なる二つの模型の間でも法 8 に降ろす。 -/
theorem congr8 (r : CH P 0 →+ CH T 0) {x y : CH P 0}
    (h : reduce 8 x = reduce 8 y) : reduce 8 (r x) = reduce 8 (r y) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,reduce_exact]
  obtain ⟨z,hz⟩ := (reduce_exact 8 (x-y)).mp (by rw [map_sub,h,sub_self])
  exact ⟨r z,by rw [hz,map_zsmul]⟩

def mod8 (r : CH P 0 →+ CH T 0) : CH P 8 →+ CH T 8 :=
  let g := Function.surjInv (reduce_surjective (T:=P) 8)
  have e : ∀ z, reduce 8 (g z) = z := Function.surjInv_eq _
  AddMonoidHom.mk' (fun z => reduce 8 (r (g z))) (by
    intro x y
    rw [← map_add,← map_add]
    apply congr8
    rw [map_add,e,e,e])

@[simp] theorem mod8_reduce (r : CH P 0 →+ CH T 0) (x : CH P 0) :
    mod8 r (reduce 8 x) = reduce 8 (r x) :=
  congr8 r (Function.surjInv_eq (reduce_surjective (T:=P) 8) _)

theorem mod8_square {Y V : Scheme.{0}} (s : CH Y 0 →+ CH P 0) (s' : CH V 0 →+ CH T 0)
    (g : CH Y 0 →+ CH V 0) (r : CH P 0 →+ CH T 0)
    (h : ∀ z, s' (g z) = r (s z)) (x : CH Y 8) :
    mod8 s' (mod8 g x) = mod8 r (mod8 s x) := by
  obtain ⟨z,rfl⟩ := reduce_surjective 8 x
  simp only [mod8_reduce,h]

/-- 添字中の eᵢ を Cᵢ で置き換える。各 eᵢ に対し 2 が一つ掛かる。 -/
def indices (i : Label) : List ℕ :=
  List.replicate i.val.1.val 1 ++ i.val.2.toList.map (fun l => 8 - l.val)

def chernWord (Q : Op P) (x : CH P 0) (w : List ℕ) : CH P 0 :=
  w.foldr (fun i y => Q i y) x

def normalized (Q : Op P) (x : CH P 0) : Prop :=
  ∀ i : Label, ((2 : ℤ) ^ i.val.2.card) • b i = chernWord Q x (indices i)

/-- 同じ順序で Eᵢ を作用させた基底であれば Cᵢ = 2Eᵢ から従う。 -/
theorem normalized_of_double (Q E : Op P) (x : CH P 0)
    (one : Q 1 = E 1)
    (twice : ∀ i, 2 ≤ i → i ≤ 8 → ∀ z, Q i z = (2 : ℤ) • E i z)
    (cells : ∀ i, b i = chernWord E x (indices i)) :
    normalized b Q x := by
  have tail (l : List (Fin 7)) :
      chernWord Q x (l.map (fun j => 8 - j.val)) =
        (2 : ℤ)^l.length • chernWord E x (l.map (fun j => 8 - j.val)) := by
    induction l with
    | nil => simp [chernWord]
    | cons i l ih =>
      simp only [List.map_cons,List.length_cons,chernWord,List.foldr_cons] at *
      rw [twice _ (by omega) (by omega),ih,map_zsmul,smul_smul,pow_succ']
  intro i
  rw [cells,indices]
  generalize i.val.1.val = n
  induction n with
  | zero => simpa using (tail i.val.2.toList).symm
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,chernWord,List.foldr_cons] at ih ⊢
    rw [one,← map_zsmul,ih]

theorem integral_transport {Q : Op P} {U : Op T} {x : CH P 0} {y : CH T 0}
    (hb : normalized b Q x) (hd : normalized d U y)
    (r : CH P 0 →+ CH T 0) (hr : r x = y)
    (comm : ∀ i z, r (Q i z) = U i (r z)) (i : Label) : r (b i) = d i := by
  have hw (w : List ℕ) : r (chernWord Q x w) = chernWord U y w := by
    induction w with
    | nil => exact hr
    | cons j w ih => exact (comm j _).trans (congrArg (U j) ih)
  have h : ((2 : ℤ) ^ i.val.2.card) • r (b i) = ((2 : ℤ) ^ i.val.2.card) • d i := by
    rw [← map_zsmul,hb,hd,hw]
  apply d.equivFun.injective
  replace h := congrArg d.equivFun h
  rw [map_zsmul,map_zsmul] at h
  funext k
  have e := congrFun h k
  simp only [Pi.smul_apply,zsmul_eq_mul] at e
  exact mul_left_cancel₀ (by positivity : (2 : ℤ)^i.val.2.card ≠ 0) e

theorem basis_map {Q : Op P} {U : Op T} {x : CH P 0} {y : CH T 0}
    (hb : normalized b Q x) (hd : normalized d U y)
    (r : CH P 0 →+ CH T 0) (hr : r x = y)
    (comm : ∀ i z, r (Q i z) = U i (r z)) (i : Label) :
    mod8 r (ordinary b i) = ordinary d i := by
  rw [ordinary_apply,mod8_reduce,integral_transport b d hb hd r hr comm,ordinary_apply]

#print axioms normalized_of_double
#print axioms ordinary
#print axioms basis_map
#print axioms mod8_square
end H4.Work.T10
end
