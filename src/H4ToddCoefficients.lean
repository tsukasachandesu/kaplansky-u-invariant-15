import H4Truncated
import H4DegreePencil

/-!
# 還元の定数項と残る二つの係数

通常の Chow 群で次数公式と主因子の消滅を先に示す。
残りは t の係数を作る持ち上げと t² の係数の法 4 の条件になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Truncated
open Generic.Cycles Generic.Cycles.Product Corrected
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (u : Terms p) (r : Resolution p)

theorem model_constant (x : P) : ((corrected u).gen (r.model x)).1 = prime 8 x := by
  change (r.model x).degree • prime 8 (r.model x).image = _
  rw [(r.model x).degree_eq_of_birational (r.dim x) (r.birational x),r.image,one_smul]

theorem degree_constant (a : Source p) :
    ((corrected u).gen a - a.degree • (corrected u).gen (r.model a.image)).1 = 0 := by
  change a.degree • prime 8 a.image - a.degree • ((corrected u).gen (r.model a.image)).1 = 0
  rw [model_constant,sub_self]

variable [IsIntegral P]

theorem lift_constant [LocallyOfFiniteType p] (n : ℕ) (z : Z P) :
    ((corrected u).liftCycle r n z).1 = cl 8 (part n z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,Prod.fst_add,hx,hy,map_add,map_add]
  | single x m =>
    rw [liftCycle,Finsupp.liftAddHom_apply_single]
    change m • (if pointCodim x = (n : ℤ) then (corrected u).gen (r.model x) else 0).1 =
      cl 8 ((Finsupp.single x m).filter fun y => Order.coheight y = n)
    by_cases h : Order.coheight x = n
    · rw [if_pos ((Low.codim_iff p x n).mpr h),model_constant,
        Finsupp.filter_single_of_pos (p := fun y : P => Order.coheight y = n) h,cl_single]
    · rw [if_neg (mt (Low.codim_iff p x n).mp h),
        Finsupp.filter_single_of_neg (p := fun y : P => Order.coheight y = n) h,map_zero]
      exact smul_zero _

theorem principal_constant [LocallyOfFiniteType p] (n : ℕ) (z : Z P) (h : Principal z) :
    ((corrected u).liftCycle r n z).1 = 0 := by
  rw [lift_constant]
  rcases part_principal (uniform_of_dimension_formula (Low.graded_of_finiteType p)) n z h with e | e
  · rw [e,map_zero]
  · rw [e,cl_principal 8 h]

/-- t 項を消す同じ y を t² 項でも使う。z は通常の CH の元でよい。 -/
def CoefficientLift (d : ℤ) (x : Carrier P) : Prop :=
  ∃ (y : (corrected u).M (d+3)) (z : chow P (d+6)),
    x.2.1 = (-2 : ℤ) • y.val.1 ∧
    x.2.2 = (-2 : ℤ) • y.val.2.1 + (4 : ℤ) • z.val

include r in
theorem multiples_iff (d : ℤ) (x : Carrier P) :
    x ∈ (corrected u).multiples d ↔ x.1 = 0 ∧ CoefficientLift u d x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨rfl,⟨y,hy⟩,0,rfl,?_⟩
    change (-2 : ℤ) • y.2.1 = (-2 : ℤ) • y.2.1 + (4 : ℤ) • (0 : CH P 8)
    rw [smul_zero,add_zero]
  · rintro ⟨h,y,z,h₁,h₂⟩
    obtain ⟨w,hw⟩ := (reduction u).surjective r (d+6) z
    change w.val.1 = z.val at hw
    have hw' : w.val ∈ (corrected u).M (d+3+3) := by
      rw [show d+3+3 = d+6 by omega]
      exact w.property
    refine ⟨y.val + (corrected u).v w.val,add_mem y.property ((corrected u).v_mem _ hw'),?_⟩
    change timesV P (y.val + timesV P w.val) = x
    rw [map_add,square,hw]
    apply Prod.ext
    · exact (zero_add _).trans h.symm
    apply Prod.ext
    · exact (add_zero _).trans h₁.symm
    · exact h₂.symm

/-- 境界展開を使わずに、係数だけから還元に接続する判定。 -/
theorem formula_iff [LocallyOfFiniteType p] (n : ℕ) :
    (corrected u).Formula r n ↔
      (∀ z : Z P, Principal z → CoefficientLift u n ((corrected u).liftCycle r n z)) ∧
      (∀ a : Source p, codim a = n → CoefficientLift u n
        ((corrected u).gen a - a.degree • (corrected u).gen (r.model a.image))) := by
  constructor
  · intro h
    exact ⟨fun z hz => ((multiples_iff u r _ _).mp (h.principal z hz)).2,
      fun a ha => ((multiples_iff u r _ _).mp (h.degree a ha)).2⟩
  · rintro ⟨hp,hd⟩
    exact ⟨fun z hz => (multiples_iff u r _ _).mpr ⟨principal_constant u r n z hz,hp z hz⟩,
      fun a ha => (multiples_iff u r _ _).mpr ⟨degree_constant u r a,hd a ha⟩⟩

/-- 原稿の経路では二係数の判定を変形に現れる射影束だけに適用する。
    任意の Y の次数公式や任意の主因子に対してこの判定を仮定する必要はない。 -/
theorem formula_of_pencil {d : ℤ} {B : Set (Decorated p)}
    {T : ∀ W : Source p, Chart (corrected u) W} (H : Corrected.Intersection T d)
    (models : Pencil.Models B r d)
    (proj : ∀ w ∈ B, (integral T d w).1 = 0 ∧ CoefficientLift u d (integral T d w))
    (log : LogResolution p) (norm : ∀ W : Source p, NormFormula W.f) :
    (corrected u).Formula r d :=
  Pencil.formula_of_intersection H
    (fun w hw => (multiples_iff u r d _).mpr (proj w hw)) models log norm

#print axioms formula_of_pencil
#print axioms degree_constant
#print axioms principal_constant
#print axioms formula_iff
end H4.LM.Truncated
end
