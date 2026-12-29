import H4FlagIndices
import H4ProjectiveIndex
import H4Components

/-! The last 10-dimensional chart, over the field after the 16, 14, 12 steps.
We recover its actual coefficients and compare the residual index with s 4. -/
noncomputable section
namespace Kap15.H4Index
open CliffordAlgebra Index Nine H4Coordinates QuadricCycle.Chart
open PfTenKNEvenCliffordBaseChange


namespace Indices
variable {F : Type} [Field F] {f : K₀ →+* F} {b : Fin 16 → F}
  [Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t)] (d : Indices f b)

namespace LastChart
variable {d} (l : d.LastChart)

abbrev nine : Fin 9 → l.M := fun k => l.r (d.c k)

theorem nz9 (k) : l.nine k ≠ 0 := (map_ne_zero l.r).mpr (d.cnz k)

instance charZero : CharZero l.M := by
  have := charZero_stage f
  exact (RingHom.charZero_iff (l.r.comp d.u).injective).mp inferInstance

theorem division : NoZeroDivisors (NineAlg l.nine) := by
  have := charZero_stage f
  have := d.qRun.path.neTwo
  exact residual_nine d.c d.cnz d.div l.first

instance chartFact : Fact (∀ x : ChartFrac l.M 7, x^2 ≠ radicand (m := 7) l.ten + 0*x) :=
  chart_field (m := 7) l.ten l.nz

instance integral : AlgebraicGeometry.IsIntegral (projective l.ten) :=
  (projective_integral_open (m := 7) l.ten l.nz).1

/-- The function field of the last projective quadric is the endpoint of the flag. -/
def projectiveIso : (projective l.ten).functionField ≃+* d.T :=
  (projectiveField (m := 7) l.ten l.nz).symm.trans l.iso

theorem projectiveIso_over (x : l.M) :
    l.projectiveIso (projectiveBaseMap (m := 7) l.ten l.nz x) = l.t x := by
  rw [← projectiveField_const (m := 7) l.ten l.nz x]
  exact (congrArg l.iso ((projectiveField (m := 7) l.ten l.nz).symm_apply_apply _)).trans (l.onBase x)

set_option maxHeartbeats 900000 in
/-- Use uniqueness of the exact height after three matrix doublings. This
identifies the index on the nine-form, not just that of the original 15-form. -/
theorem formula :
    Exact (Chart (m := 7) l.ten) (d.s 4)
      (NineAlg (fun k => algebraMap l.M (Chart (m := 7) l.ten) (l.nine k))) ∧
    (d.s 4 ≠ 4 ↔ Nonempty (even (Diag l.ten) →ₐ[l.M] NineAlg l.nine)) := by
  have := charZero_stage f
  have := d.qRun.path.neTwo
  let Q := Chart (m := 7) l.ten
  have : NeZero (2 : Q) := NeZero.nat_of_injective (n := 2) (algebraMap l.M Q).injective
  have : NeZero (2 : d.T) := NeZero.nat_of_injective (n := 2) l.t.injective
  let : Invertible (2 : d.T) := invertibleOfNonzero (NeZero.ne _)
  have := l.division
  obtain ⟨hf,hr,hc⟩ := cliffordEven_finrank_and_center (n := 4) l.nine l.nz9
  have : Nontrivial (NineAlg l.nine) := Module.nontrivial_of_finrank_pos (R := l.M)
    (by rw [hr]; decide)
  obtain ⟨j,hj,_,test⟩ := indexFormula (m := 7) (i := 4) (A := NineAlg l.nine) l.ten l.nz hr hc
  have heightQ : Exact Q j (NineAlg (fun k => algebraMap l.M Q (l.nine k))) :=
    .equiv (cliffordEvenBaseChange l.nine) hj
  have heightT := transport_odd (n := 4) _ heightQ l.iso
  have he : (fun k => l.iso (algebraMap l.M Q (l.nine k))) = (fun k => d.v (d.c k)) := by
    rw [l.eq]
    exact funext fun k => l.onBase (l.nine k)
  rw [he] at heightT
  obtain ⟨e⟩ := d.split.map d.v
  have step : Exact d.T j (EvenAlg (fun k => d.v (d.u (coeff f k)))) :=
    .equiv ((evenEquivOfIsometry e).trans (diagonalThreePlanes (m := 8) _
      ((map_ne_zero d.v).mpr (d.cnz 0)))) (.matrix (.matrix (.matrix heightT)))
  have eq : d.s 4 = j := d.sRun.finish.unique step
  rw [eq]
  exact ⟨heightQ,test⟩

theorem projectiveHeight :
    letI := l.integral
    Exact (projective l.ten).functionField (d.s 4)
      (NineAlg (fun k => projectiveBaseMap (m := 7) l.ten l.nz (l.nine k))) := by
  let Q := Chart (m := 7) l.ten
  have : NeZero (2 : Q) := NeZero.nat_of_injective (n := 2) (algebraMap l.M Q).injective
  have := l.integral
  have he := transport_odd (n := 4) _ l.formula.1 (projectiveField (m := 7) l.ten l.nz)
  have eq : (fun k => projectiveBaseMap (m := 7) l.ten l.nz (l.nine k)) =
      (fun k => projectiveField (m := 7) l.ten l.nz (algebraMap l.M Q (l.nine k))) :=
    funext fun _ => (projectiveField_const (m := 7) l.ten l.nz _).symm
  rw [eq]
  exact he

theorem tenData (h : d.s 4 < 4) : TenData l.nine l.ten := by
  apply ten_data l.nz9 l.division l.nz
  intro stay
  let Q := Chart (m := 7) l.ten
  have : NeZero (2 : Q) := NeZero.nat_of_injective (n := 2) (algebraMap l.M Q).injective
  let c := fun k => algebraMap l.M Q (l.nine k)
  have : NoZeroDivisors (NineAlg c) := stay
  obtain ⟨hf,hr,_⟩ := cliffordEven_finrank_and_center (n := 4) c
    (fun k => (map_ne_zero _).mpr (l.nz9 k))
  have : Nontrivial (NineAlg c) := Module.nontrivial_of_finrank_pos (R := Q) (by rw [hr]; decide)
  exact (ne_of_lt h) (l.formula.1.unique (.division hr))

/-- The partner is the two-component decomposition over the last base field. -/
def Partner : Prop :=
  Nonempty (even (Diag l.ten) ≃ₐ[l.M] NineAlg l.nine × NineAlg l.nine)

theorem comparison (h : d.s 4 < 4) : l.Partner :=
  (l.tenData h).components l.nz9

theorem partner_iff : l.Partner ↔ d.s 4 = 3 := by
  constructor
  · rintro ⟨e⟩
    have h := l.formula.2.mpr ⟨(AlgHom.fst l.M _ _).comp e.toAlgHom⟩
    exact (d.sLast.resolve_left h).1
  · intro h
    exact l.comparison (by omega)

/-- The auxiliary 6-, 3- and 4-dimensional forms and the actual smaller indices. -/
theorem auxiliary (h : l.Partner) : Nonempty (Auxiliary l.nine l.ten) :=
  (l.tenData (by rw [l.partner_iff.mp h]; decide)).auxiliary l.nz9 l.division

#print axioms projectiveIso_over
#print axioms partner_iff
#print axioms auxiliary
#print axioms formula
#print axioms projectiveHeight
#print axioms tenData
end LastChart
end Indices
end Kap15.H4Index
end
