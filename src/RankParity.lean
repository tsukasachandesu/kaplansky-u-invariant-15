import CriticalLoss
import IndexParity

/-! At the first dimension at which the congruence fails, its residue
only depends on the rank of a section over the coordinate field. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {d n k : ℕ} {U : Submodule F L} {V : Submodule F E}
    {a : Fin n → F} {x : Fin n → L}

theorem section_lead_rank {a : ℤ} {Z : Submodule F E} (hw : Z.FG) (h1 : 1 ≤ Z)
    (hg : Generates Z) (hz : Lead d (growth Z) a) (hu : U.FG) :
    Lead d (sectionDim (Z.map (IsScalarTower.toAlgHom F E L).toLinearMap) U)
      (dim (extend E U) * a) := by
  obtain ⟨k,hk⟩ := squeeze_rank hw h1 hg U hu
  let r := dim (extend E U)
  have h := hz.scale r
  have h' := (hz.shift k).scale r
  apply squeeze h (section_poly (hw.map _) hu) h'
  · apply Eventually.of_forall
    intro i
    unfold r extend dim sectionDim growth
    unfold dim
    exact_mod_cast (hk i).1
  · apply Eventually.of_forall
    intro i
    unfold r extend dim sectionDim growth
    unfold dim
    exact_mod_cast (hk i).2


theorem rank_subspace (hv : V.FG) (hu : U.FG)
    (he : V.map (IsScalarTower.toAlgHom F E L).toLinearMap = space F x) :
    ∃ A : Submodule F L, A ≤ U ∧
      sectionDim (space F x) A = dim (extend E U) • growth V := by
  have hfin : FiniteDimensional E (span E (U : Set L)) := Module.Finite.of_fg hu.span
  obtain ⟨v,hv',_,hli⟩ := exists_fun_fin_finrank_span_eq E (U : Set L)
  refine ⟨span F (Set.range v),span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hv' i
  funext i
  rw [←he,sectionDim,←Submodule.map_pow,map_mul_eq_action,
    Pi.smul_apply,smul_eq_mul,growth,dim,dim,dim,rank_expansion v _ hli (hv.pow i),Int.natCast_mul]
  rfl

theorem section_lower_bound (hv : V.FG) (h1 : 1 ≤ V) (hg : Generates V)
    (hu : U.FG) (he : V.map (IsScalarTower.toAlgHom F E L).toLinearMap = space F x)
    (hd : TailDeg (k+2) (growth V)) :
    TailDeg (k+1) (sectionDim (space F x) U - dim (extend E U) • growth V) := by
  obtain ⟨c,hc⟩ := hd.exists_lead
  have hb := section_lead_rank hv h1 hg hc hu
  rw [he] at hb
  have h' := hb.sub (hc.scale (dim (extend E U)))
  rw [sub_self] at h'
  exact tail_iff.mpr h'

theorem rank_parity (h : GrowthParity k a)
    (hv : V.FG) (h1 : 1 ≤ V) (hg : Generates V) (hu : U.FG)
    (he : V.map (IsScalarTower.toAlgHom F E L).toLinearMap = space F x)
    (hq : (∑ i,algebraMap F L (a i) * x i ^ 2) = 0)
    (hd : TailDeg (k+2) (growth V)) :
    EvenSection (k+1) (sectionDim (space F x) U - dim (extend E U) • growth V) := by
  have hl := section_lower_bound hv h1 hg hu he hd
  apply (EvenSection.next_iff hl).mpr
  obtain ⟨A,ha,ha'⟩ := rank_subspace hv hu he
  rw [←ha'] at hl ⊢
  exact parity_quotient (x := x) (Z := fun n => space F x ^ n * A)
    h hu (coherent_powers _ _) (fun _ => Submodule.smul_mono le_rfl ha)
    (fun _ _ _ => by rw [hq,zero_mul]; exact zero_mem _) hl

#print axioms rank_parity
end Kap15.Hilbert
end
