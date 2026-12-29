import H4BModTwo

/-! # B1　上の次数から順に核公式を閉じる -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}

theorem chow_above {d : ℤ} (h : ((Order.height (genericPoint P)).toNat : ℤ) < d)
    {z : CH P 8} (hz : z ∈ chow P d) : z = 0 := by
  have le : chow P d ≤ ⊥ := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,hx,rfl⟩
    unfold pointCodim at hx
    omega
  exact le hz

/-- 一次項の任意の証人を、二成分を同時に使う組に拡張する。 -/
theorem lift_first (u : Terms p) (r : Resolution p) (d : ℤ) (y : CH P 8)
    (hy : y ∈ chow P (d+3)) :
    ∃ b, ((-2 : ℤ) • y,b) ∈ pairs u d := by
  obtain ⟨x,hx⟩ := (reduction u).surjective r (d+3) ⟨y,hy⟩
  change x.val.1 = y at hx
  refine ⟨(-2 : ℤ) • x.val.2.1, (multiples_pairs u r d _).mp ?_⟩
  rw [← hx]
  exact ⟨x.val,x.property,rfl⟩

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (M : Models p) (r : Resolution p) (d : ℤ)

theorem pairs_degree {z : CH P 8 × CH P 8} (hz : z ∈ pairs (chernData M).terms d) :
    z.2 ∈ chow P (d+6) := by
  unfold pairs at hz
  induction hz using AddSubgroup.closure_induction with
  | mem z h =>
    rcases h with ⟨V,hv,rfl⟩ | ⟨y,hy,rfl⟩
    · have e := (term_degrees M V).1
      rw [hv,show d+3+3 = d+6 by omega] at e
      exact (chow P _).zsmul_mem e _
    · exact (chow P _).zsmul_mem hy _
  | zero => exact (chow P _).zero_mem
  | add _ _ _ _ ha hb => exact (chow P _).add_mem ha hb
  | neg _ _ ha => exact (chow P _).neg_mem ha

/-- 二次項の次数で法 4 の像が消えるとき、一次項の法 2 の等式が必要十分。 -/
theorem degree_iff_mod_two
    (top : ∀ z ∈ chow P (d+6), residue 4 (by decide) z = 0) :
    (corrected (chernData M).terms).DegreeFormula r d ↔ ModTwo (chernData M).terms r d := by
  rw [← first_iff_mod_two]
  refine ⟨first_of_degree _ r d,fun h => (degree_iff_pairs _ r d).mpr ?_⟩
  intro W hw
  let u := (chernData M).terms
  let z := u W - W.degree • u (r.model W.image)
  have hz : z.2 ∈ chow P (d+6) := (diff_degrees M r d W hw).2
  obtain ⟨y,hy,ey⟩ := h W hw
  obtain ⟨b,hb⟩ := lift_first u r d y hy
  let a := ((-2 : ℤ) • y,b)
  have hm : (z-a).2 ∈ chow P (d+6) := (chow P _).sub_mem hz (pairs_degree M d hb)
  obtain ⟨c,hc,ec⟩ := (residue_exact p 4 (by decide) (d+6) _ hm).mp (top _ hm)
  have ha : (z-a).1 = 0 := sub_eq_zero.mpr ey
  have hd : z-a ∈ pairs u d := AddSubgroup.subset_closure (Or.inr ⟨c,hc,Prod.ext ha ec⟩)
  have mem := (pairs u d).add_mem hd (show a ∈ pairs u d from hb)
  rw [sub_add_cancel] at mem
  exact mem

theorem kernel_iff_mod_two (h : ((Order.height (genericPoint P)).toNat : ℤ) < d+6) :
    let u := (chernData (Cotangent.models p)).terms
    ((corrected u).M d).toAddSubgroup ⊓ (reduction u).red.ker =
      (corrected u).multiples d ↔ ModTwo u r d := by
  refine (A6.kernel_iff_degree r d).trans (degree_iff_mod_two _ r d ?_)
  intro z hz
  rw [chow_above h hz,map_zero]

/-- 最上位の三次数では、核公式と主因子の持ち上げの消滅に追加の比較は要らない。 -/
theorem formula_top (h : ((Order.height (genericPoint P)).toNat : ℤ) < d+3) :
    (corrected (chernData (Cotangent.models p)).terms).Formula r d := by
  let M := Cotangent.models p
  apply A6.of_degree
  apply (degree_iff_pairs _ r d).mpr
  intro W hw
  obtain ⟨h₁,h₂⟩ := diff_degrees M r d W hw
  have e : (chernData M).terms W - W.degree • (chernData M).terms (r.model W.image) = 0 :=
    Prod.ext (chow_above h h₁) (chow_above (by omega) h₂)
  rw [e]
  exact AddSubgroup.zero_mem _

#print axioms kernel_iff_mod_two
#print axioms formula_top
end H4.Stacks433.B
end
