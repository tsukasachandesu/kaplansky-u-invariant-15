import H4BTop

/-! # B1　核公式を余次元 d+3 の生成元と法 4 の二次項だけで判定する -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 95000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}

def modFour : CH P 8 × CH P 8 →+ CH P 8 × CH P 4 :=
  AddMonoidHom.mk' (fun z => (z.1,residue 4 (by decide) z.2))
    (fun a b => Prod.ext rfl (map_add (residue 4 (by decide)) a.2 b.2))

omit [IsIntegral P] in
theorem modFour_apply (a b : CH P 8) :
    modFour (a,b) = (a,residue 4 (by decide) b) := rfl

/-- 第二成分を法 4 に落とす。両成分の係数は共通のままにする。 -/
def shortPairs (u : Terms p) (d : ℤ) : AddSubgroup (CH P 8 × CH P 4) :=
  AddSubgroup.closure {z | ∃ V : Source p, codim V = d+3 ∧ gap V ≤ 3 ∧
    z = ((-2 : ℤ) • (V.degree • prime 8 V.image),
      (-2 : ℤ) • residue 4 (by decide) (u V).1)}

def ShortTest (u : Terms p) (r : Resolution p) (d : ℤ) : Prop :=
  ∀ W : Source p, codim W = d → gap W ≤ 6 →
    modFour (u W - W.degree • u (r.model W.image)) ∈ shortPairs u d

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (M : Models p) (r : Resolution p) (d : ℤ)

private theorem short_mem {z : CH P 8 × CH P 8} (hz : z ∈ pairs (chernData M).terms d) :
    modFour z ∈ shortPairs (chernData M).terms d := by
  let S := shortPairs (chernData M).terms d
  unfold pairs at hz
  induction hz using AddSubgroup.closure_induction with
  | mem z h =>
    rcases h with ⟨V,hv,rfl⟩ | ⟨y,hy,rfl⟩
    · rw [modFour_apply,map_zsmul]
      by_cases low : gap V ≤ 3
      · exact AddSubgroup.subset_closure ⟨V,hv,low,rfl⟩
      rw [degree_zero V (by omega),zero_zsmul,first_zero M V (by omega),map_zero]
      exact S.zsmul_mem S.zero_mem (-2 : ℤ)
    · rw [modFour_apply,residue_zero]
      exact S.zero_mem
  | zero => rw [map_zero]; exact S.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | neg _ _ ha => rw [map_neg]; exact S.neg_mem ha

theorem map_pairs :
    (pairs (chernData M).terms d).map modFour = shortPairs (chernData M).terms d := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).mpr ?_)
  · rintro _ ⟨z,hz,rfl⟩
    exact short_mem M d hz
  · rintro _ ⟨V,hv,_,rfl⟩
    refine ⟨_,AddSubgroup.subset_closure (Or.inl ⟨V,hv,rfl⟩),?_⟩
    rw [modFour_apply,map_zsmul]

theorem pairs_iff_short (z : CH P 8 × CH P 8) (hz : z.2 ∈ chow P (d+6)) :
    z ∈ pairs (chernData M).terms d ↔ modFour z ∈ shortPairs (chernData M).terms d := by
  rw [← map_pairs M d]
  refine ⟨fun h => ⟨z,h,rfl⟩,?_⟩
  rintro ⟨a,ha,e⟩
  have eq : modFour (z-a) = 0 := by rw [map_sub,e,sub_self]
  have aux (x : CH P 8 × CH P 8) (ex : modFour x = 0) :
      x.1 = 0 ∧ residue 4 (by decide) x.2 = 0 := by
    rcases x with ⟨b,c⟩
    rw [modFour_apply] at ex
    exact Prod.mk.inj ex
  obtain ⟨eq1,eq2⟩ := aux _ eq
  have h : (z-a).2 ∈ chow P (d+6) := (chow P _).sub_mem hz (pairs_degree M d ha)
  obtain ⟨y,hy,ey⟩ := (residue_exact p 4 (by decide) (d+6) _ h).mp eq2
  have diff : z-a ∈ pairs (chernData M).terms d :=
    AddSubgroup.subset_closure (Or.inr ⟨y,hy,Prod.ext eq1 ey⟩)
  have mem := (pairs (chernData M).terms d).add_mem diff ha
  rwa [sub_add_cancel] at mem

theorem degree_iff_short :
    (corrected (chernData M).terms).DegreeFormula r d ↔ ShortTest (chernData M).terms r d := by
  rw [degree_iff_pairs]
  constructor
  · intro h W hw _
    exact (pairs_iff_short M d _ (diff_degrees M r d W hw).2).mp (h W hw)
  · intro h W hw
    by_cases hg : gap W ≤ 6
    · exact (pairs_iff_short M d _ (diff_degrees M r d W hw).2).mpr (h W hw hg)
    have e : (chernData M).terms W = 0 :=
      Prod.ext (first_zero M W (by omega)) (second_zero M W (by omega))
    rw [e,degree_zero W (by omega),zero_zsmul,sub_zero]
    exact AddSubgroup.zero_mem _

theorem kernel_iff_short :
    let u := (chernData (Cotangent.models p)).terms
    ((corrected u).M d).toAddSubgroup ⊓ (reduction u).red.ker =
      (corrected u).multiples d ↔ ShortTest u r d :=
  (A6.kernel_iff_degree r d).trans (degree_iff_short _ r d)

#print axioms pairs_iff_short
#print axioms kernel_iff_short
end H4.Stacks433.B
end
