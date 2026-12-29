import H4BOperation
import H4BDouble
import H4BShort

/-! # B1　補助生成元の整数線形結合を一つの通常の Chow 類に置き換える -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 85000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)}

/-- 余次元 d+3 の一つの類から、核判定に用いる両成分を同時に作る。 -/
def pairOf (L : AddMonoid.End (CH P 2)) : CH P 8 →+ CH P 8 × CH P 4 :=
  ((-2 : ℤ) • AddMonoidHom.id (CH P 8)).prod
    (double.comp (L.comp (residue 2 (by decide))))

theorem pairOf_apply (L : AddMonoid.End (CH P 2)) (y : CH P 8) :
    pairOf L y = ((-2 : ℤ) • y,double (L (residue 2 (by decide) y))) := rfl

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (r : Resolution p) (d : ℤ) (f : ModTwo (canonical p) r (d+3))

theorem pairOf_source (W : Source p) (hw : codim W = d+3) :
    pairOf (operation (d+3) r f) (W.degree • prime 8 W.image) =
      ((-2 : ℤ) • (W.degree • prime 8 W.image),
       (-2 : ℤ) • residue 4 (by decide) (canonical p W).1) := by
  rw [pairOf_apply,map_zsmul,residue_prime,operation_source _ _ _ W hw,double_residue]

private theorem pairOf_mem {y : CH P 8} (hy : y ∈ chow P (d+3)) :
    pairOf (operation (d+3) r f) y ∈ shortPairs (canonical p) d := by
  let S := shortPairs (canonical p) d
  unfold chow at hy
  induction hy using AddSubgroup.closure_induction with
  | mem y h =>
    obtain ⟨x,hx,rfl⟩ := h
    have lo : gap (r.model x) ≤ 3 := by rw [gap,Source.dim,r.dim]; omega
    have hw := (codim_model r x).trans hx
    refine AddSubgroup.subset_closure ⟨r.model x,hw,lo,?_⟩
    have e := pairOf_source r d f (r.model x) hw
    rw [(r.model x).degree_eq_of_birational (r.dim _) (r.birational _),one_zsmul,r.image] at e ⊢
    exact e
  | zero => rw [map_zero]; exact S.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | neg _ _ ha => rw [map_neg]; exact S.neg_mem ha

theorem shortPairs_eq_image :
    shortPairs (canonical p) d = (chow P (d+3)).map (pairOf (operation (d+3) r f)) := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨V,hv,_,rfl⟩
    refine ⟨_,?_,pairOf_source r d f V hv⟩
    by_cases hz : V.degree = 0
    · rw [hz,zero_zsmul]
      exact (chow P _).zero_mem
    exact (chow P _).zsmul_mem
      (AddSubgroup.subset_closure ⟨V.image,(pointCodim_image V hz).trans hv,rfl⟩) _
  · rintro _ ⟨y,hy,rfl⟩
    exact pairOf_mem r d f hy

/-- 一次項を −2 倍で表す同じ y を、二次項でも使用する。 -/
def Witness (L : AddMonoid.End (CH P 2)) (z : CH P 8 × CH P 8) : Prop :=
  ∃ y ∈ chow P (d+3), z.1 = (-2 : ℤ) • y ∧
    residue 4 (by decide) z.2 = double (L (residue 2 (by decide) y))

theorem witness_iff (z : CH P 8 × CH P 8) :
    Witness d (operation (d+3) r f) z ↔ modFour z ∈ shortPairs (canonical p) d := by
  rcases z with ⟨a,b⟩
  rw [modFour_apply,shortPairs_eq_image r d f]
  constructor
  · rintro ⟨y,hy,e₁,e₂⟩
    refine ⟨y,hy,?_⟩
    rw [pairOf_apply]
    exact Prod.ext e₁.symm e₂.symm
  · rintro ⟨y,hy,e⟩
    rw [pairOf_apply] at e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    exact ⟨y,hy,h₁.symm,h₂.symm⟩

theorem kernel_iff_witness :
    let u := canonical p
    ((corrected u).M d).toAddSubgroup ⊓ (reduction u).red.ker = (corrected u).multiples d ↔
      ∀ W : Source p, codim W = d → gap W ≤ 6 →
        Witness d (operation (d+3) r f) (u W - W.degree • u (r.model W.image)) := by
  refine (kernel_iff_short r d).trans ?_
  unfold ShortTest
  exact forall_congr' fun W => forall_congr' fun _ => forall_congr' fun _ =>
    (witness_iff r d f _).symm

#print axioms shortPairs_eq_image
#print axioms kernel_iff_witness
end H4.Stacks433.B
end
