import H4BDescent

/-! # B1　一次項の次数公式と法 2 の加法的作用の同値性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)}

variable (u : Terms p) (d : ℤ)

/-- 一次項は法 2 で v 倍を消す。 -/
def firstRead : (Carrier P) ⧸ (corrected u).multiples d →+ CH P 2 :=
  QuotientAddGroup.lift _ ((residue 2 (by decide)).comp
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))) (by
      rintro _ ⟨x,_,rfl⟩
      change residue 2 (by decide) ((-2 : ℤ) • x.1) = 0
      rw [neg_zsmul,map_neg,residue_zero,neg_zero])

theorem firstRead_mk (x : Carrier P) :
    firstRead u d (QuotientAddGroup.mk x) = residue 2 (by decide) x.2.1 := rfl

theorem firstRead_gen (W : Source p) :
    firstRead u d (QuotientAddGroup.mk ((corrected u).gen W)) =
      residue 2 (by decide) (u W).1 := firstRead_mk u d _

theorem firstRead_degree (r : Resolution p) (f : FirstTest u r d) :
    Projected.Degree r (firstRead u d) := by
  intro W hw
  rw [firstRead_gen,firstRead_gen,← map_zsmul,← sub_eq_zero,← map_sub]
  obtain ⟨y,_,e⟩ := f W hw
  rw [e,neg_zsmul,map_neg,residue_zero,neg_zero]

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (r : Resolution p)

abbrev canonical (p : P ⟶ Spec (.of k)) [Smooth p] : Terms p :=
  (chernData (Cotangent.models p)).terms

/-- 通常の Chow 群の法 2 の作用。余次元 d 以外の素サイクルは零に送る。 -/
def operation (f : ModTwo (canonical p) r d) : AddMonoid.End (CH P 2) :=
  Projected.descend r (firstRead (canonical p) d)
    (A6.intersection d).specialization.divisorLaw
    (firstRead_degree _ d r ((first_iff_mod_two _ r d).mpr f)) (multiple_zero 2)

variable (f : ModTwo (canonical p) r d)

theorem operation_prime (x : P) :
    operation d r f (prime 2 x) =
      if pointCodim x = d then residue 2 (by decide) (canonical p (r.model x)).1 else 0 := by
  unfold operation
  rw [Projected.on_prime]
  split
  · exact firstRead_gen _ _ _
  · rw [QuotientAddGroup.mk_zero,map_zero]

theorem operation_source (W : Source p) (hw : codim W = d) :
    operation d r f (W.degree • prime 2 W.image) = residue 2 (by decide) (canonical p W).1 := by
  unfold operation
  rw [Projected.on_source _ _ _ _ _ W hw, firstRead_gen]

theorem operation_ordinary (W : Source p) (hw : codim W = d) :
    operation d r f (W.degree • prime 2 W.image) = (ordinary (Cotangent.models p) 2 W).1 :=
  (operation_source d r f W hw).trans (congrArg Prod.fst (residue_terms _ 2 (by decide) W))

theorem mod_two_iff_operation :
    ModTwo (canonical p) r d ↔
    ∃ L : AddMonoid.End (CH P 2), ∀ W : Source p, codim W = d → gap W ≤ 3 →
      L (W.degree • prime 2 W.image) = residue 2 (by decide) (canonical p W).1 := by
  refine ⟨fun h => ⟨operation d r h,fun W hw _ => operation_source d r h W hw⟩,?_⟩
  rintro ⟨L,op⟩
  exact (first_iff_mod_two _ r d).mp
    (first_of_operation _ r d L (fun W hw hg => (op W hw hg).symm))

theorem mod_two_change (s : Resolution p) :
    ModTwo (canonical p) r d ↔ ModTwo (canonical p) s d := by
  rw [mod_two_iff_operation,mod_two_iff_operation]

include f in
theorem operation_change (s : Resolution p) (g : ModTwo (canonical p) s d) :
    operation d r f = operation d s g := by
  apply ext_prime
  intro x
  by_cases hx : pointCodim x = d
  · have eq := operation_source d s g (r.model x) ((codim_model r x).trans hx)
    rw [(r.model x).degree_eq_of_birational (r.dim _) (r.birational _),one_zsmul,r.image] at eq
    rw [operation_prime,if_pos hx,eq]
  · rw [operation_prime,operation_prime,if_neg hx,if_neg hx]

#print axioms operation_source
#print axioms mod_two_iff_operation
#print axioms operation_change
end H4.Stacks433.B
end
