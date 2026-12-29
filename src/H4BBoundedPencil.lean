import H4BDrop

/-! # B2・B3　像の次元差が大きい始域を変形列から外す -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [CompactSpace P]
    (r : Resolution p) (d : ℤ)

/-- 次元差 4–6 では二次項が法 4 で消えれば足りる。 -/
theorem large_degree (M : Work.T06.Models p) (W : Source p) (hw : codim W = d)
    (h : 3 < gap W)
    (four : gap W ≤ 6 → residue 4 (by decide) ((chernData M).terms W).2 = 0) :
    let C := corrected (chernData M).terms
    C.gen W - W.degree • C.gen (r.model W.image) ∈ C.multiples d := by
  let u := (chernData M).terms
  let C := corrected u
  change C.gen W - W.degree • C.gen (r.model W.image) ∈ C.multiples d
  rw [degree_zero W (by omega),zero_zsmul,sub_zero]
  by_cases hg : gap W ≤ 6
  · have hmem := (term_degrees M W).2
    rw [hw] at hmem
    obtain ⟨y,hy,ey⟩ := (residue_exact p 4 (by decide) (d+6) _ hmem).mp (four hg)
    have e : C.gen W = (0,0,(4 : ℤ) • y) := by
      refine Prod.ext ?_ (Prod.ext (first_zero M W h) ey)
      change W.degree • prime 8 W.image = 0
      rw [degree_zero W (by omega),zero_zsmul]
    rw [e]
    exact (multiples_pairs u r d _).mpr (AddSubgroup.subset_closure (Or.inr ⟨y,hy,rfl⟩))
  · have e : C.gen W = 0 := gen_zero M W (by omega)
    rw [e]
    exact AddSubgroup.zero_mem _

/-- 既存の変形列の議論を一つの始域だけに適用する。 -/
def Presented (S : Set (Decorated p)) (W : Source p) : Prop :=
  (∃ n, Pencil.Presentation S W (r.model W.image) n ∧ (n : ℤ) = W.degree) ∨
  (W.degree = 0 ∧ ∃ Z n, (⟨Z,[]⟩ : Decorated p) ∈ S ∧ Pencil.Presentation S W Z n)

private theorem presented_degree {u : Terms p} {S : Set (Decorated p)}
    (F : (corrected u).Specialization d) (proj : ∀ w ∈ S, Pencil.val F w = 0)
    (W : Source p) (hw : codim W = d) (model : Presented r S W) :
    (corrected u).gen W - W.degree • (corrected u).gen (r.model W.image) ∈
      (corrected u).multiples d := by
  have eq : Pencil.val F ⟨W,[]⟩ = W.degree • Pencil.val F ⟨r.model W.image,[]⟩ := by
    rcases model with ⟨n,hp,hn⟩ | ⟨hd,Z,n,hZ,hp⟩
    · rw [← hn,natCast_zsmul]
      exact Pencil.finite F proj hp
    · rw [Pencil.finite F proj hp,proj _ hZ,smul_zero,hd,zero_zsmul]
  change F.apply ((system p).gen ((system p).bare W)) =
    W.degree • F.apply ((system p).gen ((system p).bare (r.model W.image))) at eq
  rw [F.bare,F.bare,if_pos hw] at eq
  apply (QuotientAddGroup.eq_zero_iff _).mp
  rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_zsmul,sub_eq_zero]
  by_cases hz : W.degree = 0
  · simpa only [hz,zero_zsmul] using eq
  rw [if_pos ((codim_model r W.image).trans ((pointCodim_image W hz).trans hw))] at eq
  exact eq

/-- 変形列と法 4 の比較を始域ごとに選べる。次元差 7 以上にはどちらも要らない。 -/
theorem bounded_pencil {S : Set (Decorated p)}
    (bundle : ∀ w ∈ S, integral (A6.charts (p:=p)) d w ∈
      (corrected (chernData (Cotangent.models p)).terms).multiples d)
    (small : ∀ W : Source p, codim W = d → gap W ≤ 3 → Presented r S W)
    (middle : ∀ W : Source p, codim W = d → 3 < gap W → gap W ≤ 6 →
      Presented r S W ∨
      residue 4 (by decide) ((chernData (Cotangent.models p)).terms W).2 = 0) :
    (corrected (chernData (Cotangent.models p)).terms).Formula r d := by
  let H := A6.intersection (p:=p) d
  have proj : ∀ w ∈ S, Pencil.val H.specialization w = 0 := by
    intro w hw
    change (system p).lift (Intersection.value (A6.charts (p:=p)) d) H.additive ((system p).gen w) = 0
    exact ((system p).lift_gen _ H.additive w).trans
      ((QuotientAddGroup.eq_zero_iff _).mpr (bundle w hw))
  apply A6.of_degree
  intro W hw
  by_cases hp : Presented r S W
  · exact presented_degree r d H.specialization proj W hw hp
  have hg : 3 < gap W := lt_of_not_ge fun h => hp (small W hw h)
  exact large_degree r d _ W hw hg (fun l => (middle W hw hg l).resolve_left hp)

#print axioms large_degree
#print axioms bounded_pencil
end H4.Stacks433.B
end
