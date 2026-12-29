import H4A6Kernel

/-! # B1　核公式を通常の Chow 群の二成分で判定する
余次元 d+3 の生成元には定数項と一次項だけを使う。
余次元 d+6 では通常の Chow 類の 4 倍だけを使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
    (u : Terms p) (r : Resolution p) (d : ℤ)

/-- 二座標を同時に張る。第一成分と第二成分で別々の係数を選んではいけない。 -/
def pairs : AddSubgroup (CH P 8 × CH P 8) :=
  AddSubgroup.closure {z |
    (∃ W : Source p, codim W = d+3 ∧ z =
      ((-2 : ℤ) • (W.degree • prime 8 W.image),(-2 : ℤ) • (u W).1)) ∨
    (∃ y ∈ chow P (d+6), z = (0,(4 : ℤ) • y))}

def PairTest : Prop := ∀ W : Source p, codim W = d →
  u W - W.degree • u (r.model W.image) ∈ pairs u d

private theorem gen_mem (W : Source p) {e : ℤ} (h : codim W = e) :
    (corrected u).gen W ∈ (corrected u).M e :=
  Submodule.subset_span ⟨W,0,by decide,by simp [h],by simp⟩

include r in
theorem multiples_pairs (z : CH P 8 × CH P 8) :
    ((0,z) : Carrier P) ∈ (corrected u).multiples d ↔ z ∈ pairs u d := by
  let C := corrected u
  let R := reduction u
  constructor
  · rintro ⟨x,hx,e⟩
    let F : Carrier P →+ CH P 8 × CH P 8 :=
      (AddMonoidHom.snd _ _).comp C.v.toAddMonoidHom
    have step : (C.M (d+3)).toAddSubgroup ≤ (pairs u d).comap F := by
      apply C.M_le
      · intro W hw
        exact AddSubgroup.subset_closure (Or.inl ⟨W,hw,rfl⟩)
      · rintro _ ⟨y,hy,rfl⟩
        have h : R.red y ∈ chow P (d+6) := by
          rw [show d+6 = d+3+3 by omega]
          exact R.red_mem _ hy
        change (timesV P (timesV P y)).2 ∈ pairs u d
        rw [Truncated.square]
        exact AddSubgroup.subset_closure (Or.inr ⟨R.red y,h,rfl⟩)
    have h : (C.v x).2 ∈ pairs u d := step hx
    change C.v x = (0,z) at e
    rw [e] at h
    exact h
  · intro hz
    unfold pairs at hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨W,hw,rfl⟩ | ⟨y,hy,rfl⟩
      · exact ⟨C.gen W,gen_mem u W hw,rfl⟩
      · obtain ⟨x,hx⟩ := R.surjective r (d+6) ⟨y,hy⟩
        have hm : x.val ∈ C.M (d+3+3) := by
          rw [show d+3+3 = d+6 by omega]
          exact x.property
        refine ⟨C.v x.val,C.v_mem _ hm,?_⟩
        change timesV P (timesV P x.val) = (0,0,(4 : ℤ) • y)
        change x.val.1 = y at hx
        rw [Truncated.square,hx]
    | zero => exact (C.multiples d).zero_mem
    | add a b _ _ ha hb =>
      have h := (C.multiples d).add_mem ha hb
      rw [Prod.mk_add_mk,zero_add] at h
      exact h
    | neg a _ ha =>
      have h := (C.multiples d).neg_mem ha
      rw [Prod.neg_mk,neg_zero] at h
      exact h

theorem degree_iff_pairs : (corrected u).DegreeFormula r d ↔ PairTest u r d := by
  unfold DegreeFormula PairTest
  apply forall_congr'
  intro W
  have eq : (corrected u).gen W - W.degree • (corrected u).gen (r.model W.image) =
      (0,u W - W.degree • u (r.model W.image)) := by
    apply Prod.ext
    · change W.degree • prime 8 W.image -
        W.degree • ((r.model W.image).degree • prime 8 (r.model W.image).image) = 0
      rw [(r.model W.image).degree_eq_of_birational (r.dim _) (r.birational _),
        one_smul,r.image,sub_self]
    · rfl
  rw [eq,multiples_pairs u r d]

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P]

theorem kernel_iff_pairs :
    let u := (chernData (Cotangent.models p)).terms
    let C := corrected u
    (C.M d).toAddSubgroup ⊓ (reduction u).red.ker = C.multiples d ↔ PairTest u r d :=
  (A6.kernel_iff_degree r d).trans (degree_iff_pairs _ r d)

#print axioms multiples_pairs
#print axioms kernel_iff_pairs
end H4.Stacks433.B
end
