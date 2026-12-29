import H4BDescent

/-! # B1　法 2 の通常の生成性から法 8 の補正項の検査を縮小する -/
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

/-- 余次元 d の素サイクルを法 2 で張る滑らかな固有源の族。
    選んだ族のうち余次元の違うものは使わない。 -/
def Spans (d : ℤ) (S : Set (Source p)) : Prop :=
  ∀ x : P, pointCodim x = d → prime 2 x ∈ AddSubgroup.closure
    {z | ∃ W ∈ S, codim W = d ∧ z = W.degree • prime 2 W.image}

theorem leading_mem (W : Source p) {d : ℤ} (hw : codim W = d) :
    W.degree • prime 8 W.image ∈ chow P d := by
  by_cases hz : W.degree = 0
  · rw [hz,zero_zsmul]
    exact (chow P d).zero_mem
  exact (chow P d).zsmul_mem
    (AddSubgroup.subset_closure ⟨W.image,(pointCodim_image W hz).trans hw,rfl⟩) _

variable [LocallyOfFiniteType p] [QuasiCompact p] [CompactSpace P]
    {d : ℤ} {S : Set (Source p)}

private theorem combine {A : Type*} [AddCommGroup A] (a b c e : A) :
    a = (a - (2 : ℤ) • b) + (2 : ℤ) • (b - (2 : ℤ) • c) +
      (4 : ℤ) • (c - (2 : ℤ) • e) + (8 : ℤ) • e := by abel

private theorem lift_span {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (R : A →+ B) (M N : AddSubgroup A) (tor : ∀ x : A, (8 : ℤ) • x = 0)
    (ker : ∀ a ∈ M, R a = 0 → ∃ b ∈ M, a = (2 : ℤ) • b)
    (le : ∀ a ∈ M, R a ∈ (N ⊓ M).map R) : M ≤ N := by
  have step (a : A) (ha : a ∈ M) : ∃ b ∈ M, a - (2 : ℤ) • b ∈ N := by
    obtain ⟨z,⟨hz,hz'⟩,e⟩ := le a ha
    obtain ⟨b,hb,eb⟩ := ker _ (M.sub_mem ha hz') (by rw [map_sub,e,sub_self])
    exact ⟨b,hb,by rwa [← eb,sub_sub_cancel]⟩
  intro a ha
  obtain ⟨b,hb,q⟩ := step a ha
  obtain ⟨c,hc,t⟩ := step b hb
  obtain ⟨e,_,w⟩ := step c hc
  rw [combine a b c e,tor,add_zero]
  exact N.add_mem (N.add_mem q (N.zsmul_mem t _)) (N.zsmul_mem w _)

omit [LocallyOfFiniteType p] [QuasiCompact p] [CompactSpace P] in
private theorem span_prime (span : Spans d S) (N : AddSubgroup (CH P 8))
    (h : ∀ W ∈ S, codim W = d → W.degree • prime 8 W.image ∈ N)
    (x : P) (hx : pointCodim x = d) :
    prime 2 x ∈ (N ⊓ chow P d).map (residue 2 (by decide)) := by
  refine (AddSubgroup.closure_le _).mpr ?_ (span x hx)
  rintro _ ⟨W,hs,hw,rfl⟩
  refine ⟨W.degree • prime 8 W.image,⟨h W hs hw,leading_mem W hw⟩,?_⟩
  rw [map_zsmul,residue_prime]

theorem Spans.eight (span : Spans d S) (N : AddSubgroup (CH P 8))
    (h : ∀ W ∈ S, codim W = d → W.degree • prime 8 W.image ∈ N) :
    chow P d ≤ N := by
  refine lift_span (residue 2 (by decide)) _ _ (multiple_zero 8)
    (fun a ha => (residue_exact p 2 (by decide) d a ha).mp) ?_
  intro a ha
  let D := (N ⊓ chow P d).map (residue 2 (by decide))
  unfold chow at ha
  induction ha using AddSubgroup.closure_induction with
  | mem a hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    rw [residue_prime]
    exact span_prime span N h x hx
  | zero => rw [map_zero]; exact D.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact D.add_mem ha hb
  | neg _ _ ha => rw [map_neg]; exact D.neg_mem ha

variable [CharZero k] {A : Type*} [AddCommGroup A] [Module (ZMod 8) A] {C : Corrected p A}

/-- 判定したい部分群で割った後の次数公式だけを用いる。 -/
theorem Spans.test (span : Spans d S) (r : Resolution p) (law : C.DivisorLaw d)
    (N : AddSubgroup A)
    (kill : C.multiples d ≤ N)
    (deg : ∀ W : Source p, codim W = d →
      C.gen W - W.degree • C.gen (r.model W.image) ∈ N)
    (test : ∀ W ∈ S, codim W = d → C.gen W ∈ N) :
    ∀ W : Source p, codim W = d → C.gen W ∈ N := by
  let L : A ⧸ C.multiples d →+ A ⧸ N := QuotientAddGroup.map (C.multiples d) N (AddMonoidHom.id _) kill
  have eq (a : A) :
      L (QuotientAddGroup.mk a) = QuotientAddGroup.mk a :=
    QuotientAddGroup.map_mk (C.multiples d) N (AddMonoidHom.id _) kill a
  have hd : Projected.Degree r L := by
    intro W hw
    rw [eq,eq,← QuotientAddGroup.mk_zsmul,← sub_eq_zero,← QuotientAddGroup.mk_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (deg _ hw)
  have tor (a : A ⧸ N) : (8 : ℤ) • a = 0 := by
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [← QuotientAddGroup.mk_zsmul,← Int.cast_smul_eq_zsmul (ZMod 8),
      show ((8 : ℤ) : ZMod 8) = 0 by decide,zero_smul,QuotientAddGroup.mk_zero]
  let F := Projected.descend r L law hd tor
  have iff (W : Source p) (hw : codim W = d) :
      W.degree • prime 8 W.image ∈ F.ker ↔ C.gen W ∈ N := by
    change F (W.degree • prime 8 W.image) = 0 ↔ _
    unfold F
    rw [Projected.on_source _ _ _ _ _ W hw,eq,QuotientAddGroup.eq_zero_iff]
  have all := span.eight F.ker (fun W hs hw => (iff W hw).mpr (test W hs hw))
  exact fun W hw => (iff W hw).mp (all (leading_mem W hw))

#print axioms Spans.eight
#print axioms Spans.test
end H4.Stacks433.B
end
