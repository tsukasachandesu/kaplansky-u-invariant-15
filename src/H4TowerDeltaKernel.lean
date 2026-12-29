import H4A6Kernel
import H4BDrop

/-! # 定数項の核の生成元

次数公式を仮定せず、各源と像の解消の差を v 倍に追加して核を記述する。
この商では v を零とし、既存の主化とノルム公式で主因子を一括して処理する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles H4.LM H4.LM.Corrected
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} {A : Type*} [AddCommGroup A] [Module (ZMod 8) A]
    (C : Corrected p A) (r : Resolution p) (d : ℤ)

def differences : AddSubgroup A :=
  AddSubgroup.closure {z | ∃ W : Source p, codim W = d ∧
    z = C.gen W - W.degree • C.gen (r.model W.image)}

variable {C r d}

theorem differences_le (R : C.Reduction) (r : Resolution p) (d : ℤ) :
    C.multiples d ⊔ differences C r d ≤ (C.M d).toAddSubgroup ⊓ R.red.ker := by
  refine sup_le ?_ ((AddSubgroup.closure_le _).mpr ?_)
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨C.v_mem d hy, R.on_v _⟩
  rintro _ ⟨W,hw,rfl⟩
  have gen (Y : Source p) (hy : codim Y = d) : C.gen Y ∈ (C.M d).toAddSubgroup :=
    Submodule.subset_span ⟨Y,0,by decide,by simp [hy],by simp⟩
  refine ⟨(C.M d).toAddSubgroup.sub_mem (gen W hw) ?_,?_⟩
  · by_cases hz : W.degree = 0
    · rw [hz,zero_smul]
      exact AddSubgroup.zero_mem _
    apply AddSubgroup.zsmul_mem
    exact gen _ ((codim_model r W.image).trans ((pointCodim_image W hz).trans hw))
  · change R.red (C.gen W - W.degree • C.gen (r.model W.image)) = 0
    rw [map_sub,map_zsmul,R.on_gen,R.on_gen,
      (r.model W.image).degree_eq_of_birational (r.dim _) (r.birational _),
      one_smul,r.image,sub_self]

variable [CharZero k] [LocallyOfFiniteType p]

/-- 主因子の持ち上げの誤差も、同じ次数差の部分群に入る。 -/
theorem kernel_generators (R : C.Reduction) (r : Resolution p) (d : ℤ)
    (L : C.DivisorLaw d) :
    (C.M d).toAddSubgroup ⊓ R.red.ker = C.multiples d ⊔ differences C r d := by
  have low := differences_le R r d
  refine le_antisymm ?_ low
  let N := C.multiples d ⊔ differences C r d
  have inc : C.multiples d ≤ N := le_sup_left
  have inc' : differences C r d ≤ N := le_sup_right
  let q := QuotientAddGroup.mk' N
  letI : Module (ZMod 8) (A ⧸ N) := AddCommGroup.zmodModule fun x => by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
    have e : (8:ℕ) • a = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 8),show ((8:ℕ) : ZMod 8) = 0 by decide,zero_smul]
    change (8:ℕ) • q a = 0
    rw [← map_nsmul,e,map_zero]
  let D : Corrected p (A ⧸ N) := {
    gen := fun W => q (C.gen W)
    v := 0
    cube := by simp }
  let U : D.Reduction := {
    red := QuotientAddGroup.lift N R.red (low.trans inf_le_right)
    on_gen := fun W => R.on_gen W
    on_v := fun x => by
      change (QuotientAddGroup.lift N R.red _) 0 = 0
      rw [map_zero] }
  let g := QuotientAddGroup.lift (C.multiples d) q
    (show C.multiples d ≤ q.ker from fun _ h =>
      (QuotientAddGroup.eq_zero_iff _).mpr (show _ ∈ N from inc h))
  let b := (QuotientAddGroup.mk' (D.multiples d)).comp g
  let law : D.DivisorLaw d := {
    first := fun W a => b (L.first W a)
    empty := fun h => by rw [L.empty h,map_zero]
    component := fun {W a Y f} h => by
      rw [L.component h]
      split
      · rfl
      · rw [QuotientAddGroup.mk_zero,map_zero,QuotientAddGroup.mk_zero]
    add := fun W a c => by rw [L.add,map_add]
    change := fun h => congrArg b (L.change h) }
  have deg : D.DegreeFormula r d := by
    intro W hw
    change q (C.gen W) - W.degree • q (C.gen (r.model W.image)) ∈ D.multiples d
    rw [← map_zsmul,← map_sub]
    have h : C.gen W - W.degree • C.gen (r.model W.image) ∈ N :=
      inc' (AddSubgroup.subset_closure ⟨W,hw,rfl⟩)
    rw [show q _ = 0 from (QuotientAddGroup.eq_zero_iff _).mpr h]
    exact AddSubgroup.zero_mem _
  have incl : (C.M d).toAddSubgroup ≤ (D.M d).toAddSubgroup.comap q := by
    refine C.M_le d _ (fun W hw => ?_) ?_
    · change D.gen W ∈ D.M d
      exact Submodule.subset_span ⟨W,0,by decide,by simp [hw],by simp⟩
    intro a ha
    change q a ∈ D.M d
    have e : q a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (show a ∈ N from inc ha)
    rw [e]
    exact Submodule.zero_mem _
  rintro x ⟨hx,he⟩
  have h : q x ∈ D.multiples d := by
    rw [← B.kernel U law deg]
    exact ⟨incl hx,he⟩
  obtain ⟨y,_,hy⟩ := h
  exact (QuotientAddGroup.eq_zero_iff _).mp (show q x = 0 from hy.symm)

open H4.LM.Truncated H4.Stacks433.A3
variable [Smooth p] [QuasiCompact p] [CompactSpace P]

/-- 実際の余接層を使う補正群。像との次元差 7 以上は除く。 -/
theorem canonical_kernel (r : Resolution p) (d : ℤ) :
    let t := (chernData (Cotangent.models p)).terms
    let M := corrected t
    (M.M d).toAddSubgroup ⊓ (reduction t).red.ker =
      M.multiples d ⊔ AddSubgroup.closure {z | ∃ W : Source p, codim W = d ∧
        B.gap W ≤ 6 ∧ z = M.gen W - W.degree • M.gen (r.model W.image)} := by
  let t := (chernData (Cotangent.models p)).terms
  let M := corrected t
  have e := kernel_generators (reduction t) r d (A6.intersection d).specialization.divisorLaw
  refine e.trans (congrArg (M.multiples d ⊔ ·) ?_)
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨W,hw,rfl⟩
    by_cases g : B.gap W ≤ 6
    · exact AddSubgroup.subset_closure ⟨W,hw,g,rfl⟩
    have hz : M.gen W = 0 := B.gen_zero _ W (by omega)
    rw [hz,B.degree_zero W (by omega),zero_zsmul,sub_zero]
    exact AddSubgroup.zero_mem _
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨W,hw,_,rfl⟩
  exact AddSubgroup.subset_closure ⟨W,hw,rfl⟩

#check canonical_kernel
#print axioms kernel_generators
#print axioms canonical_kernel
end H4.Stacks433.TowerDelta
end
