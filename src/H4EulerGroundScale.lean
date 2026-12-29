import H4EulerGroundEven
import H4EulerTarget

/-!
# 補正した切断の整数倍

超平面の d 乗が法 2 で消えれば、dk 回以上の切断で三つの成分が
同時に 2^k 倍になる。初期模型の有限分裂体と共通複素模型では d = 7。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.BaseChange
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground.Split
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

section
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}
    [LocallyOfFiniteType p] (B : Source p) [Smooth B.f] (l : Line B.Y)
    {d : ℕ} (h : c₁ B 2 l ^ d = 0)

include h

theorem integral_factor {k n : ℕ} (hn : d*k ≤ n) (z : CH B.Y 0) :
    ∃ w, (c₁ B 0 l ^ n) z = (2 : ℤ)^k • w := by
  induction k generalizing n with
  | zero => exact ⟨_,by rw [pow_zero,one_zsmul]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hn
    obtain ⟨y,hy⟩ := ih (n:=n-d) (by omega)
    obtain ⟨w,hw⟩ := (reduce_exact 2 _).mp
      (show reduce 2 ((c₁ B 0 l ^ d) y) = 0 by
        rw [reduce_line_power,h,AddMonoidHom.zero_apply])
    refine ⟨w,?_⟩
    rw [show n = d + (n-d) by omega,pow_add]
    change (c₁ B 0 l ^ d) ((c₁ B 0 l ^ (n-d)) z) = _
    rw [hy,map_zsmul,hw,← mul_smul,pow_succ]

theorem line_factor (m : ℤ) {k n : ℕ} (hn : d*k ≤ n) (z : CH B.Y m) :
    ∃ w, (c₁ B m l ^ n) z = (2 : ℤ)^k • w := by
  obtain ⟨x,rfl⟩ := reduce_surjective m z
  obtain ⟨y,hy⟩ := integral_factor B l h hn x
  exact ⟨reduce m y,by rw [← reduce_line_power,hy,map_zsmul]⟩

#print axioms integral_factor
#print axioms line_factor

theorem corrected_factor {k n : ℕ} (hn : d*k ≤ n) (z : Carrier B.Y) :
    ∃ w, (H (c₁ B 8 l) ^ n) z = (2 : ℤ)^k • w := by
  obtain ⟨a,ha⟩ := line_factor B l h 8 hn z.1
  obtain ⟨b,hb⟩ := line_factor B l h 8 hn z.2.1
  obtain ⟨c,hc⟩ := line_factor B l h 8 hn z.2.2
  obtain ⟨u,hu⟩ := line_factor B l h 8 (k:=k) (n:=n+3) (by omega) z.1
  obtain ⟨v,hv⟩ := line_factor B l h 8 (k:=k) (n:=n+3) (by omega) z.2.1
  obtain ⟨t,ht⟩ := line_factor B l h 8 (k:=k) (n:=n+6) (by omega) z.1
  refine ⟨(a,b + n • u,c + n • v + (4*n+n.choose 2) • t),?_⟩
  rw [Cuts.cut_power,ha,hb,hc,hu,hv,ht]
  have swap (m : ℕ) (x : CH B.Y 8) :
      (2^k : ℤ) • (m • x) = m • (2^k : ℤ) • x := by
    rw [← Nat.cast_smul_eq_nsmul ℤ,← Nat.cast_smul_eq_nsmul ℤ m,
      ← mul_smul,← mul_smul,mul_comm]
  simp only [Prod.smul_mk]
  erw [smul_add (2^k : ℤ) b (n • u),smul_add (2^k : ℤ) (c+n • v) _,
    smul_add (2^k : ℤ) c _,swap n u,swap n v,swap _ t]

variable [AlgebraicGeometry.IsNoetherian X] [GeometricallyIntegral B.f]

theorem cuts_factor (D : ChernData p) {k n : ℕ} (hn : d*k ≤ n) (z : Carrier X) :
    ∃ w, cuts B l D n z = (2 : ℤ)^k • w := by
  obtain ⟨u,hu⟩ := corrected_factor B l h hn
    (tau (D.cap B) (Work.T06.lift (pullB B 8) z))
  exact ⟨Work.T06.send D B u,(congrArg (Work.T06.send D B) hu).trans (map_zsmul _ _ _)⟩

#print axioms corrected_factor
#print axioms cuts_factor

end

attribute [local instance] noethStage stageIntegral rootsChar
variable {F : Type} [Field F] (f : K₀ →+* F)

theorem split_factor {k n : ℕ} (hn : 7*k ≤ n) (z : Carrier (splitModel f)) :
    ∃ w, splitOp f n z = (2 : ℤ)^k • w :=
  cuts_factor _ _ (split_power f) (chernData (Cotangent.models _)) hn z

theorem closed_factor [IsAlgClosed F] {k n : ℕ} (hn : 7*k ≤ n) (z : Carrier (model f)) :
    ∃ w, sectionOp f n z = (2 : ℤ)^k • w := by
  have := charZero_stage f
  exact cuts_factor _ _ (closed_power f) (chernData (Cotangent.models _)) hn z

/-- 長さではなく、各射影束での実際の切断回数を数える。 -/
def count (l : List ℕ) : ℕ := (l.map (fun i => (5+i)/7)).sum

private theorem word_factor
    (hyp : ∀ {k n}, 7*k ≤ n → ∀ z, ∃ w, sectionOp f n z = (2 : ℤ)^k • w)
    (l : List ℕ) : ∃ w, word f l = (2 : ℤ)^count l • w := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨_,by rw [show count [] = 0 from rfl,pow_zero,one_zsmul]⟩
  | append_singleton l i ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨w,hw⟩ := hyp (n:=5+i) (k:=(5+i)/7) (by omega) u
    refine ⟨w,?_⟩
    have hc : count (l ++ [i]) = count l + (5+i)/7 := by simp [count]
    rw [word_append,hu,map_zsmul,hw,← mul_smul,hc,pow_add]

theorem split_word_factor (l : List ℕ) :
    ∃ w, restrictAll (restriction f 8) (word f l) = (2 : ℤ)^count l • w := by
  rw [word_split]
  exact word_factor _ (fun hn z => split_factor f hn z) l

theorem closed_word_factor [IsAlgClosed F] (l : List ℕ) :
    ∃ w, word f l = (2 : ℤ)^count l • w :=
  word_factor f (fun hn z => closed_factor f hn z) l

open H4.Generic.IncidenceChart H4.CommonField H4.CommonField.Eighth
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
variable (τ : Symmetric.F →+* ℂ)

theorem target_word_factor (l : List ℕ) :
    ∃ w, restrictAll (fromGeneric τ 8) (Cuts.correctedWord l) = (2 : ℤ)^count l • w := by
  rw [specialize_word]
  exact closed_word_factor _ l

#print axioms split_factor
#print axioms closed_factor
#print axioms split_word_factor
#print axioms target_word_factor

end H4.Stacks433.Two.Ground.Split
end
