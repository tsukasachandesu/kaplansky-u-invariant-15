import H4TwoGeneration
import H4BInitial
import H4BOperation

/-! # 余次元 5 の商束の積の偶奇から vM⁵ の初期合同式を導く -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T09.GrNumbers H4.Stacks433.A3 H4.Generic
namespace H4.Stacks433.B.TwoGeneration
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000
local notation "p₀" => IAS.genericMap Gr.π
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth p₀

variable (m : Tests)

/-- 法 2 での目標部分群。 -/
def fiveImage : AddSubgroup (CH Gr.fiber 2) :=
  (fiveGroup m ⊓ chow Gr.fiber 8).map (residue 2 (by decide))

theorem even_five_fiber {a : CH Gr.fiber 8} (ha : a ∈ chow Gr.fiber 8) :
    (-2 : ℤ) • a ∈ fiveGroup m := by
  obtain ⟨z,hz,ez⟩ := Gr.chow_onto 8 ha
  refine ⟨(-2 : ℤ) • z,AddSubgroup.zsmul_mem _ hz _,?_,?_⟩
  · rw [← ez]
    simp only [H4.Work.T09.GrNumbers.toFiber,map_zsmul,AddMonoidHom.comp_apply]
  · simp only [odd8,map_zsmul,smul_eq_mul]
    omega

theorem five_iff_image {a : CH Gr.fiber 8} (ha : a ∈ chow Gr.fiber 8) :
    a ∈ fiveGroup m ↔ residue 2 (by decide) a ∈ fiveImage m := by
  refine ⟨fun h => ⟨a,⟨h,ha⟩,rfl⟩,?_⟩
  rintro ⟨b,⟨hb,hb'⟩,e⟩
  have h : residue 2 (by decide) (a-b) = 0 := by rw [map_sub,e,sub_self]
  obtain ⟨y,hy,he⟩ := (residue_two p₀ 8 _ ((chow Gr.fiber 8).sub_mem ha hb')).mp h
  rw [sub_eq_iff_eq_add.mp he]
  exact (fiveGroup m).add_mem (even_five_fiber m hy) hb

private theorem tail_dvd (a : Fin 14 → ℤ) (h : 2 ∣ odd8 a) :
    8 ∣ H4.Work.T09.GrNumbers.Z (fun i => -2 * a i) := by
  obtain ⟨k,hk⟩ := h
  unfold odd8 at hk
  refine ⟨-k - (a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 +
    a 9 + a 10 + a 11 + a 12 + a 13),?_⟩
  unfold H4.Work.T09.GrNumbers.Z
  linear_combination -4 * hk

theorem tail_two_fiber {a : CH Gr.fiber 8} (ha : a ∈ chow Gr.fiber 5)
    {b : CH Gr.fiber 8} (hb : b ∈ fiveGroup m) :
    (0,(-2 : ℤ) • a,(-2 : ℤ) • b) ∈ twoGroup m := by
  obtain ⟨y,hy,ey⟩ := Gr.chow_onto 5 ha
  obtain ⟨z,hz,ez,h⟩ := hb
  refine ⟨0,AddSubgroup.zero_mem _,(-2 : ℤ) • y,AddSubgroup.zsmul_mem _ hy _,
    (-2 : ℤ) • z,AddSubgroup.zsmul_mem _ hz _,?_,?_,?_⟩
  · rw [← ey,ez]
    simp [H4.Work.T09.GrNumbers.toFiber]
  · simp only [sum5,map_zsmul,smul_eq_mul,map_zero]
    omega
  · simpa only [map_zsmul,smul_eq_mul,map_zero,sub_self,mul_zero,add_zero] using
      tail_dvd (fun i => m.p8 i z) h


private theorem lead_mem {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} (u : Terms p) (d : ℤ) {x : Carrier X}
    (hx : x ∈ (corrected u).M d) : x.1 ∈ chow X d :=
  (reduction u).red_mem d hx

private theorem five_on_span (u : Terms p₀)
    (h : ∀ W : Source p₀, Corrected.codim W = 5 → (u W).1 ∈ fiveGroup m)
    {x : Carrier Gr.fiber} (hx : x ∈ (corrected u).M 5) : x.2.1 ∈ fiveGroup m := by
  let pr : Carrier Gr.fiber →+ CH Gr.fiber 8 :=
    (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  refine (corrected u).M_le 5 ((fiveGroup m).comap pr) (fun W hw => h W hw) ?_ hx
  rintro _ ⟨y,hy,rfl⟩
  have lead : y.1 ∈ chow Gr.fiber (5+3) := lead_mem u _ hy
  exact even_five_fiber m lead

private theorem five_to_two (u : Terms p₀)
    (h : ∀ {x : Carrier Gr.fiber}, x ∈ (corrected u).M 5 → x.2.1 ∈ fiveGroup m) :
    (corrected u).multiples 2 ≤ twoGroup m := by
  rintro _ ⟨y,hy,rfl⟩
  have lead : y.1 ∈ chow Gr.fiber (2+3) := lead_mem u _ hy
  exact tail_two_fiber m lead (h hy)

variable (r : Resolution p₀) (f : ModTwo (canonical p₀) r 5)
  (test : ∀ x, Word Q 5 x → operation 5 r f (reduce 2 x) ∈ fiveImage m)
include test

theorem five_chow {a : CH Gr.fiber 8} (ha : a ∈ chow Gr.fiber 5) :
    operation 5 r f (residue 2 (by decide) a) ∈ fiveImage m := by
  obtain ⟨x,hx,rfl⟩ := chow_five ha
  rw [residue_reduce]
  have le : words Q 5 ≤ (fiveImage m).comap ((operation 5 r f).comp (reduce 2)) :=
    (AddSubgroup.closure_le _).mpr fun z hz => test z hz
  exact le hx

theorem five_of_words {x : Carrier Gr.fiber} (hx : x ∈ (corrected (canonical p₀)).M 5) :
    x.2.1 ∈ fiveGroup m := by
  refine five_on_span m (canonical p₀) ?_ hx
  intro W hw
  have h := (term_degrees (Cotangent.models p₀) W).1
  rw [hw] at h
  apply (five_iff_image m h).mpr
  rw [← operation_source 5 r f W hw]
  have lead : W.degree • prime 8 W.image ∈ chow Gr.fiber 5 := by
    by_cases hz : W.degree = 0
    · rw [hz,zero_zsmul]
      exact AddSubgroup.zero_mem _
    exact (chow Gr.fiber 5).zsmul_mem
      (AddSubgroup.subset_closure ⟨W.image,(pointCodim_image W hz).trans hw,rfl⟩) _
  have h' := five_chow m r f test lead
  rwa [map_zsmul,residue_prime] at h'

theorem v_of_words :
    (corrected (canonical p₀)).multiples 2 ≤ twoGroup m :=
  five_to_two m (canonical p₀) (fun {_} hx => five_of_words m r f test hx)

#print axioms five_of_words
#print axioms v_of_words
end H4.Stacks433.B.TwoGeneration
end
