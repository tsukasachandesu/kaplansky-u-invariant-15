import H4BSpan
import H4BOperation
import H4BShort

/-! # B1　補正項の判定を通常の生成元の判定に落とす -/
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

section
variable {d : ℤ} {S : Set (Source p)}

/-- 係数 2 では偶数次数の源は生成に寄与しない。 -/
theorem Spans.odd (h : Spans d S) :
    Spans d {W | W ∈ S ∧ ¬ (2 : ℤ) ∣ W.degree} := by
  intro x hx
  refine (AddSubgroup.closure_le _).mpr ?_ (h x hx)
  rintro _ ⟨W,hs,hw,rfl⟩
  by_cases e : (2 : ℤ) ∣ W.degree
  · obtain ⟨a,ha⟩ := e
    rw [ha,mul_smul,multiple_zero]
    exact AddSubgroup.zero_mem _
  · exact AddSubgroup.subset_closure ⟨W,⟨hs,e⟩,hw,rfl⟩

/-- 像の類が生成族なら、各像の上で任意の奇数次数の源を選べる。 -/
theorem Spans.of_images
    (h : ∀ x : P, pointCodim x = d → prime 2 x ∈ AddSubgroup.closure
      {z | ∃ W ∈ S, codim W = d ∧ (¬ (2 : ℤ) ∣ W.degree) ∧ z = prime 2 W.image}) :
    Spans d S := by
  intro x hx
  refine (AddSubgroup.closure_le _).mpr ?_ (h x hx)
  rintro _ ⟨W,hs,hw,ho,rfl⟩
  refine AddSubgroup.subset_closure ⟨W,hs,hw,?_⟩
  obtain ⟨a,ha⟩ : (2 : ℤ) ∣ W.degree - 1 := by omega
  have e := sub_eq_iff_eq_add.mp ha
  have split {A : Type} [AddCommGroup A] (t : A) :
      (2 * a + 1) • t = (2 : ℤ) • (a • t) + t := by
    rw [add_smul,mul_smul,one_zsmul]
  rw [e,split,multiple_zero,zero_add]

end

variable [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {d : ℤ} {S : Set (Source p)} (span : Spans d S) (r : Resolution p)

include span

/-- 一次の判定には、二次項が任意で一次項が偶数の組を消すことだけを要求する。 -/
theorem Spans.first (f : ModTwo (canonical p) r d) (N : AddSubgroup (Carrier P))
    (even : ∀ y ∈ chow P (d+3), ∀ z : CH P 8, (0,(-2 : ℤ) • y,z) ∈ N)
    (test : ∀ W ∈ S, codim W = d → (corrected (canonical p)).gen W ∈ N) :
    ∀ W : Source p, codim W = d → (corrected (canonical p)).gen W ∈ N := by
  let u := canonical p
  let C := corrected u
  refine span.test r (A6.intersection d).specialization.divisorLaw N ?_ ?_ test
  · rintro _ ⟨x,hx,rfl⟩
    exact even x.1 ((reduction u).red_mem (d+3) hx) ((-2 : ℤ) • x.2.1)
  · intro W hw
    obtain ⟨y,hy,e⟩ := (first_iff_mod_two _ r d).mpr f W hw
    let z := C.gen W - W.degree • C.gen (r.model W.image)
    have e0 : z.1 = 0 := by
      change W.degree • prime 8 W.image -
        W.degree • ((r.model W.image).degree • prime 8 (r.model W.image).image) = 0
      rw [(r.model W.image).degree_eq_of_birational (r.dim _) (r.birational _),
        one_zsmul,r.image,sub_self]
    have ez : z = (0,(-2 : ℤ) • y,z.2.2) := Prod.ext e0 (Prod.ext e rfl)
    change z ∈ N
    rw [ez]
    exact even y hy _

theorem Spans.second (f : ShortTest (canonical p) r d) (N : AddSubgroup (Carrier P))
    (kill : (corrected (canonical p)).multiples d ≤ N)
    (test : ∀ W ∈ S, codim W = d → (corrected (canonical p)).gen W ∈ N) :
    ∀ W : Source p, codim W = d → (corrected (canonical p)).gen W ∈ N :=
  span.test r (A6.intersection d).specialization.divisorLaw N kill
    (fun W hw => kill ((degree_iff_short _ r d).mpr f W hw)) test

#print axioms Spans.first
#print axioms Spans.second
end H4.Stacks433.B
end
