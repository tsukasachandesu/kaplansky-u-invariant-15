import H4LinesReadMod
import H4EulerOrderedRead

/-! # 補正群から与えられた三成分の読み取りを通常の Gr の整数多項式で表す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.Rays
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.LM.Corrected H4.Stacks433.A3
attribute [local instance] smooth_root gi_root

/-- 線形と二次の補正を同時に余次元に入れる。 -/
private theorem gr_terms (d : ℤ) {y : Carrier Gr.scheme} (hy : y ∈ grGroup.M d) :
    y.2.1 ∈ chow Gr.scheme (d+3) ∧ y.2.2 ∈ chow Gr.scheme (d+6) := by
  have lin (e : ℤ) {z : Carrier Gr.scheme} (hz : z ∈ grGroup.M e) :
      z.2.1 ∈ chow Gr.scheme (e+3) := by
    let p : Carrier Gr.scheme →+ CH Gr.scheme 8 :=
      (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
    refine grGroup.M_le e ((chow Gr.scheme (e+3)).comap p) ?_ ?_ hz
    · intro W hw
      have h := (H4.Stacks433.B.term_degrees (Cotangent.models Gr.structureMap) W).1
      rw [hw] at h
      exact h
    · rintro _ ⟨w,hw,rfl⟩
      exact (chow Gr.scheme (e+3)).zsmul_mem
        ((reduction (H4.Stacks433.B.canonical Gr.structureMap)).red_mem _ hw) (-2)
  refine ⟨lin d hy,?_⟩
  let p : Carrier Gr.scheme →+ CH Gr.scheme 8 :=
    (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
  refine grGroup.M_le d ((chow Gr.scheme (d+6)).comap p) ?_ ?_ hy
  · intro W hw
    have h := (H4.Stacks433.B.term_degrees (Cotangent.models Gr.structureMap) W).2
    rw [hw] at h
    exact h
  · rintro _ ⟨w,hw,rfl⟩
    have h := lin (d+3) hw
    rw [show d+3+3 = d+6 by omega] at h
    exact (chow Gr.scheme (d+6)).zsmul_mem h (-2)

private theorem read_lift {d : ℕ} (hd : d < 10) {x : CH Gr.scheme 8} {z : CH six.Y 8}
    (hx : x ∈ degree Gr.scheme 8 d) (hz : z ∈ degree six.Y 8 d)
    (he : openChow (j six) 8 z = spanPull six 8 x) :
    ∃ u ∈ degree Gr.scheme 0 d, reduce 8 u = x ∧ z = reduce 8 (extendGr d u) := by
  obtain ⟨c,hc,rfl⟩ := hx
  have hu : cl 0 c ∈ degree Gr.scheme 0 d := ⟨c,hc,rfl⟩
  obtain ⟨h,e⟩ := extendGr_spec hd hu
  refine ⟨cl 0 c,hu,rfl,sub_eq_zero.mp (zero_of_restrict six 8 d hd
    ((degree _ _ _).sub_mem hz ?_) ?_)⟩
  · obtain ⟨a,ha,ea⟩ := h
    exact ⟨a,ha,congrArg (reduce 8) ea⟩
  rw [map_sub,he,sub_eq_zero]
  rw [spanPull,AddMonoidHom.comp_apply,pull_flat] at e ⊢
  obtain ⟨w,hw⟩ := cl_surj 0 (extendGr d (cl 0 c))
  rw [← hw] at e ⊢
  exact (congrArg (reduce 8) e).symm

def coefficient8 (p : Vieta.Poly) (a : List ℕ) : ZMod 8 :=
  (MvPolynomial.coeff (Vieta.exponents 6 a) p : ℤ)

/-- 三成分は同じ y の持ち上げ。法 8 での読み取りに追加の幾何入力はない。 -/
theorem product_polynomials (y : grGroup.M 2) :
    ∃ a ∈ degree Gr.scheme 0 2, ∃ b ∈ degree Gr.scheme 0 5, ∃ c ∈ degree Gr.scheme 0 8,
      y.val = (reduce 8 a,reduce 8 b,reduce 8 c) ∧
      productRead y = survey (coefficient8 (readPoly 2 a)) (coefficient8 (readPoly 5 b))
        (coefficient8 (readPoly 8 c)) := by
  have h := gr_terms 2 y.property
  have h₀ := (Low.chow_eq Gr.structureMap 2).le
    ((reduction (H4.Stacks433.B.canonical Gr.structureMap)).red_mem _ y.property)
  have h₁ := (Low.chow_eq Gr.structureMap 5).le h.1
  have h₂ := (Low.chow_eq Gr.structureMap 8).le h.2
  obtain ⟨p,q,r⟩ := degrees six (productMap y).property
  have e := product_eq y
  obtain ⟨a,ha,ea,fa⟩ := read_lift (by decide) h₀ p (congrArg Prod.fst e)
  obtain ⟨b,hb,eb,fb⟩ := read_lift (by decide) h₁ q (congrArg (fun t => t.2.1) e)
  obtain ⟨c,hc,ec,fc⟩ := read_lift (by decide) h₂ r (congrArg (fun t => t.2.2) e)
  refine ⟨a,ha,b,hb,c,hc,Prod.ext ea.symm (Prod.ext eb.symm ec.symm),?_⟩
  change profile (productMap y).val = _
  have u (l : List ℕ) (hl : l.sum ≤ 2) :
      coeff 6 l (productMap y).val.1 = coefficient8 (readPoly 2 a) l :=
    (congrArg (coeff 6 l) fa).trans (coeff_mod l hl a)
  have v (l : List ℕ) (hl : l.sum ≤ 5) :
      coeff 6 l (productMap y).val.2.1 = coefficient8 (readPoly 5 b) l :=
    (congrArg (coeff 6 l) fb).trans (coeff_mod l hl b)
  have w (l : List ℕ) (hl : l.sum ≤ 8) :
      coeff 6 l (productMap y).val.2.2 = coefficient8 (readPoly 8 c) l :=
    (congrArg (coeff 6 l) fc).trans (coeff_mod l hl c)
  simp (disch := decide) only [profile,AddMonoidHom.coe_mk,ZeroHom.coe_mk,survey,u,v,w]

#check product_polynomials
#print axioms product_polynomials
end H4.Stacks433.EulerGeometry.Lines.Rays
end
