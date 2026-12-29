import H4A7Etale
import H4A7Moments
import H4BParityPencil
import H4BFour

/-! # B1　始域のエタール被覆に対する次数公式

基底 P への射はエタールでなくてよい。二つの源の間の射に対して
同じ仮想接束の作用を移し、両補正を剰余体次数の整数倍として計算する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
    {W V : Source p} (g : W.Y ⟶ V.Y) [Etale g] (e : g ≫ₘ V.f = W.f)

include e in
theorem etale_terms_mul :
    (chernData M).terms W =
      (residueDegree g (genericPoint W.Y) : ℤ) • (chernData M).terms V := by
  have : IsProper (g ≫ₘ V.f) := by rw [e]; infer_instance
  have : IsProper g := IsProper.of_comp g V.f
  have := flatDominant g
  let D := chernData M
  let dg : DivisorCriterion g :=
    Work.T03.descend (V.f ≫ₘ p) (overSource (W:=V) (Y:=W) g e)
  let G := properPush g dg 8
  let F := properPush V.f (D.descend V) 8
  have comp (x : CH W.Y 8) : properPush W.f (D.descend W) 8 x = F (G x) := by
    have h := DFunLike.congr_fun (properPush_comp g V.f dg (D.descend V) 8) x
    exact Eq.trans (by simp only [e]) h
  have hc : pulledCap (W:=V) (Y:=W) g e projections M = cap M projections W := by
    rw [A7.pulled_relative,A7.etale_source]
    rfl
  have move (i : ℕ) (z : CH W.Y 8) : G (D.cap W i z) = D.cap V i (G z) := by
    have h := cap_push (W:=V) (Y:=W) g e projections M dg i z
    rw [hc] at h
    exact h
  let z := prime 8 (genericPoint W.Y)
  have top : G z = (residueDegree g (genericPoint W.Y) : ℤ) •
      prime 8 (genericPoint V.Y) := by
    rw [← generic_image g]
    exact properPush_single g dg 8 _
  obtain ⟨a,b⟩ := Todd.commute G _ _ move z
  change (properPush W.f (D.descend W) 8 (Todd.t (D.cap W) z),
    properPush W.f (D.descend W) 8 (Todd.t2 (D.cap W) z)) = _
  rw [comp,comp,a,b,top,map_zsmul,map_zsmul,map_zsmul,map_zsmul]
  rfl

omit [CharZero k] [IsIntegral P] in
theorem degree_residue (Y : Source p) :
    Y.degree = (residueDegree Y.f (genericPoint Y.Y) : ℤ) := by
  rw [Source.degree]
  split
  · rfl
  · rename_i hn
    have hz : residueDegree Y.f (genericPoint Y.Y) = 0 :=
      not_ne_iff.mp (fun ne => hn (ResidueHeight.height_image p Y.f _ ne).symm)
    rw [hz,Nat.cast_zero]

include e in
theorem etale_difference (r : Resolution p) :
    let u := (chernData M).terms
    u W - W.degree • u (r.model W.image) =
      (residueDegree g (genericPoint W.Y) : ℤ) • (u V - V.degree • u (r.model V.image)) := by
  have := flatDominant g
  have im : W.image = V.image := by
    rw [Source.image,← e,Scheme.Hom.comp_apply,generic_image]
    rfl
  have deg : W.degree = (residueDegree g (genericPoint W.Y) : ℤ) * V.degree := by
    rw [degree_residue,degree_residue,← e,H4.Generic.Cycles.residueDegree_comp,
      generic_image,Nat.cast_mul,mul_comm]
  dsimp only
  rw [im,deg,etale_terms_mul M g e]
  erw [mul_smul]
  exact (smul_sub (residueDegree g (genericPoint W.Y) : ℤ)
    ((chernData M).terms V) (V.degree • (chernData M).terms (r.model V.image))).symm

include e in
/-- 途中に偶数次数のエタール被覆があれば、次元差 1–3 でも左辺が消える。 -/
theorem first_zero_of_even_etale (he : (2 : ℤ) ∣ (residueDegree g (genericPoint W.Y) : ℤ)) :
    residue 2 (by decide) ((chernData M).terms W).1 = 0 := by
  rw [etale_terms_mul M g e,Prod.smul_fst,map_zsmul]
  exact ParityPencil.even_zero he _

/-- 固定した像の解消のエタール被覆なら、二成分とも法 8 で次数公式が成り立つ。 -/
theorem terms_of_etale_model (r : Resolution p) (W : Source p)
    (f : W.Y ⟶ (r.model W.image).Y) [Etale f] (hf : f ≫ₘ (r.model W.image).f = W.f) :
    (chernData M).terms W = W.degree • (chernData M).terms (r.model W.image) := by
  have h := etale_difference M (W:=W) (V:=r.model W.image) f hf r
  dsimp only at h
  rw [(r.model W.image).degree_eq_of_birational (r.dim _) (r.birational _),
    one_zsmul,r.image,sub_self,smul_zero] at h
  exact sub_eq_zero.mp h

variable [QuasiCompact p] [CompactSpace P]

include e in
/-- 倍率が 4 の倍数なら二次項は法 4 で零。一次項の 4 倍は、
解消に対応する補助生成元をもう一度 −2 倍して吸収する。 -/
theorem short_of_four_etale (r : Resolution p) (d : ℤ) (hw : codim W = d)
    (h : (4 : ℤ) ∣ (residueDegree g (genericPoint W.Y) : ℤ)) :
    let u := (chernData M).terms
    modFour (u W - W.degree • u (r.model W.image)) ∈ shortPairs u d := by
  have dim : W.dim = V.dim := A7.etale_height g
    (show g ≫ₘ (V.f ≫ₘ p) = W.f ≫ₘ p by rw [← Category.assoc,e])
  have hv : codim V = d := by rw [← hw,Corrected.codim,Corrected.codim,dim]
  let u := (chernData M).terms
  let z := u V - V.degree • u (r.model V.image)
  have hz : z.1 ∈ chow P (d+3) := (diff_degrees M r d V hv).1
  obtain ⟨m,hm⟩ := h
  dsimp only
  rw [etale_difference M g e r,hm,mul_smul]
  exact four_mem_short u r d (m • z) ((chow P _).zsmul_mem hz m)

#check first_zero_of_even_etale
#print axioms etale_terms_mul
#print axioms first_zero_of_even_etale
#print axioms terms_of_etale_model
#print axioms short_of_four_etale
end H4.Stacks433.B
end
