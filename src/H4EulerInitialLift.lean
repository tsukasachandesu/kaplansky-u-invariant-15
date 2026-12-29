import H4EulerInitialCuts
import H4EulerClosure
import H4Work10CoordinatesOrdinary

/-!
# 初期体上の切断による補正類の持ち上げ

各積を同じ順序で初期体上に作る。通常成分と二つの補正のすべてを保ち、
余次元二の任意の補正類は四倍すれば初期体上から得られる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.Work.T05 H4.Work.T06 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 230000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
open H4.Work.T10 H4.Work.T05.OnFiber
open H4.LM.BaseChange
attribute [local instance] noethStage stageIntegral rootsChar

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

abbrev group := corrected (D5.terms @D5.allModels f)
abbrev unitClass := constTerm (model f) (prime 8 (genericPoint (model f)))

theorem unit_mem : unitClass f ∈ (group f).M 0 := by
  have := charZero_stage f
  have q : QuasiProjective (Family.proj f) :=
    qp_field (model_ground_square f) Work.T05.Plucker.ground_qp
  let a := baseSource q
  have : Etale a.f := inferInstanceAs (Etale (𝟙 (model f)))
  have h := baseSource_unit q (D5.terms @D5.allModels f)
  have e : (group f).gen a = unitClass f :=
    Prod.ext h.2 (terms_etale (Cotangent.models _) a)
  exact e ▸ h.1

def word (l : List ℕ) : Carrier (model f) :=
  l.foldl (fun z i => sectionOp f (5+i) z) (unitClass f)

theorem word_append (l : List ℕ) (i : ℕ) :
    word f (l ++ [i]) = sectionOp f (5+i) (word f l) := by
  rw [word,List.foldl_append]
  rfl

theorem word_mem (l : List ℕ) : word f l ∈ (group f).M l.sum := by
  induction l using List.reverseRecOn with
  | nil => exact unit_mem f
  | append_singleton l i ih =>
    have := charZero_stage f
    rw [word_append,List.sum_append,List.sum_singleton,Nat.cast_add]
    exact cut_graded _ _ (atlas f) (Cotangent.models _) i ih

theorem word_change (l : List ℕ) :
    restrictAll (baseRes f σ 8) (word f l) = word (σ.comp f) l := by
  induction l using List.reverseRecOn with
  | nil =>
    have := charZero_stage f
    exact Prod.ext (field_unit (model_square f σ rfl) 8) (Prod.ext (map_zero _) (map_zero _))
  | append_singleton l i ih =>
    rw [word_append,word_append,base_section,ih]

theorem word_split (l : List ℕ) :
    restrictAll (restriction f 8) (word f l) = word ((Family.inclusion f).comp f) l :=
  word_change f (Family.inclusion f) l

theorem word_across (l : List ℕ) :
    restrictAll (splitRes f σ 8) (word ((Family.inclusion f).comp f) l) =
      word ((Family.inclusion (σ.comp f)).comp (σ.comp f)) l := by
  rw [← word_split,← word_split,← word_change f σ]
  exact Prod.ext (field_square f σ 8 _).symm
      (Prod.ext (field_square f σ 8 _).symm (field_square f σ 8 _).symm)

abbrev change := (restrictAll (Initial.h 8)).toAddMonoidHom

theorem h_word (l : List ℕ) :
    change (word (RingHom.id K₀) l) = Cuts.correctedWord l := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [Euler.tower _ (by simp)]
    have a : (lifted Euler.actual IAS.model_qp []).1 = prime 8 (genericPoint Gr.fiber) :=
      (baseSource_unit IAS.model_qp fiberTerms).2
    refine Prod.ext ((h_unit 8).trans a.symm) ?_
    exact (Prod.ext (map_zero _) (map_zero _)).trans (unit_zero Euler.actual IAS.model_qp).symm
  | append_singleton l i ih =>
    rw [word_append,← Euler.slice_append,Euler.slice,← Euler.actual_op,← ih]
    exact h_corrected _ _

theorem s_word (l : List ℕ) :
    restrictAll (Initial.s 8) (Cuts.correctedWord l) =
      word ((Family.inclusion Initial.toGeneric).comp Initial.toGeneric) l := by
  rw [← h_word,← word_across (RingHom.id K₀) Symmetric.embed,← word_split]
  exact Prod.ext (Initial.square 8 _) (Prod.ext (Initial.square 8 _) (Initial.square 8 _))

#print axioms unit_mem
#print axioms word_mem
#print axioms word_change
#print axioms word_split
#print axioms word_across
#print axioms h_word
#print axioms s_word

open H4.Stacks433.Two.Euler

theorem products_lift (n : ℕ) :
    Cuts.products n ≤ ((group (RingHom.id K₀)).M n).toAddSubgroup.map change := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,rfl,_,rfl⟩
  exact ⟨_,word_mem (RingHom.id K₀) l,h_word l⟩

theorem productsAt_lift (d : ℤ) :
    productsAt d ≤ ((group (RingHom.id K₀)).M d).toAddSubgroup.map change := by
  by_cases h : 0 ≤ d
  · lift d to ℕ using h
    rw [products_nat]
    exact products_lift d
  rw [productsAt,if_neg h]
  exact bot_le

/-- 三つの次数 d, d+3, d+6 の持ち上げに同じ初期模型を使う。 -/
theorem cutGroup_lift (d : ℤ) :
    cutGroup d ≤ ((group (RingHom.id K₀)).M d).toAddSubgroup.map change := by
  intro x hx
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := cutGroup_iff.mp hx
  obtain ⟨u,hu,rfl⟩ := productsAt_lift d ha
  obtain ⟨v,hv,rfl⟩ := productsAt_lift (d+3) hb
  obtain ⟨w,hw,rfl⟩ := productsAt_lift (d+6) hc
  rw [show d+6 = d+3+3 by omega] at hw
  let C := group (RingHom.id K₀)
  have e (t : Carrier (model (RingHom.id K₀))) : change (C.v t) = vMap (change t) :=
    restrict_v (Initial.h 8) t
  refine ⟨u + C.v (v + C.v w),(C.M d).add_mem hu
    (C.v_mem d ((C.M (d+3)).add_mem hv (C.v_mem _ hw))),?_⟩
  rw [map_add,e,map_add,e]

theorem representatives_lift :
    representatives ≤ ((group (RingHom.id K₀)).M 2).toAddSubgroup.map change := by
  rw [← cutGroup_two]
  exact cutGroup_lift 2

theorem four_lift {x : Carrier Gr.fiber} (hx : x ∈ fiberGroup.M 2) :
    ∃ y ∈ (group (RingHom.id K₀)).M 2, change y = (4 : ℤ) • x :=
  representatives_lift (four_mem hx)

theorem lift_reduction (n : ℕ) :
    chow Gr.fiber n ≤ (((group (RingHom.id K₀)).M n).toAddSubgroup.map change).map (reduction fiberTerms).red := by
  rw [← Cuts.onto]
  exact AddSubgroup.map_mono (products_lift n)

#print axioms products_lift
#print axioms cutGroup_lift
#print axioms representatives_lift
#print axioms four_lift
#print axioms lift_reduction

/-- 一般ファイバーの補正群における初期体からの像。 -/
abbrev initialImage : AddSubgroup (Carrier Gr.fiber) :=
  ((group (RingHom.id K₀)).M 2).toAddSubgroup.map change

theorem initialImage_le : initialImage ≤ (fiberGroup.M 2).toAddSubgroup := by
  rintro _ ⟨x,hx,rfl⟩
  exact maps_two (u:=D5.terms @D5.allModels (RingHom.id K₀)) (t:=fiberTerms)
    (Initial.h 8) D5.initial hx

theorem initialImage_red : initialImage.map (reduction fiberTerms).red = chow Gr.fiber 2 := by
  refine le_antisymm ?_ (lift_reduction 2)
  rintro _ ⟨x,hx,rfl⟩
  exact (reduction fiberTerms).red_mem 2 (initialImage_le hx)

/-- 初期の像は、有限個の代表とその像の中の通常成分が零の部分で生成される。 -/
theorem initialImage_eq :
    initialImage = representatives ⊔ (initialImage ⊓ (reduction fiberTerms).red.ker) := by
  refine le_antisymm ?_ (sup_le representatives_lift inf_le_left)
  intro x hx
  have h : (reduction fiberTerms).red x ∈ chow Gr.fiber (↑(2 : ℕ)) :=
    (reduction fiberTerms).red_mem 2 (initialImage_le hx)
  rw [← Cuts.onto] at h
  obtain ⟨y,hy,e⟩ := h
  have w : y ∈ representatives := by
    rw [representatives,← finite_products]
    exact AddSubgroup.mem_sup_left hy
  exact AddSubgroup.mem_sup.mpr ⟨y,w,x-y,⟨initialImage.sub_mem hx (representatives_lift w),
    by change (reduction fiberTerms).red (x-y) = 0; rw [map_sub,e,sub_self]⟩,by abel⟩

#print axioms initialImage_le
#print axioms initialImage_red
#print axioms initialImage_eq

end H4.Stacks433.Two.Ground
end
