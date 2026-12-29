import H4Work05SpanSquare

/-! # 無限遠を含む標準開上のベクトル座標 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification.Chart
open H4.LM H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp
open H4.Work.T04.Hyperplane
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev F := Symmetric.F
abbrev Idx := Fin 16
abbrev Ring (l : Idx) := Segre.RingAt (m:=15) F l
abbrev SpecAt (l : Idx) := Spec (.of (Ring l))
abbrev incl (l : Idx) := Segre.chart (m:=15) F l
variable {i : I} {a : Level i.val} (z : StageOver a)
  {T S : Scheme.{0}} {l : Idx}
abbrev here (u : T ⟶ SpecAt l) := Segre.coord (m:=15) (k:=F) (i:=l) u
def tail (u : T ⟶ SpecAt l) (k : V) := here u k.succ
abbrev ground := z.map ≫ a.s.π


private theorem quotient_affine : IsAffineHom Gr.Quot.bundle := by
  apply IsZariskiLocalAtTarget.of_openCover Gr.cover
  intro k
  have b := (Gr.Quot.locally k).flip
  change IsAffineHom (pullback.snd Gr.Quot.bundle (Gr.cover.f k))
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=@IsAffineHom) b.isoPullback.hom,
    b.isoPullback_hom_snd]
  exact inferInstanceAs (IsAffineHom (𝔸(W; _) ↘ _))

theorem contains_dense (f : T ⟶ scheme) (v : V → Γ(T, ⊤))
    (j : S ⟶ T) [IsDominant j] [AlgebraicGeometry.IsReduced T]
    (h : Contains (j ≫ f) (j.appTop.hom ∘ v)) : Contains f v := by
  have := quotient_affine
  have e : Gr.Quot.projQ f v = Gr.Quot.projQ f 0 := by
    apply ext_of_isDominant_of_isSeparated Gr.Quot.bundle
      (by rw [Gr.Quot.projQ_base,Gr.Quot.projQ_base]) j
    rw [Gr.Quot.projQ_pre,Gr.Quot.projQ_pre,Gr.Quot.exact_iff]
    rw [show j.appTop.hom ∘ (0 : V → Γ(T, ⊤)) = 0 by funext k; exact map_zero _,sub_zero]
    exact h
  have he : Contains f (v - 0) := (Gr.Quot.exact_iff f v 0).mp e
  rw [sub_zero] at he
  exact @he

theorem affine_homogeneous :
    affine z ≫ₘ homogeneous z = pointAt z ≫ₘ incl 0 := by
  rw [affine,homogeneous,← Category.assoc,Scheme.Hom.toImage_imageι]
  exact embed_snd z

theorem head_one : here (l:=0) (pointAt z) 0 = 1 := Segre.coord_self _

theorem chart_vector (hi : i.val < 6) (p : T ⟶ closure z) [IsOpenImmersion p]
    (u : T ⟶ SpecAt l) (e : u ≫ₘ incl l = p ≫ₘ homogeneous z) :
    Contains (p ≫ projective z ≫ ground z) (tail u) := by
  have := (rankTotal z hi).integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i z)
  have := image_dense (embed z)
  have := IsSchemeTheoreticallyDominant.isReduced (affine z)
  have := isReduced_of_isOpenImmersion p
  let j := pullback.fst p (affine z)
  let k := pullback.snd p (affine z)
  have jk : j ≫ₘ p = k ≫ₘ affine z := pullback.condition
  apply contains_dense _ _ j
  have h : (j ≫ u) ≫ₘ incl l = (k ≫ pointAt z) ≫ₘ incl 0 := by
    rw [Category.assoc,e,← Category.assoc,jk,Category.assoc,affine_homogeneous,Category.assoc k (pointAt z)]
  have eq : j.appTop.hom ∘ tail u =
      here (l:=l) (j ≫ u) 0 • Taut.read (k ≫ vector z) := by
    funext m
    change j.appTop (here u m.succ) = here (l:=l) (j ≫ u) 0 * Taut.read (k ≫ vector z) m
    rw [Taut.read_comp,Function.comp_apply,← point_coord]
    rw [here,← Segre.coord_comp]
    exact Segre.transition (m:=15) (k:=F) (i:=l) (j:=0) (j ≫ u) (k ≫ pointAt z) h m.succ |>.trans
      (congrArg (here (l:=l) (j ≫ u) 0 * ·) (Segre.coord_comp ..)) |>.trans rfl
  rw [eq,← Category.assoc,jk,Category.assoc,← Category.assoc (affine z),over_stage,
    show q i z ≫ₘ ground z = vector z ≫ₘ Taut.bundle from (squares z).w,← Category.assoc]
  change _ ∈ sections ((k ≫ vector z) ≫ Taut.bundle)
  exact (sections _).smul_mem _ (Taut.mem _)


theorem vec_lift (b : T ⟶ z.Y) (v : V → Γ(T, ⊤)) (hv : Contains (b ≫ ground z) v) :
    ∃ u : T ⟶ totalSpace i z, u ≫ₘ q i z = b ∧ Taut.read (u ≫ vector z) = v := by
  obtain ⟨t,⟨ht,et⟩,_⟩ := Taut.represents _ _ hv
  let u := (squares z).lift b t ht.symm
  have e : u ≫ₘ vector z = t := (squares z).lift_snd ..
  exact ⟨u,(squares z).lift_fst ..,by rw [e,et]⟩

theorem vec_ext {u v : T ⟶ totalSpace i z} (h : u ≫ₘ q i z = v ≫ₘ q i z)
    (e : Taut.read (u ≫ vector z) = Taut.read (v ≫ vector z)) : u = v := by
  apply (squares z).hom_ext h
  apply Taut.arrow_ext _ e
  have w : vector z ≫ₘ Taut.bundle = q i z ≫ₘ ground z := (squares z).w.symm
  rw [Category.assoc u,Category.assoc v,w,← Category.assoc,h,Category.assoc]

theorem proj_ext {u v : T ⟶ closure z} (h : u ≫ₘ projective z = v ≫ₘ projective z)
    (e : u ≫ₘ homogeneous z = v ≫ₘ homogeneous z) : u = v := by
  apply (cancel_mono (embed z).imageι).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]; exact h
  · rw [Category.assoc,Category.assoc]; exact e

theorem proj_base :
    homogeneous z ≫ₘ projectiveMap F 15 = projective z ≫ₘ field i z := by
  rw [homogeneous,projective,Category.assoc,Category.assoc,pullback.condition]


theorem point_read (u : T ⟶ totalSpace i z) (m : V) :
    here (l:=0) (u ≫ pointAt z) m.succ = Taut.read (u ≫ vector z) m := by
  rw [here,Segre.coord_comp,point_coord,Taut.read_comp]; rfl

/-- X₀ ≠ 0 の開は元の全空間と一致する。 -/
theorem affine_of_head (hi : i.val < 6) (x : closure z)
    (hx : x ∈ H4.Work.T04.Hyperplane.patch (homogeneous z) 0) : x ∈ Set.range (affine z) := by
  let U := H4.Work.T04.Hyperplane.patch (homogeneous z) 0
  let p := U.ι
  let u : U.toScheme ⟶ SpecAt 0 :=
    H4.Work.T04.Hyperplane.lift (homogeneous z) (i:=0) le_rfl
  have e : u ≫ₘ incl 0 = p ≫ₘ homogeneous z := lift_chart ..
  have h : Contains (p ≫ projective z ≫ ground z) (tail u) := chart_vector z hi p u e
  obtain ⟨v,hv,ev⟩ := vec_lift z (p ≫ projective z) (tail u) (by rw [Category.assoc]; exact @h)
  have hu : v ≫ₘ pointAt z = u := by
    apply Segre.chart_ext (m:=15) (k:=F) (i:=0)
    · change (v ≫ pointAt z) ≫ₘ incl 0 ≫ₘ projectiveMap F 15 = u ≫ₘ incl 0 ≫ₘ projectiveMap F 15
      rw [← Category.assoc u,e,Category.assoc p,proj_base,Category.assoc v (pointAt z),point_base,
        ← Category.assoc v,hv,Category.assoc]
    · intro l
      cases l using Fin.cases with
      | zero => rw [Segre.coord_self,Segre.coord_self]
      | succ k => exact (point_read z v k).trans (congrFun ev k)
  have hp : v ≫ₘ affine z = p := by
    apply proj_ext z
    · rw [Category.assoc,over_stage,hv]
    · rw [Category.assoc,affine_homogeneous,← Category.assoc,hu,e]
  exact ⟨v ⟨x,hx⟩,by rw [← Scheme.Hom.comp_apply,hp]; rfl⟩

#print axioms chart_vector
#print axioms affine_of_head
end H4.Work.T05.OnFiber.Compactification.Chart
end
