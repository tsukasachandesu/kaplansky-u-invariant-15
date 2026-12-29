import H4Eq8Aligned
import H4Eq8Binary
import H4Eq8ClosedChart

/-! # The lower image and its aligned affine cover

A ratio identity evaluated in the original field is an identity on a whole
affine window by injectivity. It supplies an actual unit and hence a new pivot.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

open H4.Work.T04.Hyperplane
variable {t : ℕ}

theorem finite_chart (b : X ⟶ Spec (.of k)) [LocallyOfFiniteType b] {U : X.Opens}
    (hu : IsAffineOpen U) : letI := (scalar b U).toAlgebra; Algebra.FiniteType k Γ(X,U) := by
  let := (scalar b U).toAlgebra
  apply RingHom.finiteType_algebraMap.mp
  change (scalar b U).FiniteType
  have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (scalar b U))) := by
    rw [scalar_spec b U hu]; infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h

theorem row_closure (a : S ⟶ Spec (.of k)) (x : Spec (.of L) ⟶ S)
    (v : Fin (t+1) → L) (i : Fin (t+1)) (hi : v i ≠ 0) :
    ∃ (B : Scheme.{0}) (f : B ⟶ S) (g : B ⟶ projectiveSpace k t)
      (e : f ≫ₘ a = g ≫ₘ projectiveMap k t) (z : Spec (.of L) ⟶ B)
      (_ : IsIntegral B), IsClosedImmersion (pullback.lift f g e) ∧
      z ≫ₘ f = x ∧ (∀ u, z u = genericPoint B) ∧ Reads v (z ≫ₘ g) := by
  obtain ⟨g,eg,hg,q⟩ := row_point (x ≫ₘ a) (fun l => v l / v i) (div_self hi)
  let y := pullback.lift x g eg.symm
  let f := pullback.fst a (projectiveMap k t)
  let b := pullback.snd a (projectiveMap k t)
  have e : (y.imageι ≫ₘ f) ≫ₘ a = (y.imageι ≫ₘ b) ≫ₘ projectiveMap k t := by
    rw [Category.assoc,Category.assoc]; exact congrArg (y.imageι ≫ₘ ·) pullback.condition
  refine ⟨y.image,y.imageι ≫ₘ f,y.imageι ≫ₘ b,e,y.toImage,H4.Work.T03.image_integral y,?_,?_,
    image_point y,?_⟩
  · have h : pullback.lift _ _ e = y.imageι := by
      apply pullback.hom_ext <;> simp [f,b]
    rw [h]; infer_instance
  · rw [Scheme.Hom.toImage_imageι_assoc]; exact pullback.lift_fst ..
  · rw [Scheme.Hom.toImage_imageι_assoc,show y ≫ₘ b = g from pullback.lift_snd ..]
    intro j hj
    obtain ⟨ne,eq⟩ := ratio_change g i j hg hj
    refine ⟨fun w => ne ((q j).trans (by rw [w,zero_div])),fun l => ?_⟩
    exact (eq l).trans ((congrArg₂ (· / ·) (q l) (q j)).trans (div_div_div_cancel_right₀ hi _ _))

theorem window_unit (g : X ⟶ projectiveSpace k t) {W : X.Opens} {i : Fin (t+1)}
    (e : W ≤ g ⁻¹ᵁ window k i) (l : Fin (t+1))
    (hu : IsUnit ((g.appLE _ W e).hom (ImageChart.ratio k i l))) : W ≤ g ⁻¹ᵁ window k l := by
  have h : W ≤ patch g i := by rw [window,Scheme.Hom.image_top_eq_opensRange] at e; exact e
  rw [ratio_coeff g e h] at hu
  rw [window,Scheme.Hom.image_top_eq_opensRange]
  exact (inf_eq_left.mp ((basic g h l).symm.trans (X.basicOpen_of_isUnit hu)))

variable [Algebra k L] {v : Fin (n+1) → L} {w : Fin (n+1) → ℤ}

/-- On a window with an arbitrary nonzero Segre coordinate we may always
switch to a pair containing the chosen square index. -/
theorem aligned_cover [IsIntegral X] {a : S ⟶ Spec (.of k)} (f : X ⟶ S)
    (g : X ⟶ projectiveSpace k t) (e : f ≫ₘ a = g ≫ₘ projectiveMap k t)
    (hc : IsClosedImmersion (pullback.lift f g e)) (x : Spec (.of L) ⟶ X)
    (hx : ∀ u, x u = genericPoint X)
    (ex : x ≫ₘ f ≫ₘ a = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (o : Fin (t+1) ≃ Pair w × Fin (n+1)) (row : Reads (nextRow v w ∘ o) (x ≫ₘ g))
    {U : S.Opens} (hu : IsAffineOpen U) (z : X) (hz : f z ∈ U) :
    ∃ (r : Pair w) (i j : Fin (n+1)), Aligned r i j ∧ g z ∈ window k (o.symm (r,i)) := by
  obtain ⟨l,hl⟩ := window_cover (g z)
  let W := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k l
  have hw : z ∈ W := ⟨hz,hl⟩
  let := (scalar (f ≫ₘ a) W).toAlgebra
  obtain ⟨ne,_,_,_,ι,_,inj,vals,_⟩ := closed_chart f g e hc x hx ex row hu l z hw
  obtain ⟨r,j,b,al,he⟩ := realign (o l) (v := v) ne
  refine ⟨r,(o l).2,j,al,?_⟩
  refine window_unit g (show W ≤ g ⁻¹ᵁ window k l from inf_le_right) _ ?_ hw
  refine (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (isUnit_iff_exists_inv.mpr
    ⟨(g.appLE _ W inf_le_right).hom (ImageChart.ratio k l (o.symm b)),inj ?_⟩)
  rw [map_mul,map_pow,map_one,vals,vals]
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he

theorem lower_chart [IsIntegral X] {a : S ⟶ Spec (.of k)} (f : X ⟶ S)
    (g : X ⟶ projectiveSpace k t) (e : f ≫ₘ a = g ≫ₘ projectiveMap k t)
    (hc : IsClosedImmersion (pullback.lift f g e)) (x : Spec (.of L) ⟶ X)
    (hx : ∀ u, x u = genericPoint X)
    (ex : x ≫ₘ f ≫ₘ a = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (o : Fin (t+1) ≃ Pair w × Fin (n+1)) (row : Reads (nextRow v w ∘ o) (x ≫ₘ g))
    {U : S.Opens} (hu : IsAffineOpen U) (z : X) (hz : f z ∈ U)
    {r : Pair w} {i j : Fin (n+1)} (al : Aligned r i j) (hr : g z ∈ window k (o.symm (r,i))) :
    let W := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k (o.symm (r,i))
    letI := (scalar (f ≫ₘ a) W).toAlgebra
    v i ≠ 0 ∧ v j ≠ 0 ∧ IsAffineOpen W ∧ ∃ (hf : ⊤ ≤ (x ≫ₘ f) ⁻¹ᵁ U) (hp : ⊤ ≤ x ⁻¹ᵁ W)
      (b : Γ(X,W) →ₐ[k] L), b.toRingHom = atPoint x _ hp ∧ Function.Injective b ∧
      b.range = Algebra.adjoin k (lower (Set.range (atPoint (x ≫ₘ f) U hf)) v w i j) := by
  intro W
  let := (scalar (f ≫ₘ a) W).toAlgebra
  obtain ⟨ne,hw,hf,hp,b,eb,inj,_,gen⟩ := closed_chart f g e hc x hx ex row hu (o.symm (r,i)) z ⟨hz,hr⟩
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at ne gen
  rw [nextRow,al.mul v] at ne
  have ni := left_ne_zero_of_mul (left_ne_zero_of_mul ne)
  have nj := right_ne_zero_of_mul (left_ne_zero_of_mul ne)
  refine ⟨ni,nj,hw,hf,hp,b,eb,inj,?_⟩
  rw [gen,← lower_range k _ al ni nj]
  exact congrArg (fun R => Algebra.adjoin k (Set.range (atPoint (x ≫ₘ f) U hf) ∪ R))
    (o.surjective.range_comp (fun s => nextRow v w s / nextRow v w (r,i)))

#print axioms finite_chart
#print axioms row_closure
#print axioms window_unit
#print axioms aligned_cover
#print axioms lower_chart
end H4.LM.Corrected.Pencil.Diagonal
end
