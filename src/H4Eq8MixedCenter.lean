import H4Eq8ClosedChart
import H4Eq8Binary
import H4Eq8Sign

/-! # The global fixed centre of a mixed projective row

The homogeneous cross products define the centre as a scheme. On the actual
affine windows of the given closed immersion we recognize its quotient as
the smooth fixed scheme; no action on the whole source is needed.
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
variable {g : X ⟶ projectiveSpace k n} {w : Fin (n+1) → ℤ} {I : X.IdealSheafData}

def mixedForm (k : Type) [Field k] (r : Pair w) : Poly k n :=
  MvPolynomial.X r.1.1 * MvPolynomial.X r.2.1

theorem mixed_degree (k : Type) [Field k] (r : Pair w) :
    mixedForm k r ∈ totalDegreeGrading k n 2 :=
  SetLike.mul_mem_graded (X_mem_totalDegreeGrading_one k n _) (X_mem_totalDegreeGrading_one k n _)

theorem mixed_read {i : Fin (n+1)} (a : Y ⟶ Spec (.of (RingAt k i))) (r : Pair w) :
    Segre.read a (dehom k i (mixedForm k r)) = coord a r.1.1 * coord a r.2.1 := by
  rw [mixedForm,map_mul,map_mul]
  simp [coord,dehom,dehomogenize,variableAt]

def MixedIdeal (g : X ⟶ projectiveSpace k n) (w : Fin (n+1) → ℤ) (I : X.IdealSheafData) : Prop :=
  ∀ {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ X) {i : Fin (n+1)} (a : Y ⟶ Spec (.of (RingAt k i))),
    f ≫ₘ g = a ≫ₘ chart k i → globalIdeal (I.comap f) = products (coord a) w

theorem mixed_range (e : Fin (m+1) ≃ Pair w) {i : Fin (n+1)}
    (a : Y ⟶ Spec (.of (RingAt k i))) :
    Ideal.span (Set.range fun l => Segre.read a (dehom k i (mixedForm k (e l)))) =
      products (coord a) w := by
  simp only [mixed_read]
  exact congrArg Ideal.span (e.surjective.range_comp (fun r => coord a r.1.1 * coord a r.2.1))

theorem mixed_ideal (g : X ⟶ projectiveSpace k n) (e : Fin (m+1) ≃ Pair w) :
    ∃ I, MixedIdeal g w I := by
  obtain ⟨J,hJ⟩ := tuple_center (fun l => mixedForm k (e l)) (fun l => mixed_degree k (e l))
  refine ⟨J.comap g,?_⟩
  intro Y _ f i a ha
  rw [← Scheme.IdealSheafData.comap_comp,ha,hJ]
  exact mixed_range e a

def MixedIdeal.system (h : MixedIdeal g w I) (e : Fin (m+1) ≃ Pair w)
    {q : X ⟶ Spec (.of k)} (hq : g ≫ₘ projectiveMap k n = q) : Equations q I :=
  ⟨n,m,2,g,hq,fun l => mixedForm k (e l),fun l => mixed_degree k (e l),
    by intro Y _ f i a ha; exact (h f a ha).trans (mixed_range e a).symm⟩

theorem MixedIdeal.on_open (h : MixedIdeal g w I) {U : X.Opens} (hu : IsAffineOpen U)
    {i : Fin (n+1)} (e : U ≤ g ⁻¹ᵁ window k i) :
    I.ideal ⟨U,hu⟩ = products (fun j => (g.appLE _ U e).hom (ImageChart.ratio k i j)) w := by
  have : IsAffine U.toScheme := hu
  have le : U ≤ patch g i := by
    rw [window,Scheme.Hom.image_top_eq_opensRange] at e
    exact e
  have eq := h U.ι (lift g le) (lift_chart g le).symm
  have t := Scheme.IdealSheafData.comap_ideal_eq_map_appLE I U.ι ⟨U,hu⟩ ⟨⊤,isAffineOpen_top _⟩
    (Scheme.Opens.ι_preimage_self U).ge
  change globalIdeal (I.comap U.ι) = Ideal.map (U.ι.appLE U ⊤ _).hom _ at t
  rw [EulerGeometry.Affine.open_top] at t
  have hv := congrArg (Ideal.map U.topIso.hom.hom) (t.symm.trans eq)
  have id : U.topIso.hom.hom.comp U.topIso.inv.hom = RingHom.id _ :=
    RingHom.ext fun y => CommRingCat.hom_inv_apply U.topIso y
  rw [Ideal.map_map,id,Ideal.map_id] at hv
  rw [hv,products,Ideal.map_span,← Set.range_comp,products]
  congr 2
  funext r
  simp only [Function.comp_apply,map_mul,ratio_coeff g e le]
  rfl

theorem Reads.coord {v : Fin (n+1) → L} {i : Fin (n+1)}
    (a : Spec (.of L) ⟶ Spec (.of (RingAt k i))) (hr : Reads v (a ≫ₘ chart k i)) :
    v i ≠ 0 ∧ ∀ l, (Scheme.ΓSpecIso (.of L)).hom.hom (Segre.coord a l) = v l / v i := by
  have ht : ⊤ ≤ (a ≫ₘ chart k i) ⁻¹ᵁ window k i := fun t _ => chart_into k i (show a t ∈ _ from trivial)
  obtain ⟨ne,e⟩ := hr i ht
  refine ⟨ne,fun l => ?_⟩
  rw [← ratio_read a ht l]
  exact e l

theorem MixedIdeal.avoids [IsIntegral X] (h : MixedIdeal g w I) (x : Spec (.of L) ⟶ X)
    (hx : ∀ t, x t = genericPoint X) {v : Fin (n+1) → L} (hr : Reads v (x ≫ₘ g))
    (mix : Mixed v w) : genericPoint X ∉ I.support := by
  obtain ⟨i,a,ha⟩ := point_chart (x ≫ₘ g)
  rw [ha] at hr
  obtain ⟨ne,q⟩ := hr.coord a
  obtain ⟨l,r,hl,hr,el,er⟩ := mix
  let t := IsLocalRing.closedPoint L
  have hn : coord a l * coord a r ≠ 0 := by
    intro e
    have z := congrArg (Scheme.ΓSpecIso (.of L)).hom.hom e
    rw [map_mul,q,q,map_zero] at z
    exact mul_ne_zero (div_ne_zero hl ne) (div_ne_zero hr ne) z
  rw [← hx t]
  refine avoid x t _ hn ?_
  rw [h x a ha]
  exact Ideal.subset_span ⟨(⟨l,el⟩,⟨r,er⟩),rfl⟩

theorem Mixed.enumerate {v : Fin (n+1) → L} (mix : Mixed v w) :
    ∃ m : ℕ, Nonempty (Fin (m+1) ≃ Pair w) := by
  classical
  obtain ⟨i,j,_,_,hi,hj⟩ := mix
  have : Nonempty (Pair w) := ⟨(⟨i,hi⟩,⟨j,hj⟩)⟩
  have hp : 0 < Fintype.card (Pair w) := Fintype.card_pos
  exact ⟨Fintype.card (Pair w)-1,⟨(Fintype.equivFinOfCardEq (by omega)).symm⟩⟩

variable [Algebra k L] {ρ : L →ₐ[k] L} {u : k} {v : Fin (n+1) → L}

/-- Smoothness of the scheme defined by the mixed products, without reduction. -/
theorem MixedIdeal.smooth [CharZero k] [IsIntegral X] {a : S ⟶ Spec (.of k)}
    (h : MixedIdeal g w I) (f : X ⟶ S) (e : f ≫ₘ a = g ≫ₘ projectiveMap k n)
    (hc : IsClosedImmersion (pullback.lift f g e)) [Smooth (f ≫ₘ a)]
    (x : Spec (.of L) ⟶ X) (hx : ∀ t, x t = genericPoint X)
    (ex : x ≫ₘ f ≫ₘ a = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (fixed : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ x ≫ₘ f = x ≫ₘ f)
    (row : Reads v (x ≫ₘ g)) (scale : Scaled ρ v u w) (hu : u ≠ 0)
    (inj : Function.Injective fun j : ℤ => u ^ j) : Smooth (I.subschemeι ≫ₘ f ≫ₘ a) := by
  apply smooth_subscheme
  intro z
  obtain ⟨U,hU,hz,_⟩ := exists_isAffineOpen_mem_and_subset (show f z ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨j,hj⟩ := window_cover (g z)
  let W := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k j
  have hw : z ∈ W := ⟨hz,hj⟩
  let := (scalar (f ≫ₘ a) W).toAlgebra
  obtain ⟨ne,aw,hf,hp,i,ei,hi,vals,gen⟩ := closed_chart f g e hc x hx ex row hU j z hw
  refine ⟨W,hw,aw,?_⟩
  have : Algebra.Smooth k Γ(X,W) := (ImageChart.smooth_iff _ _ aw).mpr (by infer_instance)
  rw [h.on_open aw (show W ≤ g ⁻¹ᵁ window k j from inf_le_right)]
  exact scale.fixed_chart hu inj ne _ (fixed_values ρ (x ≫ₘ f) fixed hf) i hi _ vals gen

#print axioms mixed_degree
#print axioms mixed_read
#print axioms mixed_range
#print axioms mixed_ideal
#print axioms MixedIdeal.on_open
#print axioms Reads.coord
#print axioms MixedIdeal.avoids
#print axioms Mixed.enumerate
#print axioms MixedIdeal.smooth
end H4.LM.Corrected.Pencil.Diagonal
end
