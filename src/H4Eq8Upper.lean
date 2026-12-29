import H4Eq8MixedGraph
import H4Eq8Lower

/-! # Smoothness and both equations on the actual lower windows

Compute the upper affine ring twice over the base, first using the original
row and then the graph of the mixed products. Only the images in the common
field enter the comparison. No map of function fields in the other direction.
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

variable [Algebra k L] {v : Fin (n+1) → L} {w : Fin (n+1) → ℤ}

omit [Algebra k L] in
theorem Reads.enters {g : Spec (.of L) ⟶ projectiveSpace k n} (h : Reads v g)
    {i : Fin (n+1)} (hi : v i ≠ 0) : ⊤ ≤ g ⁻¹ᵁ window k i := by
  obtain ⟨l,a,ha⟩ := point_chart g
  subst g
  have ht : ⊤ ≤ (a ≫ₘ chart k l) ⁻¹ᵁ window k l := fun t _ => chart_into k l (show a t ∈ _ from trivial)
  obtain ⟨ne,vals⟩ := h l ht
  apply window_unit _ ht i
  let b := (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv
  have hn : atPoint _ _ ht (ImageChart.ratio k l i) ≠ 0 := (vals i).symm ▸ div_ne_zero hi ne
  have hu := (isUnit_iff_ne_zero.mpr hn).map b.symm
  change IsUnit (b.symm (b _)) at hu
  rw [b.symm_apply_apply] at hu
  exact hu

theorem range_congr {x y : Spec (.of L) ⟶ X} (e : x = y) {U : X.Opens}
    (h : ⊤ ≤ x ⁻¹ᵁ U) (g : ⊤ ≤ y ⁻¹ᵁ U) :
    Set.range (atPoint x U h) = Set.range (atPoint y U g) := by subst y; rfl

theorem upper_chart [IsIntegral X] [IsIntegral Y] {a : S ⟶ Spec (.of k)} (f : X ⟶ S)
    (g : X ⟶ projectiveSpace k n) (e : f ≫ₘ a = g ≫ₘ projectiveMap k n)
    (hc : IsClosedImmersion (pullback.lift f g e)) (x : Spec (.of L) ⟶ X)
    (hx : ∀ u, x u = genericPoint X)
    (ex : x ≫ₘ f ≫ₘ a = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (row : Reads v (x ≫ₘ g)) (d : Fin (m+1) ≃ Pair w)
    (π : Y ⟶ X) (H : Y ⟶ projectiveSpace k m) {q : X ⟶ Spec (.of k)} (hq : f ≫ₘ a = q)
    (eH : π ≫ₘ q = H ≫ₘ projectiveMap k m) (hcH : IsClosedImmersion (pullback.lift π H eH))
    (z : Spec (.of L) ⟶ Y) (ez : z ≫ₘ π = x) (hz : ∀ u, z u = genericPoint Y)
    (hr : Reads (crossRow d v) (z ≫ₘ H)) [Smooth (π ≫ₘ q)]
    {U : S.Opens} (hu : IsAffineOpen U) (hf : ⊤ ≤ (x ≫ₘ f) ⁻¹ᵁ U)
    {r : Pair w} {i j : Fin (n+1)} (al : Aligned r i j) (ni : v i ≠ 0) (nj : v j ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (b : R →ₐ[k] L),
      Algebra.Smooth k R ∧ Function.Injective b ∧ b.range =
        Algebra.adjoin k (lower (Set.range (atPoint (x ≫ₘ f) U hf)) v w i j ∪
          Set.range (fun l => v l / v i)) := by
  let l := d.symm r
  have nl : crossRow d v l ≠ 0 := by
    unfold crossRow l
    rw [Equiv.apply_symm_apply,al.mul v]
    exact mul_ne_zero ni nj
  let t := IsLocalRing.closedPoint L
  have ht : t ∈ (⊤ : (Spec (.of L)).Opens) := trivial
  let D := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k i
  have hd : x t ∈ D := ⟨hf ht,row.enters ni ht⟩
  let := (scalar (f ≫ₘ a) D).toAlgebra
  obtain ⟨_,ad,hf',hp,b,eb,_,_,gen⟩ := closed_chart f g e hc x hx ex row hu i (x t) hd
  let W := π ⁻¹ᵁ D ⊓ H ⁻¹ᵁ window k l
  have hw : z t ∈ W := by
    refine ⟨?_,hr.enters nl ht⟩
    change π (z t) ∈ D
    rw [← Scheme.Hom.comp_apply,ez]
    exact hd
  let := (scalar (π ≫ₘ q) W).toAlgebra
  have zv : z ≫ₘ π ≫ₘ q = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [← Category.assoc,ez,← hq,ex]
  obtain ⟨_,aw,hπ,_,c,_,ic,_,gc⟩ := closed_chart π H eH hcH z hz zv hr ad l (z t) hw
  refine ⟨Γ(Y,W),inferInstance,inferInstance,c,(ImageChart.smooth_iff _ _ aw).mpr
    (by infer_instance),ic,?_⟩
  have low : Set.range (atPoint (z ≫ₘ π) D hπ) = (b.range : Set L) := by
    rw [range_congr ez hπ hp,← eb,AlgHom.coe_range]; rfl
  rw [gc,low,gen]
  have eq : Set.range (fun a => crossRow d v a / crossRow d v l) =
      Set.range (fun a : Pair w => (v a.1 * v a.2) / (v r.1 * v r.2)) := by
    simp only [crossRow,l,Equiv.apply_symm_apply]
    exact d.surjective.range_comp (fun a => (v a.1 * v a.2) / (v r.1 * v r.2))
  rw [eq]
  exact graph_range k _ al v

/-- The upper chart rings needed for descent, with their actual images in `L`. -/
def Upper (k : Type) [Field k] [Algebra k L] (x : Spec (.of L) ⟶ S) (v : Fin (n+1) → L)
    (w : Fin (n+1) → ℤ) : Prop :=
  ∀ (U : S.Opens), IsAffineOpen U → ∀ (hf : ⊤ ≤ x ⁻¹ᵁ U) (r : Pair w) (i j : Fin (n+1)),
    Aligned r i j → v i ≠ 0 → v j ≠ 0 →
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (b : R →ₐ[k] L),
      Algebra.Smooth k R ∧ Function.Injective b ∧ b.range =
        Algebra.adjoin k (lower (Set.range (atPoint x U hf)) v w i j ∪ Set.range (fun l => v l / v i))

variable [CharZero k] {ρ : L →ₐ[k] L} {u : k} {t : ℕ}

theorem quotient_chart [IsIntegral X] {a : S ⟶ Spec (.of k)} (f : X ⟶ S)
    (g : X ⟶ projectiveSpace k t) (e : f ≫ₘ a = g ≫ₘ projectiveMap k t)
    (hc : IsClosedImmersion (pullback.lift f g e)) [LocallyOfFiniteType (f ≫ₘ a)]
    (x : Spec (.of L) ⟶ X) (hx : ∀ u, x u = genericPoint X)
    (ex : x ≫ₘ f ≫ₘ a = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (o : Fin (t+1) ≃ Pair w × Fin (n+1)) (row : Reads (nextRow v w ∘ o) (x ≫ₘ g))
    (fixed : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ x ≫ₘ f = x ≫ₘ f)
    (scale : Scaled ρ v u w) (hu : u ≠ 0) (inj : Function.Injective fun j : ℤ => u ^ j)
    (up : Upper k (x ≫ₘ f) v w) {U : S.Opens} (hU : IsAffineOpen U) (z : X) (hz : f z ∈ U)
    {r : Pair w} {i j : Fin (n+1)} (al : Aligned r i j) (hr : g z ∈ window k (o.symm (r,i))) :
    let W := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k (o.symm (r,i))
    letI := (scalar (f ≫ₘ a) W).toAlgebra
    IsAffineOpen W ∧ Algebra.Smooth k Γ(X,W) ∧ v i ≠ 0 ∧ v j ≠ 0 ∧
    ∃ (hp : ⊤ ≤ x ⁻¹ᵁ W) (c : Γ(X,W)), atPoint x W hp c = (v j / v i)^2 ∧ c ≠ 0 ∧
      Equation.Defines (atPoint x W hp) (v j / v i) (Polynomial.X^2 - Polynomial.C c) ∧
      Equation.Defines (atPoint x W hp) (v j / v i)⁻¹ (1 - Polynomial.C c * Polynomial.X^2) := by
  intro W
  let := (scalar (f ≫ₘ a) W).toAlgebra
  obtain ⟨ni,nj,aw,hf,hp,b,eb,ib,gb⟩ := lower_chart f g e hc x hx ex o row hU z hz al hr
  have : Algebra.FiniteType k Γ(X,W) := finite_chart (f ≫ₘ a) aw
  obtain ⟨R,cr,ar,y,sm,iy,gy⟩ := up U hU hf r i j al ni nj
  obtain ⟨s,c,ec,nc,k₁,k₂⟩ := scale.charts hu inj ni nj al.parity _
    (fixed_values ρ (x ≫ₘ f) fixed hf) b ib y iy gb gy
  refine ⟨aw,s,ni,nj,hp,c,?_,nc,?_,?_⟩ <;> rw [← eb]
  · exact ec
  · exact k₁
  · exact k₂

theorem quotient_smooth [IsIntegral X] {a : S ⟶ Spec (.of k)} (f : X ⟶ S)
    (g : X ⟶ projectiveSpace k t) (e : f ≫ₘ a = g ≫ₘ projectiveMap k t)
    (hc : IsClosedImmersion (pullback.lift f g e)) [LocallyOfFiniteType (f ≫ₘ a)]
    (x : Spec (.of L) ⟶ X) (hx : ∀ u, x u = genericPoint X)
    (ex : x ≫ₘ f ≫ₘ a = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (o : Fin (t+1) ≃ Pair w × Fin (n+1)) (row : Reads (nextRow v w ∘ o) (x ≫ₘ g))
    (fixed : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ x ≫ₘ f = x ≫ₘ f)
    (scale : Scaled ρ v u w) (hu : u ≠ 0) (inj : Function.Injective fun j : ℤ => u ^ j)
    (up : Upper k (x ≫ₘ f) v w) : Smooth (f ≫ₘ a) := by
  apply smooth_cover
  intro z
  obtain ⟨U,hU,hz,_⟩ := exists_isAffineOpen_mem_and_subset (show f z ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨r,i,j,al,hr⟩ := aligned_cover f g e hc x hx ex o row hU z hz
  obtain ⟨aw,sm,_⟩ := quotient_chart f g e hc x hx ex o row fixed scale hu inj up hU z hz al hr
  exact ⟨f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k (o.symm (r,i)),⟨hz,hr⟩,aw,sm⟩

#print axioms Reads.enters
#print axioms range_congr
#print axioms upper_chart
#print axioms quotient_chart
#print axioms quotient_smooth
end H4.LM.Corrected.Pencil.Diagonal
end
