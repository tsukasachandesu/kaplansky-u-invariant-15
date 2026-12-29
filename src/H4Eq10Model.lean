import H4Eq10Fraction
import H4Eq10Rows
import H4Eq10Auxiliary

/-! # 標準の体値点の射影像と全茎での二次関係 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.LM H4.Generic.Cycles H4.Generic.Cycles.Product H4.Stacks433.Homogeneous
open Kap15 Kap15.Hilbert H4.LM.Corrected.Pencil.ImageChart H4.LM.Segre
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]
variable {n : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

theorem read_chart (b : Spec (.of E) ⟶ projectiveSpace k n)
    {i : Fin (n+1)} (h : ⊤ ≤ b ⁻¹ᵁ window k i) (v : Fin (n+1) → E)
    (ev : ∀ l, atPoint b _ h (ratio k i l) = v l) :
    Same (std b) (constant (𝟙 _) v) := by
  have inc : Set.range b ⊆ Set.range (chart k i) := by
    rw [window,Scheme.Hom.image_top_eq_opensRange] at h
    rintro _ ⟨t,rfl⟩
    exact h (show t ∈ (⊤ : (Spec (.of E)).Opens) from trivial)
  obtain ⟨f,hf⟩ : ∃ f, f ≫ₘ chart k i = b := ⟨_,IsOpenImmersion.lift_fac _ _ inc⟩
  subst b
  have e : Homogeneous.row (Segre.coord f) = constant (𝟙 _) v := by
    funext l t
    have et : (Scheme.ΓSpecIso (.of E)).hom.hom (Segre.coord f l) = v l :=
      (congrArg (Scheme.ΓSpecIso (.of E)).hom.hom (ratio_read f h l)).symm.trans (ev l)
    simp only [Homogeneous.row,constant,κ,Scheme.Hom.id_appTop,Category.comp_id,RingHom.comp_apply,← et]
    exact congrArg ((Spec (.of E)).presheaf.germ ⊤ t trivial).hom
      (CommRingCat.inv_hom_apply _ _).symm
  rw [← e]
  exact chart_row f

theorem image_quad [Algebra k E] {b : Spec (.of E) ⟶ projectiveSpace k n}
    [Flat b.toImage] [IsPreimmersion b.toImage] (s : Fin (n+1) → k) (v : Fin (n+1) → E)
    (hb : b ≫ₘ projectiveMap k n = Spec.map (CommRingCat.ofHom (algebraMap k E)))
    (hv : Same (std b) (constant (𝟙 _) v))
    (hq : ∑ i, algebraMap k E (s i) * v i ^ 2 = 0) :
    On (b.imageι ≫ₘ projectiveMap k n) s (std b.imageι) := by
  have := Work.T03.image_integral b
  apply on_generic
  let t := genericPoint (Spec (.of E))
  suffices step : ∀ x : b.image, b.toImage t = x →
      ∑ i, κ (b.imageι ≫ₘ projectiveMap k n) x (s i) * std b.imageι i x ^ 2 = 0 from
    step _ (generic_image b.toImage)
  rintro _ rfl
  apply ((ConcreteCategory.isIso_iff_bijective _).mp (stalkIso b.toImage t)).injective
  have e (l : Fin (n+1)) : (b.toImage.stalkMap t).hom (std b.imageι l (b.toImage t)) =
      std b l t := by
    change Homogeneous.read b.toImage (std b.imageι) l t = _
    rw [std_read,Scheme.Hom.toImage_imageι]
  obtain ⟨u,hu⟩ := hv t
  have eq : b.toImage ≫ₘ b.imageι ≫ₘ projectiveMap k n =
      𝟙 _ ≫ₘ Spec.map (CommRingCat.ofHom (algebraMap k E)) := by
    rw [← Category.assoc,Scheme.Hom.toImage_imageι,hb,Category.id_comp]
  change (b.toImage.stalkMap t).hom _ = (b.toImage.stalkMap t).hom 0
  simp only [map_zero,map_sum,map_mul,map_pow,e,κ_read,eq,κ_spec,hu,constant]
  have w := congrArg (fun c => u.val ^ 2 * κ (𝟙 _) t c) hq
  simp only [map_zero,mul_zero,map_sum,Finset.mul_sum,map_mul,map_pow] at w
  exact Eq.trans (Finset.sum_congr rfl fun i _ => by ring) w

theorem model_point (s : Fin 16 → k)
    [Fact (∀ t : ChartFrac k 13, t^2 ≠ radicand s + 0*t)] (hs : ∀ i, s i ≠ 0) :
    ∃ b : Spec (.of (Chart s)) ⟶ projectiveSpace k 15,
      Flat b.toImage ∧ IsPreimmersion b.toImage ∧
      b ≫ₘ projectiveMap k 15 = Spec.map (CommRingCat.ofHom (algebraMap k (Chart s))) ∧
      Same (std b) (constant (𝟙 _) (standard s)) ∧
      On (b.imageι ≫ₘ projectiveMap k 15) s (std b.imageι) := by
  obtain ⟨b,hb,h,ev⟩ := row_point (Spec.map (CommRingCat.ofHom (algebraMap k (Chart s))))
    (standard s) (standard_last s)
  obtain ⟨h1,h2⟩ := row_fraction b hb h (standard s) (standard_last s) ev (H4Coordinates.fraction s)
  have hv := read_chart b h (standard s) ev
  exact ⟨b,h1,h2,hb,hv,image_quad s _ hb hv (standard_quad hs)⟩

#print axioms model_point
end H4.Stacks433.Eq10
end
