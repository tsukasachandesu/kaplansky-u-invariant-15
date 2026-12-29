import H4BlowupSystem

/-!
# 例外因子の局所方程式で割って射影座標を作る
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup
namespace H4.LM.ProjectiveIdeal.Equations
open Segre ProjectiveBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X Y T S : Scheme.{0}} {I : X.IdealSheafData}
  {q : X ⟶ Spec (.of k)} (E : Equations q I)

private theorem divide {R L : Type} [CommRing R] (v : L → R) (u : R)
    (hu : u ∈ nonZeroDivisors R) (h : Ideal.span (Set.range v) = Ideal.span {u}) :
    ∃ w : L → R, (∀ l, v l = u * w l) ∧ Ideal.span (Set.range w) = ⊤ := by
  have hv (l : L) : u ∣ v l := Ideal.mem_span_singleton.mp
    (h ▸ (Ideal.subset_span (show v l ∈ Set.range v from ⟨l, rfl⟩)))
  choose w hw using hv
  refine ⟨w, hw, (Ideal.eq_top_iff_one _).mpr ?_⟩
  have hd (a : R) (ha : a ∈ Ideal.span (Set.range v)) :
      ∃ b ∈ Ideal.span (Set.range w), a = u * b := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact ⟨w l, Ideal.subset_span ⟨l,rfl⟩, hw l⟩
    | zero => exact ⟨0, Ideal.zero_mem _, (mul_zero _).symm⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a,ha,rfl⟩ := ha
      obtain ⟨b,hb,rfl⟩ := hb
      exact ⟨a+b, Ideal.add_mem _ ha hb, (mul_add _ _ _).symm⟩
    | smul r _ _ hb =>
      obtain ⟨b,hb,rfl⟩ := hb
      exact ⟨r*b, Ideal.mul_mem_left _ _ hb, mul_left_comm r u b⟩
  obtain ⟨b,hb,hbu⟩ := hd u (by rw [h]; exact Ideal.subset_span (Set.mem_singleton _))
  have he : b = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hu).1 _
    (by rw [mul_sub, mul_one, ← hbu, sub_self]))
  rwa [he] at hb

private theorem basic_unit (r : Γ(T, ⊤)) : IsUnit ((T.basicOpen r).ι.appTop r) := by
  have h := (T.toRingedSpace.isUnit_res_basicOpen r).map (T.basicOpen r).topIso.inv.hom
  rw [Scheme.Opens.ι_appTop]
  convert! h using 1
  change _ = (T.presheaf.map (homOfLE (T.basicOpen_le r)).op ≫ (T.basicOpen r).topIso.inv).hom r
  rw [Scheme.Opens.topIso, Functor.mapIso_inv, ← Functor.map_comp]
  rfl

/-- 一枚の標準開での射影座標と、中心の方程式との比例関係。 -/
structure Local (f : T ⟶ X) where
  i : Fin (E.m+1)
  l : Fin (E.n+1)
  a : T ⟶ Spec (.of (RingAt k i))
  b : T ⟶ Spec (.of (RingAt k l))
  ha : f ≫ E.j = a ≫ chart k i
  base_eq : b ≫ chart k l ≫ projectiveMap k E.n = f ≫ q
  rel : ∀ r, E.val a r = E.val a l * coord b r

theorem normalized [IsAffine T] (f : T ⟶ X)
    {i : Fin (E.m+1)} (a : T ⟶ Spec (.of (RingAt k i))) (ha : f ≫ E.j = a ≫ chart k i)
    (hI : IsLocallyGeneratedByNonZeroDivisor (I.comap f)) (u : Γ(T,⊤))
    (hu : globalIdeal (I.comap f) = Ideal.span {u}) (y : T) :
    ∃ U : T.Opens, y ∈ U ∧ Nonempty (E.Local (U.ι ≫ f)) := by
  obtain ⟨w, hw, htop⟩ := divide (E.val a) u (regular hI u hu) ((E.generate f a ha).symm.trans hu)
  have hy : y ∈ ⨆ r ∈ Set.range w, T.basicOpen r := by
    rw [iSup_basicOpen_of_span_eq_top _ _ htop]; trivial
  obtain ⟨r,hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  obtain ⟨⟨l,rfl⟩,hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hr
  let U := T.basicOpen (w l)
  let g := U.ι.appTop.hom
  have hl' : IsUnit (g (w l)) := basic_unit (w l)
  let v := hl'.unit
  let z (r) := (↑v⁻¹ : Γ(U,⊤)) * g (w r)
  have hz : z l = 1 := v.inv_mul
  refine ⟨U, hl, ⟨⟨i, l, U.ι ≫ a, make ((U.ι ≫ f) ≫ q) z hz,
    by simp only [Category.assoc, ha], make_base .., ?_⟩⟩⟩
  intro r
  rw [val_comp, val_comp, hw, hw, coord_make]
  change g (u * w r) = g (u * w l) * ((↑v⁻¹ : Γ(U,⊤)) * g (w r))
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (g (w l)), show g (w l) * (↑v⁻¹ : Γ(U,⊤)) = 1
    from v.mul_inv, one_mul]

theorem local_exists (f : Y ⟶ X) (hI : IsLocallyGeneratedByNonZeroDivisor (I.comap f)) (y : Y) :
    ∃ (S : Scheme.{0}) (g : S ⟶ Y), IsOpenImmersion g ∧ y ∈ Set.range g ∧
      Nonempty (E.Local (g ≫ f)) := by
  obtain ⟨U, t, hy, _, ht⟩ := hI y
  obtain ⟨i,z,hz⟩ := (chartOpenCover k E.m).exists_eq ((f ≫ E.j) y)
  have hy' : y ∈ U.1 ⊓ (f ≫ E.j) ⁻¹ᵁ (chart k i).opensRange := ⟨hy,z,hz⟩
  obtain ⟨V,hV,hyV,hVU⟩ := exists_isAffineOpen_mem_and_subset hy'
  have : IsAffine V.toScheme := hV
  let a := IsOpenImmersion.lift (chart k i) (V.ι ≫ f ≫ E.j)
    (by rintro _ ⟨x,rfl⟩; exact (hVU x.2).2)
  have ha : (V.ι ≫ f) ≫ E.j = a ≫ chart k i := by
    rw [Category.assoc, IsOpenImmersion.lift_fac]
  have h' : IsLocallyGeneratedByNonZeroDivisor (I.comap (V.ι ≫ f)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact hI.comap_of_isOpenImmersion _
  have e : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ U.1 := fun x _ => (hVU x.2).1
  have hs : globalIdeal (I.comap (V.ι ≫ f)) =
      Ideal.span {(V.ι.appLE U.1 ⊤ e).hom t} := by
    rw [Scheme.IdealSheafData.comap_comp, globalIdeal,
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ U _ e, ht,
      Ideal.map_span, Set.image_singleton]
  obtain ⟨W, hw, hc⟩ := E.normalized (V.ι ≫ f) a ha h' _ hs ⟨y,hyV⟩
  exact ⟨_, W.ι ≫ V.ι, inferInstance, ⟨⟨_,hw⟩,rfl⟩, by rwa [Category.assoc]⟩

#print axioms local_exists
end H4.LM.ProjectiveIdeal.Equations
end
