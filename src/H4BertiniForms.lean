import H4LogRegular

/-!
# 射影空間の同次数斉次式による開被覆とその比

局所閉埋め込みで引き戻す。分母の基本開の上では、分子の基本開が
ちょうど比が単元となる開集合である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace H4.Generic.Cycles
namespace H4.LM.Bertini.Forms
open LogModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {R σ : Type} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (A : ℕ → σ) [GradedRing A] {d : ℕ} {X : Scheme.{0}} (i : X ⟶ Proj A)

theorem refine_open [IsImmersion i] (U : X.Opens) (x : X) (hx : x ∈ U) :
    ∃ (d : ℕ) (_ : 0 < d) (f : A d), i x ∈ Proj.basicOpen A f.val ∧
      i ⁻¹ᵁ Proj.basicOpen A f.val ≤ U := by
  obtain ⟨V,hV,e⟩ := i.isEmbedding.toIsInducing.isOpen_iff.mp U.isOpen
  have h : i x ∈ (⟨V,hV⟩ : (Proj A).Opens) := (show x ∈ i ⁻¹' V by rwa [e])
  obtain ⟨_,⟨f,rfl⟩,hf,hle⟩ := Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen A) h
  rw [Proj.basicOpen_eq_iSup_proj] at hf hle
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hf
  have hm : GradedRing.proj A j f ∈ A j := (DirectSum.decompose A f j).2
  have pos : ∃ n > 0, ∃ g : A n, i x ∈ Proj.basicOpen A g.val := by
    by_contra! no
    apply (i x).not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le]
    intro n hn g hg
    exact not_not.mp (no n hn ⟨g,hg⟩)
  obtain ⟨n,hn,g,hg⟩ := pos
  refine ⟨j+n,by omega,⟨_,SetLike.mul_mem_graded hm g.property⟩,?_,?_⟩
  · rw [Proj.basicOpen_mul]; exact ⟨hj,hg⟩
  · intro z hz
    change z ∈ (U : Set X)
    rw [← e]
    exact (iSup_le_iff.mp hle j) (Proj.basicOpen_mono A _ _ (dvd_mul_right _ _) hz)

theorem cover [CompactSpace X] [IsImmersion i] (U : X → X.Opens) (hu : ∀ x, x ∈ U x) :
    ∃ (F : Finset X) (D : ℕ) (f : F → A D),
      (∀ t : F, i ⁻¹ᵁ Proj.basicOpen A (f t).val ≤ U t.val) ∧
      (∀ t : F, i t.val ∈ Proj.basicOpen A (f t).val) ∧
      ∀ x, ∃ t : F, i x ∈ Proj.basicOpen A (f t).val := by
  classical
  choose d hd f hf he using fun x => refine_open A i (U x) x (hu x)
  let V (x : X) := i ⁻¹ᵁ Proj.basicOpen A (f x).val
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hf x⟩)
  let D := ∏ x ∈ F, d x
  have hp : 0 < D := Finset.prod_pos (fun x _ => hd x)
  have dvd (t : F) : d t.val ∣ D := Finset.dvd_prod_of_mem d t.property
  choose n hn using dvd
  have hpos (t : F) : 0 < n t := Nat.pos_of_ne_zero fun h => by
    have e := hn t
    rw [h,mul_zero] at e
    exact hp.ne' e
  have mem (t : F) : (f t.val).val ^ n t ∈ A D := by
    rw [hn t,mul_comm]
    exact SetLike.pow_mem_graded (n t) (f t.val).property
  let g (t : F) : A D := ⟨_,mem t⟩
  have e (t : F) : Proj.basicOpen A (g t).val = Proj.basicOpen A (f t.val).val :=
    Proj.basicOpen_pow _ _ _ (hpos t)
  refine ⟨F,D,g,fun t => by rw [e]; exact he _,fun t => by rw [e]; exact hf _,fun x => ?_⟩
  obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  exact ⟨⟨z,hz⟩,by rw [e]; exact hx⟩

def ratio (a b : A d) : Γ(Proj A, Proj.basicOpen A b.val) :=
  ⟨fun y => HomogeneousLocalization.mk ⟨d, a, b, y.2⟩, fun y =>
    ⟨ProjectiveSpectrum.basicOpen A b.val,y.2,𝟙 _,⟨d,⟨a,b,_,fun _ => rfl⟩⟩⟩⟩

def value (a b : A d) (z : Proj A) (hz : z ∈ Proj.basicOpen A b.val) :=
  (Proj A).presheaf.germ _ z hz (ratio A a b)

open HomogeneousLocalization in
theorem value_unit (a b : A d) (z : Proj A) (hz : z ∈ Proj.basicOpen A b.val) :
    IsUnit (value A a b z hz) ↔ z ∈ Proj.basicOpen A a.val := by
  rw [← isUnit_map_iff (Proj.stalkIso' A z)]
  change IsUnit (Proj.stalkIso' A z ((ProjectiveSpectrum.Proj.structureSheaf A).presheaf.germ _ z hz (ratio A a b))) ↔ _
  rw [Proj.stalkIso'_germ]
  change IsUnit (HomogeneousLocalization.mk
    (⟨d,a,b,hz⟩ : NumDenSameDeg A z.asHomogeneousIdeal.toIdeal.primeCompl)) ↔ _
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val,val_mk,Localization.mk_eq_mk',
    IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

open HomogeneousLocalization in
theorem cocycle (a b c : A d) (z : Proj A)
    (hb : z ∈ Proj.basicOpen A b.val) (hc : z ∈ Proj.basicOpen A c.val) :
    value A a b z hb * value A b c z hc = value A a c z hc := by
  apply (Proj.stalkIso' A z).injective
  rw [map_mul]
  let M := z.asHomogeneousIdeal.toIdeal.primeCompl
  have eq (u v : A d) (h : z ∈ Proj.basicOpen A v.val) :
      Proj.stalkIso' A z (value A u v z h) =
        HomogeneousLocalization.mk (⟨d,u,v,h⟩ : NumDenSameDeg A M) :=
    Proj.stalkIso'_germ A _ z h (ratio A u v)
  rw [eq,eq,eq,ext_iff_val,val_mul,val_mk,val_mk,val_mk,Localization.mk_mul,
    Localization.mk_eq_mk_iff]
  apply Localization.r_iff_exists.mpr
  exact ⟨1,by simp; ring⟩

end H4.LM.Bertini.Forms
end
