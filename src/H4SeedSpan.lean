import H4SeedFree
import H4Resolution

/-!
# 既存の列が張る部分束の像

階数 i の自明束から、i 本の列の線形結合を作る閉埋め込みを考える。
その像に属することと、剰余体での一次従属性を同定する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Matrix
namespace H4.Generic.Cycles.Diagonal
open H4.LM H4.Generic.Cycles.Frame
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {P X Y E B Z : Scheme.{0}} {p : P ⟶ Spec (.of K₀)}
  {s : Stage X P} {i : I} {D : Planes p}

theorem factor_residue (b : B ⟶ E) [IsClosedImmersion b] (a : Z ⟶ E) (z : Z) :
    a z ∈ Set.range b ↔
      ∃ k : Spec (Z.residueField z) ⟶ B, (k ≫ b) = (Z.fromSpecResidueField z ≫ a) := by
  constructor
  · rintro ⟨y,hy⟩
    let e := RingEquiv.ofBijective (b.residueFieldMap y).hom
      (residueBijectiveOfStalkSurjective b _ (b.stalkMap_surjective _))
    let v := CommRingCat.ofHom e.symm.toRingHom
    have hv : (b.residueFieldMap y ≫ v) = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun x => e.symm_apply_apply x)
    have h : (Spec.map v ≫ B.fromSpecResidueField y ≫ b) = E.fromSpecResidueField (b y) := by
      rw [← b.SpecMap_residueFieldMap_fromSpecResidueField,← Category.assoc,← Spec.map_comp,
        hv,Spec.map_id]
      exact Category.id_comp _
    rw [← a.SpecMap_residueFieldMap_fromSpecResidueField]
    refine ⟨Spec.map (a.residueFieldMap z) ≫ Spec.map (E.residueFieldCongr hy).hom ≫
      Spec.map v ≫ B.fromSpecResidueField y,?_⟩
    rw [Category.assoc,Category.assoc,Category.assoc,h,Scheme.residueFieldCongr_fromSpecResidueField]
  · rintro ⟨k,hk⟩
    let x := IsLocalRing.closedPoint (Z.residueField z)
    exact ⟨k x,by rw [← Scheme.Hom.comp_apply,hk,Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]⟩

theorem residue_app (z : Z) :
    (Z.fromSpecResidueField z).appTop =
      (Z.Γevaluation z ≫ (Scheme.ΓSpecIso (Z.residueField z)).inv) := by
  rw [Scheme.fromSpecResidueField,Scheme.Hom.comp_appTop,Scheme.fromSpecStalk_appTop]
  simp only [Scheme.Γevaluation,Scheme.evaluation,Category.assoc]
  simp [← Scheme.ΓSpecIso_inv_naturality]

def prior (i : I) (l : Fin i.val) : I := ⟨l.val,lt_trans l.isLt i.isLt⟩

def combination (s : Stage X P) (i : I) (f : Z ⟶ X)
    (c : Fin i.val → Γ(Z, ⊤)) : I → Γ(Z, ⊤) :=
  ∑ l, c l • (s.cols f).col (prior i l)

theorem combination_apply (f : Z ⟶ X) (c : Fin i.val → Γ(Z, ⊤)) (l : I) :
    combination s i f c l = ∑ k, c k * f.appTop (s.G l (prior i k)) := by
  rw [combination,Finset.sum_apply]; rfl

theorem combination_pull (f : Z ⟶ X) (c : Fin i.val → Γ(Z, ⊤)) (a : Y ⟶ Z) :
    combination s i (a ≫ f) (a.appTop.hom ∘ c) = a.appTop.hom ∘ combination s i f c := by
  funext l
  simp only [Function.comp_apply,combination_apply,map_sum,map_mul,Scheme.Hom.comp_appTop]
  rfl

theorem fresh_iff (s : Stage X P) (i : I) (f : Z ⟶ X) (w : I → Γ(Z, ⊤)) (z : Z) :
    ¬ Fresh (s.cols f) i w z ↔
      ∃ c, combination s i (Z.fromSpecResidueField z ≫ f) c =
        (Z.fromSpecResidueField z).appTop.hom ∘ w := by
  let e := (Z.Γevaluation z).hom
  let j := (Scheme.ΓSpecIso (Z.residueField z)).symm.commRingCatIsoToRingEquiv
  let v := (e.mapMatrix (s.cols f)).col
  have im : v '' before i = Set.range (v ∘ prior i) := by
    ext a
    constructor
    · rintro ⟨k,h,rfl⟩; exact ⟨⟨k.val,h⟩,rfl⟩
    · rintro ⟨k,rfl⟩; exact ⟨prior i k,k.isLt,rfl⟩
  have eq (c : Fin i.val → Z.residueField z) :
      (∑ k, c k • v (prior i k)) = e ∘ w ↔
      combination s i (Z.fromSpecResidueField z ≫ f) (j ∘ c) =
        (Z.fromSpecResidueField z).appTop.hom ∘ w := by
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro l
    rw [← j.injective.eq_iff]
    simp only [combination_apply,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,map_sum,map_mul,Scheme.Hom.comp_appTop,residue_app]
    rfl
  unfold Fresh
  rw [not_not]
  change e ∘ w ∈ Submodule.span (Z.residueField z) (v '' before i) ↔ _
  rw [im,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,h⟩; exact ⟨_,(eq c).mp h⟩
  · rintro ⟨c,h⟩
    refine ⟨j.symm ∘ c,(eq _).mpr ?_⟩
    rwa [← Function.comp_assoc,show j ∘ j.symm = id from funext j.apply_symm_apply,
      Function.id_comp]


/-- 既に選んだ列の線形結合の係数空間。 -/
abbrev Small (i : I) (X : Scheme.{0}) := 𝔸(Fin i.val; X)

structure VectorSpaceStep (D : Planes p) (s : Stage X P) (i : I) (q : E ⟶ X) where
  v : I → Γ(E, ⊤)
  mem : ∀ {Z : Scheme.{0}} (a : Z ⟶ E), i.val < 6 →
    D.contains ((a ≫ q) ≫ s.π) (a.appTop.hom ∘ v)
  vector : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (w : I → Γ(Z, ⊤)),
    (i.val < 6 → D.contains (f ≫ s.π) w) →
    ∃! a : Z ⟶ E, (a ≫ q) = f ∧ a.appTop.hom ∘ v = w
  b : Small i X ⟶ E
  [closed : IsClosedImmersion b]
  project : (b ≫ q) = (𝔸(Fin i.val; X) ↘ X)
  coeff : b.appTop.hom ∘ v =
    combination s i (𝔸(Fin i.val; X) ↘ X) (AffineSpace.coord X)

attribute [instance] VectorSpaceStep.closed
namespace VectorSpaceStep
variable {q : E ⟶ X} (r : VectorSpaceStep D s i q)

def complement : E.Opens :=
  ⟨(Set.range r.b)ᶜ,r.b.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem coeff_pull (k : Z ⟶ Small i X) :
    (k ≫ r.b).appTop.hom ∘ r.v = combination s i ((k ≫ r.b) ≫ q)
      (k.appTop.hom ∘ AffineSpace.coord X) := by
  rw [Category.assoc,r.project,combination_pull,← r.coeff,Scheme.Hom.comp_appTop]
  rfl

theorem factors (a : Z ⟶ E) :
    (∃ k : Z ⟶ Small i X, (k ≫ r.b) = a) ↔
      ∃ c, combination s i (a ≫ q) c = a.appTop.hom ∘ r.v := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,(r.coeff_pull k).symm⟩
  · rintro ⟨c,hc⟩
    let k := AffineSpace.homOfVector (a ≫ q) c
    have hq : ((k ≫ r.b) ≫ q) = (a ≫ q) := by
      rw [Category.assoc,r.project]; exact AffineSpace.homOfVector_over _ _
    have hv : k.appTop.hom ∘ AffineSpace.coord X = c :=
      funext fun j => AffineSpace.homOfVector_appTop_coord _ _ j
    refine ⟨k,(r.vector _ _ (r.mem a)).unique ⟨hq,?_⟩ ⟨rfl,rfl⟩⟩
    rw [r.coeff_pull,hq,hv,hc]

theorem locus (a : Z ⟶ E) (z : Z) :
    a z ∈ Set.range r.complement.ι ↔ Fresh (s.cols (a ≫ q)) i (a.appTop.hom ∘ r.v) z := by
  rw [Scheme.Opens.range_ι]
  change a z ∉ Set.range r.b ↔ _
  rw [← not_iff_not,not_not,factor_residue,r.factors,fresh_iff,
    Category.assoc,Scheme.Hom.comp_appTop]
  rfl

def selection : Selection D s i r.complement.ι where
  q := q
  v := r.v
  mem := r.mem
  vector := r.vector
  locus := r.locus

open Product Low H4.LM.Corrected

/-- 階数 i の係数空間からの射。後半の九段に用いる。 -/
def inclusion (s : Stage X P) (i : I) : Small i X ⟶ 𝔸(I; X) :=
  AffineSpace.homOfVector (𝔸(Fin i.val; X) ↘ X)
    (combination s i (𝔸(Fin i.val; X) ↘ X) (AffineSpace.coord X))

def free (D : Planes p) (s : Stage X P) (i : I) (hi : 6 ≤ i.val)
    [IsClosedImmersion (inclusion s i)] : VectorSpaceStep D s i (𝔸(I; X) ↘ X) where
  v := AffineSpace.coord X
  mem := fun _ e => (hi.not_gt e).elim
  vector := by
    intro Z f w _
    refine ⟨AffineSpace.homOfVector f w,⟨AffineSpace.homOfVector_over _ _,?_⟩,?_⟩
    · exact funext fun k => AffineSpace.homOfVector_appTop_coord f w k
    · rintro a ⟨ha,hw⟩
      refine AffineSpace.hom_ext (ha.trans (AffineSpace.homOfVector_over _ _).symm) ?_
      exact fun k => (congrFun hw k).trans (AffineSpace.homOfVector_appTop_coord f w k).symm
  b := inclusion s i
  project := AffineSpace.homOfVector_over _ _
  coeff := funext fun l => AffineSpace.homOfVector_appTop_coord _ _ l

theorem small_rank (i : I) (X : Scheme.{0}) : Rank (𝔸(Fin i.val; X) ↘ X) i.val := by
  simpa only [Fintype.card_fin] using free_rank (Fin i.val) X

theorem large_rank (i : I) (hi : 6 ≤ i.val) (X : Scheme.{0}) :
    Rank (𝔸(I; X) ↘ X) (i.val + codim i) := by
  rw [codim,if_neg hi.not_gt,Nat.add_sub_of_le i.isLt.le]
  simpa only [I,Fintype.card_fin] using free_rank I X

variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian E]
    [AlgebraicGeometry.IsNoetherian (Small i X)] [Flat q] [LocallyOfFinitePresentation q]
    {U Q : Op P} {ρ : CH P 0 →+ CH X 0}

/-- 係数空間の階数と開閉分解はここで計算する。 -/
theorem extend (a : Chain D U Q i.val s ρ)
    (x : X ⟶ Spec (.of K₀)) [LocallyOfFiniteType x] (he : Rank q (i.val + codim i))
    (back : CH E 0 →+ CH X 0) (zero : ∀ y, back (he.pull (prime 0 y)) = prime 0 y)
    (hc : ∀ n v, v ∈ degree P 0 n → action U Q i v ∈ degree P 0 (n + codim i))
    (top : letI := flat_free (Fin i.val) x
           ∀ z : P, closedPush r.b 0 ((small_rank i X).pull (ρ (prime 0 z))) =
             he.pull (ρ (action U Q i (prime 0 z)))) :
    ∃ ρ', Chain D U Q (i.val+1) r.selection.next ρ' := by
  have := flat_free (Fin i.val) x
  have cover (t : E) (ht : t ∉ Set.range r.complement.ι) : t ∈ Set.range r.b := by
    rw [Scheme.Opens.range_ι] at ht
    exact not_not.mp ht
  exact ⟨_,.step i a (bundleCut x he (small_rank i X) r.b r.complement.ι cover back zero hc top)
    r.selection⟩

end VectorSpaceStep
#print axioms VectorSpaceStep.extend
#print axioms VectorSpaceStep.selection

end H4.Generic.Cycles.Diagonal
end
