import H4Work05SpanBundle
import H4Work05SpanStep

/-! # 普遍部分束の試験スキーム上での表現性と一列の追加 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr H4.Generic.Cycles.Frame
namespace H4.Work.T05.Taut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

theorem rank : Rank bundle 6 := by
  intro k _ f
  obtain ⟨i,y,hy⟩ := cover.exists_eq (f (genericPoint (Spec (.of k))))
  have hr : Set.range f ⊆ Set.range (cover.f i) := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (genericPoint (Spec (.of k)))]
    exact ⟨y,hy⟩
  let u := IsOpenImmersion.lift (cover.f i) f hr
  have h := ((AffineSpace.isPullback_map (n:=U) u).paste_horiz (locally i).flip).flip
  rw [show (u ≫ cover.f i) = f from IsOpenImmersion.lift_fac ..] at h
  let r := MvPolynomial.renameEquiv k (Fintype.equivFinOfCardEq (show Fintype.card U = 6 by simp [U]))
  exact ⟨h.isoPullback.symm ≪≫ AffineSpace.SpecIso U (.of k) ≪≫
    (Scheme.Spec.mapIso r.toRingEquiv.toCommRingCatIso.op).symm⟩

private theorem chart_property (P : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtTarget P] (h : ∀ i, P (p i)) : P bundle := by
  apply IsZariskiLocalAtTarget.of_openCover cover
  intro i
  change P (pullback.snd bundle (cover.f i))
  have b := (locally i).flip
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=P) b.isoPullback.hom,
    b.isoPullback_hom_snd]
  exact h i

instance fp : LocallyOfFinitePresentation bundle :=
  chart_property _ fun _ => inferInstanceAs (LocallyOfFinitePresentation (𝔸(U; _) ↘ _))

instance affine : IsAffineHom bundle :=
  chart_property _ fun _ => inferInstanceAs (IsAffineHom (𝔸(U; _) ↘ _))

instance flat : Flat bundle := by
  apply chart_property
  intro i
  apply MorphismProperty.of_isPullback (P:=@Flat)
    (AffineSpace.isPullback_map (n:=U) (cover.X i).toSpecΓ)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=@Flat)
    (AffineSpace.SpecIso U Γ(cover.X i, ⊤)).inv,AffineSpace.SpecIso_inv_over]
  exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)


variable {Y Z : Scheme.{0}}

def ambient (i : J) : localSpace i ⟶ 𝔸(V; base) :=
  AffineSpace.homOfVector (p i ≫ cover.f i ≫ structureMap) (column i (𝟙 _))

theorem ambient_coord (i : J) (k : V) :
    (ambient i).appTop.hom (AffineSpace.coord base k) = column i (𝟙 _) k :=
  AffineSpace.homOfVector_appTop_coord _ _ _

def forget : total ⟶ 𝔸(V; base) :=
  colimit.desc glue.functor {
    pt := 𝔸(V; base)
    ι := {
      app := ambient
      naturality := by
        intro i j v
        change (transition v ≫ ambient j) = (ambient i ≫ 𝟙 _)
        rw [Category.comp_id]
        apply AffineSpace.hom_ext
        · apply H4.LM.Segre.read_mono; exact Subsingleton.elim _ _
        · intro k
          rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
          have ht : column j (transition v) = column i (𝟙 _) := (change_ex v).choose_spec.2
          have eq := col_comp j (𝟙 _) (transition v)
          rw [Category.comp_id,ht] at eq
          exact (congrArg (transition v).appTop.hom (ambient_coord j k)).trans
            ((congrFun eq.symm k).trans (ambient_coord i k).symm) } }

def value : V → Γ(total, ⊤) := forget.appTop.hom ∘ AffineSpace.coord base
def read (a : Y ⟶ total) : V → Γ(Y, ⊤) := a.appTop.hom ∘ value

theorem read_comp (a : Y ⟶ total) (w : Z ⟶ Y) :
    read (w ≫ a) = w.appTop.hom ∘ read a := by
  rw [read,Scheme.Hom.comp_appTop]; rfl

theorem read_inc (i : J) (f : Y ⟶ localSpace i) : read (f ≫ inc i) = column i f := by
  have fac : (inc i ≫ forget) = ambient i := colimit.ι_desc _ _
  have t : read (inc i) = column i (𝟙 _) := by
    funext k
    have hh := ambient_coord i k
    rw [← fac,Scheme.Hom.comp_appTop] at hh
    exact hh
  rw [read_comp,t,← col_comp,Category.comp_id]

theorem mem (a : Y ⟶ total) : Contains (a ≫ bundle) (read a) := by
  intro T w e x h
  let i : J := (e,⊤)
  let A : chart.Opens := ⊤
  have hr : Set.range x ⊆ Set.range A.ι := by rw [Scheme.Opens.range_ι]; exact Set.subset_univ _
  let u : T ⟶ cover.X i := IsOpenImmersion.lift A.ι x hr
  have hu : (u ≫ part i) = x := IsOpenImmersion.lift_fac A.ι x hr
  have eq : (u ≫ cover.f i) = ((w ≫ a) ≫ bundle) := by
    change (u ≫ part i ≫ ι e) = _
    rw [← Category.assoc,hu,Category.assoc,h]
  let f := (locally i).lift u (w ≫ a) eq
  have hf : (f ≫ p i) = u := (locally i).lift_fst ..
  have hi : (f ≫ inc i) = (w ≫ a) := (locally i).lift_snd ..
  rw [← read_comp,← hi,read_inc,column,basis,hf,hu]
  exact ⟨_,rfl⟩

theorem arrow_ext {a b : Y ⟶ total} (h : (a ≫ bundle) = (b ≫ bundle))
    (hv : read a = read b) : a = b := by
  let c : Y.OpenCover.{0} := cover.pullback₁ (a ≫ bundle)
  apply Scheme.Cover.hom_ext c
  intro i
  let v := pullback.snd (a ≫ bundle) (cover.f i)
  have ha : (v ≫ cover.f i) = ((c.f i ≫ a) ≫ bundle) := by rw [Category.assoc]; exact pullback.condition.symm
  have hb : (v ≫ cover.f i) = ((c.f i ≫ b) ≫ bundle) := by
    rw [Category.assoc,← h,← Category.assoc]; exact ha
  let f := (locally i).lift v (c.f i ≫ a) ha
  let g := (locally i).lift v (c.f i ≫ b) hb
  have fa : (f ≫ inc i) = (c.f i ≫ a) := (locally i).lift_snd ..
  have gb : (g ≫ inc i) = (c.f i ≫ b) := (locally i).lift_snd ..
  have e : (f ≫ p i) = (g ≫ p i) :=
    ((locally i).lift_fst _ _ ha).trans ((locally i).lift_fst _ _ hb).symm
  have eq : f = g := col_ext i e (by
    rw [← read_inc,← read_inc,fa,gb,read_comp,read_comp,hv])
  rw [← fa,← gb,eq]

theorem represents (g : Y ⟶ scheme) (a : V → Γ(Y, ⊤)) (h : Contains g a) :
    ∃! f : Y ⟶ total, (f ≫ bundle) = g ∧ read f = a := by
  let c : Y.OpenCover.{0} := cover.pullback₁ g
  have ex (i : c.I₀) : ∃ f : c.X i ⟶ total,
      (f ≫ bundle) = (c.f i ≫ g) ∧ read f = (c.f i).appTop.hom ∘ a := by
    let x := pullback.snd g (cover.f i)
    have he : (c.f i ≫ g) = (x ≫ cover.f i) := pullback.condition
    obtain ⟨u,hu⟩ := h (c.f i) (perm i) (x ≫ part i) (by rw [Category.assoc]; exact he)
    obtain ⟨f,hf,hc⟩ := col_lift i x u
    refine ⟨f ≫ inc i,?_,?_⟩
    · rw [Category.assoc,← (locally i).w,← Category.assoc,hf,he]
    · rw [read_inc,hc]; exact hu.symm
  choose l hl vl using ex
  have same (i j : c.I₀) : (pullback.fst (c.f i) (c.f j) ≫ l i) = (pullback.snd _ _ ≫ l j) := by
    apply arrow_ext
    · rw [Category.assoc,Category.assoc,hl,hl,← Category.assoc,pullback.condition,Category.assoc]
    · rw [read_comp,read_comp,vl,vl]
      have hh := congrArg Scheme.Hom.appTop (pullback.condition (f:=c.f i) (g:=c.f j))
      rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at hh
      exact congrArg (fun u => CommRingCat.Hom.hom u ∘ a) hh
  let f := c.glueMorphisms l same
  have hf (i : c.I₀) : (c.f i ≫ f) = l i := Scheme.Cover.ι_glueMorphisms c _ _ i
  have he : (f ≫ bundle) = g :=
    Scheme.Cover.hom_ext c _ _ fun i => by rw [← Category.assoc,hf,hl]
  have ha : read f = a := by
    funext k
    apply Scheme.OpenCover.ext_elem _ _ c
    intro i
    exact congrFun (show (c.f i).appTop.hom ∘ read f = (c.f i).appTop.hom ∘ a by
      rw [← read_comp,hf,vl]) k
  exact ⟨f,⟨he,ha⟩,fun b hb => arrow_ext (hb.1.trans he.symm) (hb.2.trans ha.symm)⟩

#print axioms represents
#print axioms rank
#print axioms flat
end H4.Work.T05.Taut
end
