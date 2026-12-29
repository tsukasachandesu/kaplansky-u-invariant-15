import H4SeedGrProperties

/-! # Gr(6,15) 上で一列を選ぶ階数 6 の普遍部分束 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
namespace H4.Work.T05.Taut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

abbrev J := cover.I₀
abbrev localSpace (i : J) := 𝔸(U; cover.X i)
abbrev p (i : J) : localSpace i ⟶ cover.X i := 𝔸(U; cover.X i) ↘ cover.X i

variable {Y Z : Scheme.{0}} {i j : J}

def basis (i : J) (x : Y ⟶ cover.X i) := frame (perm i) (x ≫ part i)
def column (i : J) (f : Y ⟶ localSpace i) :=
  basis i (f ≫ p i) *ᵥ (f.appTop.hom ∘ AffineSpace.coord (cover.X i))

theorem col_comp (i : J) (f : Y ⟶ localSpace i) (a : Z ⟶ Y) :
    column i (a ≫ f) = a.appTop.hom ∘ column i f := by
  unfold column basis
  rw [Category.assoc,Category.assoc,frame_comp _ a,Scheme.Hom.comp_appTop]
  exact funext fun t => (RingHom.map_mulVec _ _ _ t).symm

theorem col_ext (i : J) {f g : Y ⟶ localSpace i}
    (e : (f ≫ p i) = (g ≫ p i)) (h : column i f = column i g) : f = g := by
  unfold column at h
  rw [e] at h
  refine AffineSpace.hom_ext e fun k => ?_
  have eq (u : U → Γ(Y, ⊤)) :
      (basis i (g ≫ p i) *ᵥ u) (perm i (.inl k)) = u k := by
    change (rows (perm i) (basis i (g ≫ p i)) *ᵥ u) k = _
    rw [basis,rows_self,one_mulVec]
  have a := congrFun h (perm i (.inl k))
  rw [eq,eq] at a
  exact a

theorem col_lift (i : J) (x : Y ⟶ cover.X i) (u : U → Γ(Y, ⊤)) :
    ∃ f : Y ⟶ localSpace i, (f ≫ p i) = x ∧ column i f = basis i x *ᵥ u := by
  let f := AffineSpace.homOfVector x u
  have h : (f ≫ p i) = x := AffineSpace.homOfVector_over _ _
  have a : f.appTop.hom ∘ AffineSpace.coord (cover.X i) = u :=
    funext fun k => AffineSpace.homOfVector_appTop_coord _ _ k
  exact ⟨f,h,by rw [column,h,a]⟩

theorem transfer (x : Y ⟶ cover.X i) (y : Y ⟶ cover.X j)
    (e : (x ≫ cover.f i) = (y ≫ cover.f j)) (u : U → Γ(Y, ⊤)) :
    ∃ v, basis i x *ᵥ u = basis j y *ᵥ v := by
  have h : ((x ≫ part i) ≫ ι (perm i)) = ((y ≫ part j) ≫ ι (perm j)) := by
    rw [Category.assoc,Category.assoc]; exact e
  obtain ⟨r,_,hr⟩ := (same_of_eq h).symm
  exact ⟨r *ᵥ u,by rw [basis,basis,hr,Matrix.mulVec_mulVec]⟩

variable (v : i ⟶ j)

theorem change_ex : ∃ f : localSpace i ⟶ localSpace j,
    (f ≫ p j) = (p i ≫ cover.trans v) ∧ column j f = column i (𝟙 _) := by
  obtain ⟨u,hu⟩ := transfer (p i) (p i ≫ cover.trans v)
    (by rw [Category.assoc,cover.trans_map]) (AffineSpace.coord (cover.X i))
  obtain ⟨f,hf,hc⟩ := col_lift j (p i ≫ cover.trans v) u
  refine ⟨f,hf,?_⟩
  rw [hc,← hu,column,Category.id_comp,Scheme.Hom.id_appTop]; rfl

def transition := (change_ex v).choose
theorem trans_p : (transition v ≫ p j) = (p i ≫ cover.trans v) := (change_ex v).choose_spec.1
theorem trans_col (f : Y ⟶ localSpace i) :
    column j (f ≫ transition v) = column i f := by
  rw [col_comp,(show column j (transition v) = column i (𝟙 _) from (change_ex v).choose_spec.2),
    ← col_comp,Category.comp_id]

private theorem lift (s : PullbackCone (p j) (cover.trans v)) :
    ∃! f : s.pt ⟶ localSpace i, (f ≫ transition v) = s.fst ∧ (f ≫ p i) = s.snd := by
  obtain ⟨u,hu⟩ := transfer (s.fst ≫ p j) s.snd
    (by rw [s.condition,Category.assoc,cover.trans_map])
    (s.fst.appTop.hom ∘ AffineSpace.coord (cover.X j))
  obtain ⟨f,hf,hc⟩ := col_lift i s.snd u
  have ht : column i f = column j s.fst := hc.trans hu.symm
  refine ⟨f,⟨col_ext j ?_ ?_,hf⟩,?_⟩
  · rw [Category.assoc,trans_p,← Category.assoc,hf,s.condition]
  · rw [trans_col,ht]
  · rintro g ⟨hg,he⟩
    exact col_ext _ (he.trans hf.symm) (by rw [ht,← hg,trans_col])

theorem square : IsPullback (transition v) (p i) (p j) (cover.trans v) := by
  refine ⟨⟨trans_p v⟩,⟨PullbackCone.IsLimit.mk _ (fun s => (lift v s).choose)
    (fun s => (lift v s).choose_spec.1.1) (fun s => (lift v s).choose_spec.1.2) ?_⟩⟩
  exact fun s m h₁ h₂ => (lift v s).choose_spec.2 m ⟨h₁,h₂⟩

def diagram : J ⥤ Scheme.{0} where
  obj := localSpace
  map f := transition f
  map_id i := by
    apply col_ext i
    · rw [trans_p,cover.trans_id,Category.comp_id,Category.id_comp]
    · exact (change_ex (𝟙 i)).choose_spec.2
  map_comp {i j k} f g := by
    apply col_ext k
    · rw [trans_p,cover.trans_comp,Category.assoc,trans_p,
        ← Category.assoc (transition f),trans_p,Category.assoc]
    · rw [trans_col]
      exact (change_ex (f ≫ g)).choose_spec.2.trans (change_ex f).choose_spec.2.symm

def glue : Scheme.Cover.RelativeGluingData cover where
  functor := diagram
  natTrans := { app := p, naturality := fun _ _ v => trans_p v }
  equifibered := fun _ _ v => square v

abbrev total := glue.glued
abbrev bundle : total ⟶ scheme := glue.toBase
abbrev inc (i : J) : localSpace i ⟶ total := colimit.ι glue.functor i

theorem locally (i : J) : IsPullback (p i) (inc i) (cover.f i) bundle :=
  glue.isPullback_natTrans_ι_toBase i

#print axioms locally
end H4.Work.T05.Taut
end
