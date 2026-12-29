import H4SeedGrQuot

/-! # 普遍商束への射影と完全性。任意の基底変換の上で局所分裂する。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Work.T05 H4.Generic.Cycles.Frame
namespace H4.Generic.IncidenceChart.Gr.Quot
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {Y Z : Scheme.{0}} {i j : J}

def localClass (x : Y ⟶ cover.X i) (a : V → Γ(Y, ⊤)) := pt x a ≫ inc i

theorem local_base (x : Y ⟶ cover.X i) (a : V → Γ(Y, ⊤)) :
    (localClass x a ≫ bundle) = (x ≫ cover.f i) := by
  rw [localClass,Category.assoc,← (locally i).w,← Category.assoc,pt_base]

theorem local_pre (v : Z ⟶ Y) (x : Y ⟶ cover.X i) (a : V → Γ(Y, ⊤)) :
    (v ≫ localClass x a) = localClass (v ≫ x) (v.appTop.hom ∘ a) := by
  rw [localClass,← Category.assoc,pre]; rfl

theorem compatible (x : Y ⟶ cover.X i) (y : Y ⟶ cover.X j)
    (e : (x ≫ cover.f i) = (y ≫ cover.f j)) (a : V → Γ(Y, ⊤)) :
    localClass x a = localClass y a := by
  let O := (cover.f i).opensRange ⊓ (cover.f j).opensRange
  let k : J := (perm i, (ι (perm i)) ⁻¹ᵁ O)
  have hk : (cover.f k).opensRange ≤ O := by
    change (((ι (perm i)) ⁻¹ᵁ O).ι ≫ ι (perm i)).opensRange ≤ O
    rw [Scheme.Hom.opensRange_comp,Scheme.Opens.opensRange_ι]
    exact (ι (perm i)).image_preimage_le _
  have hr : Set.range (x ≫ cover.f i) ⊆ Set.range (cover.f k) := by
    rintro _ ⟨z,rfl⟩
    have ho : (x ≫ cover.f i) z ∈ O :=
      ⟨⟨x z,rfl⟩,by rw [e]; exact ⟨y z,rfl⟩⟩
    exact ⟨⟨part i (x z),ho⟩,rfl⟩
  let u := IsOpenImmersion.lift (cover.f k) _ hr
  have hu : (u ≫ cover.f k) = (x ≫ cover.f i) := IsOpenImmersion.lift_fac ..
  have step {l : J} (v : k ⟶ l) (w : Y ⟶ cover.X l) (hw : (u ≫ cover.f k) = (w ≫ cover.f l)) :
      localClass u a = localClass w a := by
    have hw' : (u ≫ cover.trans v) = w := by
      apply (cancel_mono (cover.f l)).mp
      rw [Category.assoc,cover.trans_map,hw]
    have f : (trans v ≫ inc l) = inc k := colimit.w glue.functor v
    rw [localClass,← f,← Category.assoc,transition,hw']; rfl
  exact (step (homOfLE (show k ≤ i from hk.trans inf_le_left)) x hu).symm.trans
    (step (homOfLE (show k ≤ j from hk.trans inf_le_right)) y (hu.trans e))

def IsClass (g : Y ⟶ scheme) (a : V → Γ(Y, ⊤)) (f : Y ⟶ total) : Prop :=
  ∀ {T : Scheme.{0}} (v : T ⟶ Y) (k : J) (x : T ⟶ cover.X k),
    (v ≫ g) = (x ≫ cover.f k) → (v ≫ f) = localClass x (v.appTop.hom ∘ a)

theorem class_exists (g : Y ⟶ scheme) (a : V → Γ(Y, ⊤)) : ∃! f, IsClass g a f := by
  let c : Y.OpenCover.{0} := cover.pullback₁ g
  let x (i : c.I₀) : c.X i ⟶ cover.X i := pullback.snd g (cover.f i)
  have e (i : c.I₀) : (c.f i ≫ g) = (x i ≫ cover.f i) := pullback.condition
  let l (i : c.I₀) := localClass (x i) ((c.f i).appTop.hom ∘ a)
  have eq {i : c.I₀} {T : Scheme.{0}} (u : T ⟶ c.X i) (v : T ⟶ Y) (h : (u ≫ c.f i) = v)
      (j : J) (y : T ⟶ cover.X j) (hy : (v ≫ g) = (y ≫ cover.f j)) :
      (u ≫ l i) = localClass y (v.appTop.hom ∘ a) := by
    unfold l
    rw [local_pre,← h,Scheme.Hom.comp_appTop]
    apply compatible
    rw [Category.assoc,← e,← Category.assoc,h,hy]
  have same (i j : c.I₀) : (pullback.fst (c.f i) (c.f j) ≫ l i) = (pullback.snd _ _ ≫ l j) := by
    let w := pullback.snd (c.f i) (c.f j)
    exact (eq (i:=i) (pullback.fst _ _) (w ≫ c.f j) pullback.condition j (w ≫ x j)
      (by rw [Category.assoc,Category.assoc,e])).trans
        (eq (i:=j) w _ rfl j (w ≫ x j) (by rw [Category.assoc,Category.assoc,e])).symm
  let f := c.glueMorphisms l same
  have fac (i : c.I₀) : (c.f i ≫ f) = l i := Scheme.Cover.ι_glueMorphisms c _ _ i
  refine ⟨f,?_,?_⟩
  · intro T v j y hy
    let u := pullback.lift v y hy
    have hu : (u ≫ c.f j) = v := pullback.lift_fst ..
    exact (show (v ≫ f) = (u ≫ l j) by rw [← fac,← Category.assoc,hu]).trans
      (eq (i:=j) u v hu j y hy)
  · intro b hb
    apply c.hom_ext
    intro j
    rw [fac]; exact hb _ j _ (e j)

def projQ (g : Y ⟶ scheme) (a : V → Γ(Y, ⊤)) := (class_exists g a).choose

theorem projQ_pre (g : Y ⟶ scheme) (a : V → Γ(Y, ⊤)) (v : Z ⟶ Y) :
    (v ≫ projQ g a) = projQ (v ≫ g) (v.appTop.hom ∘ a) := by
  apply (class_exists _ _).choose_spec.2
  intro T w k x e
  rw [← Category.assoc] at e ⊢
  have h := (class_exists g a).choose_spec.1 (w ≫ v) k x e
  rw [Scheme.Hom.comp_appTop] at h
  exact h

theorem projQ_local (x : Y ⟶ cover.X i) (a : V → Γ(Y, ⊤)) :
    projQ (x ≫ cover.f i) a = localClass x a := by
  have h := (class_exists _ a).choose_spec.1 (𝟙 Y) i x (Category.id_comp _)
  rw [Category.id_comp,Scheme.Hom.id_appTop] at h
  exact h

theorem projQ_base (g : Y ⟶ scheme) (a : V → Γ(Y, ⊤)) :
    (projQ g a ≫ bundle) = g := by
  apply (cover.pullback₁ g).hom_ext
  intro k
  have e : (pullback.fst g (cover.f k) ≫ g) = (pullback.snd _ _ ≫ cover.f k) := pullback.condition
  change (pullback.fst g (cover.f k) ≫ _) = (pullback.fst g (cover.f k) ≫ g)
  rw [← Category.assoc,projQ_pre,e,projQ_local,local_base]

theorem locally_onto (f : Y ⟶ total) (x : Y ⟶ cover.X i)
    (e : (f ≫ bundle) = (x ≫ cover.f i)) : ∃ a, projQ (x ≫ cover.f i) a = f := by
  let u := (locally i).lift x f e.symm
  obtain ⟨a,ha⟩ := covers u
  have he : (u ≫ p i) = x := (locally i).lift_fst ..
  rw [he] at ha
  refine ⟨a,?_⟩
  rw [projQ_local,localClass,ha]
  exact (locally i).lift_snd ..


theorem exact_iff (g : Y ⟶ scheme) (a b : V → Γ(Y, ⊤)) :
    projQ g a = projQ g b ↔ Contains g (a-b) := by
  constructor
  · intro eq T v e x hv
    let A : chart.Opens := ⊤
    have hr : Set.range x ⊆ Set.range A.ι := by rw [Scheme.Opens.range_ι]; exact Set.subset_univ _
    let k : J := (e,A)
    let y : T ⟶ cover.X k := IsOpenImmersion.lift A.ι x hr
    have hy : (y ≫ part k) = x := IsOpenImmersion.lift_fac ..
    have h : (v ≫ g) = (y ≫ cover.f k) := by
      change _ = (y ≫ part k ≫ ι e)
      rw [← Category.assoc,hy,hv]
    have e' := congrArg (fun w => v ≫ w) eq
    rw [projQ_pre,projQ_pre,h,projQ_local,projQ_local] at e'
    have same : pt y (v.appTop.hom ∘ a) = pt y (v.appTop.hom ∘ b) :=
      (locally k).hom_ext (by rw [pt_base,pt_base]) e'
    obtain ⟨u,hu⟩ := (kernel ..).mp same (𝟙 _) e x (by
      change (𝟙 T ≫ y ≫ part k ≫ ι e) = _
      rw [Category.id_comp,← Category.assoc,hy])
    rw [Scheme.Hom.id_appTop] at hu
    refine ⟨u,?_⟩
    rw [← hu]
    funext l
    exact map_sub v.appTop.hom _ _
  · intro h
    apply (cover.pullback₁ g).hom_ext
    intro k
    let v := pullback.fst g (cover.f k)
    let x := pullback.snd g (cover.f k)
    have e : (v ≫ g) = (x ≫ cover.f k) := pullback.condition
    change (v ≫ _) = (v ≫ _)
    rw [projQ_pre,projQ_pre,e,projQ_local,projQ_local,localClass,localClass]
    apply congrArg (fun z => z ≫ inc k)
    apply (kernel ..).mpr
    intro T w d t ht
    obtain ⟨u,hu⟩ := h (w ≫ v) d t (by rw [Category.assoc,e];exact ht)
    refine ⟨u,?_⟩
    rw [← hu,Scheme.Hom.comp_appTop]
    funext l
    exact congrArg w.appTop.hom (map_sub v.appTop.hom (a l) (b l)).symm

theorem rank : Rank bundle 9 := by
  intro k _ f
  obtain ⟨i,y,hy⟩ := cover.exists_eq (f (genericPoint (Spec (.of k))))
  have hr : Set.range f ⊆ Set.range (cover.f i) := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (genericPoint (Spec (.of k)))]
    exact ⟨y,hy⟩
  let u := IsOpenImmersion.lift (cover.f i) f hr
  have h := ((AffineSpace.isPullback_map (n:=W) u).paste_horiz (locally i).flip).flip
  rw [show (u ≫ cover.f i) = f from IsOpenImmersion.lift_fac ..] at h
  exact ⟨h.isoPullback.symm ≪≫ AffineSpace.SpecIso W (.of k)⟩

#print axioms exact_iff
#print axioms rank
#print axioms locally_onto
end H4.Generic.IncidenceChart.Gr.Quot
end
