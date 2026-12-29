import H4SeedGrIsotropic

/-!
# K₀ 上の OGr(6,⟨a₁,…,a₁₅⟩) の模型

120 個のパラメータに対角行列を代入して得られるファイバーが
任意の試験スキーム上で全等方平面を分類することを示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Kap15
namespace H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles.Diagonal H4.LM.Segre
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

abbrev initial := Spec (.of K₀)
def diagonalMap : initial ⟶ Spec (.of Symmetric.Base) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap ℚ K₀)
    (fun j : Symmetric.Entries => diagonal coeff₀ j.val.1 j.val.2)))

abbrev ground := pullback diagonalMap π
abbrev groundMap : ground ⟶ initial := pullback.fst _ _
abbrev groundPlane : ground ⟶ scheme := pullback.snd _ _ ≫ atlas.bundle

variable {Y Z : Scheme.{0}}
def form (x : Y ⟶ initial) := diagonal (H4.LM.Segre.read x ∘ coeff₀)

theorem form_comp (v : Z ⟶ Y) (x : Y ⟶ initial) :
    form (v ≫ x) = (form x).map v.appTop.hom := by
  ext i j
  by_cases eq : i = j
  · subst j
    rw [form,form,Matrix.map_apply,diagonal_apply_eq,diagonal_apply_eq]
    exact H4.LM.Segre.read_comp v x _
  · simp [form,eq]

private theorem matrix_eq (x : Y ⟶ initial) (i : cover.I₀) (z : Y ⟶ Space (cover.X i)) :
    (z ≫ atlas.chart i ≫ π) = (x ≫ diagonalMap) ↔ (atlas.plane i).form z = form x := by
  have l (j : Symmetric.Entries) :
      H4.LM.Segre.read (z ≫ atlas.chart i ≫ π) (MvPolynomial.X j) =
        (atlas.plane i).form z j.val.1 j.val.2 := by
    rw [π,atlas.parameters_chart,read_comp,Atlas.local_entry]; rfl
  have r (j : Symmetric.Entries) :
      H4.LM.Segre.read (x ≫ diagonalMap) (MvPolynomial.X j) = form x j.val.1 j.val.2 := by
    rw [diagonalMap,read_spec,MvPolynomial.eval₂Hom_X']
    by_cases h : j.val.1 = j.val.2 <;> simp [form,h]
  constructor
  · intro e
    have w (a b : V) (h : a ≤ b) : (atlas.plane i).form z a b = form x a b := by
      let j : Symmetric.Entries := ⟨(a,b),h⟩
      exact (l j).symm.trans (by rw [e]; exact r j)
    ext a b
    rcases le_total a b with ab|ba
    · exact w _ _ ab
    · rw [((atlas.plane i).fits z).1.apply b a,w _ _ ba]
      exact congrArg (fun M : Matrix V V Γ(Y, ⊤) => M a b) (diagonal_transpose _)
  · intro e
    apply read_mono
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun j => ?_
    rw [l,r,e]

private theorem chart_lift (x : Y ⟶ initial) (i : cover.I₀) (v : Y ⟶ cover.X i)
    (l : Y ⟶ atlas.total) (h : (l ≫ atlas.bundle) = (v ≫ cover.f i))
    (e : (l ≫ π) = (x ≫ diagonalMap)) :
    ∃ z : Y ⟶ Space (cover.X i), (z ≫ proj _) = v ∧
      (atlas.plane i).form z = form x ∧ (z ≫ atlas.chart i) = l := by
  have b := atlas.locally i
  refine ⟨b.lift v l h.symm,b.lift_fst ..,(matrix_eq x i _).mp ?_,b.lift_snd ..⟩
  rw [← Category.assoc,b.lift_snd,e]

private theorem unique_over (x : Y ⟶ initial) (g : Y ⟶ scheme) (l m : Y ⟶ atlas.total)
    (hl : (l ≫ atlas.bundle) = g) (hm : (m ≫ atlas.bundle) = g)
    (pl : (l ≫ π) = (x ≫ diagonalMap)) (pm : (m ≫ π) = (x ≫ diagonalMap)) : l = m := by
  apply (cover.pullback₁ g).hom_ext
  intro i
  let w := pullback.fst g (cover.f i)
  let v := pullback.snd g (cover.f i)
  have e : (w ≫ g) = (v ≫ cover.f i) := pullback.condition
  obtain ⟨b,hb,pb,eb⟩ := chart_lift (w ≫ x) i v (w ≫ l)
    (by rw [Category.assoc,hl,e]) (by rw [Category.assoc,pl,Category.assoc])
  obtain ⟨c,hc,pc,ec⟩ := chart_lift (w ≫ x) i v (w ≫ m)
    (by rw [Category.assoc,hm,e]) (by rw [Category.assoc,pm,Category.assoc])
  have eq := (atlas.plane i).ext (hb.trans hc.symm) (pb.trans pc.symm)
  exact eb.symm.trans (by rw [eq,ec]; rfl)

theorem ground_points (x : Y ⟶ initial) (g : Y ⟶ scheme) :
    orthogonal (form x) g ↔
      ∃! f : Y ⟶ ground, (f ≫ groundMap) = x ∧ (f ≫ groundPlane) = g := by
  have eq (f : Y ⟶ ground) :
      ((f ≫ pullback.snd _ _) ≫ π) = ((f ≫ groundMap) ≫ diagonalMap) := by
    rw [groundMap,Category.assoc,Category.assoc,pullback.condition]
  constructor
  · intro h
    let c : Y.OpenCover.{0} := cover.pullback₁ g
    have ex (i : c.I₀) : ∃ l : c.X i ⟶ atlas.total,
        (l ≫ atlas.bundle) = (c.f i ≫ g) ∧ (l ≫ π) = ((c.f i ≫ x) ≫ diagonalMap) := by
      let v : c.X i ⟶ cover.X i := pullback.snd g (cover.f i)
      have e : (c.f i ≫ g) = (v ≫ cover.f i) := pullback.condition
      have fit : (atlas.plane i).Fits v (form (c.f i ≫ x)) := by
        refine ⟨diagonal_transpose _,?_⟩
        rw [atlas_frame,← frame_comp,form_comp]
        exact h (c.f i) (perm i) (v ≫ part i) (by rw [Category.assoc]; exact e)
      obtain ⟨z,⟨hz,pz⟩,_⟩ := (atlas.plane i).unique v _ fit
      refine ⟨z ≫ atlas.chart i,?_,by rw [Category.assoc]; exact (matrix_eq _ i z).mpr pz⟩
      rw [Category.assoc,← (atlas.locally i).w,← Category.assoc,hz,e]
    choose l hl pl using ex
    have same (i j : c.I₀) :
        (pullback.fst (c.f i) (c.f j) ≫ l i) = (pullback.snd _ _ ≫ l j) := by
      let w := pullback.fst (c.f i) (c.f j) ≫ c.f i
      apply unique_over (w ≫ x) (w ≫ g)
      · rw [Category.assoc,hl,← Category.assoc]
      · unfold w; rw [Category.assoc,hl,← Category.assoc,pullback.condition]
      · simp only [w,Category.assoc,pl]
      · unfold w; rw [pullback.condition]; simp only [Category.assoc,pl]
    let m := c.glueMorphisms l same
    have fac (i : c.I₀) : (c.f i ≫ m) = l i := Scheme.Cover.ι_glueMorphisms c _ _ i
    have hm : (m ≫ atlas.bundle) = g := Scheme.Cover.hom_ext c _ _ fun i => by rw [← Category.assoc,fac,hl]
    have pm : (m ≫ π) = (x ≫ diagonalMap) :=
      Scheme.Cover.hom_ext c _ _ fun i => by rw [← Category.assoc,fac,pl,Category.assoc]
    refine ⟨pullback.lift x m pm.symm,⟨pullback.lift_fst ..,?_⟩,?_⟩
    · rw [groundPlane,← Category.assoc,pullback.lift_snd,hm]
    · rintro f ⟨hf,hg⟩
      apply pullback.hom_ext
      · rw [pullback.lift_fst]; exact hf
      · rw [pullback.lift_snd]
        exact unique_over x g _ _ (by rw [Category.assoc]; exact hg) hm (by rw [eq,hf]) pm
  · rintro ⟨f,⟨hf,hg⟩,_⟩ Z v e u hu
    let O : chart.Opens := ⊤
    have r : Set.range u ⊆ Set.range O.ι := by rw [Scheme.Opens.range_ι]; exact Set.subset_univ _
    let w := IsOpenImmersion.lift O.ι u r
    let i : cover.I₀ := (e,O)
    have hw : (w ≫ part i) = u := IsOpenImmersion.lift_fac ..
    obtain ⟨z,hz,pz,_⟩ := chart_lift (v ≫ x) i w (v ≫ f ≫ pullback.snd _ _)
      (by
        rw [Category.assoc,Category.assoc]
        change (v ≫ f ≫ groundPlane) = (w ≫ part i ≫ ι e)
        rw [hg,hu,← Category.assoc w,hw]) (by rw [Category.assoc,eq,hf,Category.assoc])
    have a := ((atlas.plane i).fits z).2
    rw [hz,pz,atlas_frame,← frame_comp,hw,form_comp] at a
    exact a

theorem ground_valid : orthogonal (form groundMap) groundPlane := by
  apply (ground_points _ _).mpr
  refine ⟨𝟙 _,⟨Category.id_comp _,Category.id_comp _⟩,?_⟩
  rintro f ⟨hf,hg⟩
  apply pullback.hom_ext
  · rw [Category.id_comp]; exact hf
  · rw [Category.id_comp]
    apply unique_over groundMap groundPlane
    · rw [Category.assoc]; exact hg
    · rfl
    · rw [Category.assoc,← pullback.condition,← Category.assoc]
      exact congrArg (fun z => z ≫ diagonalMap) hf
    · exact pullback.condition.symm

#check @ground_points
#print axioms ground_points
end H4.Generic.IncidenceChart.Gr
end
