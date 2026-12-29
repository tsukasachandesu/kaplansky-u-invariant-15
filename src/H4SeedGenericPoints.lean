import H4SeedGenericChart

/-!
# 一般ファイバーの大域的な普遍性

試験スキーム Y 上の平面が大域的な基底を持つとは仮定しない。
開被覆の引き戻しで全等方条件を調べ、局所解の一意性で射を貼り合わせる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Kap15
namespace H4.Generic.IncidenceChart.Atlas
open H4.Generic.Cycles.Diagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G Y : Scheme.{0}} {𝒰 : G.OpenCover.{0}} [Category.{0} 𝒰.I₀]
  [𝒰.LocallyDirected] [Quiver.IsThin 𝒰.I₀] (a : Atlas 𝒰) (s : G ⟶ Spec (.of ℚ))
  (x : Y ⟶ Spec (.of Symmetric.F)) (u : Y ⟶ G)

omit [Quiver.IsThin 𝒰.I₀] in
def Isotropic : Prop :=
  ∀ {T : Scheme.{0}} (w : T ⟶ Y) (i : 𝒰.I₀) (v : T ⟶ 𝒰.X i),
    (w ≫ u) = (v ≫ 𝒰.f i) →
    let f := H4.LM.Segre.read (w ≫ x)
    let b := Symmetric.T.map f * (a.plane i).i.map v.appTop.hom
    bᵀ * diagonal (f.comp Symmetric.embed ∘ coeff₀) * b = 0

private theorem in_chart (i : 𝒰.I₀) (v : Y ⟶ 𝒰.X i) (l : Y ⟶ a.total)
    (h : (l ≫ a.bundle) = (v ≫ 𝒰.f i)) (p : (l ≫ a.parameters s) = (x ≫ Symmetric.eta)) :
    ∃ z : Y ⟶ Space (𝒰.X i), (z ≫ proj _) = v ∧
      (z ≫ a.chart i ≫ a.parameters s) = (x ≫ Symmetric.eta) ∧ (z ≫ a.chart i) = l := by
  have k := a.locally i
  refine ⟨k.lift v l h.symm,k.lift_fst ..,?_,k.lift_snd ..⟩
  rw [← Category.assoc,k.lift_snd,p]

private theorem over_unique (l m : Y ⟶ a.total)
    (hl : (l ≫ a.bundle) = u) (hm : (m ≫ a.bundle) = u)
    (pl : (l ≫ a.parameters s) = (x ≫ Symmetric.eta))
    (pm : (m ≫ a.parameters s) = (x ≫ Symmetric.eta)) : l = m := by
  apply (𝒰.pullback₁ u).hom_ext
  intro i
  let w := pullback.fst u (𝒰.f i)
  let v := pullback.snd u (𝒰.f i)
  have e : (w ≫ u) = (v ≫ 𝒰.f i) := pullback.condition
  obtain ⟨b,hb,pb,eb⟩ := a.in_chart s (w ≫ x) i v (w ≫ l)
    (by rw [Category.assoc,hl,e]) (by rw [Category.assoc,pl,Category.assoc])
  obtain ⟨c,hc,pc,ec⟩ := a.in_chart s (w ≫ x) i v (w ≫ m)
    (by rw [Category.assoc,hm,e]) (by rw [Category.assoc,pm,Category.assoc])
  rw [a.parameters_chart,a.matrix_iff] at pb pc
  have eq := (a.plane i).ext (hb.trans hc.symm) (pb.trans pc.symm)
  change (w ≫ l) = (w ≫ m)
  rw [← eb,← ec,eq]

/-- 一般ファイバー自身の普遍平面が全等方的であること。 -/
theorem universal_isotropic :
    a.Isotropic (pullback.fst Symmetric.eta (a.parameters s))
      (pullback.snd _ _ ≫ a.bundle) := by
  intro T w i v e
  apply (a.generic_chart s (w ≫ pullback.fst _ _) i v).mpr
  obtain ⟨z,hz,pz,_⟩ := a.in_chart s (w ≫ pullback.fst _ _) i v (w ≫ pullback.snd _ _)
    (by rw [Category.assoc,e]) (by rw [Category.assoc,Category.assoc,pullback.condition])
  refine ⟨z,⟨hz,pz⟩,?_⟩
  rintro z' ⟨hz',pz'⟩
  rw [a.parameters_chart,a.matrix_iff] at pz pz'
  exact (a.plane i).ext (hz'.trans hz.symm) (pz'.trans pz.symm)

theorem generic_points : a.Isotropic x u ↔
    ∃! f : Y ⟶ pullback Symmetric.eta (a.parameters s),
      (f ≫ pullback.fst _ _) = x ∧ (f ≫ pullback.snd _ _ ≫ a.bundle) = u := by
  have eq {T : Scheme.{0}} (f : T ⟶ pullback Symmetric.eta (a.parameters s)) :
      ((f ≫ pullback.snd _ _) ≫ a.parameters s) = ((f ≫ pullback.fst _ _) ≫ Symmetric.eta) := by
    rw [Category.assoc,Category.assoc,pullback.condition]
  constructor
  · intro h
    let c : Y.OpenCover.{0} := 𝒰.pullback₁ u
    have ex (i : c.I₀) : ∃ l : c.X i ⟶ a.total,
        (l ≫ a.bundle) = (c.f i ≫ u) ∧ (l ≫ a.parameters s) = ((c.f i ≫ x) ≫ Symmetric.eta) := by
      let v := pullback.snd u (𝒰.f i)
      have e : (c.f i ≫ u) = (v ≫ 𝒰.f i) := pullback.condition
      obtain ⟨z,⟨hz,pz⟩,_⟩ := (a.generic_chart s (c.f i ≫ x) i v).mp (h _ i v e)
      refine ⟨z ≫ a.chart i,?_,by rw [Category.assoc,pz]⟩
      rw [Category.assoc,← (a.locally i).w,← Category.assoc,hz,e]
    choose l hl pl using ex
    have same (i j : c.I₀) :
        (pullback.fst (c.f i) (c.f j) ≫ l i) = (pullback.snd _ _ ≫ l j) := by
      let w := pullback.fst (c.f i) (c.f j) ≫ c.f i
      apply a.over_unique s (w ≫ x) (w ≫ u)
      · rw [Category.assoc,hl,← Category.assoc]
      · unfold w; rw [Category.assoc,hl,← Category.assoc,pullback.condition]
      · unfold w; simp only [Category.assoc,pl]
      · unfold w; rw [pullback.condition]; simp only [Category.assoc,pl]
    let m := c.glueMorphisms l same
    have fac (i : c.I₀) : (c.f i ≫ m) = l i := Scheme.Cover.ι_glueMorphisms c _ _ i
    have hm : (m ≫ a.bundle) = u := Scheme.Cover.hom_ext c _ _ fun i => by rw [← Category.assoc,fac,hl]
    have pm : (m ≫ a.parameters s) = (x ≫ Symmetric.eta) :=
      Scheme.Cover.hom_ext c _ _ fun i => by rw [← Category.assoc,fac,pl,Category.assoc]
    refine ⟨pullback.lift x m pm.symm,⟨pullback.lift_fst ..,?_⟩,?_⟩
    · rw [← Category.assoc,pullback.lift_snd,hm]
    · rintro f ⟨hf,hg⟩
      apply pullback.hom_ext
      · rw [pullback.lift_fst,hf]
      · rw [pullback.lift_snd]
        exact a.over_unique s x u _ _ (by rw [Category.assoc,hg]) hm (by rw [eq,hf]) pm
  · rintro ⟨f,⟨hf,hg⟩,_⟩ T w i v e
    have r := a.universal_isotropic s (w ≫ f) i v (by rw [Category.assoc,hg,e])
    rw [Category.assoc,hf] at r
    exact r

/-- 同じ全等方条件を表現する任意の模型と、基礎体・平面の両方を保つ同型。 -/
theorem generic_iso {P : Scheme.{0}} (p : P ⟶ Spec (.of Symmetric.F)) (g : P ⟶ G)
    (valid : a.Isotropic p g)
    (univ : ∀ {T : Scheme.{0}} (y : T ⟶ Spec (.of Symmetric.F)) (v : T ⟶ G),
      a.Isotropic y v → ∃! f : T ⟶ P, (f ≫ p) = y ∧ (f ≫ g) = v) :
    ∃ e : pullback Symmetric.eta (a.parameters s) ≅ P,
      (e.hom ≫ p) = pullback.fst _ _ ∧ (e.hom ≫ g) = (pullback.snd _ _ ≫ a.bundle) := by
  let y := pullback.fst Symmetric.eta (a.parameters s)
  let v := pullback.snd Symmetric.eta (a.parameters s) ≫ a.bundle
  obtain ⟨f,⟨fy,fv⟩,_⟩ := univ y v (a.universal_isotropic s)
  obtain ⟨b,⟨bp,bg⟩,_⟩ := (a.generic_points s p g).mp valid
  change (b ≫ y) = p at bp
  change (b ≫ v) = g at bg
  refine ⟨⟨f,b,?_,?_⟩,fy,fv⟩
  · apply ((a.generic_points s y v).mp (a.universal_isotropic s)).unique _
      ⟨Category.id_comp _,Category.id_comp _⟩
    change ((f ≫ b) ≫ y) = y ∧ ((f ≫ b) ≫ v) = v
    rw [Category.assoc,Category.assoc,bp,bg,fy,fv]
    exact ⟨rfl,rfl⟩
  · apply (univ p g valid).unique _ ⟨Category.id_comp _,Category.id_comp _⟩
    rw [Category.assoc,Category.assoc,fy,fv,bp,bg]
    exact ⟨rfl,rfl⟩

#print axioms generic_points
#print axioms generic_iso
end H4.Generic.IncidenceChart.Atlas
end
