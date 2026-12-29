import H4SeedGrTaut

/-!
# 普遍商束の全空間

商の局所座標は p = (-X,1) で与える。同じ剰余類の判定を普遍部分束上の
切断に帰着して貼り合わせる。代表元が大域的に持ち上がるとは仮定しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Work.T05 H4.Generic.Cycles.Frame
namespace H4.Generic.IncidenceChart.Gr.Quot
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

abbrev J := cover.I₀
abbrev space (i : J) := 𝔸(W; cover.X i)
abbrev p (i : J) : space i ⟶ cover.X i := 𝔸(W; cover.X i) ↘ cover.X i
variable {Y Z : Scheme.{0}} {i j : J}

def pt (x : Y ⟶ cover.X i) (a : V → Γ(Y, ⊤)) : Y ⟶ space i :=
  AffineSpace.homOfVector x ((atlas.plane i).p.map x.appTop.hom *ᵥ a)

theorem pt_base (x : Y ⟶ cover.X i) (a : V → Γ(Y, ⊤)) :
    (pt x a ≫ p i) = x := AffineSpace.homOfVector_over _ _

theorem pre (v : Z ⟶ Y) (x : Y ⟶ cover.X i) (a : V → Γ(Y, ⊤)) :
    (v ≫ pt x a) = pt (v ≫ x) (v.appTop.hom ∘ a) := by
  rw [pt,AffineSpace.comp_homOfVector,pt,Scheme.Hom.comp_appTop]
  exact congrArg (AffineSpace.homOfVector _) (funext fun k => RingHom.map_mulVec _ _ _ k)

theorem covers (f : Y ⟶ space i) : ∃ a, pt (f ≫ p i) a = f := by
  obtain ⟨a,ha⟩ := ((atlas.plane i).split.map (f ≫ p i).appTop.hom).surjective
    (f.appTop.hom ∘ AffineSpace.coord (cover.X i))
  refine ⟨a,AffineSpace.hom_ext (pt_base ..) fun k => ?_⟩
  rw [pt,AffineSpace.homOfVector_appTop_coord]
  exact congrFun ha k

theorem kernel (x : Y ⟶ cover.X i) (a b : V → Γ(Y, ⊤)) :
    pt x a = pt x b ↔ Contains (x ≫ cover.f i) (a - b) := by
  have e : pt x a = pt x b ↔ (atlas.plane i).p.map x.appTop.hom *ᵥ (a-b) = 0 := by
    rw [mulVec_sub,sub_eq_zero]
    constructor
    · intro h
      funext k
      have l := AffineSpace.homOfVector_appTop_coord x
        ((atlas.plane i).p.map x.appTop.hom *ᵥ a) k
      unfold pt at h
      rw [h,AffineSpace.homOfVector_appTop_coord] at l
      exact l.symm
    · intro h
      rw [pt,pt,h]
  rw [e,((atlas.plane i).split.map x.appTop.hom).exact_iff,atlas_frame,← frame_comp]
  constructor
  · rintro ⟨u,hu⟩ T v d z hv
    obtain ⟨r,_,hr⟩ := basis_frame (perm i) (x ≫ part i) v d z (by
      rw [Category.assoc]
      exact hv)
    change (frame (perm i) (x ≫ part i)).map v.appTop.hom = frame d z * r at hr
    refine ⟨r *ᵥ (v.appTop.hom ∘ u),?_⟩
    rw [← hu,Matrix.mulVec_mulVec,← hr]
    exact funext fun k => RingHom.map_mulVec _ _ _ k
  · intro h
    obtain ⟨u,hu⟩ := h (𝟙 _) (perm i) (x ≫ part i) (by rw [Category.id_comp,Category.assoc]; rfl)
    rw [Scheme.Hom.id_appTop] at hu
    exact ⟨u,hu.symm⟩

variable (v : i ⟶ j)

theorem exists_trans : ∃ t : space i ⟶ space j, ∀ {T : Scheme.{0}}
    (x : T ⟶ cover.X i) (a : V → Γ(T, ⊤)), (pt x a ≫ t) = pt (x ≫ cover.trans v) a := by
  obtain ⟨b,hb⟩ := covers (𝟙 (space i))
  rw [Category.id_comp] at hb
  refine ⟨pt (p i ≫ cover.trans v) b,?_⟩
  intro T x a
  have he := pre (pt x a) (p i) b
  rw [hb,Category.comp_id,pt_base] at he
  rw [pre,← Category.assoc,pt_base,kernel,Category.assoc,cover.trans_map]
  exact (kernel ..).mp he.symm

def trans := (exists_trans v).choose
theorem transition (x : Y ⟶ cover.X i) (a : V → Γ(Y, ⊤)) :
    (pt x a ≫ trans v) = pt (x ≫ cover.trans v) a := (exists_trans v).choose_spec x a

theorem trans_p : (trans v ≫ p j) = (p i ≫ cover.trans v) := by
  obtain ⟨b,hb⟩ := covers (𝟙 (space i))
  rw [Category.id_comp] at hb
  rw [← Category.id_comp (trans v),← hb,transition,pt_base]

private theorem lift (s : PullbackCone (p j) (cover.trans v)) :
    ∃! f : s.pt ⟶ space i, (f ≫ trans v) = s.fst ∧ (f ≫ p i) = s.snd := by
  obtain ⟨a,ha⟩ := covers s.fst
  rw [s.condition] at ha
  refine ⟨pt s.snd a,⟨by rw [transition,ha],pt_base ..⟩,?_⟩
  rintro g ⟨hg,he⟩
  obtain ⟨b,hb⟩ := covers g
  rw [he] at hb
  rw [← hb,transition,← ha,kernel,Category.assoc,cover.trans_map] at hg
  exact hb.symm.trans ((kernel ..).mpr hg)

theorem square : IsPullback (trans v) (p i) (p j) (cover.trans v) := by
  refine ⟨⟨trans_p v⟩,⟨PullbackCone.IsLimit.mk _ (fun s => (lift v s).choose)
    (fun s => (lift v s).choose_spec.1.1) (fun s => (lift v s).choose_spec.1.2) ?_⟩⟩
  exact fun s m h₁ h₂ => (lift v s).choose_spec.2 m ⟨h₁,h₂⟩

def diagram : J ⥤ Scheme.{0} where
  obj := space
  map f := trans f
  map_id i := by
    obtain ⟨a,ha⟩ := covers (𝟙 (space i))
    rw [Category.id_comp] at ha
    rw [← Category.id_comp (trans _),← ha,transition,cover.trans_id,Category.comp_id,ha]
  map_comp {i j k} f g := by
    obtain ⟨a,ha⟩ := covers (𝟙 (space i))
    rw [Category.id_comp] at ha
    rw [← Category.id_comp (trans (f ≫ g)),← Category.id_comp (trans f),← ha,
      transition,transition,transition,cover.trans_comp,Category.assoc]

def glue : Scheme.Cover.RelativeGluingData cover where
  functor := diagram
  natTrans := { app := p, naturality := fun _ _ v => trans_p v }
  equifibered := fun _ _ v => square v

abbrev total := glue.glued
abbrev bundle : total ⟶ scheme := glue.toBase
abbrev inc (i : J) : space i ⟶ total := colimit.ι glue.functor i

theorem locally (i : J) : IsPullback (p i) (inc i) (cover.f i) bundle :=
  glue.isPullback_natTrans_ι_toBase i

#print axioms locally
end H4.Generic.IncidenceChart.Gr.Quot
end
