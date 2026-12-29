import H4Work05SpanFrames

/-!
# 満階数の六列から Gr(6,15) への射

小行列式を可逆にして六列を正規化し、基底変換で局所射を貼る。
任意の試験スキームからの射について普遍部分束の枠を特徴づける。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
namespace H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {Y Z : Scheme.{0}} {e d : Index} {x y : Y ⟶ chart} {m : Y ⟶ Matrices}

def Fits (m : Y ⟶ Matrices) (e : Index) (x : Y ⟶ chart) : Prop :=
  ∃ r : Matrix U U Γ(Y, ⊤), IsUnit r.det ∧ values m = frame e x * r

theorem Fits.comp (a : Fits m e x) (w : Z ⟶ Y) : Fits (w ≫ m) e (w ≫ x) := by
  obtain ⟨r,hr,h⟩ := a
  refine ⟨w.appTop.hom.mapMatrix r,?_,?_⟩
  · rw [← RingHom.map_det]; exact hr.map _
  · rw [frame_comp,values_comp,h,Matrix.map_mul]; rfl

theorem Fits.unique (a : Fits m e x) (b : Fits m d y) : (x ≫ ι e) = (y ≫ ι d) := by
  obtain ⟨r,hr,h⟩ := a
  obtain ⟨s,hs,k⟩ := b
  apply eq_of_same
  refine ⟨r*s⁻¹,by rw [det_mul]; exact hr.mul (s.isUnit_nonsing_inv_det hs),?_⟩
  rw [← Matrix.mul_assoc,← h,k,Matrix.mul_assoc,Matrix.mul_nonsing_inv s hs,Matrix.mul_one]

theorem Fits.change (a : Fits m e x) (h : (x ≫ ι e) = (y ≫ ι d)) : Fits m d y := by
  obtain ⟨r,hr,u⟩ := a
  obtain ⟨s,hs,v⟩ := (same_of_eq h).symm
  exact ⟨s*r,by rw [det_mul]; exact hs.mul hr,by rw [u,v,Matrix.mul_assoc]⟩

theorem Fits.mem (a : Fits m e x) (z : Y) : m z ∈ minor e := by
  obtain ⟨r,hr,h⟩ := a
  change z ∈ m ⁻¹ᵁ minor e
  rw [preimage_minor,h,rows_mul,rows_self,Matrix.one_mul,Y.basicOpen_of_isUnit hr]
  trivial

theorem normalize (e : Index) (h : ∀ z : Y, m z ∈ minor e) :
    ∃ x : Y ⟶ chart, Fits m e x := by
  let r := rows e (values m)
  have hr : IsUnit r.det := by
    apply Y.toRingedSpace.isUnit_of_isUnit_germ
    intro z hz
    apply (Y.mem_basicOpen _ z hz).mp
    rw [← preimage_minor]
    exact h z
  let B := values m * r⁻¹
  let X := B.submatrix (fun i : W => e (.inr i)) id
  have hb : rows e B = 1 := (rows_mul e _ _).trans (Matrix.mul_nonsing_inv r hr)
  let x := vector (m ≫ (𝔸(V × U; base) ↘ base)) X
  have hx : frame e x = B := by
    unfold x
    rw [frame_eq,coords_vector]
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [Matrix.submatrix_apply,e.symm_apply_apply]
    cases i with
    | inl i => exact (congrArg (fun M : Matrix U U Γ(Y, ⊤) => M i j) hb).symm
    | inr i => rfl
  refine ⟨x,r,hr,?_⟩
  rw [hx]
  unfold B
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul r hr,Matrix.mul_one]

abbrev patches : Stiefel.OpenCover.{0} := Scheme.Opens.iSupOpenCover minor

theorem local_frame (e : Index) :
    ∃ x : patches.X e ⟶ chart, Fits (patches.f e ≫ full.ι) e x := by
  apply normalize
  intro z
  have a : (patches.f e ≫ full.ι) = (minor e).ι := Scheme.homOfLE_ι _ (le_iSup minor e)
  rw [a]
  exact z.property

def patch (e : Index) := (local_frame e).choose
theorem patch_fits (e : Index) : Fits (patches.f e ≫ full.ι) e (patch e) :=
  (local_frame e).choose_spec

theorem agree (e d : patches.I₀) :
    (pullback.fst (patches.f e) (patches.f d) ≫ patch e ≫ ι e) =
    (pullback.snd _ _ ≫ patch d ≫ ι d) := by
  have a := (patch_fits e).comp (pullback.fst (patches.f e) (patches.f d))
  rw [← Category.assoc,pullback.condition,Category.assoc] at a
  rw [← Category.assoc,← Category.assoc]
  exact a.unique ((patch_fits d).comp _)

def plane : Stiefel ⟶ scheme :=
  patches.glueMorphisms (fun e => patch e ≫ ι e) agree

theorem plane_patch (e : Index) : (patches.f e ≫ plane) = (patch e ≫ ι e) :=
  Scheme.Cover.ι_glueMorphisms patches _ _ e

theorem Fits.plane_eq {w : Y ⟶ Stiefel} (a : Fits (w ≫ full.ι) e x) :
    (w ≫ plane) = (x ≫ ι e) := by
  let c : Y.OpenCover.{0} := patches.pullback₁ w
  apply Scheme.Cover.hom_ext c
  intro i
  let v := pullback.snd w (patches.f i)
  have h : (c.f i ≫ w) = (v ≫ patches.f i) := pullback.condition
  have b := a.comp (c.f i)
  rw [← Category.assoc,h,Category.assoc] at b
  rw [← Category.assoc,h,Category.assoc,plane_patch,← Category.assoc,← Category.assoc]
  exact ((patch_fits i).comp v).unique b

theorem plane_eq_iff (w : Y ⟶ Stiefel) (e : Index) (x : Y ⟶ chart) :
    (w ≫ plane) = (x ≫ ι e) ↔ Fits (w ≫ full.ι) e x := by
  refine ⟨fun h => ?_,Fits.plane_eq⟩
  have mem (z : Y) : (w ≫ full.ι) z ∈ minor e := by
    let c : Y.OpenCover.{0} := patches.pullback₁ w
    obtain ⟨i,t,rfl⟩ := c.exists_eq z
    let v := pullback.snd w (patches.f i)
    have k : (c.f i ≫ w) = (v ≫ patches.f i) := pullback.condition
    have a : Fits (c.f i ≫ w ≫ full.ι) i (v ≫ patch i) := by
      rw [← Category.assoc,k,Category.assoc]
      exact (patch_fits i).comp v
    have b : ((v ≫ patch i) ≫ ι i) = ((c.f i ≫ x) ≫ ι e) := by
      rw [Category.assoc,← plane_patch,← Category.assoc,← k,Category.assoc,h,Category.assoc]
    exact (a.change b).mem t
  obtain ⟨y,hy⟩ := normalize e mem
  exact hy.change (hy.plane_eq.symm.trans h)

/-- 各 Gr 座標で六列が普遍部分束の基底をなす条件。 -/
def IsBasis (g : Y ⟶ scheme) (A : Matrix V U Γ(Y, ⊤)) : Prop :=
  ∀ {T : Scheme.{0}} (v : T ⟶ Y) (e : Index) (x : T ⟶ chart),
    (v ≫ g) = (x ≫ ι e) → ∃ r : Matrix U U Γ(T, ⊤), IsUnit r.det ∧
      A.map v.appTop.hom = frame e x * r

theorem isBasis (w : Y ⟶ Stiefel) : IsBasis (w ≫ plane) (values (w ≫ full.ι)) := by
  intro T v e x h
  rw [← Category.assoc] at h
  have a := (plane_eq_iff (v ≫ w) e x).mp h
  rw [Category.assoc] at a
  rw [← values_comp]
  exact a

/-- どの試験スキームでも、平面とその順序付き基底の組を表現する。 -/
theorem frames (g : Y ⟶ scheme) (A : Matrix V U Γ(Y, ⊤)) :
    IsBasis g A ↔ ∃! w : Y ⟶ Stiefel, (w ≫ plane) = g ∧ values (w ≫ full.ι) = A := by
  constructor
  · intro h
    let m := AffineSpace.homOfVector (g ≫ structureMap) (fun ij : V × U => A ij.1 ij.2)
    have hv : values m = A := by
      ext i j
      exact AffineSpace.homOfVector_appTop_coord _ (fun ij : V × U => A ij.1 ij.2) (i,j)
    let c : Y.OpenCover.{0} := data.openCover.pullback₁ g
    let v (i : c.I₀) : c.X i ⟶ chart := pullback.snd g (data.openCover.f i)
    have a (i : c.I₀) : Fits (c.f i ≫ m) i (v i) := by
      unfold Fits
      rw [values_comp,hv]
      exact h _ _ _ pullback.condition
    have hr : Set.range m ⊆ Set.range full.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z,rfl⟩
      obtain ⟨i,t,rfl⟩ := c.exists_eq z
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,(a i).mem t⟩
    let w := IsOpenImmersion.lift full.ι m hr
    have hw : (w ≫ full.ι) = m := IsOpenImmersion.lift_fac ..
    refine ⟨w,⟨?_,by rw [hw,hv]⟩,?_⟩
    · apply Scheme.Cover.hom_ext c
      intro i
      have fi : Fits ((c.f i ≫ w) ≫ full.ι) i (v i) := by rw [Category.assoc,hw]; exact a i
      rw [← Category.assoc,fi.plane_eq]
      exact pullback.condition.symm
    · rintro w' ⟨_,hw'⟩
      apply (cancel_mono full.ι).mp
      rw [hw]
      exact values_ext (hw'.trans hv.symm)
  · rintro ⟨w,⟨rfl,rfl⟩,_⟩
    exact isBasis w

theorem unique_plane (b : Y ⟶ base) (A : Matrix V U Γ(Y, ⊤)) :
    Independent A ↔ ∃! g : Y ⟶ scheme, IsBasis g A := by
  rw [points b]
  constructor
  · rintro ⟨w,h,un⟩
    refine ⟨w ≫ plane,h ▸ isBasis w,?_⟩
    intro g hg
    obtain ⟨v,⟨rfl,hv⟩,_⟩ := (frames g A).mp hg
    rw [un v hv]
  · rintro ⟨g,hg,_⟩
    obtain ⟨w,⟨_,hw⟩,_⟩ := (frames g A).mp hg
    exact ⟨w,hw,fun v hv => (cancel_mono full.ι).mp (values_ext (hv.trans hw.symm))⟩

#print axioms frames
#print axioms unique_plane
end H4.Work.T05
end
