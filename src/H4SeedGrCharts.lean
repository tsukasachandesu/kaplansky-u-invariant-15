import H4SeedGraphAtlas
import H4SeedIncidenceBundle

/-!
# Gr(6,15) の標準開集合と重なり

グラフの 6 行を正規化する。重なりの条件はもう一つの小行列式が単元であること。
基底変換は各試験スキームの大域切断環上で計算する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix
namespace H4.Generic.IncidenceChart.Gr
open H4.LM.Segre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Index := E ≃ V
abbrev base := Spec (.of ℚ)
abbrev chart := 𝔸(W × U; base)
abbrev toBase : chart ⟶ base := 𝔸(W × U; base) ↘ base
def coords : Matrix W U Γ(chart, ⊤) := Matrix.of fun i j => AffineSpace.coord base (i,j)

variable {Y Z : Scheme.{0}}

def vector (x : Y ⟶ base) (X : Matrix W U Γ(Y, ⊤)) : Y ⟶ chart :=
  AffineSpace.homOfVector x (fun ij : W × U => X ij.1 ij.2)

theorem coords_vector (x : Y ⟶ base) (X : Matrix W U Γ(Y, ⊤)) :
    coords.map (vector x X).appTop.hom = X := by
  ext i j
  exact AffineSpace.homOfVector_appTop_coord x (fun ij : W × U => X ij.1 ij.2) (i,j)

def frame (e : Index) (x : Y ⟶ chart) : Matrix V U Γ(Y, ⊤) :=
  (LocalPlane.ofGraph e coords).i.map x.appTop.hom

theorem frame_eq (e : Index) (x : Y ⟶ chart) :
    frame e x = (graph (coords.map x.appTop.hom)).submatrix e.symm id := by
  ext i j
  obtain ⟨k,rfl⟩ := e.surjective i
  change x.appTop.hom (graph coords (e.symm (e k)) j) =
    graph (coords.map x.appTop.hom) (e.symm (e k)) j
  rw [e.symm_apply_apply]
  cases k with
  | inl i => by_cases h : i = j <;> simp [graph,Matrix.one_apply,h]
  | inr i => rfl

theorem frame_comp (e : Index) (v : Z ⟶ Y) (x : Y ⟶ chart) :
    frame e (v ≫ x) = (frame e x).map v.appTop.hom := by
  rw [frame,Scheme.Hom.comp_appTop]; rfl

variable {R : Type} [CommRing R]
def rows (e : Index) (B : Matrix V U R) := B.submatrix (fun i : U => e (.inl i)) id

theorem rows_mul (e : Index) (B : Matrix V U R) (r : Matrix U U R) :
    rows e (B * r) = rows e B * r := by
  unfold rows
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]

theorem rows_self (e : Index) (x : Y ⟶ chart) : rows e (frame e x) = 1 := by
  rw [frame_eq]
  ext i j
  change graph _ (e.symm (e (.inl i))) j = _
  rw [e.symm_apply_apply]; rfl

/-- 同じ部分束を指定する関係。 -/
def Rel (e : Index) (x : Y ⟶ chart) (d : Index) (y : Y ⟶ chart) : Prop :=
  ∃ r : Matrix U U Γ(Y, ⊤), IsUnit r.det ∧ frame d y = frame e x * r

variable {e d k : Index} {x y z : Y ⟶ chart}

theorem Rel.refl (e : Index) (x : Y ⟶ chart) : Rel e x e x :=
  ⟨1, by simp, by simp⟩

theorem Rel.symm (h : Rel e x d y) : Rel d y e x := by
  obtain ⟨r,hr,a⟩ := h
  exact ⟨r⁻¹,r.isUnit_nonsing_inv_det hr,by rw [a,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hr,Matrix.mul_one]⟩

theorem Rel.trans (h : Rel e x d y) (g : Rel d y k z) : Rel e x k z := by
  obtain ⟨r,hr,a⟩ := h
  obtain ⟨s,hs,b⟩ := g
  exact ⟨r*s, by rw [det_mul]; exact hr.mul hs, by rw [b,a,Matrix.mul_assoc]⟩

theorem Rel.comp (h : Rel e x d y) (v : Z ⟶ Y) : Rel e (v ≫ x) d (v ≫ y) := by
  obtain ⟨r,hr,a⟩ := h
  refine ⟨v.appTop.hom.mapMatrix r, ?_, ?_⟩
  · rw [← RingHom.map_det]; exact hr.map _
  · rw [frame_comp,frame_comp,a,Matrix.map_mul]; rfl

theorem Rel.eq (h : Rel e x e y) : x = y := by
  obtain ⟨r,hr,a⟩ := h
  have b := congrArg (rows e) a
  rw [rows_self,rows_mul,rows_self,Matrix.one_mul] at b
  rw [← b,Matrix.mul_one,frame_eq,frame_eq] at a
  apply AffineSpace.hom_ext
  · apply H4.LM.Segre.read_mono; exact Subsingleton.elim _ _
  · rintro ⟨i,j⟩
    have u := congrArg (fun M : Matrix V U Γ(Y, ⊤) => M (e (.inr i)) j) a.symm
    simp only [Matrix.submatrix_apply,e.symm_apply_apply] at u
    exact u

theorem Rel.unit (h : Rel e x d y) : IsUnit (rows d (frame e x)).det := by
  obtain ⟨r,hr,a⟩ := h.symm
  rwa [a,rows_mul,rows_self,Matrix.one_mul]

theorem change_basis (d : Index) (h : IsUnit (rows d (frame e x)).det) :
    ∃ y : Y ⟶ chart, Rel e x d y := by
  let r := rows d (frame e x)
  let B := frame e x * r⁻¹
  let X := B.submatrix (fun i : W => d (.inr i)) id
  have hb : rows d B = 1 := (rows_mul d _ _).trans (Matrix.mul_nonsing_inv r h)
  refine ⟨vector (x ≫ toBase) X,r⁻¹,r.isUnit_nonsing_inv_det h,?_⟩
  rw [frame_eq,coords_vector]
  ext i j
  obtain ⟨i,rfl⟩ := d.surjective i
  rw [Matrix.submatrix_apply,d.symm_apply_apply]
  cases i with
  | inl i => exact (congrArg (fun M : Matrix U U Γ(Y, ⊤) => M i j) hb).symm
  | inr i => rfl

def overlap (e d : Index) : chart.Opens :=
  chart.basicOpen (rows d (LocalPlane.ofGraph e coords).i).det

theorem preimage_overlap (e d : Index) (x : Y ⟶ chart) :
    x ⁻¹ᵁ overlap e d = Y.basicOpen (rows d (frame e x)).det := by
  rw [overlap,Scheme.Hom.preimage_basicOpen_top]
  change Y.basicOpen (x.appTop.hom _) = _
  rw [RingHom.map_det]; rfl

theorem in_overlap (e d : Index) :
    ∃ y : (overlap e d).toScheme ⟶ chart, Rel e (overlap e d).ι d y := by
  apply change_basis
  apply (overlap e d).toScheme.toRingedSpace.isUnit_of_isUnit_germ
  intro z hz
  apply ((overlap e d).toScheme.mem_basicOpen _ z hz).mp
  rw [← preimage_overlap]
  exact z.property

theorem Rel.range (h : Rel e x d y) : Set.range x ⊆ Set.range (overlap e d).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨z,rfl⟩
  change z ∈ x ⁻¹ᵁ overlap e d
  rw [preimage_overlap,Y.basicOpen_of_isUnit h.unit]
  trivial

#print axioms change_basis
#print axioms in_overlap
end H4.Generic.IncidenceChart.Gr
end
