import H4Work05Recover
import H4Work05Closed

/-! # 全等方条件と最大小行列式の関係式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr H4.LM
namespace H4.Work.T05.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {k : Type} [Field k] {m : ℕ} {Y Z T : Scheme.{0}}
  (code : Gr.Index ≃ Fin (m+1))

variable [CharZero k] (d : V → k) (e : Gr.Index)

def diagAt (v : T ⟶ Spec (.of k)) := diagonal (Segre.read v ∘ d)

omit [CharZero k] in
theorem diagAt_comp (v : T ⟶ Spec (.of k)) (a : Z ⟶ T) :
    diagAt d (a ≫ v) = (diagAt d v).map a.appTop.hom := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagAt,diagAt,Matrix.map_apply,diagonal_apply_eq,diagonal_apply_eq]
    exact Segre.read_comp a v _
  · simp [diagAt,h]

theorem graph_orthogonal (x : T ⟶ chart) (D : Matrix V V Γ(T, ⊤)) :
    orthogonal D (x ≫ ι e) ↔ (frame e x)ᵀ * D * frame e x = 0 := by
  constructor
  · intro h
    have a := h (𝟙 T) e x (Category.id_comp _)
    rw [Scheme.Hom.id_appTop] at a
    exact a
  · intro h Z v j y eq
    rw [← Category.assoc] at eq
    obtain ⟨r,_,hr⟩ := same_of_eq eq
    have a := congrArg (fun M : Matrix U U Γ(T, ⊤) => M.map v.appTop.hom) h
    rw [Matrix.map_mul,Matrix.map_mul,transpose_map,Matrix.map_zero _ (map_zero _)] at a
    rw [hr,frame_comp,transpose_mul]
    simp only [Matrix.mul_assoc] at a ⊢
    rw [← Matrix.mul_assoc (D.map v.appTop.hom) ((frame e x).map v.appTop.hom) r,
      ← Matrix.mul_assoc _ (D.map v.appTop.hom * (frame e x).map v.appTop.hom) r,a,Matrix.zero_mul,Matrix.mul_zero]

abbrev EqIndex (m : ℕ) := (U × U) ⊕ Fin (m+1)
def gramAt (z : T ⟶ pChart code k e) :=
  (frame e (graphAt code e z))ᵀ * diagAt d (scalarAt code e z) * frame e (graphAt code e z)

def equations (z : T ⟶ pChart code k e) : EqIndex m → Γ(T, ⊤) :=
  Sum.elim (fun ij => gramAt code d e z ij.1 ij.2)
    (fun l => entry code e (graphAt code e z) l - Segre.coord z l)

theorem equations_comp (z : T ⟶ pChart code k e) (v : Z ⟶ T) (a : EqIndex m) :
    equations code d e (v ≫ z) a = v.appTop.hom (equations code d e z a) := by
  cases a with
  | inl ij =>
    have eq : gramAt code d e (v ≫ z) = (gramAt code d e z).map v.appTop.hom := by
      have hs : scalarAt code e (v ≫ z) = (v ≫ scalarAt code e z) := Category.assoc _ _ _
      rw [gramAt,gramAt,hs,graphAt_comp,frame_comp,diagAt_comp,
        Matrix.map_mul,Matrix.map_mul,transpose_map]
    exact congrArg (fun M : Matrix U U Γ(Z, ⊤) => M ij.1 ij.2) eq
  | inr l =>
    change entry code e (graphAt code e (v ≫ z)) l - Segre.coord (v ≫ z) l =
      v.appTop.hom (entry code e (graphAt code e z) l - Segre.coord z l)
    rw [map_sub,Segre.coord_comp,graphAt_comp,entry,entry,frame_comp,RingHom.map_det]
    rfl

theorem eq_iff (z : T ⟶ pChart code k e) :
    (∀ a, z.appTop.hom (equations code d e (𝟙 (pChart code k e)) a) = 0) ↔
    orthogonal (diagAt d (scalarAt code e z)) (graphAt code e z ≫ ι e) ∧
    localPoint code e (scalarAt code e z) (graphAt code e z) = z := by
  have ev (a : EqIndex m) :
      z.appTop.hom (equations code d e (𝟙 (pChart code k e)) a) = equations code d e z a := by
    rw [← equations_comp,Category.comp_id]
  simp only [ev,graph_orthogonal]
  constructor
  · intro h
    constructor
    · ext i j
      exact h (.inl (i,j))
    · apply Segre.chart_ext
      · exact point_over code _ _ _
      · intro l
        rw [localPoint,Segre.coord_make]
        exact sub_eq_zero.mp (h (.inr l))
  · rintro ⟨h,hz⟩ (⟨i,j⟩|l)
    · exact congrArg (fun A : Matrix U U Γ(T, ⊤) => A i j) h
    · have a := congrArg (fun y => Segre.coord y l) hz
      rw [localPoint,Segre.coord_make] at a
      exact sub_eq_zero.mpr a

#print axioms eq_iff
end H4.Work.T05.Plucker
end
