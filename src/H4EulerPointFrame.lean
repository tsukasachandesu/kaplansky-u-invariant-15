import H4EulerPointMotion
import H4SeedGrAction
import H4Work17EndpointModel

/-!
# 可逆な六行を持つ等方行列と実際の模型

環の上で直交する列から Gr のグラフを構成する。
各列の属する平面はこの枠で一意に決まる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Work.T17
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {f : K₀ →+* F}
variable {T : Scheme.{0}}

abbrev pivot : Gr.Index := finSumFinEquiv

def matrixOf (v : Col → V → R) : Matrix V Col R := Matrix.of fun i j => v j i

variable {chartIndex : Gr.Index}

theorem det_map (g : R →+* S) (v : Col → V → R) :
    g (Gr.rows chartIndex (matrixOf v)).det =
      (Gr.rows chartIndex (matrixOf (fun j => g ∘ v j))).det := by
  rw [RingHom.map_det]
  rfl

theorem normalize (b : T ⟶ Gr.base) (A : Matrix V Col Γ(T,⊤))
    (h : IsUnit (Gr.rows chartIndex A).det) :
    ∃ x : T ⟶ Gr.chart, Gr.frame chartIndex x = A * (Gr.rows chartIndex A)⁻¹ := by
  let M := A * (Gr.rows chartIndex A)⁻¹
  let D := M.submatrix (fun i : W => chartIndex (.inr i)) id
  have hm : Gr.rows chartIndex M = 1 := (Gr.rows_mul chartIndex _ _).trans (Matrix.mul_nonsing_inv _ h)
  refine ⟨Gr.vector b D,?_⟩
  rw [Gr.frame_eq,Gr.coords_vector]
  ext i j
  obtain ⟨i,rfl⟩ := chartIndex.surjective i
  rw [Matrix.submatrix_apply,chartIndex.symm_apply_apply]
  cases i with
  | inl i => exact (congrArg (fun A : Matrix Col Col Γ(T,⊤) => A i j) hm).symm
  | inr i => rfl

theorem plane_point (f : K₀ →+* F) (a : T ⟶ Spec (.of F)) (v : Col → V → Γ(T,⊤))
    (h : IsUnit (Gr.rows chartIndex (matrixOf v)).det)
    (q : ∀ i j, ∑ k, Segre.read a (coeff f k) * v i k * v j k = 0) :
    ∃ u : T ⟶ model f, u ≫ₘ Family.proj f = a ∧
      ∃ x : T ⟶ Gr.chart, u ≫ₘ toGrass f = x ≫ₘ Gr.ι chartIndex ∧
        IsBasis (x ≫ₘ Gr.ι chartIndex) (matrixOf v) := by
  have := charZero_stage f
  let b := a ≫ₘ Spec.map (CommRingCat.ofHom (algebraMap ℚ F))
  let A := matrixOf v
  let D := Plucker.diagAt (coeff f) a
  obtain ⟨x,hx⟩ := normalize b A h
  have ort : Aᵀ * D * A = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply,← q i j]
    apply Finset.sum_congr rfl
    intro k _
    unfold D Plucker.diagAt
    rw [
      Matrix.mul_diagonal,Matrix.transpose_apply,mul_comm (A k i)]
    rfl
  have ho : Gr.orthogonal D (x ≫ₘ Gr.ι chartIndex) := by
    rw [Plucker.graph_orthogonal,hx,Matrix.transpose_mul]
    let N := (Gr.rows chartIndex A)⁻¹
    change Nᵀ * Aᵀ * D * (A * N) = 0
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Nᵀ,Matrix.mul_assoc Nᵀ,ort,
      Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨u,⟨hu,eq⟩,_⟩ := (classify f T a _).mp ho
  refine ⟨u,hu,x,eq,?_⟩
  have hb : IsBasis (x ≫ₘ Gr.ι chartIndex) (Gr.frame chartIndex x * Gr.rows chartIndex A) :=
    Gr.basis_mul (Gr.basis_frame chartIndex x) (Gr.rows chartIndex A) h
  rw [hx,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.mul_one] at hb
  exact @hb

theorem basis_of_columns {g : T ⟶ Gr.scheme} (v : Col → V → Γ(T,⊤))
    (h : IsUnit (Gr.rows chartIndex (matrixOf v)).det) (mem : ∀ j, Contains g (v j)) :
    IsBasis g (matrixOf v) := by
  intro Z t e x hx
  choose u eu using fun j => mem j t e x hx
  let B := Matrix.of fun i j => u j i
  have hb : (matrixOf v).map t.appTop.hom = Gr.frame e x * B := by
    ext i j
    exact congrFun (eu j) i
  have hd : IsUnit (Gr.rows chartIndex ((matrixOf v).map t.appTop.hom)).det := by
    rw [← show t.appTop.hom (Gr.rows chartIndex (matrixOf v)).det =
      (Gr.rows chartIndex ((matrixOf v).map t.appTop.hom)).det from det_map t.appTop.hom v]
    exact h.map _
  rw [hb,Gr.rows_mul,Matrix.det_mul] at hd
  exact ⟨B,isUnit_of_mul_isUnit_right hd,hb⟩

#print axioms plane_point
#print axioms basis_of_columns

theorem column_mem {g : T ⟶ Gr.scheme} {v : Col → V → Γ(T,⊤)}
    (b : IsBasis g (matrixOf v)) (j : Col) : Contains g (v j) := by
  intro Z t e y hy
  obtain ⟨m,_,hm⟩ := b t e y hy
  exact ⟨m.col j,congrArg (fun A : Matrix V Col Γ(Z,⊤) => A.col j) hm⟩

theorem same_plane (f : K₀ →+* F) {a b : T ⟶ model f}
    (s : a ≫ₘ Family.proj f = b ≫ₘ Family.proj f)
    (v : Col → V → Γ(T,⊤)) (h : IsUnit (Gr.rows chartIndex (matrixOf v)).det)
    (ha : ∀ j, Contains (a ≫ₘ toGrass f) (v j))
    (hb : ∀ j, Contains (b ≫ₘ toGrass f) (v j)) : a = b := by
  have e := Gr.basis_unique (basis_of_columns v h ha) (basis_of_columns v h hb)
  have ho := (classify f T (a ≫ₘ Family.proj f) (a ≫ₘ toGrass f)).mp
    (by
      rw [diag_model,Category.assoc,← projection_over]
      rw [toGrass,← Category.assoc,← Category.assoc]
      exact @H4.Work.T17.universal T (a ≫ₘ groundProjection f))
  exact ho.unique ⟨rfl,rfl⟩ ⟨s.symm,e.symm⟩

#print axioms same_plane

end H4.Stacks433.Two.Ground.PointCut
end
