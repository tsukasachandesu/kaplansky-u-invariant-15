import H4SeedModel
import H4OG

/-!
# Kap15 の係数に対する OGr の体値点

一般対角形式の適合基底を忘れる写像の像はすべての拡大体上で
H4.Orthogonal.V の全体。基礎体上に有理点があるとは仮定しない。
-/
noncomputable section
open AlgebraicGeometry Kap15 Matrix Module QuadraticMap H4.Orthogonal
namespace H4.Generic.Cycles.Diagonal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F]

def first (i : Fin 6) : I := ⟨i.val,by omega⟩

def plane (g : Mat F) : Submodule F (I → F) :=
  Submodule.span F (Set.range (g.col ∘ first))

theorem dim {g : Mat F} (h : IsUnit g.det) : finrank F (plane g) = 6 := by
  have li := Matrix.linearIndependent_cols_iff_isUnit.mpr (g.isUnit_iff_isUnit_det.mpr h)
  have inj : Function.Injective first := fun _ _ e => Fin.ext (congrArg (fun z : I => z.val) e)
  exact (finrank_span_eq_card (li.comp first inj)).trans (Fintype.card_fin _)

abbrev form (x : K₀ →+* F) : Form F 15 := weightedSumSquares F (coeff x)

theorem polar_col (x : K₀ →+* F) (g : Mat F) (i j : I) :
    polar (form x) (g.col i) (g.col j) = 2 * gram (x ∘ coeff₀) g i j := by
  rw [gram,Matrix.mul_apply]
  simp only [polar,form,weightedSumSquares_apply,smul_eq_mul,Pi.add_apply,
    ← Finset.sum_sub_distrib,Matrix.mul_diagonal,
    transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change x (coeff₀ k) * ((g k i + g k j) * (g k i + g k j)) -
    x (coeff₀ k) * (g k i * g k i) - x (coeff₀ k) * (g k j * g k j) =
      2 * (g k i * x (coeff₀ k) * g k j)
  ring

theorem Adapted.isotropic {x : K₀ →+* F} {g t : Mat F} (h : Adapted x g t)
    (v : I → F) (hv : v ∈ plane g) : form x v = 0 := by
  have := charZero_stage x
  have eq : (form x).polarBilin v v ∈ (⊥ : Submodule F F) := by
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ _ ?_ v v hv hv
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    change polar (form x) (g.col (first i)) (g.col (first j)) = 0
    rw [polar_col,h.zero _ _ i.isLt j.isLt,mul_zero]
  change polar (form x) v v = 0 at eq
  rw [polar_self,two_smul,← two_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

def Adapted.point {x : K₀ →+* F} {g t : Mat F} (h : Adapted x g t) : V (form x) :=
  ⟨plane g,dim h.basis,h.isotropic⟩

private theorem matrix_of_plane (W : Submodule F (I → F)) (hw : finrank F W = 6) :
    ∃ g : Mat F, IsUnit g.det ∧ plane g = W := by
  let p := plane (1 : Mat F)
  let e : p ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ ((dim (g:=1) (by simp)).trans hw.symm)
  obtain ⟨a,ha⟩ := Submodule.exists_linearEquiv_restrict_eq e
  let g : Mat F := Matrix.of fun i j => a ((1 : Mat F).col j) i
  have hg : g.col = a ∘ (1 : Mat F).col := rfl
  have hu : IsUnit g.det := by
    rw [← g.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit,hg]
    exact (Matrix.linearIndependent_cols_iff_isUnit.mpr (isUnit_one (M := Mat F))).map'
      a.toLinearMap (LinearMap.ker_eq_bot.mpr a.injective)
  refine ⟨g,hu,Submodule.eq_of_le_of_finrank_eq ?_ ((dim hu).trans hw.symm)⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let z : p := ⟨(1 : Mat F).col (first i),Submodule.subset_span ⟨i,rfl⟩⟩
  change a z.val ∈ W
  rw [← ha z]
  exact (e z).property

theorem exists_adapted {x : K₀ →+* F} (W : V (form x)) :
    ∃ g : Mat F, Adapted x g 1 ∧ plane g = W.U := by
  have := charZero_stage x
  obtain ⟨g,hu,he⟩ := matrix_of_plane W.U W.dim
  have mem (i : I) (hi : i.val < 6) : g.col i ∈ W.U := by
    rw [← he]
    exact Submodule.subset_span ⟨⟨i.val,hi⟩,rfl⟩
  refine ⟨g,⟨hu,⟨fun i j hj => by simp [hj.ne'],fun i => by simp⟩,?_⟩,he⟩
  intro i j hi hj
  have hz := polar_col x g i j
  rw [polar,W.iso _ (W.U.add_mem (mem i hi) (mem j hj)),W.iso _ (mem i hi),
    W.iso _ (mem j hj),sub_zero,sub_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (by norm_num)

/-- 任意の拡大体の任意の全等方 6 平面に、局所化環 L の点がある。 -/
theorem covers :
    ∃ (x : K₀ →+* L) (G T : Mat L), Adapted x G T ∧
      ∀ (F : Type) [Field F] (y : K₀ →+* F) (W : V (form y)),
        ∃ u : L →+* F, u.comp x = y ∧ plane (u.mapMatrix G) = W.U := by
  obtain ⟨x,G,T,h,r⟩ := represents
  refine ⟨x,G,T,h,?_⟩
  intro F _ y W
  obtain ⟨g,hg,e⟩ := exists_adapted W
  obtain ⟨u,⟨hu,he,_⟩,_⟩ := r F y g 1 hg
  exact ⟨u,hu,by rw [he,e]⟩

#print axioms Adapted.point
#print axioms covers
end H4.Generic.Cycles.Diagonal
end
