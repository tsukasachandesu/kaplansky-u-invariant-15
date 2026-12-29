import ConeRing

/-! Parameterize each linear space by independent vectors. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial Submodule QuadraticMap
open scoped Pointwise
variable {F A B α σ : Type} [Field F] [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] [Fintype α] (w : α → σ → F)

def vec (x : α → A) : σ → A := fun i => ∑ j, w j i • x j

theorem vec_map (f : A →ₐ[F] B) (x : α → A) : f ∘ vec w x = vec w (f ∘ x) := by
  ext i
  simp [vec]

theorem vec_mem (x : α → A) (i : σ) : vec w x i ∈ span F (Set.range x) :=
  Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self j)))

variable [Fintype σ] [DecidableEq σ]

theorem vec_span (hw : LinearIndependent F w) (x : α → A) :
    span F (Set.range (vec w x)) = span F (Set.range x) := by
  classical
  apply le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr (vec_mem w x)))
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨l,hl⟩ := (Fintype.linearCombination F w).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hw.fintypeLinearCombination_injective)
  let c := fun i => l (Pi.single i 1) j
  have hc (k : α) : ∑ i, c i * w k i = if j = k then 1 else 0 := by
    have he : l (w k) = Pi.single k 1 := by
      have ht := DFunLike.congr_fun hl (Pi.single k 1)
      have h0 : Fintype.linearCombination F w (Pi.single k 1) = w k := by
        simp [Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
      simpa only [LinearMap.comp_apply,h0,LinearMap.id_apply] using ht
    have hsum : ∑ i, w k i • (Pi.single i 1 : σ → F) = w k := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    have hi := congrFun (congrArg l hsum) j
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,
      Pi.single_apply] at hi
    simpa only [c,mul_comm (w k _)] using hi
  have hs : (∑ i, c i • vec w x i) = x j := by
    simp only [vec,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,hc]
    simp [ite_smul]
  rw [← hs]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (subset_span (Set.mem_range_self i)))

def restrictDilation (hw : LinearIndependent F w) {x : α → A} (D : Dilation F x) :
    Dilation F (vec w x) where
  toAlgHom := D.toAlgHom
  coord i := D.linear (vec_mem w x i)
  generates := by
    rw [← Algebra.adjoin_span, vec_span w hw,Algebra.adjoin_span,D.generates]

variable (a : σ → F)

def equation := diagonal a (MvPolynomial α F) (vec w X)

theorem equation_hom : (equation w a).IsHomogeneous 2 := by
  have hv (i : σ) : (vec w (X : α → MvPolynomial α F) i).IsHomogeneous 1 := by
    simp only [vec,Algebra.smul_def,algebraMap_eq]
    exact IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
  simp only [equation,diagonal,weightedSumSquares_apply,smul_eq_mul,algebraMap_eq]
  exact IsHomogeneous.sum _ _ _ fun i _ => ((hv i).mul (hv i)).C_mul (a i)

def point : σ → RingOf (equation w a) := vec w (quot (equation w a) ∘ X)

theorem point_null : diagonal a _ (point w a) = 0 := by
  have h := rel (equation w a)
  rw [show equation w a = diagonal a _ (vec w X) from rfl, diagonal_map,vec_map] at h
  exact h

def pointDilation (hw : LinearIndependent F w) : Dilation F (point w a) :=
  restrictDilation w hw (dilation (equation_hom w a))

theorem var_linear (hw : LinearIndependent F w) (i : α) :
    quot (equation w a) (X i) ∈ Dilation.layer F (point w a) 1 := by
  rw [Dilation.layer,pow_one,point,vec_span w hw]
  exact subset_span (Set.mem_range_self (f := quot (equation w a) ∘ X) i)

#print axioms pointDilation
#print axioms point_null
end Kap15.Moving.Cone
end

