import H4Work05Plucker

/-! # 射影座標が単元の開集合でグラフを復元する -/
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

variable [CharZero k]

def coeff (e : Gr.Index) (z : T ⟶ pChart code k e) : Matrix W U Γ(T, ⊤) :=
  Matrix.of fun i j => Segre.coord z (code (replaceRow e i j))

def scalarAt (e : Gr.Index) (z : T ⟶ pChart code k e) :=
  z ≫ pInc code k e ≫ projectiveMap k m

def graphAt (e : Gr.Index) (z : T ⟶ pChart code k e) : T ⟶ chart :=
  vector (scalarAt code e z ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ k))) (coeff code e z)

theorem graphAt_comp (e : Gr.Index) (z : T ⟶ pChart code k e) (v : Z ⟶ T) :
    graphAt code e (v ≫ z) = (v ≫ graphAt code e z) := by
  apply AffineSpace.hom_ext
  · apply Segre.read_mono; exact Subsingleton.elim _ _
  · rintro ⟨i,j⟩
    have val (A : Scheme.{0}) (u : A ⟶ pChart code k e) :
        (graphAt code e u).appTop.hom (AffineSpace.coord base (i,j)) =
        Segre.coord u (code (replaceRow e i j)) :=
      AffineSpace.homOfVector_appTop_coord _ (fun ij : W × U => coeff code e u ij.1 ij.2) (i,j)
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
    exact (val Z _).trans ((Segre.coord_comp _ _ _).trans (congrArg v.appTop.hom (val T z).symm))

theorem graphAt_local (e : Gr.Index) (s : Y ⟶ Spec (.of k)) (x : Y ⟶ chart) :
    graphAt code e (localPoint code e s x) = x := by
  apply AffineSpace.hom_ext
  · apply Segre.read_mono; exact Subsingleton.elim _ _
  · rintro ⟨i,j⟩
    have a := AffineSpace.homOfVector_appTop_coord
      (scalarAt code e (localPoint code e s x) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ k)))
      (fun ij : W × U => coeff code e (localPoint code e s x) ij.1 ij.2) (i,j)
    refine a.trans ?_
    change Segre.coord (localPoint code e s x) (code (replaceRow e i j)) = _
    rw [localPoint,Segre.coord_make,entry,Equiv.symm_apply_apply,recover_entry]
    rfl

variable (s : Y ⟶ Spec (.of k)) (g : Y ⟶ scheme)

theorem recover_local (d e : Gr.Index) (v : T ⟶ Y) (x : T ⟶ chart) (z : T ⟶ pChart code k e)
    (h : (v ≫ g) = (x ≫ ι d)) (a : (v ≫ morphism code s g) = (z ≫ pInc code k e)) :
    (v ≫ g) = (graphAt code e z ≫ ι e) := by
  have b := (restrict_any code s g d v x h).symm.trans a
  have u := Segre.transition _ _ b (code d)
  rw [Segre.coord_self,localPoint,Segre.coord_make,entry,Equiv.symm_apply_apply] at u
  obtain ⟨y,hy⟩ := change_basis (e:=d) (x:=x) e (IsUnit.of_mul_eq_one _ u.symm)
  have hg := h.trans (eq_of_same hy)
  have eq : z = localPoint code e (v ≫ s) y :=
    (cancel_mono (pInc code k e)).mp (a.symm.trans (restrict_any code s g e v y hg))
  rw [eq,graphAt_local,hg]

theorem recover (e : Gr.Index) (v : T ⟶ Y) (z : T ⟶ pChart code k e)
    (a : (v ≫ morphism code s g) = (z ≫ pInc code k e)) :
    (v ≫ g) = (graphAt code e z ≫ ι e) := by
  let c : T.OpenCover.{0} := data.openCover.pullback₁ (v ≫ g)
  apply Scheme.Cover.hom_ext c
  intro d
  rw [← Category.assoc,← Category.assoc,← graphAt_comp]
  apply recover_local code s g d e _ (pullback.snd (v ≫ g) (ι d))
  · rw [Category.assoc]; exact pullback.condition
  · rw [Category.assoc,a,Category.assoc]

#print axioms recover
end H4.Work.T05.Plucker
end
