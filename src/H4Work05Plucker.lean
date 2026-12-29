import H4SeedGrComparison
import H4Segre

/-! # 正規化した最大小行列式による射影座標

小行列式の比を局所座標とし、一行だけを置き換えた小行列式で
グラフを復元する。試験スキームに既約性や被約性を要求しない。
-/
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

def replaceRow (e : Gr.Index) (i : W) (j : U) : Gr.Index :=
  (Equiv.swap (.inl j) (.inr i)).trans e

theorem recover_entry (e : Gr.Index) (x : Y ⟶ chart) (i : W) (j : U) :
    (rows (replaceRow e i j) (frame e x)).det = (coords.map x.appTop.hom) i j := by
  let r := (coords.map x.appTop.hom) i
  have h : rows (replaceRow e i j) (frame e x) = (1 : Matrix U U Γ(Y, ⊤)).updateRow j r := by
    ext a b
    by_cases ha : a = j
    · subst a
      rw [Matrix.updateRow_self]
      change frame e x (e (Equiv.swap (.inl j) (.inr i) (.inl j))) b = _
      rw [Equiv.swap_apply_left,frame_eq,Matrix.submatrix_apply,e.symm_apply_apply]
      rfl
    · rw [Matrix.updateRow_ne ha]
      change frame e x (e (Equiv.swap (.inl j) (.inr i) (.inl a))) b = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using ha) (by simp)]
      exact congrArg (fun A : Matrix U U Γ(Y, ⊤) => A a b) (rows_self e x)
  rw [h,← Matrix.cramer_transpose_apply,transpose_one,Matrix.cramer_one]; rfl

def entry (e : Gr.Index) (x : Y ⟶ chart) (l : Fin (m+1)) :=
  (rows (code.symm l) (frame e x)).det

theorem pivot (e : Gr.Index) (x : Y ⟶ chart) : entry code e x (code e) = 1 := by
  rw [entry,Equiv.symm_apply_apply,rows_self,det_one]

abbrev pChart (k : Type) [Field k] (e : Gr.Index) := Spec (.of (Segre.RingAt k (code e)))
abbrev pInc (k : Type) [Field k] (e : Gr.Index) := Segre.chart k (code e)

def localPoint (e : Gr.Index) (s : Y ⟶ Spec (.of k)) (x : Y ⟶ chart) :
    Y ⟶ pChart code k e := Segre.make s _ (pivot code e x)

theorem local_coord (e : Gr.Index) (s : Y ⟶ Spec (.of k)) (x : Y ⟶ chart)
    (v : Z ⟶ Y) (l : Fin (m+1)) :
    Segre.coord (v ≫ localPoint code e s x) l = entry code e (v ≫ x) l := by
  rw [Segre.coord_comp,localPoint,Segre.coord_make,entry,entry,frame_comp]
  change v.appTop.hom (Matrix.det _) = _
  rw [RingHom.map_det]; rfl

theorem point_over (e : Gr.Index) (s : Y ⟶ Spec (.of k)) (x : Y ⟶ chart) :
    (localPoint code e s x ≫ pInc code k e ≫ projectiveMap k m) = s :=
  Segre.make_base _ _ _

theorem agree {e d : Gr.Index} {x : Y ⟶ chart} {y : Z ⟶ chart}
    {s : Y ⟶ Spec (.of k)} {p : Z ⟶ Spec (.of k)} (v : T ⟶ Y) (w : T ⟶ Z)
    (hs : (v ≫ s) = (w ≫ p)) (h : ((v ≫ x) ≫ ι e) = ((w ≫ y) ≫ ι d)) :
    (v ≫ localPoint code e s x ≫ pInc code k e) =
      (w ≫ localPoint code d p y ≫ pInc code k d) := by
  rw [← Category.assoc,← Category.assoc]
  apply Segre.chart_eq
  · rw [Category.assoc,Category.assoc,point_over,point_over,hs]
  · intro l
    obtain ⟨r,_,hr⟩ := (same_of_eq h).symm
    rw [local_coord,local_coord,local_coord,entry,entry,entry,hr,rows_mul,rows_mul,
      Equiv.symm_apply_apply,rows_self,Matrix.one_mul,det_mul,mul_comm]

variable (s : Y ⟶ Spec (.of k)) (g : Y ⟶ scheme)

abbrev grCover : Y.OpenCover.{0} := data.openCover.pullback₁ g
abbrev toChart (e : Gr.Index) := pullback.snd g (ι e)
def localMap (e : Gr.Index) :=
  localPoint code e ((grCover g).f e ≫ s) (toChart g e) ≫ pInc code k e

theorem compatible (e d : (grCover g).I₀) :
    (pullback.fst ((grCover g).f e) ((grCover g).f d) ≫ localMap code s g e) =
    (pullback.snd _ _ ≫ localMap code s g d) := by
  apply agree
  · rw [← Category.assoc,pullback.condition,Category.assoc]
  · have eq (i : Gr.Index) : (toChart g i ≫ ι i) = ((grCover g).f i ≫ g) := pullback.condition.symm
    rw [Category.assoc,Category.assoc,eq,eq,← Category.assoc,pullback.condition,Category.assoc]

def morphism :=
  Scheme.Cover.glueMorphisms (grCover g) (localMap code s g) (compatible code s g)

theorem restrict (e : Gr.Index) : ((grCover g).f e ≫ morphism code s g) = localMap code s g e :=
  Scheme.Cover.ι_glueMorphisms (grCover g) (localMap code s g) (compatible code s g) e

theorem overBase : (morphism code s g ≫ projectiveMap k m) = s := by
  apply Scheme.Cover.hom_ext (grCover g)
  intro e
  rw [← Category.assoc,restrict,localMap,Category.assoc,point_over]

theorem restrict_any (e : Gr.Index) (v : T ⟶ Y) (x : T ⟶ chart)
    (h : (v ≫ g) = (x ≫ ι e)) :
    (v ≫ morphism code s g) = (localPoint code e (v ≫ s) x ≫ pInc code k e) := by
  let a := pullback.lift v x h
  have hv : (a ≫ (grCover g).f e) = v := pullback.lift_fst ..
  have hx : (a ≫ toChart g e) = x := pullback.lift_snd ..
  have t := agree code (x:=toChart g e) (y:=x) (e:=e) (d:=e)
    (s:=(grCover g).f e ≫ s) (p:=v ≫ s) a (𝟙 T)
    (by rw [← Category.assoc,hv,Category.id_comp]) (by rw [hx,Category.id_comp])
  rw [Category.id_comp] at t
  exact (show (v ≫ morphism code s g) = (a ≫ localMap code s g e) by
    rw [← restrict,← Category.assoc,hv]).trans t

#print axioms recover_entry
#print axioms restrict_any
end H4.Work.T05.Plucker
end
