import H4SeedGrCharts

/-!
# Gr(6,15) の貼り合わせ

二つの標準座標の重なりは pivot の行列式の主開集合。
三重の重なりでは同じ平面の正規化の一意性から cocycle を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.Generic.IncidenceChart.Gr
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {Y : Scheme.{0}} {e d k : Index} {x y : Y ⟶ chart}

abbrev incl (e d : Index) := (overlap e d).ι

def Rel.factor (h : Rel e x d y) : Y ⟶ (overlap e d).toScheme :=
  IsOpenImmersion.lift (incl e d) x h.range

theorem Rel.fac (h : Rel e x d y) : (h.factor ≫ incl e d) = x :=
  IsOpenImmersion.lift_fac ..

instance diag_iso (e : Index) : IsIso (incl e e) := by
  let h := Rel.refl e (𝟙 chart)
  exact ⟨h.factor, (cancel_mono (incl e e)).mp (by rw [Category.assoc,h.fac]; simp), h.fac⟩

def trans (e d : Index) : (overlap e d).toScheme ⟶ (overlap d e).toScheme :=
  (in_overlap e d).choose_spec.symm.factor

theorem trans_rel (e d : Index) : Rel e (incl e d) d (trans e d ≫ incl d e) := by
  rw [trans,Rel.fac]
  exact (in_overlap e d).choose_spec

abbrev triple (e d k : Index) := pullback (incl e d) (incl e k)
abbrev ref (e d k : Index) : triple e d k ⟶ chart :=
  pullback.fst _ _ ≫ incl e d

theorem tri_rel (e d k : Index) :
    Rel d (pullback.fst (incl e d) (incl e k) ≫ trans e d ≫ incl d e)
      k (pullback.snd (incl e d) (incl e k) ≫ trans e k ≫ incl k e) := by
  have h := (trans_rel e d).comp (pullback.fst (incl e d) (incl e k))
  rw [pullback.condition] at h
  exact h.symm.trans ((trans_rel e k).comp _)

def rotate (e d k : Index) : triple e d k ⟶ triple d k e :=
  pullback.lift (tri_rel e d k).factor (pullback.fst _ _ ≫ trans e d)
    (by rw [Rel.fac,Category.assoc])

theorem rotate_rel (e d k : Index) :
    Rel e (ref e d k) d (rotate e d k ≫ ref d k e) := by
  rw [ref,ref,← Category.assoc,rotate,pullback.lift_fst,Rel.fac]
  exact (trans_rel e d).comp _

theorem rotate_three (e d k : Index) :
    (rotate e d k ≫ rotate d k e ≫ rotate k e d) = 𝟙 _ := by
  have h := (rotate_rel e d k).trans ((rotate_rel d k e).comp (rotate e d k))
  have w := h.trans ((rotate_rel k e d).comp (rotate d k e) |>.comp (rotate e d k))
  apply (cancel_mono (ref e d k)).mp
  rw [Category.id_comp,Category.assoc,Category.assoc]
  exact w.eq.symm

def data : Scheme.GlueData.{0} where
  J := Index
  U _ := chart
  V i := (overlap i.1 i.2).toScheme
  f := incl
  f_id := diag_iso
  t := trans
  t_id e := by
    apply (cancel_mono (incl e e)).mp
    rw [Category.id_comp]
    exact (trans_rel e e).eq.symm
  t' := rotate
  t_fac e d k := pullback.lift_snd ..
  cocycle := rotate_three
  f_open _ _ := inferInstance

abbrev scheme := data.glued
abbrev ι (e : Index) : chart ⟶ scheme := data.ι e

theorem same_of_eq (h : (x ≫ ι e) = (y ≫ ι d)) : Rel e x d y := by
  have sq : IsPullback (incl e d) (trans e d ≫ incl d e) (ι e) (ι d) :=
    ⟨⟨(data.glue_condition e d).symm.trans (Category.assoc _ _ _).symm⟩,
      ⟨data.vPullbackConeIsLimit e d⟩⟩
  have a := (trans_rel e d).comp (sq.lift x y h)
  rwa [sq.lift_fst,sq.lift_snd] at a

theorem eq_of_same (h : Rel e x d y) : (x ≫ ι e) = (y ≫ ι d) := by
  have a := (trans_rel e d).comp h.factor
  rw [h.fac] at a
  have b := (h.symm.trans a).eq
  have w : (trans e d ≫ incl d e ≫ ι d) = (incl e d ≫ ι e) := data.glue_condition e d
  rw [b,Category.assoc,Category.assoc,w,← Category.assoc,h.fac]

#print axioms same_of_eq
#print axioms eq_of_same
end H4.Generic.IncidenceChart.Gr
end
