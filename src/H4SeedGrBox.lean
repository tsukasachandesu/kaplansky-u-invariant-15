import H4ProjectiveCharts
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # 相対アフィン 15 空間の射影座標 [1:v] -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM
namespace H4.Work.T05.OnFiber.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{0}} {k : Type} [Field k] (s : Y ⟶ Spec (.of k))

abbrev A (Y : Scheme.{0}) := 𝔸(Fin 15; Y)
abbrev p (Y : Scheme.{0}) : A Y ⟶ Y := 𝔸(Fin 15; Y) ↘ Y
abbrev C (k : Type) [Field k] := Spec (.of (Segre.RingAt (m:=15) k (0 : Fin 16)))
abbrev ι (k : Type) [Field k] : C k ⟶ projectiveSpace k 15 := Segre.chart (m:=15) k 0
abbrev D := pullback s (ι k ≫ projectiveMap k 15)
abbrev B := pullback s (projectiveMap k 15)
abbrev base : B s ⟶ Y := pullback.fst _ _
abbrev left : D s ⟶ Y := pullback.fst _ _
abbrev right : D s ⟶ C k := pullback.snd _ _

def vec (Y : Scheme.{0}) : Fin 16 → Γ(A Y, ⊤) := Fin.cons 1 (AffineSpace.coord Y)
theorem head (Y : Scheme.{0}) : vec Y 0 = 1 := Fin.cons_zero ..
def point : A Y ⟶ C k := Segre.make (m:=15) (i:=0) (p Y ≫ s) (vec Y) (head Y)
def tab : A Y ⟶ D s := pullback.lift (p Y) (point s) (Segre.make_base (m:=15) (i:=0) (p Y ≫ s) (vec Y) (head Y)).symm

def back : D s ⟶ A Y :=
  AffineSpace.homOfVector (left s) (fun j : Fin 15 => Segre.coord (m:=15) (k:=k) (i:=0) (right s) j.succ)

theorem recover : (tab s ≫ back s) = 𝟙 _ := by
  have hl : (tab s ≫ left s) = p Y := pullback.lift_fst ..
  have hr : (tab s ≫ right s) = point s := pullback.lift_snd ..
  apply AffineSpace.hom_ext
  · rw [Category.id_comp,Category.assoc,back,AffineSpace.homOfVector_over,hl]
  · intro j
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,back,
      AffineSpace.homOfVector_appTop_coord,← Segre.coord_comp,hr,point,Segre.coord_make,
      Scheme.Hom.id_appTop,vec,Fin.cons_succ]
    rfl

def patch : D s ⟶ B s :=
  pullback.lift (left s) (right s ≫ ι k) (by rw [Category.assoc]; exact pullback.condition)

theorem patch_open : IsOpenImmersion (patch s) := by
  have outer : IsPullback (patch s ≫ base s) (right s) s (ι k ≫ projectiveMap k 15) := by
    rw [show (patch s ≫ base s) = left s from pullback.lift_fst ..]
    exact IsPullback.of_hasPullback _ _
  have sq : IsPullback (patch s) (right s) (pullback.snd s (projectiveMap k 15)) (ι k) :=
    outer.of_right (pullback.lift_snd ..) (IsPullback.of_hasPullback s (projectiveMap k 15))
  exact MorphismProperty.of_isPullback sq.flip (inferInstanceAs (IsOpenImmersion (ι k)))

def affine : A Y ⟶ B s := tab s ≫ patch s

theorem affine_base : (affine s ≫ base s) = p Y := by
  rw [affine,Category.assoc,base,patch,pullback.lift_fst,left,tab,pullback.lift_fst]

instance immerses : IsImmersion (affine s) := by
  have : IsImmersion (tab s ≫ back s) := by rw [recover]; infer_instance
  have := IsImmersion.of_comp (tab s) (back s)
  have := patch_open s
  unfold affine
  infer_instance

instance proper : IsProper (base s) := by
  have := properProjectiveMap k 15
  unfold base
  infer_instance

#print axioms immerses
end H4.Work.T05.OnFiber.Box
end
