import H4TowerPlaneShift
import H4TowerPlaneZero
import H4EulerCenter

/-! # 同じ直線束の切断を任意の正則パラメータで動かす
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Bertini
structure Axes (L : Line X) where
  w : Values X
  x : Ix → Values X
  v : Ix → Values X
  hw : L.IsSection w
  hx : ∀ j, L.IsSection (x j)
  hv : ∀ j, L.IsSection (v j)
  quad : ∀ t, (∑ j, x j t * v j t) + w t ^ 2 = 0
  nz : ∀ t, (∀ j, ¬ IsUnit (v j t)) → ∃ j, IsUnit (x j t)

namespace Axes
variable {L : Line X} (A : Axes L)
open Shift
def pull (g : Y ⟶ X) : Axes (L.pull g) where
  w := EulerGeometry.read g A.w
  x j := EulerGeometry.read g (A.x j)
  v j := EulerGeometry.read g (A.v j)
  hw := section_read A.hw g
  hx j := section_read (A.hx j) g
  hv j := section_read (A.hv j) g
  quad t := by
    have h := congrArg (g.stalkMap t).hom (A.quad (g t))
    rw [map_add,map_sum,map_pow,map_zero] at h
    simp only [map_mul] at h
    exact h
  nz t h := by
    obtain ⟨j,hj⟩ := A.nz (g t) (fun j e => h j (e.map (g.stalkMap t).hom))
    exact ⟨j,hj.map (g.stalkMap t).hom⟩

def full : Family X 13 := Fin.append (m:=7) (n:=7) A.x A.v
theorem full_regular : ∀ j, L.IsSection (A.full j) := by
  intro j
  refine Fin.addCases (m:=7) (n:=7) ?_ ?_ j
  · intro l; simpa [full,Fin.append_left] using A.hx l
  · intro l; simpa only [full,Fin.append_right] using A.hv l
theorem full_spans : Spans A.full := by
  intro t
  by_cases h : ∃ j, IsUnit (A.v j t)
  · obtain ⟨j,hj⟩ := h
    exact ⟨j.natAdd 7,by simpa only [full,Fin.append_right] using hj⟩
  push Not at h
  obtain ⟨j,hj⟩ := A.nz t h
  exact ⟨j.castAdd 7,by simpa [full,Fin.append_left] using hj⟩

theorem zero_scheme (p : X ⟶ Spec (.of k)) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X), IsClosedImmersion g ∧
      Spread.IsZeroScheme g (Plane.row A.w A.v) :=
  all_cuts p A.full_regular A.full_spans (row_regular A.w A.v A.hw A.hv)

variable (a : Param → Γ(X,⊤))
def atPoint (t : X) (j : Param) : LocalRing t := X.presheaf.germ ⊤ t trivial (a j)
def sw (t : X) := short (atPoint a t) (A.w t) (fun j => A.x j t)
def sv (j : Ix) (t : X) := long (atPoint a t) (A.w t) (fun j => A.x j t) (fun j => A.v j t) j

private theorem minus {u v : Values X} (hu : L.IsSection u) (hv : L.IsSection v) :
    L.IsSection (fun t => u t - v t) := by
  intro t
  obtain ⟨U,hU,b,hb⟩ := hu t
  obtain ⟨V,hV,c,hc⟩ := hv t
  refine ⟨U ⊓ V,⟨hU,hV⟩,X.presheaf.map (homOfLE inf_le_left).op b -
    X.presheaf.map (homOfLE inf_le_right).op c,fun z hz => ?_⟩
  rw [map_sub,X.presheaf.germ_res_apply,X.presheaf.germ_res_apply,hb,hc]
  exact (sub_mul _ _ _).symm

private theorem times {u : Values X} (hu : L.IsSection u) (b : Γ(X,⊤)) :
    L.IsSection (fun t => u t * globalValue b t) := by
  intro t
  have e : GermAt t (globalValue b) := ⟨⊤,trivial,b,fun _ _ => rfl⟩
  simpa only [mul_comm (globalValue b _),mul_assoc] using (hu t).mul e

theorem sz : L.IsSection (fun t => H4.Tower.Plane.z (m (atPoint a t)) (fun j => A.x j t) 0) :=
  Polar.sum_sections (fun j => times (A.hx j) (m a j 0))
theorem sw_regular : L.IsSection (A.sw a) := minus A.hw (A.sz a)
theorem sv_regular (j : Ix) : L.IsSection (A.sv a j) := by
  have h₁ := Polar.sum_sections (fun l => times (A.hx l) (b a j l - b a l j))
  have h₂ := times (A.sz a) (m a j 0)
  have h₃ := times (A.sw_regular a) (2 * m a j 0)
  have h := minus (A.hv j) (minus (minus h₁ h₂) h₃)
  convert h using 1
  funext t
  simp only [sv,long,H4.Tower.Plane.y,Fin.sum_univ_one,one_mul,atPoint,globalValue,
    m,b,map_mul,map_sub,map_ofNat,sw]
  ring

def turn : Axes L where
  w := A.sw a
  x := A.x
  v := A.sv a
  hw := A.sw_regular a
  hx := A.hx
  hv := A.sv_regular a
  quad t := Shift.quad (atPoint a t) (A.w t) (fun j => A.x j t) (fun j => A.v j t) (A.quad t)
  nz t := Shift.nonzero (atPoint a t) (A.w t) (fun j => A.x j t) (fun j => A.v j t)
    (A.quad t) (A.nz t)
end Axes

#print axioms Axes.zero_scheme
#print axioms Axes.turn
end H4.Stacks433.Plane
end
