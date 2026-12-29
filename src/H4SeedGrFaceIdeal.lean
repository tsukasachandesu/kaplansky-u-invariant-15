import H4SeedGrFaceDivisor
import H4LogPrime

/-! # 最後の係数が旗の埋め込みの茎の核を生成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 770000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

namespace Faces
open Scheme.IdealSheafData

section
variable {X D : Scheme.{0}} (k : D ⟶ X) [IsClosedImmersion k] (f : Γ(X, ⊤))

/-- 大域切断が定める零点の普遍性からイデアル層を求める。 -/
theorem ker_eq (hk : k.appTop.hom f = 0)
    (rep : ∀ {T : Scheme.{0}} (u : T ⟶ X), u.appTop.hom f = 0 →
      ∃! v : T ⟶ D, (v ≫ k) = u) : k.ker = ofIdealTop (Ideal.span {f}) := by
  let J := ofIdealTop (X:=X) (Ideal.span {f})
  let g := J.subschemeι
  have hz : g.appTop.hom f = 0 := by
    apply J.subscheme.IsSheaf.section_ext
    intro x _
    obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset (U:=⊤) (x:=g x) trivial
    let e := homOfLE (show U ≤ ⊤ from le_top)
    have mem : (X.presheaf.map e.op).hom f ∈ J.ideal ⟨U,hU⟩ :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton f))
    have hg : g.ker = J := J.ker_subschemeι
    rw [← hg] at mem
    have zero := RingHom.mem_ker.mp (g.ideal_ker_le _ mem)
    refine ⟨g ⁻¹ᵁ U,le_top,hx,?_⟩
    rw [map_zero]
    exact (congrArg (fun l => CommRingCat.Hom.hom l f) (g.naturality e.op)).symm.trans zero
  obtain ⟨v,hv,_⟩ := rep g hz
  apply le_antisymm
  · have h := v.le_ker_comp k
    rw [hv,show g.ker = J from J.ker_subschemeι] at h
    exact h
  · intro U
    rw [k.ker_apply,ofIdealTop_ideal,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem]
    apply RingHom.mem_ker.mpr
    let e := homOfLE (show U.1 ≤ ⊤ from le_top)
    have eq := congrArg (fun l => CommRingCat.Hom.hom l f) (k.naturality e.op)
    rw [CommRingCat.hom_comp,RingHom.comp_apply,CommRingCat.hom_comp,RingHom.comp_apply] at eq
    exact eq.trans ((congrArg _ hk).trans (map_zero _))

theorem kernel [IsIntegral D] (hk : k.appTop.hom f = 0)
    (rep : ∀ {T : Scheme.{0}} (u : T ⟶ X), u.appTop.hom f = 0 →
      ∃! v : T ⟶ D, (v ≫ k) = u) (y : D) :
    RingHom.ker (k.stalkMap y).hom = Ideal.span {X.presheaf.germ ⊤ (k y) trivial f} := by
  obtain ⟨U,hU,hy,-⟩ := exists_isAffineOpen_mem_and_subset (U:=⊤) (x:=k y) trivial
  rw [ker_germ k y ⟨U,hU⟩ hy,ker_eq k f hk rep,ofIdealTop_ideal,
    Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun a => Ideal.span {a})
    (X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) _ hy f)
end

def eqn (d : ℕ) (y : A z d) : LocalRing (attach z d y) :=
  (A z (d+1)).presheaf.germ ⊤ _ trivial (AffineSpace.coord z.Y (Fin.last d))

theorem face_kernel (d : ℕ) (y : A z d) :
    RingHom.ker ((attach z d).stalkMap y).hom = Ideal.span {eqn z d y} := by
  have := (rank z d).integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (proj z d)
  exact kernel (attach z d) _ (attach_last z d) (represents z d) y

#print axioms face_kernel
end Faces
end H4.Work.T05.OnFiber.Compactification
end
