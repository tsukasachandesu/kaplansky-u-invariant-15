import H4TowerPlaneAxes
import H4A3Coordinates

/-! # 一つの可逆な座標で全切断を同時に正規化する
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

/-- Use the same coordinate chart as `Homogeneous.realize_locally`, but
normalize all sections by one pivot after mapping an arbitrary scheme into it. -/
theorem normalize_over {L : Line X} {b : Values X} (hb : L.IsSection b)
    {y : X} (hy : IsUnit (b y)) :
    ∃ U : X.Opens, y ∈ U ∧ ∀ ⦃T : Scheme.{0}⦄ (r : T ⟶ X), (∀ t, r t ∈ U) →
      (∀ t, IsUnit (EulerGeometry.read r b t)) ∧
      ∀ (s : Values X), L.IsSection s → ∃ a : Γ(T,⊤),
        ∀ t, EulerGeometry.read r s t = EulerGeometry.read r b t * globalValue a t := by
  obtain ⟨d,hd⟩ := coordinates L hb
  let U := X.basicOpen (d.coord y)
  have hU : y ∈ U := (X.mem_basicOpen _ y (L.mem y)).mpr (by
    rw [hd]
    exact hy.mul (Units.isUnit _))
  refine ⟨U,hU,?_⟩
  intro T r h
  have e : ⊤ ≤ r ⁻¹ᵁ L.chart y := fun t _ => X.basicOpen_le (d.coord y) (h t)
  let g := r.appLE (L.chart y) ⊤ e
  have at_g (u : Γ(X,L.chart y)) (t : T) :
      globalValue (g u) t =
        (r.stalkMap t).hom (X.presheaf.germ _ (r t) (e (show t ∈ (⊤ : T.Opens) from trivial)) u) := by
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact T.presheaf.germ_res_apply (homOfLE e) t trivial _
  have hu : IsUnit (g (d.coord y)) := by
    apply T.toRingedSpace.isUnit_of_isUnit_germ
    intro t _
    change IsUnit (globalValue (g _) t)
    rw [at_g]
    exact ((X.mem_basicOpen (d.coord y) (r t) (e (show t ∈ (⊤ : T.Opens) from trivial))).mp
      (h t)).map _
  obtain ⟨c,hc⟩ := hu
  have u (t : T) : IsUnit (EulerGeometry.read r b t) := by
    have f := (X.mem_basicOpen (d.coord y) (r t) (e (show t ∈ (⊤ : T.Opens) from trivial))).mp (h t)
    erw [hd y (r t) (e (show t ∈ (⊤ : T.Opens) from trivial))] at f
    exact (isUnit_of_mul_isUnit_left f).map (r.stalkMap t).hom
  refine ⟨u,?_⟩
  intro s hs
  obtain ⟨a,ha⟩ := coordinates L hs
  refine ⟨g (a.coord y) * ↑c⁻¹,fun t => ?_⟩
  let h' : Γ(T,⊤) →+* LocalRing t := (T.presheaf.germ ⊤ t trivial).hom
  have cross : EulerGeometry.read r s t * globalValue (g (d.coord y)) t =
      EulerGeometry.read r b t * globalValue (g (a.coord y)) t := by
    rw [at_g,at_g,hd,ha,map_mul,map_mul]
    unfold EulerGeometry.read
    ring
  change EulerGeometry.read r s t * h' (g (d.coord y)) =
    EulerGeometry.read r b t * h' (g (a.coord y)) at cross
  change EulerGeometry.read r s t = EulerGeometry.read r b t * h' (g (a.coord y) * ↑c⁻¹)
  rw [map_mul,← mul_assoc,← cross,← hc,mul_assoc,← map_mul,c.mul_inv,map_one,mul_one]

#print axioms normalize_over
end H4.Stacks433.Plane
end
