import H4EulerSections
import H4SurfaceRestriction
import H4Work06ToddSquare

/-! # 平坦な前埋め込みによる超平面の冪と平坦引き戻しの制限 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.Work.T06 H4.Generic.Cycles.Low
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
variable {j : V ⟶ P} {u : Y ⟶ X} [IsPreimmersion u] [Flat u]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

theorem flat_open [IsPreimmersion j] [Flat j] [IsLocallyNoetherian P] [IsLocallyNoetherian V]
    {f : X ⟶ P} {g : Y ⟶ V} [Smooth f] [Smooth g]
    [GeometricallyIntegral f] [GeometricallyIntegral g] (w : u ≫ₘ f = g ≫ₘ j)
    (m : ℤ) (z : CH P m) :
    openChow u m (flatPull f m z) = flatPull g m (openChow j m z) := by
  suffices (openChow u m).comp (flatPull f m) = (flatPull g m).comp (openChow j m)
      from DFunLike.congr_fun this z
  apply ext_prime
  intro x
  have e (t : Y) : f (u t) = j (g t) := congrArg (fun h : Y ⟶ P => h t) w
  simp only [AddMonoidHom.comp_apply,flatPull_prime]
  by_cases hx : x ∈ Set.range j
  · obtain ⟨v,rfl⟩ := hx
    have eq : u (Flag.liftPoint g v) = Flag.liftPoint f (j v) := by
      have le : u (Flag.liftPoint g v) ≤ Flag.liftPoint f (j v) :=
        (Flag.le_lift _ _ _).mpr (by rw [e,Flag.projection])
      obtain ⟨y,hy⟩ := generalization_mem u le
      have h : g y = v := j.injective (by rw [← e,hy,Flag.projection])
      refine (Specializes.antisymm le ?_).eq.symm
      rw [← hy]
      exact ((Flag.le_lift _ _ _).mpr h.le).map u.continuous
    rw [← eq,openChow_prime,openChow_prime,flatPull_prime]
  · have hz : Flag.liftPoint f x ∉ Set.range u := by
      rintro ⟨y,hy⟩
      exact hx ⟨g y,by rw [← e,hy,Flag.projection]⟩
    rw [openChow_boundary _ _ hz,openChow_boundary _ _ hx,map_zero]

variable [Infinite k] [Infinite K]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] {q : Y ⟶ Spec (.of K)} [LocallyOfFiniteType q]

theorem first_open (u : Y ⟶ X) [IsPreimmersion u] [Flat u] (a : QuasiProjective p)
    (b : QuasiProjective q) (l : Line X) (m : ℤ) (z : CH X m) :
    openChow u m (first l a m z) = first (l.pull u) b m (openChow u m z) := by
  have e : Work.T04.first ((frames l).pull u) m b = first (l.pull u) b m := by
    apply ext_prime
    intro y
    unfold first
    rw [Work.T04.first_prime,Work.T04.first_prime]
    have ch : Cycles.Frames.FrameChange (frames (l.pull u)) ((frames l).pull u) := by
      refine ⟨fun _ => 1,?_⟩
      intro x y h
      rw [pulled_ratio,Units.val_one,Units.val_one,map_one,mul_one]
    exact Cycles.Frames.firstPrime_invariant _ ch m y
  rw [← e]
  exact Work.T04.cap_restrict u (frames l) m (Work.T04.kills a _ _) z

theorem power_open (u : Y ⟶ X) [IsPreimmersion u] [Flat u] (a : QuasiProjective p)
    (b : QuasiProjective q) (l : Line X) (m : ℤ) (n : ℕ) (z : CH X m) :
    openChow u m ((first l a m ^ n) z) = (first (l.pull u) b m ^ n) (openChow u m z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (first_open u a b l m _).trans (congrArg (first (l.pull u) b m) ih)

#print axioms flat_open
#print axioms power_open

end H4.Stacks433.EulerGeometry.Spread
end
