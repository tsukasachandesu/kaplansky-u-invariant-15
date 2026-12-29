import H4LinesFromGr
import H4Work05SpanFlat

/-! # 六本の射影に沿って同じ Euler 関係式を引き戻す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.Rays
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Work.T05.OnFiber H4.Stacks433.Two

private theorem gi_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Smooth f] [GeometricallyIntegral f] [LocallyOfFiniteType g] [QuasiCompact g]
    [GeometricallyIntegral g] : GeometricallyIntegral (f ≫ₘ g) := by
  have s : Surjective (𝟙 X ≫ₘ f) := by
    rw [Category.id_comp]
    exact ⟨fun x => ⟨_,Flag.projection f x⟩⟩
  simpa only [Category.id_comp] using Compactification.open_step (𝟙 X) f g s

attribute [local instance] smooth_root

theorem gi_root (n : ℕ) : GeometricallyIntegral (root n) := by
  induction n with
  | zero =>
    change GeometricallyIntegral (𝟙 Gr.scheme)
    constructor
    intro K _ g T f t pb
    have : IsIso t := pb.isIso_snd_of_isIso
    exact IsIntegral.of_isIso (inv t)
  | succ n ih => exact gi_comp (crossed B (tower n)).f (root n)

attribute [local instance] gi_root

theorem ray_properties (n : ℕ) (i : Fin n) :
    ray n i ≫ₘ B.f = root n ∧ Smooth (ray n i) ∧ GeometricallyIntegral (ray n i) ∧
      QuasiCompact (ray n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change firstRay n ≫ₘ B.f = prev n ≫ₘ root n ∧ Smooth (firstRay n) ∧
        GeometricallyIntegral (firstRay n) ∧ QuasiCompact (firstRay n)
      have pb := across_square B (tower n)
      exact ⟨pb.w,MorphismProperty.of_isPullback pb.flip (smooth_root n),
        MorphismProperty.of_isPullback pb.flip (gi_root n),
        MorphismProperty.of_isPullback pb.flip (inferInstanceAs (QuasiCompact (tower n).f))⟩
    | succ i =>
      obtain ⟨e,a,b,c⟩ := ih i
      have : Smooth (prev n) := inferInstanceAs (Smooth (crossed B (tower n)).f)
      have : GeometricallyIntegral (prev n) :=
        inferInstanceAs (GeometricallyIntegral (crossed B (tower n)).f)
      change (prev n ≫ₘ ray n i) ≫ₘ B.f = prev n ≫ₘ root n ∧ Smooth (prev n ≫ₘ ray n i) ∧
        GeometricallyIntegral (prev n ≫ₘ ray n i) ∧ QuasiCompact (prev n ≫ₘ ray n i)
      exact ⟨by rw [Category.assoc,e],inferInstance,gi_comp _ _,inferInstance⟩

instance ray_sm (n : ℕ) (i : Fin n) : Smooth (ray n i) := (ray_properties n i).2.1
instance ray_gi (n : ℕ) (i : Fin n) : GeometricallyIntegral (ray n i) := (ray_properties n i).2.2.1
instance noeth_B : AlgebraicGeometry.IsNoetherian B.Y := source_noetherian _ B

private theorem flat_twice {X Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian Z] (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    [Smooth f] [Smooth g] [Smooth h] [GeometricallyIntegral f] [GeometricallyIntegral g]
    [GeometricallyIntegral h] (e : f ≫ₘ g = h) (m : ℤ) (x : CH Z m) :
    flatPull f m (flatPull g m x) = flatPull h m x := by
  suffices (flatPull f m).comp (flatPull g m) = flatPull h m from DFunLike.congr_fun this x
  apply ext_prime
  intro z
  rw [AddMonoidHom.comp_apply,flatPull_prime,flatPull_prime,flatPull_prime]
  apply congrArg (prime m)
  have a (t : X) : t ≤ Flag.liftPoint f (Flag.liftPoint g z) ↔ t ≤ Flag.liftPoint h z := by
    rw [Flag.le_lift,Flag.le_lift,Flag.le_lift,← Scheme.Hom.comp_apply,e]
  exact (Specializes.antisymm ((a _).mpr le_rfl) ((a _).mp le_rfl)).eq

theorem pull_flat (n : ℕ) (m : ℤ) (x : CH Gr.scheme m) : pull m n x = flatPull (root n) m x := by
  induction n with
  | zero =>
    suffices (AddMonoidHom.id (CH Gr.scheme m)) = flatPull (root 0) m from DFunLike.congr_fun this x
    apply ext_prime
    intro z
    exact ((flatPull_prime (root 0) m z).trans
      (congrArg (fun t : Gr.scheme => prime m t) (Flag.projection (root 0) z))).symm
  | succ n ih =>
    change pullB (crossed B (tower n)) m (pull m n x) = _
    rw [ih]
    have := source_noetherian _ (crossed B (tower n))
    exact flat_twice (crossed B (tower n)).f (root n) (root (n+1)) rfl m x

theorem ray_pull (n : ℕ) (i : Fin n) (m : ℤ) (x : CH Gr.scheme m) :
    flatPull (ray n i) m (pullB B m x) = pull m n x := by
  rw [pull_flat]
  exact flat_twice (ray n i) B.f (root n) (ray_properties n i).1 m x

#print axioms ray_pull
end H4.Stacks433.EulerGeometry.Lines.Rays
end
