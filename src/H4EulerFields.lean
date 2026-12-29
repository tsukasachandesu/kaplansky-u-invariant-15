import H4EulerChange
import H4A3LocalFrames
import H4EighthBoundary
import H4EighthPlane

/-!
# 構造射の体によらない射影束の局所座標

標準座標の普遍性によって、異なる体についても同じ射影空間束を得る。
したがって基底変換で超平面束を含む局所座標をそのまま引き戻せる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line projectiveMap projectiveSpace)
open H4.Work.T06 (frames)

open H4.Work.T04.Hyperplane
namespace H4.Stacks433.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X Y V W : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {n : ℕ} {g : W ⟶ Y} {r : W ⟶ V} {b : V ⟶ X}

open H4.Stacks433.Homogeneous H4.Work.T05.OnFiber
variable {K : Type} [Field K]

private theorem standard (p : X ⟶ Spec (.of k)) (n : ℕ) :
    Represents (pullback.snd (projectiveMap k n) p)
      (std (pullback.fst (projectiveMap k n) p)) := by
  intro T u l a sec gen
  obtain ⟨j,⟨hj,h⟩,uniq⟩ := classify (u ≫ₘ p) sec gen
  refine ⟨pullback.lift j u hj,⟨pullback.lift_snd ..,?_⟩,?_⟩
  · rw [std_read,pullback.lift_fst]
    exact h
  rintro v ⟨hv,hc⟩
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    apply uniq
    rw [std_read] at hc
    exact ⟨by rw [Category.assoc,pullback.condition,← Category.assoc,hv],hc⟩
  rw [pullback.lift_snd,hv]

theorem Charts.change_field {L : Frames Y} (c : Charts p f L n)
    (t : X ⟶ Spec (.of K)) : Charts t f L n := by
  obtain ⟨𝒰,h⟩ := c
  refine ⟨𝒰,fun i => ?_⟩
  let a := pullback.fst (projectiveMap k n) (𝒰.f i ≫ₘ p)
  let b := pullback.fst (projectiveMap K n) (𝒰.f i ≫ₘ t)
  obtain ⟨e,he,hc⟩ := (standard (𝒰.f i ≫ₘ p) n).trivialize (𝒰.f i ≫ₘ t)
    (std_regular a) (std_spans a)
  obtain ⟨u,sq,⟨chg⟩⟩ := h i
  refine ⟨e.hom ≫ₘ u,?_,?_⟩
  · refine sq.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · simp
    rw [← he]
    simp
  obtain ⟨w⟩ := Work.T09.Direct.pull_change e.hom chg
  rw [std_read] at hc
  obtain ⟨d⟩ := change_of_sections (sectionAt (e.hom ≫ₘ a)) (sectionAt b) (std_spans b) hc
  rw [Compactification.bundle_pull,Category.comp_id,Compactification.bundle_pull] at w
  rw [Compactification.bundle_pull,Category.comp_id]
  exact Projective.compose_change w d

theorem Charts.pull_fields {l : Line Y} (c : Charts p f (frames l) n)
    (t : V ⟶ Spec (.of K)) (sq : IsPullback g r f b) :
    Charts t r (frames (l.pull g)) n := (c.pull_line sq rfl).change_field t

#print axioms Charts.change_field
#print axioms Charts.pull_fields
/-- 体値点での標準アフィン開を、同じ局所座標から与える。 -/
theorem Charts.five [CharZero k] {B : H4.LM.Source p} {l : Line B.Y}
    (c : Charts p B.f (frames l) 5) : H4.Work.T06.ChartFive B := by
  intro F _ x
  have : Infinite F := Infinite.of_injective _ (Spec.preimage (x ≫ₘ p)).hom.injective
  obtain ⟨g,sq,_⟩ := c.at_field x
  let j := (Work.FlagProbe.Plane.affineCell F 5).hom ≫ₘ H4.LM.Segre.chart F (Fin.last 5)
  exact ⟨j ≫ₘ sq.flip.isoPullback.hom,inferInstance⟩

#print axioms Charts.five

end H4.Stacks433.Fiber
end
