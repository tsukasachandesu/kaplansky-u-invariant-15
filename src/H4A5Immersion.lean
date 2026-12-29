import H4A5Map

/-! # 閉部分の余接商を周囲の射影束に埋め込む -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

namespace ClosedLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {q : Y ⟶ Spec (.of k)} {d : Y ⟶ X} [IsClosedImmersion d]
    {g : Z ⟶ Y} {u : Z ⟶ X} {v : W ⟶ X} {H : Line Z} {K : Line W}
    (b : Direction q g H) (a : Direction p u H) (l : Direction p v K) (r : Z ⟶ W)
    (ha : ∀ i : Test X, (Raw.ofDirection a).value i =
      (Raw.ofDirection b).value (liftTest d i))
    (w : r ≫ₘ v = u) (h : Fits a l r)

include h w in
theorem frame_change [Smooth p] [IsIntegral X] :
    Nonempty (Frames.FrameChange (frames H) (frames (K.pull r))) := by
  choose c hc using fun z => Raw.from_fits w h z
  apply change_local _ _ c
  intro z
  obtain ⟨F,hz⟩ := covered p (v (r z))
  have hz' : u z ∈ F.V := by rw [← w]; exact hz
  obtain ⟨j,hj⟩ : ∃ j, IsUnit (F.entries l j (r z)) := by
    rcases F.unit_at l _ hz with e|⟨j,e⟩
    · exact ⟨0,e⟩
    · exact ⟨j.succ,by rwa [F.entry l j _ hz]⟩
  refine ⟨F.entries a j,Homogeneous.read r (F.entries l) j,
    hj.map (r.stalkMap z).hom,F.entry_germ a _ hz' j,?_,?_⟩
  · have e := H4.LM.GermAt.pull r (x:=z) (F.entry_germ l _ hz j)
    simp only [map_mul] at e
    exact e
  · intro y _
    cases j using Fin.cases with
    | zero => exact hc y none
    | succ i =>
      simp only [Homogeneous.read,Frame.entries,Fin.cons_succ]
      exact hc y (some ⟨F.V,F.a i⟩)

include h w ha in
theorem same_after {α β : T ⟶ Z} (eq : α ≫ₘ r = β ≫ₘ r)
    (eg : α ≫ₘ g = β ≫ₘ g) (F : Frame q n) :
    Same (Homogeneous.read α (F.entries b)) (Homogeneous.read β (F.entries b)) := by
  intro z
  let I : Fin (n+1) → Test Y := Fin.cons none (fun i => some ⟨F.V,F.a i⟩)
  have e (i : Fin (n+1)) : (Raw.ofDirection b).value (I i) = F.entries b i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp only [I,Frame.entries,Fin.cons_succ,Raw.value]; rfl
  choose J hJ using fun i => lift_values b d (g (α z)) (I i)
  let s : Family Z n := fun i => (Raw.ofDirection a).value (J i)
  let t : Family W n := fun i => (Raw.ofDirection l).value (J i)
  have st : Same s (Homogeneous.read r t) := by
    intro x
    obtain ⟨c,hc⟩ := Raw.from_fits w h x
    exact ⟨c,fun i => hc (J i)⟩
  have h₁ := st.base α
  have h₂ := st.base β
  rw [← read_comp,eq] at h₁
  rw [← read_comp] at h₂
  obtain ⟨c,hc⟩ := (h₁.trans h₂.symm) z
  refine ⟨c,fun i => ?_⟩
  have eb : g (β z) = g (α z) := congrArg (fun f : T ⟶ Y => f z) eg.symm
  have hh := hc i
  unfold Homogeneous.read s at hh
  rw [ha,hJ i _ rfl,hJ i _ eb,e] at hh
  exact hh

/-- 商の各成分を、閉部分へ制限した関数の微分で評価する。 -/
def Induced (d : Y ⟶ X) (A : Projectivization p p (𝟙 X)) (B : Projectivization q q (𝟙 Y))
    (r : B.space.Y ⟶ A.space.Y) : Prop :=
  ∀ z : B.space.Y, ∃ c : (LocalRing z)ˣ, ∀ i : Test X,
    (Raw.ofDirection B.quotient).value (liftTest d i) z =
      c.val * r.stalkMap z ((Raw.ofDirection A.quotient).value i (r z))

theorem embedding [IsIntegral X] [IsIntegral Y] [Smooth p] [Smooth q]
    (d : Y ⟶ X) [IsClosedImmersion d] (base : d ≫ₘ p = q)
    (A : Projectivization p p (𝟙 X)) (B : Projectivization q q (𝟙 Y)) :
    ∃ r : B.space.Y ⟶ A.space.Y, IsClosedImmersion r ∧
      r ≫ₘ A.space.f = B.space.f ≫ₘ d ∧
      Induced d A B r ∧ Nonempty (Frames.FrameChange (frames B.hyperplane) (frames (A.hyperplane.pull r))) := by
  obtain ⟨a,ha⟩ := restrict B.quotient base
    (show (B.space.f ≫ₘ 𝟙 Y) ≫ₘ d = (B.space.f ≫ₘ d) ≫ₘ 𝟙 X by simp)
  obtain ⟨r,⟨hr,he⟩,_⟩ := A.universal _ _ _ a
  have h : Fits a A.quotient r := he
  have w : r ≫ₘ A.space.f ≫ₘ 𝟙 X = (B.space.f ≫ₘ d) ≫ₘ 𝟙 X := by rw [← Category.assoc,hr]
  have act : Induced d A B r := by
    intro z
    obtain ⟨c,hc⟩ := Raw.from_fits w h z
    exact ⟨c,fun i => by rw [← ha]; exact hc i⟩
  refine ⟨r,?_,hr,act,frame_change a A.quotient r w h⟩
  have : Mono r := by
    constructor
    intro T α β eq
    have e : α ≫ₘ B.space.f = β ≫ₘ B.space.f := by
      apply (cancel_mono d).mp
      rw [Category.assoc,Category.assoc,← hr,← Category.assoc,eq,Category.assoc]
    choose F hF using fun t : T => covered q (B.space.f (α t))
    let O := fun t => (α ≫ₘ B.space.f) ⁻¹ᵁ (F t).V
    let 𝒰 := T.openCoverOfIsOpenCover O (by
      apply top_unique
      exact fun t _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨t,hF t⟩)
    apply 𝒰.hom_ext
    intro (t : T)
    refine Clearing.equal_on_chart B.universal ?_ (F t) ?_ ?_
    · rw [Category.assoc,Category.assoc,e]
    · intro z
      exact z.property
    apply same_after B.quotient a A.quotient r ha w h
    · rw [Category.assoc,Category.assoc,eq]
    · rw [Category.comp_id,Category.assoc,Category.assoc,e]
  have : IsProper (r ≫ₘ A.space.f) := by rw [hr]; infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨IsProper.of_comp r A.space.f,inferInstance⟩

end ClosedLift
#print axioms ClosedLift.embedding

end H4.Stacks433.Cotangent
end
