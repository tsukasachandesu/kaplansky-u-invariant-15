import H4A4Ample
import H4A4Twist
import H4A4Separate
import H4D5Frames

/-! # 余接商の射影束を底と射影空間の積に閉埋め込みする -/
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

theorem quasi_projective [CompactSpace P] [IsIntegral Y] [CompactSpace Y]
    {q : P ⟶ Spec (.of k)} (qp : H4.LM.QuasiProjective q)
    (π : Y ⟶ P) [IsProper π] [Surjective π] (i : P ⟶ X) (c : Covered p n)
    {L : Line Y} (b : Direction p (π ≫ₘ i) L) (rep : Work.T06.represents p i π L b) :
    H4.LM.QuasiProjective (π ≫ₘ q) := by
  classical
  obtain ⟨ι,fin,V,H,F,sub,cov,ratio⟩ := Clearing.cover_ratios qp π i c
  have : Nonempty ι := ⟨(cov (π (genericPoint Y))).choose⟩
  obtain ⟨M,t,sec,scale⟩ := Clearing.extend L (fun a => π ⁻¹ᵁ V a) H ratio
    (fun z => cov (π z)) (fun a => (F a).entries b)
    (fun a j z hz => (F a).entry_germ b z (sub a hz) j)
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=ι × Fin (n+1))).ne'
  let e := Fintype.equivFinOfCardEq hN
  let u : Family Y N := fun j => t (e.symm j).1 (e.symm j).2
  have ue (a : ι) (j : Fin (n+1)) : u (e (a,j)) = t a j := by simp [u]
  have gen : Spans u := by
    intro z
    obtain ⟨a,ha⟩ := cov (π z)
    obtain ⟨r,hr⟩ := scale a z ha
    have m : (π ≫ₘ i) z ∈ (F a).V := sub a ha
    obtain ⟨j,hj⟩ : ∃ j, IsUnit ((F a).entries b j z) := by
      rcases (F a).unit_at b z m with h|⟨j,h⟩
      · exact ⟨0,h⟩
      · exact ⟨j.succ,by rw [(F a).entry b j z m]; exact h⟩
    exact ⟨e (a,j),by rw [ue,hr]; exact r.isUnit.mul hj⟩
  obtain ⟨f,⟨hf,hs⟩,_⟩ := classify (π ≫ₘ q) (L:=M) (fun j => sec _ _) gen
  let g := pullback.lift π f hf.symm
  have hπ : g ≫ₘ pullback.fst q (projectiveMap k N) = π := pullback.lift_fst ..
  have h₂ : g ≫ₘ pullback.snd q (projectiveMap k N) = f := pullback.lift_snd ..
  have : Mono g := by
    constructor
    intro T α β h
    apply Clearing.separate rep sub cov scale e ue f hs
    · simpa only [Category.assoc,hπ] using congrArg (· ≫ₘ pullback.fst q (projectiveMap k N)) h
    · simpa only [Category.assoc,h₂] using congrArg (· ≫ₘ pullback.snd q (projectiveMap k N)) h
  have := H4.LM.properProjectiveMap k N
  have : IsProper (g ≫ₘ pullback.fst q (projectiveMap k N)) := by rw [hπ]; infer_instance
  have : IsClosedImmersion g := (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp _ (pullback.fst q (projectiveMap k N)),inferInstance⟩
  obtain ⟨r,j,hj,ej⟩ := H4.LM.projectiveAmbient_of_qp q qp N
  exact ⟨r,g ≫ₘ j,inferInstance,by rw [Category.assoc,ej,← Category.assoc,hπ]⟩

#print axioms quasi_projective

end H4.Stacks433.Cotangent
end
