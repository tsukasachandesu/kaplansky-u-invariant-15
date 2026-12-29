import H4A3Coordinates

/-! # 商直線の局所的な普遍性から射影束の座標を得る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T04.Hyperplane
open H4.LM (Line projectiveSpace projectiveMap)
open H4.Work.T06 (frames)
namespace H4.Stacks433.Homogeneous
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

variable {k : Type} [Field k] {n : ℕ} {X Y T U Z : Scheme.{0}}

theorem section_line {L : Frames X} (s : L.Section) :
    (Work.T04.asLine L).IsSection s.eqn := by
  intro x
  refine ⟨L.U x,L.mem x,s.coord x,fun z hz => ?_⟩
  have id : Work.T04.localUnit L z z = 1 := by
    apply Units.ext
    have e := Work.T04.fraction L z z z (L.mem z) (L.mem z)
    rw [div_self'] at e
    unfold Work.T04.localUnit
    rw [dif_pos (L.mem z)]
    exact e.symm
  have d := Work.T04.fraction L z x z (L.mem z) hz
  rw [id,one_div] at d
  rw [s.change x z z hz (L.mem z),← d,mul_comm]
  rfl

theorem std_regular (f : X ⟶ projectiveSpace k n) (i : Fin (n+1)) :
    (Work.T04.asLine (bundle f)).IsSection (std f i) :=
  section_line (sectionAt f i)

/-- 座標を比べれば、枠の変換則も全ての特殊化で成り立つ。 -/
theorem change_of_sections {L M : Frames X} (s : Fin (n+1) → L.Section)
    (t : Fin (n+1) → M.Section) (gen : Spans (fun i => (t i).eqn))
    (h : Same (fun i => (s i).eqn) (fun i => (t i).eqn)) :
    Nonempty (Frames.FrameChange L M) := by
  choose u hu using h
  refine ⟨⟨u,?_⟩⟩
  intro x y e
  obtain ⟨i,hi⟩ := gen x
  apply hi.mul_right_cancel
  have a : germ e ((s i).eqn y) = L.ratioGerm e * (s i).eqn x := (s i).at_generic e
  have b : germ e ((t i).eqn y) = M.ratioGerm e * (t i).eqn x := (t i).at_generic e
  have hu' (z : X) : (s i).eqn z = (u z).val * (t i).eqn z := hu z i
  rw [hu' y,hu' x,map_mul,b,mul_left_comm] at a
  rw [mul_assoc,mul_assoc]
  exact a.symm

theorem change_of_standard {L : Line Y} (j : X ⟶ Y) (b : X ⟶ projectiveSpace k n)
    {s : Family X n} (hs : ∀ i, (L.pull j).IsSection (s i)) (he : Same s (std b)) :
    Nonempty (Frames.FrameChange ((frames L).pull j)
      ((bundle (𝟙 (projectiveSpace k n))).pull b)) := by
  choose a ha using fun i => Work.T06.coordinates _ (hs i)
  have v : Same (fun i => (a i).eqn) s := by
    intro x
    refine ⟨((L.pull j).frame x x)⁻¹,fun i => ?_⟩
    exact (ha i x x ((L.pull j).mem x)).trans (mul_comm _ _)
  obtain ⟨e⟩ := change_of_sections a (sectionAt b) (std_spans b) (v.trans he)
  rw [Work.T05.OnFiber.Compactification.bundle_pull,Category.comp_id]
  refine ⟨⟨e.scale,?_⟩⟩
  intro x y h
  have eq : ((frames L).pull j).ratioGerm h = (frames (L.pull j)).ratioGerm h := by
    rw [Frames.pull_ratio,Work.T06.ratio,Work.T06.ratio]
    exact congrArg Units.val (map_div (Units.map (j.stalkMap x).hom.toMonoidHom)
      (L.frame (j x) (j x)) (L.frame (j y) (j x)))
  rw [eq]
  exact e.law h

/-- 局所枠の下で、生成する n+1 個の切断が商直線を表す。 -/
def Represents (q : Z ⟶ U) (s : Family Z n) : Prop :=
  ∀ (T : Scheme.{0}) (f : T ⟶ U) (l : Line T) (v : Family T n),
    (∀ i, l.IsSection (v i)) → Spans v →
    ∃! g : T ⟶ Z, g ≫ₘ q = f ∧ Same v (read g s)

theorem Represents.trivialize {q : Z ⟶ U} {s : Family Z n} (r : Represents q s)
    (p : U ⟶ Spec (.of k)) {L : Line Z} (sec : ∀ i, L.IsSection (s i)) (gen : Spans s) :
    ∃ e : pullback (projectiveMap k n) p ≅ Z,
      e.hom ≫ₘ q = pullback.snd _ _ ∧ Same (read e.hom s) (std (pullback.fst _ _)) := by
  let a := pullback.fst (projectiveMap k n) p
  let b := pullback.snd (projectiveMap k n) p
  obtain ⟨g,⟨hg,eg⟩,_⟩ := r _ b _ _ (std_regular a) (std_spans a)
  obtain ⟨f,⟨hf,ef⟩,_⟩ := classify (q ≫ₘ p) sec gen
  let l := pullback.lift f q hf
  have la : l ≫ₘ a = f := pullback.lift_fst ..
  have lb : l ≫ₘ b = q := pullback.lift_snd ..
  have gl : g ≫ₘ l = 𝟙 _ := by
    apply pullback.hom_ext
    · change (g ≫ₘ l) ≫ₘ a = 𝟙 _ ≫ₘ a
      rw [Category.assoc,la,Category.id_comp]
      apply hom_ext
      · rw [Category.assoc,hf,← Category.assoc,hg]
        exact pullback.condition.symm
      have eq := ef.base g
      rw [std_read] at eq
      exact (eg.trans eq).symm
    · change (g ≫ₘ l) ≫ₘ b = 𝟙 _ ≫ₘ b
      rw [Category.assoc,lb,hg,Category.id_comp]
  have lg : l ≫ₘ g = 𝟙 _ := by
    apply (r _ q L s sec gen).unique
    · refine ⟨by rw [Category.assoc,hg,lb],?_⟩
      have eq := eg.base l
      rw [std_read,la,← read_comp] at eq
      exact ef.trans eq
    · exact ⟨Category.id_comp _,by rw [read_id]; exact Same.refl _⟩
  exact ⟨⟨g,l,gl,lg⟩,hg,eg.symm⟩

/-- 商直線を局所枠で読み取る。ここに射影空間との同型や Chow 群の条件は含めない。 -/
def InFrame (q : Z ⟶ U) (L : Line Z) (n : ℕ) : Prop :=
  ∃ s : Family Z n, (∀ i, L.IsSection (s i)) ∧ Spans s ∧ Represents q s

theorem section_read {L : Line X} {s : H4.LM.Bertini.Values X}
    (h : L.IsSection s) (f : T ⟶ X) :
    (L.pull f).IsSection (fun x => (f.stalkMap x).hom (s (f x))) := by
  intro x
  have a := (h (f x)).pull f
  have e : (fun z : T => f.stalkMap z (s (f z) * ((L.frame (f x) (f z))⁻¹).val)) =
      fun z => (f.stalkMap z).hom (s (f z)) * (((L.pull f).frame x z)⁻¹).val := by
    funext z
    rw [map_mul]
    rfl
  rw [e] at a
  exact a

theorem charts (p : X ⟶ Spec (.of k)) (π : Y ⟶ X) (H : Line Y)
    (𝒰 : X.OpenCover.{0})
    (localFrame : ∀ i, InFrame (pullback.snd π (𝒰.f i)) (H.pull (pullback.fst π (𝒰.f i))) n) :
    Fiber.Charts p π (frames H) n := by
  refine ⟨𝒰,fun i => ?_⟩
  let u := 𝒰.f i
  let a := pullback.fst π u
  let b := pullback.snd π u
  obtain ⟨s,sec,gen,r⟩ := localFrame i
  obtain ⟨e,he,hc⟩ := r.trivialize (u ≫ₘ p) sec gen
  refine ⟨e.hom ≫ₘ a,?_,?_⟩
  · refine (IsPullback.of_hasPullback π u).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp [u])
    · simp [a]
    · rw [← he]
      simp [u]
  · refine change_of_standard (L:=H) (s:=read e.hom s) _ _ ?_ hc
    intro j
    rw [Line.pull_comp]
    exact section_read (sec j) e.hom

#print axioms Represents.trivialize
#print axioms charts
end H4.Stacks433.Homogeneous
end
