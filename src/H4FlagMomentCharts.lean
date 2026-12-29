import H4FlagMomentBundle

/-! # 試験束の局所座標から平坦性・固有性・幾何的整性と有理ファイバーを得る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.LM (projectiveSpace projectiveMap)
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
namespace H4.Work.T09.Direct
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

theorem pull_change {Y Z : Scheme.{0}} (i : Y ⟶ Z) {L M : Frames Z}
    (e : Frames.FrameChange L M) : Nonempty (Frames.FrameChange (L.pull i) (M.pull i)) := by
  refine ⟨⟨fun y => Units.map (i.stalkMap y).hom (e.scale (i y)),?_⟩⟩
  intro x y h
  have eq := congrArg (i.stalkMap x).hom (e.law (h.map i.continuous))
  have comm (a : LocalRing (i y)) : (i.stalkMap x).hom (germ (h.map i.continuous) a) =
      germ h ((i.stalkMap y).hom a) := i.stalkSpecializes_stalkMap_apply x y h a
  rw [map_mul,map_mul,comm] at eq
  rw [Frames.pull_ratio,Frames.pull_ratio]
  exact eq

variable {k : Type} [Field k] {a b : ℕ} {X : Scheme.{0}}
    {π : X ⟶ prod k a b} {L : Frames X}

/-- 直線の自明化は遷移関数の基底変更まででよい。 -/
def Charts (π : X ⟶ prod k a b) (L : Frames X) : Prop :=
  ∃ 𝒰 : (prod k a b).OpenCover.{0}, ∀ i,
    let t := 𝒰.f i ≫ₘ baseP k a b
    ∃ j : pullback (projectiveMap k 6) t ⟶ X,
      IsPullback j (pullback.snd (projectiveMap k 6) t) π (𝒰.f i) ∧
      Nonempty (Frames.FrameChange (L.pull j)
        ((bundle (𝟙 (projectiveSpace k 6))).pull (pullback.fst (projectiveMap k 6) t)))

theorem Charts.property (c : Charts π L) (P : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]
    (hp : P (projectiveMap k 6)) : P π := by
  obtain ⟨𝒰,h⟩ := c
  apply IsZariskiLocalAtTarget.of_openCover 𝒰
  intro i
  obtain ⟨j,sq,_⟩ := h i
  change P (pullback.snd π (𝒰.f i))
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=P) sq.isoPullback.hom,
      sq.isoPullback_hom_snd]
  exact MorphismProperty.pullback_snd _ _ hp

theorem Charts.flat (c : Charts π L) : Flat π := c.property _ inferInstance
theorem Charts.fp (c : Charts π L) : LocallyOfFinitePresentation π := c.property _ inferInstance
theorem Charts.proper (c : Charts π L) : IsProper π := c.property _ inferInstance
theorem Charts.integral (c : Charts π L) : GeometricallyIntegral π := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) (IsIntegral ·) :=
    ⟨fun e h => have := h; IsIntegral.of_isIso e.hom⟩
  have : IsZariskiLocalAtTarget @GeometricallyIntegral := by
    rw [GeometricallyIntegral.eq_geometrically]; infer_instance
  exact c.property _ inferInstance

theorem Charts.fiber [Infinite k] (c : Charts π L)
    (s : Spec (.of k) ⟶ prod k a b) (hs : s ≫ₘ baseP k a b = 𝟙 _) : FiberAt π L s := by
  obtain ⟨𝒰,h⟩ := c
  obtain ⟨i,y,hy⟩ := 𝒰.exists_eq (s (genericPoint (Spec (.of k))))
  have hr : Set.range s ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (genericPoint (Spec (.of k)))]
    exact ⟨y,hy⟩
  let u := IsOpenImmersion.lift (𝒰.f i) s hr
  have hu : u ≫ₘ 𝒰.f i = s := IsOpenImmersion.lift_fac ..
  let t := 𝒰.f i ≫ₘ baseP k a b
  have ht : u ≫ₘ t = 𝟙 _ := by unfold t; rw [← Category.assoc,hu,hs]
  obtain ⟨j,sq,⟨e⟩⟩ := h i
  let r := rowSection k (projectiveMap k 6) t u ht
  have pb := (row_square k (projectiveMap k 6) t u ht).paste_horiz sq
  rw [hu] at pb
  refine ⟨r ≫ₘ j,pb,?_⟩
  obtain ⟨d⟩ := pull_change r e
  rw [pull_section _ _ (row_fst ..)] at d
  apply ext_prime
  intro x
  unfold act
  rw [first_prime,first_prime]
  exact (Frames.firstPrime_invariant _ d 0 x).symm

#print axioms Charts.integral
#print axioms Charts.fiber
end H4.Work.T09.Direct
end
