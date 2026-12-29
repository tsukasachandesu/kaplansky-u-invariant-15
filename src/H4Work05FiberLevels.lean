import H4Work05FiberBase

/-! # 既選の列の閉部分束と次の列の選択を同時に一般ファイバーへ移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {i : I} {a : Level i.val} (z : StageOver a)

def chosen (i : I) (a : Level i.val) := standardChoice (i:=i) a.good
abbrev totalSpace (i : I) {a : Level i.val} (z : StageOver a) := pullback z.map (project a.s)
abbrev q (i : I) {a : Level i.val} (z : StageOver a) : totalSpace i z ⟶ z.Y := pullback.fst _ _
abbrev t (i : I) {a : Level i.val} (z : StageOver a) : totalSpace i z ⟶ ambient a.s :=
  pullback.snd _ _
abbrev sub (i : I) {a : Level i.val} (z : StageOver a) := pullback (t i z) (chosen i a).b
abbrev b (i : I) {a : Level i.val} (z : StageOver a) : sub i z ⟶ totalSpace i z :=
  pullback.fst _ _
abbrev w (i : I) {a : Level i.val} (z : StageOver a) := b i z ≫ q i z
abbrev nextSpace (i : I) {a : Level i.val} (z : StageOver a) :=
  pullback (t i z) (chosen i a).complement.ι
abbrev j (i : I) {a : Level i.val} (z : StageOver a) : nextSpace i z ⟶ totalSpace i z :=
  pullback.fst _ _

theorem outside (y : totalSpace i z) (h : y ∉ Set.range (j i z)) : y ∈ Set.range (b i z) := by
  rw [j,Scheme.Pullback.range_fst,Scheme.Opens.range_ι] at h
  rw [b,Scheme.Pullback.range_fst]
  exact not_not.mp h

theorem subSquare :
    IsPullback (pullback.snd (t i z) (chosen i a).b) (w i z) (𝔸(Fin i.val; a.X) ↘ a.X) z.map := by
  have h := (IsPullback.of_hasPullback (t i z) (chosen i a).b).flip.paste_vert
    (IsPullback.of_hasPullback z.map (project a.s)).flip
  rw [(chosen i a).project] at h
  exact h

instance flatSub : Flat (w i z) :=
  MorphismProperty.of_isPullback (subSquare z) (flat_small _ (a.s.π ≫ structureMap))

instance fpSub : LocallyOfFinitePresentation (w i z) :=
  MorphismProperty.of_isPullback (subSquare z) inferInstance

instance noethTotal : AlgebraicGeometry.IsNoetherian (totalSpace i z) := noeth (q i z)
instance noethSub : AlgebraicGeometry.IsNoetherian (sub i z) := noeth (b i z)

theorem rankSub : Rank (w i z) i.val := by
  intro K _ f
  obtain ⟨e⟩ := VectorSpaceStep.small_rank i a.X K (f ≫ z.map)
  exact ⟨((IsPullback.of_hasPullback f (w i z)).paste_vert (subSquare z).flip).isoPullback ≪≫ e⟩

theorem rankTotal (hi : i.val < 6) : Rank (q i z) (i.val + codim i) :=
  rank_change (ambient_rank a.s i hi) z.map

theorem in_open (hi : i.val < 6)
    [∀ y, IrreducibleSpace ((q i z).fiber y)] (y : z.Y) :
    liftPoint (q i z) y ∈ Set.range (j i z) := by
  have he := rankTotal z hi
  have hb := rankSub z
  have := he.integral
  have := hb.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i z)
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (w i z)
  let x := z.down ≫ fieldMap
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height z.Y y)
  have e := lift_dim (q i z) (conditions_of_geometricallyReduced _)
    (graded_of_finiteType (q i z ≫ x)) hd.symm
  have g := lift_dim (w i z) (conditions_of_geometricallyReduced _)
    (graded_of_finiteType (w i z ≫ x)) hd.symm
  by_contra h
  obtain ⟨v,hv⟩ := outside z _ h
  have le : v ≤ liftPoint (w i z) y := (le_lift (w i z) v y).mpr (by
    rw [w,Scheme.Hom.comp_apply,hv,projection])
  have lim := Order.coheight_anti le
  rw [g] at lim
  rw [← hv,he.shift x hb (b i z)] at e
  have low : (d : ℕ∞) + (codim i : ℕ∞) ≤ d :=
    (add_le_add_left lim _).trans e.le
  rw [← Nat.cast_add] at low
  have : d + codim i ≤ d := by exact_mod_cast low
  exact (Nat.not_lt_of_ge this) (Nat.lt_add_of_pos_right (codim_pos i))

def nextPull (hi : i.val < 6) : CH P 0 →+ CH (nextSpace i z) 0 :=
  (openChow (j i z) 0).comp ((rankTotal z hi).pull.comp z.ρ)

theorem nextPull_primes (hi : i.val < 6) :
    Pulls ((j i z ≫ q i z) ≫ z.down) (nextPull z hi) := by
  have he := rankTotal z hi
  have := he.integral
  intro p
  obtain ⟨y,hy,ly,ey⟩ := z.pulls p
  obtain ⟨v,hv⟩ := in_open z hi y
  refine ⟨v,?_,?_,?_⟩
  · rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hv,projection,hy]
  · intro u hu
    apply (j i z).isEmbedding.toIsInducing.specializes_iff.mp
    rw [hv]
    exact (le_lift (q i z) _ _).mpr (ly _ hu)
  · rw [nextPull,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ey]
    have ep : he.pull (prime 0 y) = prime 0 (liftPoint (q i z) y) :=
      pull_prime (q i z) (conditions_of_geometricallyReduced _) y
    rw [ep,← hv,openChow_prime]

def advance (hi : i.val < 6) : StageOver (step i hi a) := by
  have := (rankTotal z hi).integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (q i z)
  have : Nonempty (nextSpace i z) := by
    obtain ⟨v,_⟩ := in_open z hi (genericPoint z.Y)
    exact ⟨v⟩
  exact {
    Y := nextSpace i z
    map := pullback.snd (t i z) (chosen i a).complement.ι
    down := (j i z ≫ q i z) ≫ z.down
    square := ((IsPullback.of_hasPullback (t i z) (chosen i a).complement.ι).flip.paste_vert
      (IsPullback.of_hasPullback z.map (project a.s)).flip).paste_vert z.square
    integral := isIntegral_of_isOpenImmersion (j i z)
    noetherian := noeth (j i z)
    ρ := nextPull z hi
    pulls := nextPull_primes z hi }

def stage : (n : ℕ) → (hn : n ≤ 6) → StageOver (level n hn)
  | 0, _ => firstStage
  | n+1, hn => advance (i:=⟨n,by omega⟩) (stage n (by omega)) hn

theorem terminal_vanishing (d : ℕ) (hd : 0 < d) :
    degree (stage 6 le_rfl).Y 0 d = ⊥ := last_zero _ d hd

#print axioms stage
#print axioms terminal_vanishing
end H4.Work.T05.OnFiber
end
