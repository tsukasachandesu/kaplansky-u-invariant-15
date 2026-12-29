import H4DeformOrigin

/-! # First encounter of a point with a centre of a principalization -/
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka Desingularization.Blowup
open H4.LM H4.LM.LogModel
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X : Scheme.{0}} {q : X ⟶ Spec (.of k)}
    {I : X.IdealSheafData} {E : List X.IdealSheafData} (s : MarkedSeq q I E)

def Fresh (i : ℕ) (x : s.obj i) : Prop := ∀ D ∈ s.boundary i, x ∉ D.support

def Encounter (z : X) (i : Fin s.length) : Prop :=
  ∃ x : s.obj i.val, Fresh s i.val x ∧ s.structMap i.val x = z ∧ x ∈ (s.center i.val).support

variable [AlgebraicGeometry.IsNoetherian X]

theorem fresh_succ (i : ℕ) (hi : i < s.length) (x : s.obj (i+1)) :
    Fresh s (i+1) x ↔ Fresh s i (s.blowupMap i x) ∧ s.blowupMap i x ∉ (s.center i).support := by
  have := isNoetherian_blowupSeq_obj s.toBlowupSeq (i+1) hi
  unfold Fresh
  rw [s.boundary_succ_eq i hi]
  constructor
  · intro h
    have hx : s.blowupMap i x ∉ (s.center i).support := fun he =>
      h (s.exceptional i) (List.mem_append.mpr (.inr (List.mem_singleton_self _)))
        (Scheme.IdealSheafData.mem_support_comap.mpr he)
    refine ⟨?_,hx⟩
    intro D hd hD
    apply h (strictTransform (s.blowupMap i) (s.center i) D)
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨D,hd,rfl⟩)))
    change x ∈ ((strictTransform (s.blowupMap i) (s.center i) D).support : Set _)
    rw [support_strictTransform]
    exact subset_closure (Set.mem_preimage.mpr ⟨hD,hx⟩)
  · rintro ⟨h,hx⟩ D hd hm
    rcases List.mem_append.mp hd with hd|hd
    · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hd
      change x ∈ ((strictTransform (s.blowupMap i) (s.center i) A).support : Set _) at hm
      rw [support_strictTransform] at hm
      exact h A ha (closure_minimal (Set.preimage_mono Set.sdiff_subset)
        (A.support.isClosed.preimage (s.blowupMap i).continuous) hm)
    · obtain rfl := List.mem_singleton.mp hd
      exact hx (Scheme.IdealSheafData.mem_support_comap.mp hm)

omit [AlgebraicGeometry.IsNoetherian X] in
private theorem unique_preimage (i : ℕ) (hi : i < s.length) (z : s.obj i)
    (hz : z ∉ (s.center i).support) : ∃! x, s.blowupMap i x = z := by
  let g := s.blowupMap i
  let U : (s.obj i).Opens := (s.center i).support.compl
  have hb := (s.isBlowup_blowupMap i hi).restrict U
  have ht : (s.center i).comap U.ι = ⊤ := comap_eq_top_of_notMem_support _ _ (fun y => y.2)
  rw [ht] at hb
  have : IsIso (g ∣_ U) := hb.isIso_of_top
  obtain ⟨x,hx⟩ := (g ∣_ U).surjective (⟨z,hz⟩ : U)
  rw [morphismRestrict_base] at hx
  have he : g x.val = z := congrArg Subtype.val hx
  refine ⟨x.val,he,?_⟩
  intro y hy
  let t : g ⁻¹ᵁ U := ⟨y,show g y ∈ U from hy.symm ▸ hz⟩
  have eq : t = x := by
    apply (g ∣_ U).injective
    rw [morphismRestrict_base,hx]
    exact Subtype.ext hy
  exact congrArg Subtype.val eq

theorem before_encounter (i : ℕ) (hi : i ≤ s.length) (x : s.obj i) (hx : Fresh s i x) :
    (∀ y, s.structMap i y = s.structMap i x → y = x) ∧
      ∀ j : Fin s.length, j.val < i → ¬ Encounter s (s.structMap i x) j := by
  induction i with
  | zero =>
    rw [BlowupSeq.structMap_zero]
    exact ⟨fun _ h => s.isoZero.hom.injective h, fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ i ih =>
    obtain ⟨hy,ho⟩ := (fresh_succ s i hi x).mp hx
    obtain ⟨inj,prior⟩ := ih (Nat.le_of_succ_le hi) _ hy
    rw [BlowupSeq.structMap_succ,Scheme.Hom.comp_apply]
    constructor
    · intro y h
      exact (unique_preimage s i hi _ ho).unique (inj _ h) rfl
    · intro j hj
      by_cases h : j.val < i
      · exact prior j h
      have eq : j = ⟨i,hi⟩ := Fin.ext (by simp; omega)
      subst j
      rintro ⟨y,_,he,hm⟩
      exact ho (inj y he ▸ hm)

theorem encounter_unique {z : X} {i j : Fin s.length} (hi : Encounter s z i)
    (hj : Encounter s z j) : i = j := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · obtain ⟨x,hx,rfl,_⟩ := hj
    exact ((before_encounter s j.val j.isLt.le x hx).2 i h hi).elim
  · exact Fin.ext h
  · obtain ⟨x,hx,rfl,_⟩ := hi
    exact ((before_encounter s i.val i.isLt.le x hx).2 j h hj).elim

/-- Every point of the original support meets a centre exactly once outside
all earlier exceptional divisors. A later encounter on the boundary is allowed. -/
theorem first_encounter (s : MarkedSeq q I []) (done : s.finalIdeal = ⊤) (z : X)
    (hz : z ∈ I.support) : ∃! i, Encounter s z i := by
  suffices ∃ i, Encounter s z i by
    obtain ⟨i,hi⟩ := this
    exact ⟨i,hi,fun _ hj => encounter_unique s hj hi⟩
  by_contra h
  have lift (i : ℕ) (hi : i ≤ s.length) :
      ∃ x : s.obj i, Fresh s i x ∧ s.structMap i x = z ∧ x ∈ (s.ideal i).support := by
    induction i with
    | zero =>
      obtain ⟨x,hx⟩ := s.isoZero.hom.surjective z
      rw [s.ideal_zero,BlowupSeq.structMap_zero]
      exact ⟨x,by simp [Fresh,s.boundary_zero],hx,Scheme.IdealSheafData.mem_support_comap.mpr
        (by rw [hx]; exact hz)⟩
    | succ i ih =>
      obtain ⟨x,hx,he,hm⟩ := ih (Nat.le_of_succ_le hi)
      have ho : x ∉ (s.center i).support := fun hc => h ⟨⟨i,hi⟩,x,hx,he,hc⟩
      obtain ⟨y,hy,_⟩ := unique_preimage s i hi x ho
      refine ⟨y,(fresh_succ s i hi y).mpr (by rw [hy]; exact ⟨hx,ho⟩),?_,?_⟩
      · rw [BlowupSeq.structMap_succ,Scheme.Hom.comp_apply,hy,he]
      · have hh : y ∈ ((s.ideal i).comap (s.blowupMap i)).support :=
          Scheme.IdealSheafData.mem_support_comap.mpr (by rw [hy]; exact hm)
        rw [← s.ideal_succ i hi,Scheme.IdealSheafData.support_mul] at hh
        have hor : y ∈ (s.exceptional i).support ∨ y ∈ (s.ideal (i+1)).support := hh
        exact hor.resolve_left fun h' => ho (hy ▸ Scheme.IdealSheafData.mem_support_comap.mp h')
  obtain ⟨y,_,_,hy⟩ := lift s.length le_rfl
  change y ∈ s.finalIdeal.support at hy
  rw [done] at hy
  rw [Scheme.IdealSheafData.support_top] at hy
  exact hy

variable {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} (V : Source p)
  {J : V.Y.IdealSheafData} [IsIntegral J.subscheme] (t : MarkedSeq (V.f ≫ₘ p) J [])
  (hn : NonzeroOnComponents J) (L : PrimeLists V t hn)

/-- All residual terms away from the old boundary occur at the same step. -/
theorem residual_stage (done : t.finalIdeal = ⊤) :
    ∃ i : Fin t.length, Encounter t (J.subschemeι (genericPoint J.subscheme)) i ∧
      ∀ j : Fin t.length, ∀ e ∈ residual V t hn L j,
        let a := e.c.i ≫ₘ t.blowupMap j.val
        let x := genericPoint e.c.D.Y
        (∃ D ∈ t.boundary j.val, a x ∈ D.support) ∨
          (j = i ∧ ∃ r : e.c.D.Y ⟶ J.subscheme,
            r ≫ₘ J.subschemeι = a ≫ₘ t.structMap j.val ∧ r x = genericPoint J.subscheme ∧
            Function.Bijective (r.residueFieldMap x).hom) := by
  have := isNoetherian_of_locallyOfFiniteType (V.f ≫ₘ p)
  have hz : J.subschemeι (genericPoint J.subscheme) ∈ (J.support : Set V.Y) := by
    rw [← J.range_subschemeι]; exact Set.mem_range_self _
  obtain ⟨i,hi,uniq⟩ := first_encounter t done _ hz
  refine ⟨i,hi,?_⟩
  intro j e he a x
  by_cases h : ∃ D ∈ t.boundary j.val, a x ∈ D.support
  · exact .inl h
  obtain ⟨r,hr,hrx,hb⟩ := (residual_birational V t hn L j e he).resolve_left h
  refine .inr ⟨uniq j ?_,r,hr,hrx,hb⟩
  refine ⟨a x,fun D hd hm => h ⟨D,hd,hm⟩,?_,?_⟩
  · change (a ≫ₘ t.structMap j.val) x = _
    rw [← hr,Scheme.Hom.comp_apply,hrx]
  · classical
    have hm := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨b,_,_,eq⟩ := hm
    change b ≫ₘ (t.center j.val).subschemeι = a at eq
    rw [← eq, Scheme.Hom.comp_apply]
    change _ ∈ ((t.center j.val).support : Set (t.obj j.val))
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self _

#check @residual_stage
#print axioms first_encounter
#print axioms residual_stage
end H4.LM.Corrected.Pencil.Deformation
