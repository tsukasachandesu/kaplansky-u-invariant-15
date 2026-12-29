import H4LogMonomial
import H4HironakaIAS
import ResolutionCharZero.Principalization.Seq.MarkedSeqLevels
import ResolutionCharZero.Resolution.ExtractComponents
import ResolutionCharZero.Blowup.NoSuperfluous

/-!
# IAS の主化で指定した閉集合の逆像を滑らかな因子で覆う

変換イデアルの零集合と境界を同時に追う。最終段では変換イデアルは単位なので
境界だけが残る。標数零の滑らかなモデル上で、補集合を変えない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open Scheme.IdealSheafData
namespace H4.LM.IAS
variable {k : Type} [Field k] {X : Scheme.{0}} {q : X ⟶ Spec (.of k)}
    {I : X.IdealSheafData}

private theorem mem_mul {T : Scheme.{0}} (J K : T.IdealSheafData) (x : T) :
    x ∈ (J * K).support ↔ x ∈ J.support ∨ x ∈ K.support := by
  change x ∈ ((J * K).support : Set T) ↔ x ∈ (J.support : Set T) ∪ (K.support : Set T)
  simp

private theorem over_support (s : MarkedSeq q I []) :
    s.toBlowupSeq.CentersOver (I.support : Set X) := by
  have step (i : ℕ) (hi : i ≤ s.length) (y : s.obj i) (h : y ∈ (s.ideal i).support) :
      s.toBlowupSeq.structMap i y ∈ I.support := by
    induction i with
    | zero =>
      rw [s.ideal_zero] at h
      exact mem_support_comap.mp h
    | succ i ih =>
      rw [BlowupSeq.structMap_succ,Scheme.Hom.comp_apply]
      apply ih (Nat.le_of_succ_le hi)
      apply (mem_support_comap (f := s.toBlowupSeq.blowupMap i) (I := s.ideal i) (x := y)).mp
      rw [← s.ideal_succ i hi]
      exact (mem_mul _ _ _).mpr (.inr h)
  intro i hi y hy
  exact step i hi.le y (support_antitone (s.ideal_vanishes i hi) hy)

private theorem boundary_covers [AlgebraicGeometry.IsNoetherian X]
    (s : MarkedSeq q I []) (hs : s.finalIdeal = ⊤) (y : s.toBlowupSeq.top)
    (hy : s.toBlowupSeq.topMap y ∈ I.support) :
    ∃ D ∈ s.finalBoundary, y ∈ D.support := by
  have step (i : ℕ) (hi : i ≤ s.length) (x : s.obj i)
      (hx : s.toBlowupSeq.structMap i x ∈ I.support) :
      x ∈ (s.ideal i).support ∨ ∃ D ∈ s.boundary i, x ∈ D.support := by
    induction i with
    | zero =>
      left
      rw [s.ideal_zero]
      exact mem_support_comap.mpr hx
    | succ i ih =>
      rw [BlowupSeq.structMap_succ,Scheme.Hom.comp_apply] at hx
      have := s.isNoetherian_obj (i+1) hi
      let π := s.toBlowupSeq.blowupMap i
      rw [s.boundary_succ_eq i hi]
      by_cases hz : π x ∈ (s.center i).support
      · exact .inr ⟨s.exceptional i,List.mem_append.mpr (.inr (List.mem_singleton_self _)),
          mem_support_comap.mpr hz⟩
      rcases ih (Nat.le_of_succ_le hi) (π x) hx with h|⟨D,hd,h⟩
      · have g : x ∈ ((s.ideal i).comap π).support := mem_support_comap.mpr h
        unfold π at g
        rw [← s.ideal_succ i hi,mem_mul] at g
        exact .inl (g.resolve_left (mt mem_support_comap.mp hz))
      · refine .inr ⟨_, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨D,hd,rfl⟩)),?_⟩
        change x ∈ ((Desingularization.Blowup.strictTransform π (s.center i) D).support : Set _)
        rw [support_strictTransform]
        exact subset_closure (Set.mem_preimage.mpr ⟨h,hz⟩)
  rcases step s.length le_rfl y hy with h|h
  · change y ∈ s.finalIdeal.support at h
    rw [hs] at h
    simp at h
    exact False.elim h
  · exact h

private theorem proper_map [AlgebraicGeometry.IsNoetherian X] (b : BlowupSeq X) :
    IsProper b.topMap := by
  suffices ∀ i, i ≤ b.length → IsProper (b.structMap i) from this b.length le_rfl
  intro i
  induction i with
  | zero => intro _; rw [b.structMap_zero]; infer_instance
  | succ i ih =>
    intro hi
    have := isNoetherian_blowupSeq_obj b i (Nat.le_of_succ_le hi)
    have := ih (Nat.le_of_succ_le hi)
    have := Desingularization.Blowup.blowupIsProper _ _ _ _ (b.isBlowup_blowupMap i hi)
    rw [b.structMap_succ]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- 滑らかな整準射影モデルの真閉部分集合を、補集合を保って SNC 境界で覆う。
整性は各境界因子が既約成分を含まないことから従う。 -/
theorem resolve_support [CharZero k] [IsIntegral X] (q : X ⟶ Spec (.of k))
    [Smooth q] [QuasiCompact q] (qp : QuasiProjective q)
    (I : X.IdealSheafData) (off : genericPoint X ∉ I.support) :
    ∃ Y : Source q, Y.image = genericPoint X ∧ LogModel.birational Y ∧
      IsIso (Y.f ∣_ I.support.compl) ∧
      ∃ E : List Y.Y.IdealSheafData, IsSNCPosition (Y.f ≫ q) E ∧
        ∀ y : Y.Y, Y.f y ∈ I.support → ∃ D ∈ E, y ∈ D.support := by
  have := isNoetherian_of_locallyOfFiniteType q
  have hn : NonzeroOnComponents I := by
    intro C hc h
    rw [irreducibleComponents_eq_singleton,Set.mem_singleton_iff] at hc
    exact off (h (by rw [hc]; trivial))
  let s := kollarPrincipalization k X q I hn [] (isSNCPosition_nil q)
  let b := s.toBlowupSeq
  have done : s.finalIdeal = ⊤ :=
    isPrincAlg_kollarPrincipalization.final_eq_top k X q I hn [] (isSNCPosition_nil q)
  have snc : IsSNCPosition (b.topMap ≫ q) s.finalBoundary :=
    s.isSNCPosition_boundary_of_isNoetherian (isSNCPosition_nil q) s.length le_rfl
  have cov := boundary_covers s done
  let U : X.Opens := I.support.compl
  let V := b.topMap ⁻¹ᵁ U
  have hi : IsIso (b.topMap ∣_ U) :=
    isIso_restrict_topMap_of_centersOver b _ U disjoint_compl_left (over_support s)
  have : Nonempty V := ⟨inv (b.topMap ∣_ U) (⟨genericPoint X,off⟩ : U)⟩
  have : IsOpenImmersion (V.ι ≫ b.topMap) := by
    rw [show (V.ι ≫ b.topMap) = ((b.topMap ∣_ U) ≫ U.ι) from (morphismRestrict_ι _ _).symm]
    infer_instance
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion (V.ι ≫ b.topMap)
  have hd : Dense (V : Set b.top) := by
    apply dense_of_forall_mem_of_isGenericPoint
    intro C hc η hη hmem
    obtain ⟨D,hD,h⟩ := cov η hmem
    apply effectiveCartierNoComponent _ _ (snc.1 D hD).1 C hc
    exact fun y hy => (hη.specializes hy).mem_closed D.support.isClosed h
  have irr := ((irreducibleSpace_def V.toScheme).mp inferInstance).image
    V.ι V.ι.continuous.continuousOn
  rw [Set.top_eq_univ,Set.image_univ,V.range_ι] at irr
  have : IrreducibleSpace b.top := by
    apply (irreducibleSpace_def _).mpr
    rw [Set.top_eq_univ,← hd.closure_eq]
    exact irr.closure
  have smooth : Smooth (b.topMap ≫ q) := s.smooth_structMapOver s.length le_rfl
  have := Hironaka.isReduced_of_smooth (b.topMap ≫ q)
  have := isIntegral_of_irreducibleSpace_of_isReduced b.top
  have := proper_map b
  let Y : Source q := {
    Y := b.top
    f := b.topMap
    qp := quasiProjectiveTop (blowupPreservesQP k) q qp b }
  obtain ⟨he,hκ⟩ := genericOfOpenImmersion b.topMap (𝟙 X) V
  rw [Category.comp_id] at he hκ
  have dim := (genericHeightOpen (b.topMap ≫ q) V.ι).trans
    (genericHeightOpen q (V.ι ≫ b.topMap)).symm
  exact ⟨Y,he,⟨dim.trans (congrArg Order.height he.symm),hκ⟩,hi,_,snc,cov⟩

#check @resolve_support
#print axioms resolve_support
end H4.LM.IAS
end
