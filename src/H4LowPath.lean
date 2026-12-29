import H4LowFlag
import H4NonsquareFiber

/-! Construct the restriction along an existing ChartPath.  The rank 16
entry is the actual form b of Reached.extend.  The other three entries
come from Indices.tail, so their composite field map is exactly p.g. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.LowFlag
open H4.Generic H4.Generic.Cycles H4Coordinates QuadricCycle.Chart
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 700000

/-- The only outstanding Chow group input for the restriction maps is
generation modulo eight in codimension two away from the generic point. -/
def QuadricInput : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {m : ℕ}, 9 ≤ m + 3 →
    ∀ (b : Fin (m+3) → K) (hb : ∀ i, b i ≠ 0),
    letI := projectBase_geometricallyIntegral b hb
    letI := GeometricallyIntegral.isIntegral_of_subsingleton (projectBase b)
    ∀ {W : Scheme.{0}} [IsIntegral W] (w : W ⟶ Spec (.of K)),
      Low.GeneratedAt w (projectBase b) 2 8

theorem hyperplane_generated {K : Type} [Field K] [CharZero K] {m : ℕ}
    (hr : 5 ≤ m+3) (b : Fin (m+3) → K) (hb : ∀ i, b i ≠ 0)
    [IsIntegral (projective b)] {W : Scheme.{0}} [IsIntegral W] (w : W ⟶ Spec (.of K)) :
    Low.Generated w (projectBase b) 1 := by
  obtain _ | _ | m := m
  · omega
  · omega
  let g : Spec (.of W.functionField) ⟶ Spec (.of K) := eta W ≫ₛ w
  exact Cuts.generated_of_spans w (projectBase b) (Cuts.hyperplane_codim b hb g)
    (Cuts.hyperplane_avoids b hb g) (Cuts.spans_one b g hb)

theorem quadricInput_of_squares (h : Cuts.SquareGeneration) : QuadricInput := by
  intro K _ _ m hr b hb
  obtain _ | _ | m := m
  · omega
  · omega
  have := projectBase_geometricallyIntegral b hb
  have := GeometricallyIntegral.isIntegral_of_subsingleton (projectBase b)
  intro W _ w
  let g : Spec (.of W.functionField) ⟶ Spec (.of K) := eta W ≫ₛ w
  refine Low.Generated.at_coeff w (projectBase b) ?_ 8
  exact Cuts.generated_of_spans w (projectBase b) (Cuts.doubleCut_codim b hb g)
    (Cuts.doubleCut_avoids b hb g) (h (n := m) hr b hb g)

theorem quadricInput_of_affine (h : Cuts.AffineVanishing) : QuadricInput :=
  quadricInput_of_squares (Cuts.squareGeneration_iff_affine.mpr h)

theorem quadricInput_of_anisoEight (h : Cuts.Pencil.AnisoEight) : QuadricInput :=
  quadricInput_of_squares (Cuts.Pencil.squareGeneration_iff_anisoEight.mpr h)

theorem quadricInput_of_seven (h : Cuts.Pencil.SevenNonsquare) : QuadricInput :=
  quadricInput_of_squares (Cuts.Pencil.squareGeneration_of_seven h)

theorem quadricInput_of_sections (h : Cuts.SectionGeneration) : QuadricInput :=
  quadricInput_of_squares (by intro K _ _ m hr b hb E _ g; exact (h hr b hb g).2)

#print axioms hyperplane_generated
#print axioms quadricInput_of_squares
#print axioms quadricInput_of_affine
#print axioms quadricInput_of_seven

variable {F L : Type} [Field F] [Field L] {V : Scheme.{0}} {m : ℕ}
    (b : Fin (m+3) → F) [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand b + 0*t)]
    (hb : ∀ i, b i ≠ 0)

set_option backward.isDefEq.respectTransparency false in
theorem nextBase_pullback [IsIntegral (projective b)] (v : V ⟶ Spec (.of F)) :
    IsPullback (pullback.snd (eta (projective b) ≫ₛ projectBase b) v)
      (nextBase b hb v) v (Spec.map (CommRingCat.ofHom (algebraMap F (Chart b)))) := by
  let e := Scheme.Spec.mapIso (projectiveField b hb).toCommRingCatIso.op
  refine (IsPullback.of_hasPullback (eta (projective b) ≫ₛ projectBase b) v).flip.of_iso
    (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by rw [Iso.refl_hom,Category.id_comp]; rfl)
    (by simp) ?_
  rw [Iso.refl_hom,Category.comp_id]
  let i := CommRingCat.ofHom (algebraMap F (Chart b))
  let j := CommRingCat.ofHom (projectiveField b hb).toRingHom
  have hj : i ≫ₛ j = CommRingCat.ofHom (projectiveBaseMap b hb) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (projectiveField_const b hb)
  exact (spec_base b hb).symm.trans ((congrArg Spec.map hj.symm).trans (Spec.map_comp i j))

omit [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand b + 0*t)] in
theorem data_of_input [CharZero F] [IsIntegral (projective b)]
    (h : QuadricInput) (hr : 9 ≤ m+3) (v : V ⟶ Spec (.of F))
    [GeometricallyIntegral v] [LocallyOfFiniteType v] [QuasiCompact v]
    (nz : ∀ i, b i ≠ 0) : Data v b := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton v
  have := projectBase_geometricallyIntegral b nz
  exact { gen := ⟨h hr b nz v,fun i _ _ => hyperplane_generated (by omega) b nz (i ≫ₛ v)⟩ }

theorem of_chartPath {p : F →+* L} {ds : List ℕ} (h : QuadricInput) (path : ChartPath F L p ds)
    (hr : ∀ n ∈ ds, 9 ≤ n) [zero : CharZero F] (v : V ⟶ Spec (.of F))
    [gi : GeometricallyIntegral v] [ft : LocallyOfFiniteType v] [qc : QuasiCompact v] :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ baseSpec L) (r : Two V →+ Two Z),
      GeometricallyIntegral z ∧ Along p ds v z r := by
  revert zero
  induction path generalizing V with
  | nil => intro _; exact ⟨_,v,_,inferInstance,.nil v⟩
  | @cons K E instK instE n c hc ns q es rest ih =>
    intro zero
    have := (projective_integral_open c hc).1
    have d := data_of_input c h (hr _ (by simp)) v hc
    have pb := nextBase_pullback c hc v
    have : GeometricallyIntegral (nextBase c hc v) := MorphismProperty.of_isPullback pb inferInstance
    have : LocallyOfFiniteType (nextBase c hc v) := MorphismProperty.of_isPullback pb inferInstance
    have : QuasiCompact (nextBase c hc v) := MorphismProperty.of_isPullback pb inferInstance
    have : CharZero (Chart c) := charZero_of_injective_algebraMap (algebraMap K (Chart c)).injective
    obtain ⟨Z,z,r,hz,tail⟩ := ih (fun i hi => hr i (List.mem_cons_of_mem _ hi)) (nextBase c hc v)
    exact ⟨Z,z,_,hz,.cons c hc d tail⟩

section Indices
variable {f : K₀ →+* F} {a : Fin 16 → F}
  [hn : Fact (∀ t : Rat14 F, t^2 ≠ rad a + 0*t)] [IsIntegral (projective a)]

local instance chart16path : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m:=13) a + 0*t) := hn

/-- Build the first and remaining restrictions simultaneously, keeping the
first quadric fixed even when different charts give the same field map. -/
theorem restrictions (p : H4Index.Indices f a) (ha : Aniso a)
    (h : QuadricInput) (v : V ⟶ Spec (.of F))
    [GeometricallyIntegral v] [LocallyOfFiniteType v] [QuasiCompact v] :
    ∃ (d : Data v a) (Z : Scheme.{0}) (z : Z ⟶ baseSpec p.L)
      (r : Two (fiber (projectBase a) v) →+ Two Z),
      GeometricallyIntegral z ∧
      Along p.g [14,12,10] (nextBase (m:=13) a (anisotropic_coeff_ne_zero a ha) v) z r ∧
      Function.Surjective d.map ∧ Function.Surjective (r.comp d.map) := by
  have := charZero_stage f
  have nz := anisotropic_coeff_ne_zero a ha
  have d := data_of_input (m:=13) a h (by decide) v nz
  have pb := nextBase_pullback (m:=13) a nz v
  let u := nextBase (m:=13) a nz v
  have hu : GeometricallyIntegral u := MorphismProperty.of_isPullback pb inferInstance
  have hf : LocallyOfFiniteType u := MorphismProperty.of_isPullback pb inferInstance
  have hq : QuasiCompact u := MorphismProperty.of_isPullback pb inferInstance
  have : CharZero (Quad a) := charZero_stage ((algebraMap F (Quad a)).comp f)
  obtain ⟨Z,z,r,hz,hr⟩ := of_chartPath h p.tail.path (by simp) u (gi:=hu) (ft:=hf) (qc:=hq)
  exact ⟨d,Z,z,r,hz,hr,d.onto,hr.onto.comp d.onto⟩
end Indices

#print axioms of_chartPath
#print axioms restrictions
end Kap15.LowFlag
end
