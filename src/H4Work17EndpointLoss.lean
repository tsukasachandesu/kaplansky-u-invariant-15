import H4Work17EndpointModel
import H4Work17EndpointCycles

/-! # 最初の等方化を保存と同じ模型・同じ整数基底で検出する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.BaseChange H4.Initial H4.Orthogonal H4.Orthogonal.BigCell
open Kap15.LowFlag.Reduction
namespace H4.Work.T17
open T10 T10.Family
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

/-- 整数基底上で 2 を消去してから法 8 へ移す。 -/
theorem row_of_chern {S : Scheme.{0}} (d : IntegralBasis S)
    {Q : H4.Generic.Cycles.Frame.Op S} {a : CH S 0} (n : normalized d Q a)
    (c : CH S 0) (h : Q 8 a = (2 : ℤ) • c) :
    ordinary d (factor 0) = reduce 8 c := by
  have hi : indices (factor 0) = [8] := by simp [indices,factor]
  have e := n (factor 0)
  rw [hi,show (factor 0).val.2.card = 1 from Finset.card_singleton _,pow_one] at e
  change (2 : ℤ) • d (factor 0) = Q 8 a at e
  have he : d (factor 0) = c := by
    apply d.equivFun.injective
    have b := congrArg d.equivFun (e.trans h)
    rw [map_zsmul,map_zsmul] at b
    funext k
    have c := congrFun b k
    simp only [Pi.smul_apply,zsmul_eq_mul] at c
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) c
  rw [ordinary_apply,he]

variable {F : Type} [Field F] (f : K₀ →+* F) (z : V → F)

theorem aimed (hne : z ≠ 0) (hz : Diag (coeff f) z = 0) :
    ∃ e : Frame (Diag (inclusion f ∘ coeff f)) 5, direction e = inclusion f ∘ z := by
  have := charZero_stage f
  have := charZero_stage ((inclusion f).comp f)
  obtain ⟨e⟩ := split_frame f
  have h (j : V) : (inclusion f ∘ coeff f) j ≠ 0 :=
    fun a => coeff_ne f j ((inclusion f).injective (a.trans (map_zero _).symm))
  apply e.aim (diagonal_nondegenerate _ h)
  · intro h'
    apply hne
    funext j
    exact (inclusion f).injective (by rw [Pi.zero_apply,map_zero]; exact congrFun h' j)
  · rw [extend_diag,hz,map_zero]

abbrev family (e : Frame (Diag (inclusion f ∘ coeff f)) 5) :=
  splitFamily (split_square f).w
    (quotientAt (proj f) (groundProjection f)) (model_iso_plane f) e

variable (terms : ∀ {L : Type} [Field L] (g : K₀ →+* L), Terms (proj g))
    (B : ∀ {L : Type} [Field L] (g : K₀ →+* L), IntegralBasis (splitModel g))

theorem model_noetherian : AlgebraicGeometry.IsNoetherian (model f) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (proj f)
  have := QuasiCompact.compactSpace_of_compactSpace (proj f)
  exact ⟨⟩

attribute [local instance] model_noetherian

def locus : Set (model f) :=
  {y | rationalMember (m:=5) (atResidue (proj f) y) (quotientAt (proj f) (groundProjection f) y) z}

def incidence : CH (model f) 0 := cl 0 (part 8 (components (locus f z)))

def splitIncidence (e : Frame (Diag (inclusion f ∘ coeff f)) 5) : CH (splitModel f) 0 :=
  cl 0 (part 8 (components (family f e).incident))

theorem restrict_incidence (e : Frame (Diag (inclusion f ∘ coeff f)) 5)
    (axis : direction e = inclusion f ∘ z) :
    restriction f 0 (incidence f z) = splitIncidence f e := by
  have flat := (finite_cover (split_square f)).1
  have fin := (finite_cover (split_square f)).2.1
  change cl 0 (BaseChange.pullCycle (splitMap f) (part 8 (components (locus f z)))) = _
  have hc : IsClosed (locus f z) := closed_member _ _ _
  rw [pull_components_part (splitMap f) hc,splitIncidence,family,
    splitFamily_incidence _ _ _ _ axis]
  rfl

/-- (H) に反する元を、保存で使う Family.M₂ の中に取る。
入射集合の全成分を同時に扱うため、反対 Schubert 類も既約性も使わない。 -/
theorem family_loss (e : Frame (Diag (inclusion f ∘ coeff f)) 5)
    (axis : direction e = inclusion f ∘ z)
    (row8 : ordinary (B f) (factor 0) = reduce 8 (splitIncidence f e)) :
    ∃ x : M₂ @terms f, same (coordinates f @terms @B x) ⟨0,0,1⟩ := by
  have := charZero_stage f
  have : GeometricallyIntegral (proj f) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip Gr.geometric_ground
  have : IsIntegral (model f) := GeometricallyIntegral.isIntegral_of_subsingleton (proj f)
  have mem : reduce 8 (incidence f z) ∈ Corrected.chow (model f) 8 := by
    apply (Low.chow_eq (proj f) 8).ge
    exact ⟨_,part_homogeneous 8 (components (locus f z)),rfl⟩
  obtain ⟨x,hx⟩ := (reduction (terms f)).surjective (resolve f) 8 ⟨_,mem⟩
  change x.val.1 = reduce 8 (incidence f z) at hx
  let D := corrected (terms f)
  let w : D.M 2 := ⟨D.v (D.v x.val), D.v_mem 2 (D.v_mem 5 x.property)⟩
  have hr : restriction f 8 x.val.1 = ordinary (B f) (factor 0) := by
    rw [hx,restriction8,mod8_reduce,restrict_incidence f z e axis,row8]
  have val : T09.after (ordinary (B f)) (restriction f 8) w.val = (0,0,4) := by
    change T09.after _ _ (timesV _ (timesV _ x.val)) = _
    rw [T09.after_v,T10.restrict_v,T09.probe_square]
    change (0,0,4 * T09.coeff _ (factor 0) (restriction f 8 x.val.1)) = _
    rw [hr,T09.coeff_basis,if_pos rfl,mul_one]
  refine ⟨(identify (terms f)).symm w,?_⟩
  change same (decode (T09.after (ordinary (B f)) (restriction f 8) w.val)) _
  rw [val]
  exact T10.decode_encode ⟨0,0,1⟩

/-- 原稿の (H) から異方性へ。09 で使う整数基底の規格化と
固定直線の入射に対する c₈ の式を適用する。 -/
theorem aniso_of_good {Q : H4.Generic.Cycles.Frame.Op (splitModel f)}
    {a : CH (splitModel f) 0} (n : normalized (B f) Q a)
    (chern : ∀ e : Frame (Diag (inclusion f ∘ coeff f)) 5,
      Q 8 a = (2 : ℤ) • splitIncidence f e)
    (good : Good (coordinates f @terms @B)) :
    Aniso (coeff f) := by
  intro v hv
  by_contra hv'
  have h : Diag (coeff f) v = 0 := by
    simpa only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,_root_.sq] using hv
  obtain ⟨e,axis⟩ := aimed f v hv' h
  exact no_point good (family_loss f v @terms @B e axis
    (row_of_chern _ n _ (chern e)))

#print axioms aniso_of_good
#print axioms row_of_chern
#print axioms aimed
#print axioms restrict_incidence
#print axioms family_loss
end H4.Work.T17
end
