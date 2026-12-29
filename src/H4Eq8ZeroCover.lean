import H4Eq8ParameterChart
import ResolutionCharZero.MaximalContact.StalkSpreading
import ResolutionCharZero.Principalization.Seq.ComponentsAlongSeq
import ResolutionCharZero.Derivations.DivisorComponents

/-! # The two loci of the deformation blowup for an arbitrary centre -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup Hironaka
open H4.LM H4.Work.T04.Hyperplane H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P X Y : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {V : Source p} {J : V.Y.IdealSheafData} {π : X ⟶ total V} {g : Y ⟶ V.Y}

/-- A cyclic ideal in a local domain cannot be the sum of two proper subideals. -/
theorem cyclic_sup {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (A B : Ideal R) (a : R) (e : A ⊔ B = Ideal.span {a}) : A ⊔ B = A ∨ A ⊔ B = B := by
  have aux (I : Ideal R) (u : R) (h : a * u ∈ I) (hu : IsUnit u) : Ideal.span {a} ≤ I := by
    obtain ⟨w,hw⟩ := hu.exists_right_inv
    rw [Ideal.span_singleton_le_iff_mem]
    simpa only [mul_assoc,hw,mul_one] using I.mul_mem_right w h
  by_cases ha : a = 0
  · left; exact le_antisymm (by rw [e,ha,Ideal.span_singleton_eq_bot.mpr rfl]; exact bot_le) le_sup_left
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp
    (show a ∈ A ⊔ B from by rw [e]; exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp
    (show x ∈ Ideal.span {a} by rw [← e]; exact Ideal.mem_sup_left hx)
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp
    (show y ∈ Ideal.span {a} by rw [← e]; exact Ideal.mem_sup_right hy)
  have ev : u + v = 1 := mul_left_cancel₀ ha (by rw [mul_add,eq,mul_one])
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (show IsUnit (u+v) by rw [ev]; exact isUnit_one) with hu|hv
  · left; exact le_antisymm (e.le.trans (aux _ _ hx hu)) le_sup_left
  · right; exact le_antisymm (e.le.trans (aux _ _ hy hv)) le_sup_right

/-- Where the parameter generates the exceptional ideal the specified model is absent. -/
theorem parameter_out (hy : IsBlowupAlongIdealSheaf g J) (i : Y ⟶ X)
    (hi : i ≫ₘ π = g ≫ₘ zeroSection V) (x : X)
    (h : stalkIdeal ((zeroSection V).ker.comap π) x = stalkIdeal ((centreIdeal V J).comap π) x) :
    x ∉ Set.range i := by
  rintro ⟨y,rfl⟩
  have hz : (zeroSection V).ker.comap (zeroSection V) = ⊥ := by
    apply le_bot_iff.mp
    rw [← centre_comap_zero V ⊥]
    apply Scheme.IdealSheafData.comap_mono
    rw [centreIdeal_eq_sup]; exact le_sup_left
  have eq : stalkIdeal (((zeroSection V).ker.comap π).comap i) y =
      stalkIdeal (((centreIdeal V J).comap π).comap i) y := by
    rw [stalkIdeal_comap,stalkIdeal_comap i ((centreIdeal V J).comap π)]
    exact congrArg (Ideal.map (i.stalkMap y).hom) h
  rw [← Scheme.IdealSheafData.comap_comp,← Scheme.IdealSheafData.comap_comp,hi,
    Scheme.IdealSheafData.comap_comp,Scheme.IdealSheafData.comap_comp (centreIdeal V J),
    centre_comap_zero,hz,Scheme.IdealSheafData.comap_bot,stalkIdeal_bot] at eq
  exact stalkIdeal_ne_bot_of_nonzeroOnComponents _ (effectiveCartierNoComponent _ _ hy.1) y eq.symm

/-- At all other points the pullback of the old ideal is Cartier on a neighbourhood,
so the given blowup, not just some birational model, receives a lift. -/
theorem zero_cover [IsIntegral X] [IsLocallyNoetherian X]
    (hb : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (hy : IsBlowupAlongIdealSheaf g J)
    (x : X) (h : stalkIdeal ((zeroSection V).ker.comap π) x ≠ stalkIdeal ((centreIdeal V J).comap π) x) :
    π x ∈ patch (param V) 0 ∧ ∃ (W : X.Opens) (l : W.toScheme ⟶ Y), x ∈ W ∧
      l ≫ₘ g = W.ι ≫ₘ π ≫ₘ down V ∧
      (centreIdeal V J).comap (W.ι ≫ₘ π) = J.comap (l ≫ₘ g) := by
  let A := (zeroSection V).ker.comap π
  let B := J.comap (π ≫ₘ down V)
  let E := (centreIdeal V J).comap π
  have de : E = A ⊔ B := by
    unfold E A B
    rw [centreIdeal_eq_sup,Scheme.IdealSheafData.comap_sup,Scheme.IdealSheafData.comap_comp]
  have hz : π x ∈ (zeroSection V).ker.support := by
    by_contra bad
    have no : x ∉ A.support := fun hx => bad (Scheme.IdealSheafData.mem_support_comap.mp hx)
    have top : stalkIdeal A x = ⊤ := Classical.byContradiction fun ne =>
      no ((mem_support_iff_stalkIdeal_ne_top _ _).mpr ne)
    apply h
    change stalkIdeal A x = stalkIdeal E x
    rw [de,stalkIdeal_sup,top,top_sup_eq]
  have hp : π x ∈ patch (param V) 0 := by
    have hr : ((zeroSection V).ker.support : Set (total V)) = Set.range (zeroSection V) := by
      rw [Scheme.Hom.support_ker,(zeroSection V).isClosedMap.isClosed_range.closure_eq]
    obtain ⟨y,ey⟩ : π x ∈ Set.range (zeroSection V) := hr ▸ hz
    rw [← ey]
    have m := mem_ix V (zeroSection V y)
    generalize ix V _ = j at m
    fin_cases j
    · exact m
    · exact (zero_not_last V y m).elim
  obtain ⟨U,a,hx,_,e⟩ := hb.1 x
  have ge : ∃ r, stalkIdeal E x = Ideal.span {r} := by
    rw [stalkIdeal_eq_map_germ _ _ U hx,e,Ideal.map_span,Set.image_singleton]; exact ⟨_,rfl⟩
  obtain ⟨r,er⟩ := ge
  have es : stalkIdeal E x = stalkIdeal A x ⊔ stalkIdeal B x := by rw [de,stalkIdeal_sup]
  have eb := es.trans ((cyclic_sup _ _ r (es.symm.trans er)).resolve_left (fun e' => h (es.trans e').symm))
  obtain ⟨W,hW,_,hw⟩ := exists_opens_stalkIdeal_eq_and_restrictIdeal_eq E B x eb
  have hc : IsLocallyGeneratedByNonZeroDivisor (J.comap (W.ι ≫ₘ π ≫ₘ down V)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    change IsLocallyGeneratedByNonZeroDivisor (restrictIdeal B W)
    rw [← hw]; exact hb.1.comap_of_isOpenImmersion _
  obtain ⟨l,hl,-⟩ := hy.existsUnique_lift _ _ hc
  refine ⟨hp,W,l,hW,hl,?_⟩
  rw [hl,Scheme.IdealSheafData.comap_comp,Scheme.IdealSheafData.comap_comp J W.ι]
  exact hw

#print axioms cyclic_sup
#print axioms parameter_out
#print axioms zero_cover
end H4.LM.Corrected.Pencil.Deformation
end
