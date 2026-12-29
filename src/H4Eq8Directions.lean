import H4Eq8SplitChart

/-! # Regular coefficients of the even and odd directions on an aligned open -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

variable {v : Fin (n+1) → L} {w : Fin (n+1) → ℤ}

def sideOf (w : Fin (n+1) → ℤ) (l : Fin (n+1)) : Fin 2 := if w l % 2 = 0 then 0 else 1

theorem lower_coeff {i j : Fin (n+1)} (r : Pair w) (al : Aligned r i j)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (S : Set L) (l : Fin (n+1)) :
    v l / v (![r.1.val,r.2.val] (sideOf w l)) ∈ lower S v w i j := by
  have h := (al.mul v).trans rfl
  have hn : v r.1.val * v r.2.val ≠ 0 := h.symm ▸ mul_ne_zero hi hj
  left; right
  unfold sideOf
  split
  · rename_i hl
    refine ⟨l,r.2.val,by rw [hl,r.2.property]; decide,?_⟩
    rw [← h,mul_div_mul_right _ _ (right_ne_zero_of_mul hn)]
    rfl
  · rename_i hl
    refine ⟨r.1.val,l,by rw [r.1.property]; exact Ne.symm hl,?_⟩
    rw [← h,mul_div_mul_left _ _ (left_ne_zero_of_mul hn)]
    rfl

theorem split_data (x : Spec (.of L) ⟶ S) (r : Pair w)
    (hi : v r.1.val ≠ 0) (hj : v r.2.val ≠ 0)
    (inj : Function.Injective (atPoint x ⊤ le_top))
    (ev : ∀ l, v l / v (![r.1.val,r.2.val] (sideOf w l)) ∈ Set.range (atPoint x ⊤ le_top)) :
    ∃ R : SplitRow S n, R.pick = ![r.1.val,r.2.val] ∧ R.side = sideOf w ∧
      ∀ l, atPoint x ⊤ le_top (R.c l) = v l / v (R.pick (R.side l)) := by
  choose c hc using ev
  let a := ![r.1.val,r.2.val]
  have ha (i : Fin 2) : sideOf w (a i) = i := by
    fin_cases i <;> simp [sideOf,a,r.1.property,r.2.property]
  have hu (i : Fin 2) : c (a i) = 1 := by
    have ne : v (a i) ≠ 0 := by fin_cases i; exact hi; exact hj
    apply inj
    rw [hc,ha,map_one]
    exact div_self ne
  exact ⟨⟨a,sideOf w,ha,c,hu⟩,rfl,rfl,hc⟩

theorem in_open [IsIntegral X] (x : Spec (.of L) ⟶ X) (hx : ∀ t, x t = genericPoint X)
    {W : X.Opens} (hw : IsAffineOpen W) (hp : ⊤ ≤ x ⁻¹ᵁ W) :
    ∃ (u : Spec (.of L) ⟶ W.toScheme) (_ : IsIntegral W.toScheme), u ≫ₘ W.ι = x ∧
      (∀ t, u t = genericPoint W.toScheme) ∧ Function.Injective (atPoint u ⊤ le_top) ∧
      Set.range (atPoint x W hp) ⊆ Set.range (atPoint u ⊤ le_top) := by
  have sub : Set.range x ⊆ Set.range W.ι := by
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨_,hp (show t ∈ (⊤ : (Spec (.of L)).Opens) from trivial)⟩,rfl⟩
  let u := IsOpenImmersion.lift W.ι x sub
  have e : u ≫ₘ W.ι = x := IsOpenImmersion.lift_fac ..
  have : Nonempty W.toScheme := ⟨u (IsLocalRing.closedPoint L)⟩
  have := isIntegral_of_isOpenImmersion W.ι
  have gu (t) : u t = genericPoint W.toScheme := open_generic W.ι _ (by rw [← Scheme.Hom.comp_apply,e,hx])
  have : IsAffine W.toScheme := hw
  refine ⟨u,‹IsIntegral W.toScheme›,e,gu,point_injective u gu (isAffineOpen_top _) _,?_⟩
  rintro _ ⟨c,rfl⟩
  have le : ⊤ ≤ W.ι ⁻¹ᵁ W := fun t _ => t.property
  refine ⟨_,(atPoint_comp u W.ι le le_top c).trans ?_⟩
  simp only [e]

structure Directions (u : Spec (.of L) ⟶ S) (v : Fin (n+1) → L) (w : Fin (n+1) → ℤ)
    (r : Pair w) extends SplitRow S n where
  chosen : pick = ![r.1.val,r.2.val]
  parity : side = sideOf w
  value : ∀ l, atPoint u ⊤ le_top (c l) = v l / v (pick (side l))

variable {r : Pair w} {u : Spec (.of L) ⟶ S}

theorem Directions.swept (dir : Directions u v w r) (hi : v r.1.val ≠ 0) (hj : v r.2.val ≠ 0)
    (x : Spec (.of (RatFunc L)) ⟶ S)
    (ex : x = Spec.map (CommRingCat.ofHom (algebraMap L (RatFunc L))) ≫ₘ u)
    {g : Spec (.of (RatFunc L)) ⟶ projectiveSpace k n} (hr : Reads (sweep v w) g) :
    Reads (fun l => atPoint x ⊤ le_top (dir.c l) *
      ![1,sweep v w r.2.val / sweep v w r.1.val] (dir.side l)) g := by
  have e (l : Fin (n+1)) : atPoint x ⊤ le_top (dir.c l) *
      ![1,sweep v w r.2.val / sweep v w r.1.val] (dir.side l) = sweep v w l / sweep v w r.1.val := by
    rw [extend_value u x ex le_top le_top,RingHom.comp_apply,dir.value,dir.chosen,dir.parity]
    by_cases h : w l % 2 = 0
    · simp [sideOf,h,sweep,r.1.property,map_div₀]
    · simp only [sideOf,h,if_false,Matrix.cons_val_one,Matrix.cons_val_zero,sweep_ratio r.1.property r.2.property]
      simp only [sweep,h,r.1.property,map_div₀,if_true,if_false]
      have ne : algebraMap L (RatFunc L) (v r.2.val) ≠ 0 := (map_ne_zero _).mpr hj
      have ni : algebraMap L (RatFunc L) (v r.1.val) ≠ 0 := (map_ne_zero _).mpr hi
      field_simp
  simp only [e]
  exact hr.rescale (sweep_ne hi)

theorem Directions.original (dir : Directions u v w r) (hi : v r.1.val ≠ 0) (hj : v r.2.val ≠ 0)
    {g : Spec (.of L) ⟶ projectiveSpace k n} (hr : Reads v g) :
    Reads (fun l => atPoint u ⊤ le_top (dir.c l) *
      ![1,v r.2.val / v r.1.val] (dir.side l)) g := by
  have e (l : Fin (n+1)) : atPoint u ⊤ le_top (dir.c l) *
      ![1,v r.2.val / v r.1.val] (dir.side l) = v l / v r.1.val := by
    rw [dir.value,dir.chosen,dir.parity]
    unfold sideOf
    split
    · simp
    · simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
      field_simp
  simp only [e]
  exact hr.rescale hi

#print axioms lower_coeff
#print axioms split_data
#print axioms in_open
#print axioms Directions.swept
#print axioms Directions.original
end H4.LM.Corrected.Pencil.Diagonal
end
