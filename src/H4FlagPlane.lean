import H4SurfaceHyperplane
import H4SeedGrFaceIdeal
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # 座標超平面 Pⁿ ⟶ Pⁿ⁺¹ とその方程式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM H4.LM.ProjectiveBaseChange H4.LM.Segre
namespace H4.Work.FlagProbe.Plane
local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp
open H4.Work.T04.Hyperplane
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
variable (k : Type) [Field k] {n : ℕ} {T : Scheme.{0}}
abbrev I (n : ℕ) := Fin (n+1)
abbrev C (i : I n) := Spec (.of (RingAt k i))

def put (i : I n) : C k i ⟶ C k i.castSucc :=
  make (chart k i ≫ₘ projectiveMap k n)
    (Fin.lastCases 0 (coord (𝟙 (C k i)))) (by simp)

theorem entry (i : I n) (a : T ⟶ C k i) (j : I n) :
    coord (a ≫ₘ put k i) j.castSucc = coord a j := by
  rw [coord_comp, put, coord_make, Fin.lastCases_castSucc, ← coord_comp,Category.comp_id]

theorem last_zero (i : I n) (a : T ⟶ C k i) :
    coord (a ≫ₘ put k i) (Fin.last (n+1)) = 0 := by
  rw [coord_comp, put, coord_make, Fin.lastCases_last, map_zero]

@[reassoc] theorem put_base (i : I n) :
    put k i ≫ₘ chart k i.castSucc ≫ₘ projectiveMap k (n+1) = chart k i ≫ₘ projectiveMap k n :=
  make_base .. 

def incl (n : ℕ) : projectiveSpace k n ⟶ projectiveSpace k (n+1) :=
  (chartOpenCover k n).glueMorphisms (fun i => put k i ≫ₘ chart k i.castSucc) (by
    intro i j
    change I n at i j
    let l := pullback.fst (chart k i) (chart k j)
    let r := pullback.snd (chart k i) (chart k j)
    change l ≫ₘ put k i ≫ₘ chart k i.castSucc = r ≫ₘ put k j ≫ₘ chart k j.castSucc
    rw [← Category.assoc, ← Category.assoc]
    apply chart_eq
    · simp only [Category.assoc, put_base, l, r, pullback.condition_assoc]
    · intro t
      cases t using Fin.lastCases with
      | last => rw [last_zero, last_zero, mul_zero]
      | cast u => rw [entry, entry, entry, transition l r pullback.condition u])

@[reassoc] theorem chart_incl (i : I n) :
    chart k i ≫ₘ incl k n = put k i ≫ₘ chart k i.castSucc :=
  Scheme.Cover.ι_glueMorphisms (chartOpenCover k n) _ _ i

@[reassoc] theorem over_base (n : ℕ) :
    incl k n ≫ₘ projectiveMap k (n+1) = projectiveMap k n := by
  apply (chartOpenCover k n).hom_ext
  intro i
  change I n at i
  exact (chart_incl_assoc k i _).trans (put_base k i)

theorem pair_ext (i j : I n) (a : T ⟶ C k i) (b : T ⟶ C k j)
    (e : a ≫ₘ chart k i ≫ₘ incl k n = b ≫ₘ chart k j ≫ₘ incl k n) :
    a ≫ₘ chart k i = b ≫ₘ chart k j := by
  apply chart_eq
  · simpa only [Category.assoc,over_base] using congrArg (· ≫ₘ projectiveMap k (n+1)) e
  · rw [chart_incl,chart_incl,← Category.assoc,← Category.assoc] at e
    intro u
    simpa only [entry] using transition _ _ e u.castSucc

instance mono (n : ℕ) : Mono (incl k n) where
  right_cancellation {T} a b h := by
    apply ((chartOpenCover k n).pullback₁ a).hom_ext
    intro i
    change I n at i
    let p := pullback.fst a (chart k i)
    let q := pullback.snd a (chart k i)
    change p ≫ₘ a = p ≫ₘ b
    rw [show p ≫ₘ a = q ≫ₘ chart k i from pullback.condition]
    apply ((chartOpenCover k n).pullback₁ (p ≫ₘ b)).hom_ext
    intro j
    change I n at j
    let r := pullback.fst (p ≫ₘ b) (chart k j)
    let s := pullback.snd (p ≫ₘ b) (chart k j)
    change r ≫ₘ q ≫ₘ chart k i = r ≫ₘ p ≫ₘ b
    have e : r ≫ₘ p ≫ₘ b = s ≫ₘ chart k j := pullback.condition
    rw [e,← Category.assoc]
    apply pair_ext
    rw [Category.assoc, ← Category.assoc s, ← e, ← Category.assoc q,
      show q ≫ₘ chart k i = p ≫ₘ a from pullback.condition.symm]
    simp only [Category.assoc,h]

instance closed (n : ℕ) : IsClosedImmersion (incl k n) := by
  have := properProjectiveMap k (n+1)
  have : IsProper (incl k n ≫ₘ projectiveMap k (n+1)) := by
    rw [over_base]; exact properProjectiveMap k n
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp _ (projectiveMap k (n+1)),inferInstance⟩


/-- 任意の試験スキームで、像に入る条件を一つの座標で判定する。 -/
theorem vanishes (i : I (n+1)) (a : T ⟶ C k i) (b : T ⟶ projectiveSpace k n)
    (e : a ≫ₘ chart k i = b ≫ₘ incl k n) :
    coord a (Fin.last (n+1)) = 0 := by
  let c := (chartOpenCover k n).pullback₁ b
  apply Scheme.OpenCover.ext_elem _ _ c
  intro j
  change I n at j
  let r := pullback.fst b (chart k j)
  let s := pullback.snd b (chart k j)
  have eq : (r ≫ₘ a) ≫ₘ chart k i = (s ≫ₘ put k j) ≫ₘ chart k j.castSucc := by
    rw [Category.assoc,e,Category.assoc,← chart_incl,← Category.assoc,
      show r ≫ₘ b = s ≫ₘ chart k j from pullback.condition, Category.assoc]
  have h := transition _ _ eq (Fin.last (n+1))
  rw [last_zero,mul_zero,coord_comp] at h
  exact (show r.appTop (coord a (Fin.last (n+1))) = r.appTop 0 by rw [h,map_zero])

def dropLast (i : I n) (a : T ⟶ C k i.castSucc) : T ⟶ C k i :=
  make (a ≫ₘ chart k i.castSucc ≫ₘ projectiveMap k (n+1))
    (fun j => coord a j.castSucc) (by simp)

theorem back (i : I n) (a : T ⟶ C k i.castSucc)
    (h : coord a (Fin.last (n+1)) = 0) :
    dropLast k i a ≫ₘ put k i = a := by
  apply chart_ext
  · rw [Category.assoc, put_base, dropLast, make_base]
  · intro t
    cases t using Fin.lastCases with
    | last => rw [last_zero,h]
    | cast j => rw [entry,dropLast,coord_make]

theorem restrict_top {D X : Scheme.{0}} (g : D ⟶ X) (U : X.Opens) :
    U.topIso.hom ≫ₘ g.app U = (g ∣_ U).appTop ≫ₘ (g ⁻¹ᵁ U).topIso.hom := by
  rw [Scheme.Opens.topIso_hom,Scheme.Opens.topIso_hom,morphismRestrict_appTop,
    Category.assoc, ← Functor.map_comp]
  rw [g.naturality]
  congr 2

open H4.Generic.Cycles

/-- 基底変換で自明化の選択が変わっても、各枠が標準座標から来ることを保つ。 -/
def Standard {n : ℕ} (L : H4.Generic.Cycles.Frames (projectiveSpace k n)) : Prop :=
  ∀ i : I n, ∃ s : L.Section, ∀ x, ∃ j : I n,
    ∃ h : L.U x ≤ patch (𝟙 (projectiveSpace k n)) j,
      s.coord x = coeff (𝟙 _) h i

theorem tautological (n : ℕ) : Standard k (bundle (𝟙 (projectiveSpace k n))) :=
  fun i => ⟨sectionAt _ i,fun x => ⟨idx _ x,le_rfl,rfl⟩⟩


theorem lift_id {U : (projectiveSpace k n).Opens} {i : I n}
    (h : U ≤ patch (𝟙 (projectiveSpace k n)) i) :
    lift (𝟙 _) h ≫ₘ chart k i = U.ι := by rw [lift_chart,Category.comp_id]

theorem normalize (i : I n) (b : T ⟶ projectiveSpace k n)
    (a : T ⟶ C k i.castSucc) (e : a ≫ₘ chart k i.castSucc = b ≫ₘ incl k n) :
    dropLast k i a ≫ₘ chart k i = b := by
  apply (cancel_mono (incl k n)).mp
  rw [Category.assoc,chart_incl,← Category.assoc,back k i a (vanishes k _ _ b e),e]

theorem avoid_last (n : ℕ) (x : projectiveSpace k n) :
    incl k n x ∉ (chart k (Fin.last (n+1))).opensRange := by
  obtain ⟨i,a,rfl⟩ := (chartOpenCover k n).exists_eq x
  change I n at i
  change C k i at a
  change a ∉ (chart k i ≫ₘ incl k n) ⁻¹ᵁ (chart k (Fin.last (n+1))).opensRange
  rw [chart_incl]
  change a ∉ (put k i ≫ₘ chart k i.castSucc) ⁻¹ᵁ (chart k (Fin.last (n+1))).opensRange
  rw [chart_preimage,put,coord_make,Fin.lastCases_last,Scheme.basicOpen_zero]
  exact fun h => h

theorem standard_restrict {L : H4.Generic.Cycles.Frames (projectiveSpace k (n+1))} (hL : Standard k L) :
    Standard k (L.pull (incl k n)) := by
  intro i
  obtain ⟨s,hs⟩ := hL i.castSucc
  refine ⟨s.pull (incl k n),fun x => ?_⟩
  obtain ⟨j,hj,e⟩ := hs (incl k n x)
  cases j using Fin.lastCases with
  | last => exact (avoid_last k n x (hj (L.mem _))).elim
  | cast j =>
    let U := L.U (incl k n x)
    let V := incl k n ⁻¹ᵁ U
    let a := (incl k n ∣_ U) ≫ₘ lift (𝟙 _) hj
    have eq : a ≫ₘ chart k j.castSucc = V.ι ≫ₘ incl k n := by
      unfold a
      rw [Category.assoc,lift_id,morphismRestrict_ι]
    have en := normalize k j V.ι a eq
    have h : V ≤ patch (𝟙 (projectiveSpace k n)) j := by
      intro y hy
      exact ⟨dropLast k j a ⟨y,hy⟩,by rw [← Scheme.Hom.comp_apply,en];rfl⟩
    have ha : dropLast k j a = lift (𝟙 _) h :=
      (cancel_mono (chart k j)).mp (en.trans (lift_id k h).symm)
    refine ⟨j,h,?_⟩
    change (incl k n).app U (s.coord (incl k n x)) = coeff (𝟙 _) h i
    rw [e,coeff,← CommRingCat.comp_apply,restrict_top,CommRingCat.comp_apply,
      ← coord_comp,coeff,← ha,dropLast,coord_make]

open HomogeneousLocalization
instance integral (n : ℕ) : IsIntegral (projectiveSpace k n) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n+1)) k
  let η : ProjectiveSpectrum A :=
    ⟨⊥, show (⊥ : Ideal (MvPolynomial (Fin (n+1)) k)).IsPrime from Ideal.isPrime_bot,
      fun h => MvPolynomial.X_ne_zero (0 : Fin (n+1)) (R:=k)
        (h (HomogeneousIdeal.mem_irrelevant_of_mem A Nat.zero_lt_one
          (X_mem_totalDegreeGrading_one k n 0)))⟩
  have generic : IsGenericPoint η Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact (ProjectiveSpectrum.le_iff_mem_closure _ η y).mp (show
      (⊥ : HomogeneousIdeal A) ≤ y.asHomogeneousIdeal from bot_le)
  have ir : IrreducibleSpace (projectiveSpace k n) := (irreducibleSpace_def _).mpr generic.isIrreducible
  have red : AlgebraicGeometry.IsReduced (projectiveSpace k n) := by
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro x
    change ProjectiveSpectrum A at x
    let P := x.asHomogeneousIdeal.toIdeal
    have : P.IsPrime := x.isPrime
    have : _root_.IsReduced (CommRingCat.of (AtPrime A P)) :=
      isReduced_of_injective (algebraMap (AtPrime A P) (Localization.AtPrime P))
        (val_injective P.primeCompl)
    exact isReduced_of_injective (Proj.stalkIso A x).hom.hom
      (Proj.stalkIso A x).commRingCatIsoToRingEquiv.injective
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance proper (n : ℕ) : IsProper (projectiveMap k n) := properProjectiveMap k n

instance noeth (n : ℕ) : AlgebraicGeometry.IsNoetherian (projectiveSpace k n) :=
  Hironaka.isNoetherian_of_locallyOfFiniteType (projectiveMap k n)

end H4.Work.FlagProbe.Plane
end
