import H4FlagPlaneCut
import H4Work05Infinity

/-! # 射影空間の同じ座標旗でセル分解と超平面切断を計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM (projectiveSpace projectiveMap flatDominant)
open H4.LM.Segre H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Work.T04.Hyperplane
open H4.Work.T05.Infinity
namespace H4.Work.FlagProbe.Plane
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable (k : Type) [Field k]

/-- 最後の斉次座標を 1 に規格化した開セル。 -/
def affineCell (n : ℕ) :
    Spec (.of (MvPolynomial (Fin n) k)) ≅ C k (Fin.last n) := by
  let B := Spec (.of k)
  let S := C k (Fin.last n)
  let r := chart k (Fin.last n) ≫ₘ projectiveMap k n
  let v : 𝔸(Fin n; B) ⟶ B := 𝔸(Fin n; B) ↘ B
  let g : S ⟶ 𝔸(Fin n; B) :=
    AffineSpace.homOfVector r (fun j : Fin n => coord (𝟙 S) j.castSucc)
  have gv : g ≫ₘ v = r := AffineSpace.homOfVector_over _ _
  let t : Fin (n+1) → Γ(𝔸(Fin n; B), ⊤) := Fin.lastCases 1 (AffineSpace.coord B)
  let f := make (i:=Fin.last n) v t (by simp [t])
  have fr : f ≫ₘ r = v := make_base _ _ _
  refine (AffineSpace.SpecIso (Fin n) (.of k)).symm ≪≫ ⟨f,g,?_,?_⟩
  · apply AffineSpace.hom_ext
    · change (f ≫ₘ g) ≫ₘ v = 𝟙 _ ≫ₘ v
      rw [Category.assoc,gv,fr,Category.id_comp]
    intro j
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,Scheme.Hom.id_appTop,
      show g.appTop (AffineSpace.coord B j) = coord (𝟙 S) j.castSucc from
        AffineSpace.homOfVector_appTop_coord r _ j,
      ← coord_comp,Category.comp_id]
    simp [f,t,B]
  · apply chart_ext
    · change (g ≫ₘ f) ≫ₘ r = 𝟙 S ≫ₘ r
      rw [Category.assoc,fr,gv,Category.id_comp]
    intro j
    cases j using Fin.lastCases with
    | last => rw [coord_self,coord_self]
    | cast j =>
      rw [coord_comp,show coord f j.castSucc = t j.castSucc from coord_make ..]
      unfold t
      rw [Fin.lastCases_castSucc]
      exact AffineSpace.homOfVector_appTop_coord r _ j

variable {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]

/-- 任意の同型で移した座標旗。閉部分では同じ旗の末尾を使う。 -/
theorem face_cells (d : ℕ) (e : projectiveSpace k d ⟶ X) [IsIso e] (H : Set X)
    (h : ∀ j, j ≤ d → e (face k d j) ∈ H) : Cells X H (d+1) := by
  induction d generalizing X with
  | zero =>
    obtain ⟨j,hj,he⟩ := zero_iso k
    have : IsIso j := ⟨projectiveMap k 0,hj,he⟩
    refine Cells.attach (j ≫ₘ e) (Scheme.emptyTo X) (fun x hx => ?_) ?_ ?_ (.empty _ _)
    · exact (hx ((j ≫ₘ e).surjective x)).elim
    · intro d hd y hy
      rw [Subsingleton.elim y (genericPoint (Spec (.of k))),Curve.generic_height] at hy
      exact (hd.ne (by exact_mod_cast hy)).elim
    · rw [Scheme.Hom.comp_apply,H4.Generic.generic_image j]
      exact h 0 le_rfl
  | succ d ih =>
    let a := (affineCell k (d+1)).hom
    let u : Spec (.of (MvPolynomial (Fin (d+1)) k)) ⟶ projectiveSpace k (d+1) :=
      a ≫ₘ chart k (Fin.last (d+1))
    refine Cells.attach (u ≫ₘ e) (incl k d ≫ₘ e) ?_ (positiveZero_affine k (d+1)) ?_ ?_
    · intro x hx
      obtain ⟨y,rfl⟩ := e.surjective x
      have out : y ∉ lastOpen k d := by
        rintro ⟨v,rfl⟩
        obtain ⟨w,rfl⟩ := a.surjective v
        exact hx ⟨w,rfl⟩
      obtain ⟨t,rfl⟩ := outside k y out
      exact ⟨t,rfl⟩
    · have := flatDominant u
      rw [Scheme.Hom.comp_apply,H4.Generic.generic_image u]
      exact h 0 (Nat.zero_le _)
    · refine ih (𝟙 _) _ (fun j hj => ?_)
      exact h (j+1) (Nat.succ_le_succ hj)

theorem map_cut [Infinite k] {d : ℕ} (e : projectiveSpace k d ⟶ X) [IsClosedImmersion e]
    (L : Frames X) (h : Frames.FrameChange (L.pull e) (bundle (𝟙 (projectiveSpace k d))))
    (j : ℕ) (hj : j < d) :
    L.firstPrime 0 (e (face k d j)) = prime 0 (e (face k d (j+1))) := by
  have w := cut_face k (tautological k d) j hj
  rw [act,H4.Work.T04.first_prime] at w
  rw [← L.closedPush_firstPrime e 0,← Frames.firstPrime_invariant _ h 0,w]
  exact closedPush_single _ _ _ _

#print axioms face_cells
#print axioms map_cut
end H4.Work.FlagProbe.Plane
end
