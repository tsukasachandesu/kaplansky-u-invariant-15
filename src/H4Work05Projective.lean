import H4Work05PluckerEquations

/-! # 全等方部分空間の具体的な二つの模型の準射影性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr H4.LM
namespace H4.Work.T05.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {k : Type} [Field k] {m : ℕ} {Y Z T : Scheme.{0}}
  (code : Gr.Index ≃ Fin (m+1))

variable [CharZero k] (d : V → k) (s : Y ⟶ Spec (.of k)) (g : Y ⟶ scheme)

/-- 体と部分空間への射の組が全等方条件を表現する。 -/
structure Represents (d : V → k) (s : Y ⟶ Spec (.of k)) (g : Y ⟶ scheme) : Prop where
  valid : orthogonal (diagAt d s) g
  classify : ∀ {T : Scheme.{0}} (x : T ⟶ Spec (.of k)) (v : T ⟶ scheme),
    orthogonal (diagAt d x) v ↔ ∃! f : T ⟶ Y, (f ≫ s) = x ∧ (f ≫ g) = v

omit [CharZero k] in
theorem scalar_eq (e : Gr.Index) (v : T ⟶ Y) (z : T ⟶ pChart code k e)
    (a : (v ≫ morphism code s g) = (z ≫ pInc code k e)) :
    (v ≫ s) = scalarAt code e z := by
  rw [← overBase code s g,← Category.assoc,a,Category.assoc]; rfl

theorem closed_chart (h : Represents d s g) (e : Gr.Index) :
    IsClosedImmersion (pullback.snd (morphism code s g) (pInc code k e)) := by
  let f := morphism code s g
  let p := pullback.fst f (pInc code k e)
  let q := pullback.snd f (pInc code k e)
  have hw : (p ≫ f) = (q ≫ pInc code k e) := pullback.condition
  apply closed_zero q (equations code d e (𝟙 (pChart code k e)))
  · apply (eq_iff code d e q).mpr
    have hp := recover code s g e p q hw
    have hs := scalar_eq code s g e p q hw
    constructor
    · rw [← hs,← hp]
      intro T v i x eq
      have c := h.valid (v ≫ p) i x (by rw [Category.assoc]; exact eq)
      rw [diagAt_comp]
      rw [Scheme.Hom.comp_appTop] at c
      exact c
    · apply (cancel_mono (pInc code k e)).mp
      rw [← hs,← restrict_any code s g e p _ hp]
      exact hw
  · intro T z hz
    obtain ⟨ho,hx⟩ := (eq_iff code d e z).mp hz
    obtain ⟨v,⟨hs,hg⟩,un⟩ := (h.classify _ _).mp ho
    have hv : (v ≫ f) = (z ≫ pInc code k e) := by
      rw [show f = morphism code s g from rfl,restrict_any code s g e v _ hg,hs,hx]
    refine ⟨pullback.lift v z hv,pullback.lift_snd ..,?_⟩
    intro u hu
    have w : ((u ≫ p) ≫ f) = (z ≫ pInc code k e) := by
      rw [Category.assoc,hw,← Category.assoc,hu]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact un _ ⟨scalar_eq code s g e _ _ w,recover code s g e _ _ w⟩
    · rw [pullback.lift_snd]; exact hu

theorem closed (h : Represents d s g) : IsClosedImmersion (morphism code s g) := by
  apply IsZariskiLocalAtTarget.of_openCover (ProjectiveBaseChange.chartOpenCover k m)
  intro t
  change Fin (m+1) at t
  obtain ⟨e,rfl⟩ := code.surjective t
  exact closed_chart code d s g h e

theorem quasi (h : Represents d s g) : QuasiProjective s := by
  classical
  let : Nonempty Gr.Index := ⟨finSumFinEquiv⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=Gr.Index)).ne'
  let c := Fintype.equivFinOfCardEq hn
  have := closed c d s g h
  exact ⟨n,morphism c s g,inferInstance,overBase c s g⟩

theorem ground_qp : QuasiProjective groundMap :=
  quasi Kap15.coeff₀ groundMap groundPlane ⟨ground_valid,fun x v => ground_points x v⟩

theorem fiber_qp : QuasiProjective scalar :=
  quasi (H4.Generic.Cycles.Diagonal.Symmetric.embed ∘ Kap15.coeff₀) scalar diagonalPlane
    ⟨by
      have b : Moves (Gr.change scalar) originalPlane diagonalPlane :=
        (moves_exists (Gr.change scalar) (change_unit scalar) originalPlane).choose_spec.1
      intro T v i x eq
      exact (isotropic_iff scalar b).mp (atlas.universal_isotropic structureMap) v i x eq,
     fun x v => diagonal_points x v⟩

#print axioms ground_qp
#print axioms fiber_qp
end H4.Work.T05.Plucker
end
