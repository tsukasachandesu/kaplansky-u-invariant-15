import H4SeedProducts
import H4SeedFiber

/-!
# 入射多様体から一般ファイバーへの生成の移送

G ← Z ← P の左の射はアフィン空間をファイバーに持ち、右の射は
平坦な前埋め込み。Z 上での Chern 作用素も、零切断の公式も使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.Generic.Cycles.Frame
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.Truncated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {P G Z : Scheme.{0}} [IsIntegral G] [IsIntegral P]
  [AlgebraicGeometry.IsNoetherian G] [AlgebraicGeometry.IsNoetherian Z]
  {q : Z ⟶ G} [Flat q] [LocallyOfFinitePresentation q]
  (h : Rank q 99) (j : P ⟶ Z) [IsPreimmersion j] [Flat j]

def toFiber : CH G 0 →+ CH P 0 := (openChow j 0).comp h.pull

theorem toFiber_unit :
    toFiber h j (prime 0 (genericPoint G)) = prime 0 (genericPoint P) := by
  have := h.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q
  obtain ⟨z,_,maximal,hz⟩ := Diagonal.pulls_rank h (genericPoint G)
  have ez : z = genericPoint Z := (Specializes.antisymm (genericPoint_specializes _)
    (maximal _ (genericPoint_specializes _))).eq.symm
  have ej : j (genericPoint P) = genericPoint Z := by
    by_contra ne
    have pos := Order.coheight_pos_of_lt_top (strict_generic ne)
    rw [flat_preimmersion_height,Curve.generic_height] at pos
    exact lt_irrefl _ pos
  rw [toFiber,AddMonoidHom.comp_apply,hz,ez,← ej,openChow_prime]

omit [IsIntegral P] in
/-- 先に素サイクルを Z に閉包し、次に G からの引き戻しで表す。 -/
theorem toFiber_onto (g : Graded Z) (d : ℕ) :
    degree P 0 d ≤ (degree G 0 d).map (toFiber h j) := by
  have := h.integral
  rintro _ ⟨z,hz,rfl⟩
  apply of_primes
  intro y hy
  have hj : prime 0 (j y) ∈ degree Z 0 d :=
    ⟨_,single_hom ((flat_preimmersion_height j y).trans (hz y hy)),rfl⟩
  obtain ⟨w,hw,e⟩ := pull_onto q (conditions_of_geometricallyReduced q) g h.affine hj
  refine ⟨w,hw,?_⟩
  change h.pull w = prime 0 (j y) at e
  rw [toFiber,AddMonoidHom.comp_apply,e,openChow_prime]

variable {k : Type} [Field k] (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  {Q : Op G} {B : Op P}

/-- Chern 作用との両立は次数 8 までの単項式に対してだけ必要。 -/
def Compatible (ρ : CH G 0 →+ CH P 0) (Q : Op G) (B : Op P) : Prop :=
  ∀ n x, Word Q n x → ∀ i, 0 < i → n+i ≤ 8 → ρ (Q i x) = B i (ρ x)

include p in
theorem toFiber_span (g : Graded Z) (c : Compatible (toFiber h j) Q B)
    (d : ℕ) (hd : d ≤ 8) (gen : degree G 0 d ≤ words Q d) :
    chow P d ≤ (words B d).map (reduce 8) := by
  have send {n : ℕ} {x : CH G 0} (w : Word Q n x) (hn : n ≤ 8) :
      Word B n (toFiber h j x) := by
    induction w with
    | unit => rw [toFiber_unit]; exact .unit
    | mul i hi w ih => rw [c _ _ w _ hi hn]; exact .mul i hi (ih (by omega))
  have inc : words Q d ≤ (words B d).comap (toFiber h j) :=
    (AddSubgroup.closure_le _).mpr fun _ w => AddSubgroup.subset_closure (send w hd)
  rw [chow_eq p]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,ex⟩ := toFiber_onto h j g d (show cl 0 z ∈ degree P 0 d from ⟨z,hz,rfl⟩)
  exact ⟨_,inc (gen hx),by rw [ex]; rfl⟩

include p in
theorem incidence_span (s : G ⟶ Spec (.of ℚ)) [LocallyOfFiniteType s]
    (c : Compatible (toFiber h j) Q B)
    (gen : ∀ d, d = 2 ∨ d = 5 ∨ d = 8 → degree G 0 d ≤ words Q d) :
    Operators.InitialSpan B := by
  have := h.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q
  have a := toFiber_span h j p (graded_of_finiteType (q ≫ s)) c
  exact ⟨a 2 (by decide) (gen 2 (.inl rfl)), a 5 (by decide) (gen 5 (.inr (.inl rfl))),
    a 8 le_rfl (gen 8 (.inr (.inr rfl)))⟩

#print axioms toFiber_onto
#print axioms incidence_span
end H4.Generic.Cycles.Frame
end
