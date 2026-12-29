import FullCone

/-! The term on the entire quadric is unchanged by the extension and the sweep. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial Submodule Kap15.Hilbert.Graded
open scoped TensorProduct Pointwise
variable {F A σ ι κ τ : Type} [Field F] [CommRing A] [Algebra F A]
    (E : Type) [Field E] [Algebra F E] {x : σ → A}
    {g : κ → ι → MvPolynomial σ F} {d : ℕ}

def extendEntries (g : κ → ι → MvPolynomial σ F) :=
  fun j i => MvPolynomial.map (algebraMap F E) (g j i)

theorem entry_extended [Algebra E A] [IsScalarTower F E A] (x : σ → A) (p : MvPolynomial σ F) :
    aeval x (MvPolynomial.map (algebraMap F E) p) = aeval x p := by
  rw [aeval_def,eval₂_map,← IsScalarTower.algebraMap_eq F E A,aeval_def]

theorem entries_lift (x : σ → A) (g : κ → ι → MvPolynomial σ F) :
    evalRows (liftCoords F E x) (extendEntries E g) =
      fun j => onRows (injR F E A) (evalRows x g j) := by
  rw [evalRows_map]
  ext j i
  exact entry_extended E _ _

variable [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] {a : σ → F}

theorem descend_dim {T : Type} [CommRing T] [Algebra E T] {y : σ → T}
    (hx : Universal a x) (hy : Universal (algebraMap F E ∘ a) y)
    (D : Dilation F x) (D' : Dilation E y)
    (hg : ∀ j i, (g j i).IsHomogeneous d) (n : ℕ) :
    dim (acted E y (evalRows y (extendEntries E g)) n) =
      dim (acted F x (evalRows x g) n) := by
  have hg' : ∀ j i, (extendEntries E g j i).IsHomogeneous d :=
    fun j i => (hg j i).map _
  have he := le_antisymm ((hx.base E).dim_le hy (D.extend E) D' hg' n)
    (hy.dim_le (hx.base E) D' (D.extend E) hg' n)
  rw [he,entries_lift,dim_base_acted]

variable [Fintype τ] [DecidableEq τ] [Algebra (Params τ σ F) E]
    [IsScalarTower F (Params τ σ F) E] (s : Sweep a τ)

def swept (x : σ → A) : σ → E ⊗[F] A :=
  turn a s.u s.e (fun k => algebraMap E (E ⊗[F] A) ∘ free F E τ σ k)
    Finset.univ.toList (liftCoords F E x)

theorem swept_span (x : σ → A) : span E (Set.range (swept E s x)) =
    span E (Set.range (liftCoords F E x)) :=
  turn_span s.null s.dual _ _ _

theorem swept_matrix (x : σ → A) (g : κ → ι → MvPolynomial σ F) :
    s.matrix E x g = evalRows (swept E s x) (extendEntries E g) := by
  ext j i
  change aeval (liftCoords F E x)
    (before a s.u s.e (free F E τ σ) Finset.univ.toList (g j i)) =
      aeval (swept E s x) (MvPolynomial.map (algebraMap F E) (g j i))
  rw [before_aeval,entry_extended]
  rfl

theorem sweep_acted (D : Dilation F x) (hg : ∀ j i, (g j i).IsHomogeneous d) (n : ℕ) :
    s.sectionDim E x g (n+d) =
      dim (acted E (swept E s x) (evalRows (swept E s x) (extendEntries E g)) n) := by
  have he (j i) : s.matrix E x g j i ∈ Dilation.layer E (liftCoords F E x) d :=
    s.entries E x (d := fun _ => d) hg j i
  rw [Sweep.sectionDim, (D.extend E).rows_acted he,swept_matrix,acted,acted,swept_span E s]

theorem full_acted (hx : Universal a x) (D : Dilation F x)
    (hg : ∀ j i, (g j i).IsHomogeneous d) (n : ℕ) :
    s.sectionDim E x g (n+d) = dim (acted F x (evalRows x g) n) := by
  have hy : Universal (algebraMap F E ∘ a) (swept E s x) :=
    (hx.base E).turning s.null s.dual (free F E τ σ) Finset.univ.toList
  rw [sweep_acted E s D hg]
  exact descend_dim E hx hy D ((D.extend E).change (swept_span E s x)) hg n

#print axioms full_acted
#print axioms descend_dim
end Kap15.Moving.Cone
end

