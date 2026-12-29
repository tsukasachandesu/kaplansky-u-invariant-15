import LineCoordinates

/-! Convert a comparison for matrices over a field to a comparison of
multiplicative filtrations after tensoring with the field of a line. -/
noncomputable section
namespace Kap15.Hilbert
open Module Submodule Filter Kap15.Hilbert.Graded
open scoped Pointwise TensorProduct

variable {F E K R T : Type} [Field F] [Field E] [Field K] [Field R] [Field T]
    [Algebra F K] [Algebra E R] [Algebra K R]

def LineFormula (X : Submodule F K) (D : Submodule E R) (d : ℕ) : Prop :=
  ∀ (r : ℕ) (A : Submodule F (Fin r → K)), A.FG → span K (A : Set (Fin r → K)) = ⊤ →
    ∀ᶠ i in atTop, delta d (fun m => dim (X^m • A)) i =
      2 * dim (D^(i+d) • span E ((fun v : Fin r → K =>
        fun j => algebraMap K R (v j)) '' (A : Set (Fin r → K)))) - (r:ℤ)

variable [Algebra F T] [Algebra K T] [IsScalarTower F K T]

theorem action_as_product {L : Type} [CommRing L] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L] (X : Submodule F K) (U : Submodule F L) (i : ℕ) :
    X^i • U = (X.map (IsScalarTower.toAlgHom F K L).toLinearMap)^i * U := by
  rw [← Submodule.map_pow]
  apply le_antisymm
  · refine Submodule.smul_le.mpr ?_
    intro a ha u hu
    rw [Algebra.smul_def]
    exact mul_mem_mul ⟨a,ha,rfl⟩ hu
  · refine Submodule.mul_le.mpr ?_
    rintro _ ⟨a,ha,rfl⟩ u hu
    change algebraMap K L a * u ∈ X^i • U
    rw [←Algebra.smul_def]
    exact smul_mem_smul ha hu

variable {X : Submodule F K} {D : Submodule E R} {d : ℕ}

set_option maxHeartbeats 950000 in
theorem LineFormula.lift (h : LineFormula X D d) {A : Submodule F T} (ha : A.FG) :
    let p : T →ₐ[K] R ⊗[K] T := Algebra.TensorProduct.includeRight
    ∀ᶠ i in atTop, delta d
      (fun m => dim ((X.map (IsScalarTower.toAlgHom F K T).toLinearMap)^m * A)) i =
      2 * dim ((D.map (IsScalarTower.toAlgHom E R (R ⊗[K] T)).toLinearMap)^(i+d) *
        (span E (p '' (A : Set T)))) - dim (extend K A) := by
  intro p
  obtain ⟨r,j,B,hB,hfull,hj,e,hr⟩ := section_coordinates K ha
  obtain ⟨g,hg,he⟩ := coordinate_extension j hj R
  let u := fun v : Fin r → K => fun i => algebraMap K R (v i)
  let C := span E (u '' (B : Set (Fin r → K)))
  have h₁ (i : ℕ) : dim (X^i • B) =
      dim ((X.map (IsScalarTower.toAlgHom F K T).toLinearMap)^i * A) := by
    rw [linear_action_dim j hj B,e,action_as_product]
  have hs : C.map (g.restrictScalars E) = span E (p '' (A : Set T)) := by
    unfold C
    rw [Submodule.map_span,Set.image_image,←e]
    change span E ((fun v => g (u v)) '' (B : Set (Fin r → K))) =
      span E (p '' (j '' (B : Set (Fin r → K))))
    rw [Set.image_image]
    have eq : (fun v => g (u v)) = fun v => p (j v) := funext he
    rw [eq]
  have h₂ (i : ℕ) : dim (D^i • C) =
      dim ((D.map (IsScalarTower.toAlgHom E R (R ⊗[K] T)).toLinearMap)^i *
        (span E (p '' (A : Set T)))) := by
    rw [linear_action_dim g hg C,hs,action_as_product]
  filter_upwards [h r B hB hfull] with i hi
  rw [hr,←h₂,←funext h₁]
  exact hi

#print axioms LineFormula.lift
end Kap15.Hilbert
end
