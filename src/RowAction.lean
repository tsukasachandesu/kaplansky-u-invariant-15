import CutGeneral

/-! Returning from homogeneous rows to powers of coordinate spaces. -/
noncomputable section
namespace Kap15.Moving
open Submodule Filter
open scoped Pointwise TensorProduct
variable {F A B σ ι κ : Type} [Field F] [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] {x : σ → A} {g : κ → ι → A}

theorem span_action (U : Set A) (V : Set (ι → A)) :
    span F U • span F V = span F (U • V) := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro a ha b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      induction ha using Submodule.span_induction with
      | mem a ha => exact subset_span (show a • b ∈ U • V from ⟨a,ha,b,hb,rfl⟩)
      | zero => rw [zero_smul]; exact zero_mem _
      | add _ _ _ _ hu hv => rw [add_smul]; exact add_mem hu hv
      | smul c a _ h => rw [smul_assoc]; exact Submodule.smul_mem _ _ h
    | zero => rw [smul_zero]; exact zero_mem _
    | add _ _ _ _ hu hv => rw [smul_add]; exact add_mem hu hv
    | smul c b _ h => rw [smul_comm]; exact Submodule.smul_mem _ _ h
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact Submodule.smul_mem_smul (subset_span ha) (subset_span hb)

def acted (F : Type) [Field F] {A σ ι κ : Type} [CommRing A] [Algebra F A]
    (x : σ → A) (g : κ → ι → A) (n : ℕ) : Submodule F (ι → A) :=
  span F (Set.range x) ^ n • span F (Set.range g)

theorem Dilation.rows_acted (D : Dilation F x) {d : ℕ}
    (hg : ∀ j i, g j i ∈ Dilation.layer F x d) (n : ℕ) :
    rows F x g (n+d) = acted F x g n := by
  apply le_antisymm
  · intro b hb
    obtain ⟨hs,hm⟩ := mem_rows.mp hb
    rw [← D.part_self hm]
    clear hm hb
    suffices hh : ∀ a : A, D.part (n+d) (a • b) ∈ acted F x g n by simpa using hh 1
    induction hs using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,rfl⟩ := hw
      intro a
      rw [D.part_layer (hg j)]
      exact Submodule.smul_mem_smul (D.piece a n) (subset_span (Set.mem_range_self j))
    | zero =>
      intro a
      rw [smul_zero, show D.part (n+d) (0 : ι → A) = 0 by ext i; simp [part]]
      exact zero_mem _
    | add _ _ _ _ hu hv =>
      intro a
      rw [smul_add,D.part_add]
      exact add_mem (hu a) (hv a)
    | smul c b _ h => intro a; rw [smul_smul]; exact h _
  · rw [acted,Submodule.span_pow,span_action]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,_,⟨j,rfl⟩,rfl⟩
    refine mem_rows.mpr ⟨Submodule.smul_mem _ a (subset_span (Set.mem_range_self j)),fun i => ?_⟩
    rw [Dilation.layer,pow_add,Submodule.span_pow]
    exact Submodule.mul_mem_mul (subset_span ha) (hg j i)

open Kap15.Hilbert.Graded
variable (E : Type) [Field E] [Algebra F E]

theorem dim_base_span [Fintype ι] (S : Set (ι → A)) :
    dim (span E ((onRows (injR F E A)) '' S)) = dim (span F S) := by
  classical
  let V := span F S
  let e := TensorProduct.piRight F E E (fun _ : ι => A)
  have hs : (V.baseChange E).map e.toLinearMap = span E ((onRows (injR F E A)) '' S) := by
    unfold V
    rw [Submodule.baseChange_span,Submodule.map_span,Set.image_image]
    rfl
  have hinj : Function.Injective (V.subtype.baseChange E) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := E) V.subtype V.subtype_injective
  rw [← hs,dim,LinearEquiv.finrank_map_eq,Submodule.baseChange,
    LinearMap.finrank_range_of_inj hinj,Module.finrank_baseChange]
  rfl

theorem dim_base_acted [Fintype ι] (n : ℕ) :
    dim (acted E (liftCoords F E x) (fun j => onRows (injR F E A) (g j)) n) =
      dim (acted F x g n) := by
  rw [acted,acted,Submodule.span_pow,Submodule.span_pow,span_action,span_action,
    ← dim_base_span E ((Set.range x) ^ n • Set.range g)]
  congr 2
  have hu : Set.range (liftCoords F E x) = injR F E A '' Set.range x := Set.range_comp _ _
  rw [hu,← Set.image_pow]
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨a • g j,⟨a,ha,_,Set.mem_range_self j,rfl⟩,
      funext fun i => map_mul (injR F E A) a (g j i)⟩
  · rintro ⟨_,⟨a,ha,_,⟨j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨j,rfl⟩,funext fun i => (map_mul (injR F E A) a (g j i)).symm⟩

#print axioms Dilation.rows_acted
#print axioms dim_base_acted
end Kap15.Moving
end

