import H4TowerCorner

/-! # 行列単位で一つの成分の分解を全空間に戻す -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil
open Module
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
open Matrix
variable {F D ι : Type} [Field F] [Ring D] [Algebra F D] [Algebra F (End K V)]
    [Fintype ι] [DecidableEq ι]

theorem matrix_row (M : Matrix ι ι D) (o i : ι) :
    single o i 1 * M = ∑ j, scalar ι (M i j) * single o j 1 := by
  ext r t
  rw [Matrix.sum_apply]
  simp only [Matrix.scalar_apply,diagonal_mul]
  simp only [Matrix.mul_apply,single_apply]
  by_cases h : r = o
  · simp [h]
  · simp [h,Ne.symm h]

theorem scalar_single (a : D) (o i : ι) :
    single o i 1 * scalar ι a = scalar ι a * single o i 1 := by
  ext r t
  simp only [scalar_apply,mul_diagonal,diagonal_mul,single_apply]
  split <;> simp

variable (ρ : Matrix ι ι D →ₐ[F] End K V) (J : End K V)
    (hc : ∀ M v, J (ρ M v) = ρ M (J v))

abbrev diagAction := ρ.comp (Matrix.scalarAlgHom ι F)

theorem stable_corner (o : ι) :
    Stable (diagAction ρ) (LinearMap.range (ρ (single o o 1))) := by
  rintro d _ ⟨x,rfl⟩
  refine ⟨ρ (scalar ι d) x,?_⟩
  change ρ _ (ρ _ _) = ρ (scalar ι d) (ρ _ _)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,scalar_single]

include hc in
theorem matrix_half (o : ι) (L : Submodule K V) (le : L ≤ LinearMap.range (ρ (single o o 1)))
    (hl : Stable (diagAction ρ) L)
    (ind : IndependentPair J L) (span : PairSpans J L (LinearMap.range (ρ (single o o 1)))) :
    ∃ U : Submodule K V, Stable ρ U ∧ IndependentPair J U ∧ PairSpans J U ⊤ := by
  let e (i j : ι) : End K V := ρ (single i j 1)
  have act (i j k : ι) (v : V) : e i j (e j k v) = e i k v := by
    unfold e
    rw [← Module.End.mul_apply,← map_mul,single_mul_single_same,one_mul]
  have total (v : V) : ∑ i, e i i v = v := by
    unfold e
    rw [← LinearMap.sum_apply,← map_sum,sum_single_eq_diagonal,diagonal_one,
      map_one,Module.End.one_apply]
  have separate (v : V) (hv : ∀ i, e o i v = 0) : v = 0 := by
    calc
      v = ∑ i, e i o (e o i v) := by simp_rw [act]; exact (total v).symm
      _ = 0 := by simp [hv]
  let U : Submodule K V :=
    { carrier := {v | ∀ i, e o i v ∈ L}
      zero_mem' := fun i => by simp
      add_mem' := fun {x y} hx hy i => by rw [map_add]; exact L.add_mem (hx i) (hy i)
      smul_mem' := fun c v hv i => by rw [map_smul]; exact L.smul_mem _ (hv i) }
  have component (i : ι) (x : V) (hx : x ∈ L) (fixed : e o o x = x) : e i o x ∈ U := by
    intro j
    by_cases h : j = i
    · subst j
      rwa [act,fixed]
    · unfold e
      rw [← Module.End.mul_apply,← map_mul,single_mul_single_of_ne _ _ _ _ h,
        map_zero,LinearMap.zero_apply]
      exact L.zero_mem
  refine ⟨U,?_,?_,?_⟩
  · intro M v hv i
    change ρ (single o i 1) (ρ M v) ∈ L
    rw [← Module.End.mul_apply,← map_mul,matrix_row,map_sum,LinearMap.sum_apply]
    apply L.sum_mem
    intro j _
    rw [map_mul,Module.End.mul_apply]
    exact hl (M i j) _ (hv j)
  · intro x hx y hy h
    have pair (i) : e o i x = 0 ∧ e o i y = 0 := by
      apply ind _ (hx i) _ (hy i)
      unfold e
      rw [hc,← map_add,h,map_zero]
    exact ⟨separate x (fun i => (pair i).1),separate y (fun i => (pair i).2)⟩
  · intro v _
    have parts (i) : ∃ x ∈ U, ∃ y ∈ U, x + J y = e i i v := by
      obtain ⟨x,hx,y,hy,h⟩ := span (e o i v) ⟨_,act o o i v⟩
      have hfix (t : V) (ht : t ∈ L) : e o o t = t := by
        obtain ⟨w,rfl⟩ := le ht
        exact act o o o w
      refine ⟨_,component i x hx (hfix x hx),_,component i y hy (hfix y hy),?_⟩
      have comm : J (e i o y) = e i o (J y) := hc _ _
      rw [comm,← map_add,h,act]
    choose x hx y hy h using parts
    refine ⟨_,U.sum_mem (t:=Finset.univ) (fun i _ => hx i),_,U.sum_mem (t:=Finset.univ) (fun i _ => hy i),?_⟩
    rw [map_sum,← Finset.sum_add_distrib]
    simp_rw [h]
    exact total v

#print axioms matrix_half

#print axioms matrix_row
#print axioms stable_corner
end Kap15.H4Coordinates.Cuts.Pencil
end
