import PrimeChart

/-! Extracting one cyclic subquotient with a homogeneous prime annihilator. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V U : Submodule F T} {Z : ℕ → Submodule F T}

def annihilates (V : Submodule F T) (Z : ℕ → Submodule F T) (j : ℕ) (z : T)
    (n : ℕ) : Submodule F T := V^n ⊓ (Z (n+j)).comap (LinearMap.mul F T z)

theorem in_ann {n j : ℕ} {z a : T} :
    a ∈ annihilates V Z j z n ↔ a ∈ V^n ∧ a*z ∈ Z (n+j) := by
  change (a ∈ V^n ∧ z*a ∈ Z (n+j)) ↔ _
  rw [mul_comm z a]

theorem ann_coherent (hZ : Coherent V Z) (j : ℕ) (z : T) :
    Coherent V (annihilates V Z j z) := by
  intro n
  refine smul_le.mpr ?_
  intro b hb a ha
  obtain ⟨h₁,h₂⟩ := in_ann.mp ha
  apply in_ann.mpr
  refine ⟨(coherent_algebra V) n (smul_mem_smul hb h₁),?_⟩
  rw [smul_eq_mul,mul_assoc,show n+1+j=n+j+1 by omega]
  exact hZ _ (smul_mem_smul hb h₂)

theorem ann_bound (V : Submodule F T) (Z : ℕ → Submodule F T) (j : ℕ) (z : T)
    (n : ℕ) : annihilates V Z j z n ≤ V^n • (1 : Submodule F T) := by
  change annihilates V Z j z n ≤ V^n * 1
  rw [mul_one]
  exact inf_le_left

theorem ann_grows (hZ : Coherent V Z) {j m n : ℕ} {z a b : T}
    (ha : a ∈ V^m) (hb : b ∈ V^n)
    (he : a*b ∈ annihilates V Z j z (m+n)) (hb' : b ∉ annihilates V Z j z n) :
    annihilates V Z j z < annihilates V Z (m+j) (a*z) := by
  constructor
  · intro i v hv
    obtain ⟨h₁,h₂⟩ := in_ann.mp hv
    apply in_ann.mpr
    refine ⟨h₁,?_⟩
    rw [mul_left_comm,show i+(m+j)=m+(i+j) by omega]
    exact hZ.product ha h₂
  · intro hl
    apply hb' (hl n (in_ann.mpr ⟨hb,?_⟩))
    rw [←mul_assoc,mul_comm b a,show n+(m+j) = m+n+j by omega]
    exact (in_ann.mp he).2

theorem extract_prime (hv : V.FG) (hZ : Coherent V Z)
    (bad : ∃ j, ∃ z ∈ V^j * U, z ∉ Z j) :
    ∃ j, ∃ z ∈ V^j * U, z ∉ Z j ∧ PrimeLayers V (annihilates V Z j z) := by
  let P := fun I => ∀ j, ∀ z ∈ V^j * U, z ∉ Z j → I = annihilates V Z j z →
    ∃ j, ∃ z ∈ V^j * U, z ∉ Z j ∧ PrimeLayers V (annihilates V Z j z)
  obtain ⟨j,z,hz,hn⟩ := bad
  suffices h : P (annihilates V Z j z) from h j z hz hn rfl
  apply seq_induction hv finite_one P _ (ann_coherent hZ j z) (ann_bound V Z j z)
  intro I hc _ ih j z hz hn e
  subst I
  by_cases good : PrimeLayers V (annihilates V Z j z)
  · exact ⟨j,z,hz,hn,good⟩
  have ex : ∃ (m n : ℕ) (a b : T), a ∈ V^m ∧ b ∈ V^n ∧
      a*b ∈ annihilates V Z j z (m+n) ∧ a ∉ annihilates V Z j z m ∧
      b ∉ annihilates V Z j z n := by
    by_contra! h
    refine good ⟨hc,fun _ => inf_le_left,?_,?_⟩
    · intro hi
      exact hn (by simpa using (in_ann.mp hi).2)
    · intro m n a b ha hb he
      exact or_iff_not_imp_left.mpr (h m n a b ha hb he)
  obtain ⟨m,n,a,b,ha,hb,he,ha',hb'⟩ := ex
  have grow := ann_grows hZ ha hb he hb'
  have hz' : a*z ∈ V^(m+j) * U := by
    rw [pow_add,mul_assoc]
    exact Submodule.mul_mem_mul ha hz
  have hn' : a*z ∉ Z (m+j) := fun h => ha' (in_ann.mpr ⟨ha,h⟩)
  exact ih _ (ann_coherent hZ _ _) (ann_bound V Z _ _) grow _ _ hz' hn' rfl

end Kap15.Hilbert
