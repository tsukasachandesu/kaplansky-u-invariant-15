import H4TowerMatrix
import H4TowerFrame

/-! # 可換な平方根を持つ四作用の同時分解 -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil
open Module
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {F : Type} [Field F] [Algebra F K] [NeZero (2:F)] [FiniteDimensional K V]

open scoped TensorProduct

/-- 四作用を表す斜体と、体積元の二乗に現れる一つの係数のみを調べる。
次元が 16 に達した場合は、四作用がすでに斜体自身にある。 -/
def PreservesFrame (F : Type) [Field F] [Algebra F K]
    (c : K) (w : Fin 4 → F) (s : F) : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra F D] [FiniteDimensional F D],
    finrank F D ≤ 16 → (finrank F D = 16 → Index.Frame (A:=D) w) →
    NoZeroDivisors (K ⊗[F] D) ∧
      ∀ x : K ⊗[F] D, x * x ≠ algebraMap K _ (algebraMap F K s * c)

theorem PreservesSmall.for_frame {c : K} (keep : PreservesSmall F c)
    (w : Fin 4 → F) {s : F} (hs : s ≠ 0) : PreservesFrame F c w s := by
  intro D _ _ _ h _
  obtain ⟨domain,ns⟩ := keep D h
  exact ⟨domain,ns s hs⟩

theorem frame_half_for {c : K} {w : Fin 4 → F} {s : F} (keep : PreservesFrame F c w s)
    (hw : ∀ i, w i ≠ 0) (g : Fin 4 → End K V)
    (hs : ∀ i, g i * g i = algebraMap K _ (algebraMap F K (w i)))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (J : End K V)
    (hJ : J * J = algebraMap K _ (algebraMap F K s * c))
    (hc : ∀ i, J * g i = g i * J) :
    ∃ U : Submodule K V, (∀ i x, x ∈ U → g i x ∈ U) ∧
      IndependentPair J U ∧ PairSpans J U ⊤ := by
  cases subsingleton_or_nontrivial V with
  | inl hv =>
    refine ⟨⊤,fun _ _ _ => trivial,fun _ _ _ _ _ =>
      ⟨Subsingleton.elim ..,Subsingleton.elim ..⟩,fun x _ => ⟨x,trivial,0,trivial,?_⟩⟩
    simp
  | inr hv =>
    let : Algebra F (End K V) := Algebra.restrictScalars F K _
    have : IsScalarTower F K (End K V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let B := Subalgebra.centralizer F ({J} : Set (End K V))
    have mem (i) : g i ∈ B := (Subalgebra.mem_centralizer_iff F).mpr (by
      rintro t (rfl : t = J)
      exact hc i)
    obtain ⟨n,hn,D,div,alg,finite,ρ,bound,hD,hg⟩ :=
      frame_matrix_precise hw (fun i => (⟨g i,mem i⟩ : B)) (fun i => Subtype.ext (hs i))
        (fun i j h => Subtype.ext (ht i j h))
    let r := B.val.comp ρ
    have comm (M) (x : V) : J (r M x) = r M (J x) := by
      have h := (Subalgebra.mem_centralizer_iff F).mp (ρ M).property J (Set.mem_singleton _)
      exact DFunLike.congr_fun h x
    have hj (x : V) : J (J x) = (algebraMap F K s * c) • x :=
      DFunLike.congr_fun hJ x
    obtain ⟨domain,ns⟩ := keep D bound hD
    obtain ⟨L,le,hl,ind,span⟩ := scalar_half_of_ns ns (diagAction r) J hj
      (fun d x => comm _ x) _ (stable_corner r 0)
    obtain ⟨U,stable,free,full⟩ := matrix_half r J comm 0 L le hl ind span
    refine ⟨U,?_,free,full⟩
    intro i v h
    obtain ⟨M,hM⟩ := hg i
    have hr : r M = g i := congrArg Subtype.val hM
    rw [←hr]
    exact stable M v h

theorem frame_half {c : K} (keep : PreservesSmall F c)
    {w : Fin 4 → F} (hw : ∀ i, w i ≠ 0) (g : Fin 4 → End K V)
    (hs : ∀ i, g i * g i = algebraMap K _ (algebraMap F K (w i)))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (J : End K V) {s : F} (hne : s ≠ 0)
    (hJ : J * J = algebraMap K _ (algebraMap F K s * c))
    (hc : ∀ i, J * g i = g i * J) :
    ∃ U : Submodule K V, (∀ i x, x ∈ U → g i x ∈ U) ∧
      IndependentPair J U ∧ PairSpans J U ⊤ := by
  exact frame_half_for (keep.for_frame w hne) hw g hs ht J hJ hc

#print axioms frame_half
end Kap15.H4Coordinates.Cuts.Pencil
end
