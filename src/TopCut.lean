import RankParity
import ParityDescent
import GridCuts
import LineCompare

/-!
# Transfer of growth congruences to an extension of degree one

The degree here is the leading multiplicity of a generating filtration,
including the case of a purely transcendental extension of any finite rank.
The top difference agrees with the complete section function on the tail.
-/
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F K T : Type} [Field F] [Field K] [Field T] [Algebra F K]
    {k n d : ℕ} {a : Fin n → F} {X : Submodule F K}

theorem tail_of_eventually_equal {f g : Seq} (hf : TailDeg d f)
    (h : ∀ᶠ i in atTop, f i = g i) : TailDeg d g := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tail_iff.mp hf).and h)
  exact ⟨N,fun i hi => (delta_tail (f := g) (g := f) (n := i)
    (fun j hj => (hN j (hi.trans hj)).2.symm)).trans (hN i hi).1⟩

theorem top_cut [CharZero F] [Algebra F T] [Algebra K T] [IsScalarTower F K T]
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead d (growth X) 1)
    {x : Fin n → T} {U : Submodule F T} (hu : U.FG) :
    let V := X.map (IsScalarTower.toAlgHom F K T).toLinearMap
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      delta d (fun m => dim (V^m * (space F x ^ j * U))) i =
        sectionDim (space K x) (extend K U) j := by
  intro V
  have hv : V.FG := hX.map _
  obtain ⟨_,hp⟩ := uniform_algebra hv (space_fg x) hu
  have hq : Uniform 1 (fun _ => sectionDim (space K x) (extend K U)) :=
    ⟨0, fun _ _ _ _ => sub_self _⟩
  apply (hp.cut d).agreement hq
  intro j
  have ht := section_lead_rank hX h1 hg hx (((space_fg x).pow j).mul hu)
  rw [mul_one,extend_power_mul,extend_space] at ht
  exact ht

set_option maxHeartbeats 1000000 in
theorem GrowthParity.degree_one [CharZero F] (h : GrowthParity k a)
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead d (growth X) 1) :
    GrowthParity k (fun i => algebraMap F K (a i)) := by
  intro T _ _ x _ hq U hu hd
  let : Algebra F T := Algebra.compHom T (algebraMap F K)
  let : IsScalarTower F K T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨B,hB,rfl⟩ := lift_space F hu
  let V := X.map (IsScalarTower.toAlgHom F K T).toLinearMap
  have hv : V.FG := hX.map _
  have hz : (∑ i, algebraMap F T (a i) * x i ^ 2) = 0 := hq
  obtain ⟨i,hi,he⟩ := ((Grid.parity_cuts h hv hB hz d).and
    (top_cut hX h1 hg hx (x := x) hB)).exists
  exact (hi (tail_of_eventually_equal hd (he.mono fun _ h' => h'.symm))).congr he

end Kap15.Hilbert
#print axioms Kap15.Hilbert.GrowthParity.degree_one
