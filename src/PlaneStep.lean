import SurfaceData
import FirstPlane

/-! A plane over an extension of degree two modulo four
cannot first appear in the same step as the index drop. -/
namespace Kap15.Hilbert
open Module Index
open scoped Pointwise

variable {F : Type} [Field F] [CharZero F] {a : Fin 15 → F} {b : Fin 16 → F}

set_option maxHeartbeats 1800000 in
theorem plane_chart {K L : Type} [Field K] [Field L]
    [Algebra F K] [Algebra K L] [FiniteDimensional K L] [Algebra F L]
    [IsScalarTower F K L] (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (x : Fin 16 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 14 (growth (space F x)) 2)
    (hD : finrank K L % 4 = 2)
    {u v : Fin 15 → L} (li : LinearIndependent L ![u,v])
    (hu : (∑ i, algebraMap K L (algebraMap F K (a i)) * u i ^ 2) = 0)
    (hv : (∑ i, algebraMap K L (algebraMap F K (a i)) * v i ^ 2) = 0)
    (huv : (∑ i, algebraMap K L (algebraMap F K (a i)) * u i * v i) = 0) : False := by
  have han := anisotropic_of_even_domain a ha hd
  obtain ⟨z,U,hU,_,hl,hz,hZ⟩ := normalized_line F (K := K) han li hu hv huv
  let p := IsScalarTower.toAlgHom F K (RatFunc L)
  let y := fun i => p (x i)
  have hmap : (space F x).map p.toLinearMap = space F y := by
    rw [space, Submodule.map_span, ← Set.range_comp]
    rfl
  have hy : ∑ i, algebraMap F (RatFunc L) (b i) * y i ^ 2 = 0 := by
    have he := congrArg p hx
    simpa only [map_sum,map_mul,map_pow,map_zero,AlgHom.commutes,y] using he
  have low := line_low han hb hd hf (space_fg x) h1 hg ht hmap hy hU hl hz
  obtain ⟨X⟩ := complex_b ha hd hb hf y hy
  obtain ⟨Y⟩ := complex_a ha hd z hz
  exact double_surface (space_fg y) (space_fg z) hU X Y hD
    (line_top (space_fg x) h1 hg ht hmap hU hZ) low

theorem no_plane_over {K : Type} [Field K] [Algebra F K]
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (x : Fin 16 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 14 (growth (space F x)) 2) :
    ¬HasTwoPlane (fun i => algebraMap F K (a i)) := by
  rintro ⟨L,_,_,_,hD,u,v,li,hu,hv,huv⟩
  let : Algebra F L := Algebra.compHom L (algebraMap F K)
  let : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact plane_chart ha hb hd hf x hx h1 hg ht hD li hu hv huv

set_option maxHeartbeats 1350000 in
theorem no_plane_step (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (EvenAlg a))
    [Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r)] :
    ¬HasTwoPlane (fun i => algebraMap F (Quad b) (a i)) := by
  intro hp
  haveI : Fact (∀ t : ChartFrac F 13, t ^ 2 ≠ radicand (m := 13) b + 0*t) :=
    (inferInstance : Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r))
  have hd' : ¬ NoZeroDivisors (EvenAlg (fun i => algebraMap F (Quad b) (a i))) :=
    fun h => no_plane_at_division (fun i => (map_ne_zero _).mpr (ha i)) h hp
  have hf := Drop.frame_of_drop ha hd hd'
  exact no_plane_over (K := Quad b) ha hb hd hf (standard (m := 13) b)
    (standard_quad (m := 13) hb) (space_one (standard_last (m := 13) b))
    (standard_generates (m := 13) (a := b)) (standard_lead (m := 13) hb) hp

#print axioms no_plane_step

end Kap15.Hilbert
