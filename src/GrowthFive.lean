import ResidualBalance
import GrowthThree
import GrowthSmall

/-! The two chart comparisons with the residual rank threshold.
This adapts the shared project proofs SurfaceFrameN, GrowthStep and ParityStep,
and their 13-variable versions SurfaceFrameSmall and GrowthSmall. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Index Kap15.Hilbert.Graded
open scoped TensorProduct Pointwise

section
variable {F : Type} [Field F] [CharZero F] {a : Fin 15 → F} {b : Fin 16 → F}
theorem fiber_of_bound {d : ℕ} (hdim : d ≤ 7) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (E : Type) [Field E] [Algebra F E]
    (hi : IndexBound E 6 (EvenAlg (fun i => algebraMap F E (a i))))
    {T : Type} [Field T] [Algebra E T] (x : Fin 16 → T)
    (hx : ∑ i, algebraMap E T (algebraMap F E (b i)) * x i ^ 2 = 0) :
    Nonempty (TailComplexN d 2 (space E x)) := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let f := algebraMap F E
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) f.injective
  let C := EvenAlg (fun i => f (a i))
  let : Algebra F C := Algebra.compHom C f
  let : IsScalarTower F E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : EvenAlg a →ₐ[F] C :=
    ((cliffordEvenBaseChange (E := E) a).symm.toAlgHom.restrictScalars F).comp
      Algebra.TensorProduct.includeRight
  have ha' i : f (a i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (ha i)
  have hb' i : f (b i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hb i)
  have hf' := frame_map hf f j.toRingHom (fun r => j.commutes r)
  have hr : finrank E C = 16384 :=
    (cliffordEven_finrank_and_center (n := 7) (fun i => f (a i)) ha').2.1
  haveI : Nontrivial C := Module.nontrivial_of_finrank_pos (R := E) (by rw [hr]; decide)
  exact balanced_complexN hb' hi hr hf' x hx (balanced_of_pairN hb' x hx (pair_balance_seven hdim))

theorem fiber_on_chart {d : ℕ} (hdim : d ≤ 7) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a))
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    [Fact (∀ t : ChartFrac F 12, t ^ 2 ≠ radicand (m := 12) a + 0*t)] :
    ∀ {T : Type} [Field T] [Algebra (Chart (m := 12) a) T] (x : Fin 16 → T),
      (∑ i, algebraMap (Chart (m := 12) a) T (algebraMap F (Chart (m := 12) a) (b i)) * x i ^ 2 = 0) →
      Nonempty (TailComplexN d 2 (space (Chart (m := 12) a) x)) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite F (EvenAlg a) := fin
  have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr]; decide)
  have hi : IndexBound F 7 (EvenAlg a) := .division (le_refl 7) hr
  intro T _ _ x hx
  exact fiber_of_bound hdim ha hb hf _ (odd_bound_step (n := 7) (m := 12) a ha hi a ha
    (by decide) (by decide)) x hx

end

section
variable {F K T : Type} [Field F] [Field K] [Field T] [CharZero F]
    [Algebra F K] [Algebra K T] [Algebra F T] [IsScalarTower F K T]
    {a : Fin 15 → F} {b : Fin 16 → F}
    {X : Submodule F K} {U : Submodule F T} {k : ℕ}
set_option maxHeartbeats 1500000 in
theorem bounded_fiber (hdim : k ≤ 5) (bound : SwitchBound 14 13 (k+1) F K T)
    (ha : Aniso a) (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (EvenAlg a))
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (ht : Lead 14 (growth X) 2)
    {x : Fin 16 → T}
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = space F x)
    (hx : ∑ i, algebraMap F T (b i) * x i ^ 2 = 0)
    (hu : U.FG) {z : Fin 15 → T} (hl : z (Fin.last 14) = 1)
    (hz : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0)
    (hdeg : TailDeg (k+1) (sectionDim (extend K (space F z)) (extend K U))) :
    SurfaceFiber (space F x) (space F z) U := by
  by_cases hi : Function.Injective (MvPolynomial.aeval (R := F) (front (m := 12) z))
  · have ha' := anisotropic_coeff_ne_zero a ha
    haveI := chart_field (m := 12) a ha'
    obtain ⟨p,hp⟩ := standard_embedding (m := 12) ha z hl hz hi
    let E := Chart (m := 12) a
    letI : Algebra E T := p.toAlgebra
    letI : IsScalarTower F E T := IsScalarTower.of_algebraMap_eq fun y => (p.commutes y).symm
    let Z := space F (standard (m := 12) a)
    have hZ : Z.FG := space_fg _
    have hZ1 : 1 ≤ Z := space_one (standard_last _)
    have hG : Generates Z := standard_generates
    have h2 : Lead 13 (growth Z) 2 := standard_lead (m := 12) ha'
    have hxx : ∑ i, algebraMap E T (algebraMap F E (b i)) * x i ^ 2 = 0 := by
      simpa only [← IsScalarTower.algebraMap_apply F E T] using hx
    obtain ⟨C⟩ := fiber_on_chart (show k+1+1 ≤ 7 by omega) ha' hb hd hf x hxx
    have hp' : Z.map (IsScalarTower.toAlgHom F E T).toLinearMap = space F z := hp
    have hs := bound (E := E) hX h1 hg ht hV hZ hZ1 hG h2 hp' hu hdeg
    rw [extend_space] at hs
    refine ⟨_,fiber_congruence (by omega) (space_fg x) hu.span hs C,?_⟩
    intro m
    have h := section_lead hZ hZ1 hG h2 (((space_fg x).pow m).mul hu)
    rw [hp',extend_power_mul,extend_space] at h
    exact h
  · have h0 := dependent_zero (m := 12) (anisotropic_coeff_ne_zero a ha) hl hz hi
    refine ⟨0,Eventually.of_forall ?_,fun m =>
      section_zero (space_fg z) (((space_fg x).pow m).mul hu) h0⟩
    intro m
    change (32768:ℤ) ∣ tau 14 0
    rw [map_zero]
    exact dvd_zero _

set_option maxHeartbeats 1600000 in
theorem family_section (hdim : k ≤ 5) (bound : SwitchBound 14 13 (k+1) F K T)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (x : Fin 16 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 14 (growth (space F x)) 2)
    (z : Fin 15 → T) (hl : z (Fin.last 14) = 1)
    (hz : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0)
    (hu : U.FG) (hdeg : TailDeg (k+1) (sectionDim (extend K (space F z)) (extend K U))) :
    EvenSection k (sectionDim (extend K (space F z)) (extend K U)) := by
  let p := IsScalarTower.toAlgHom F K T
  let y := fun i => p (x i)
  have hmap : (space F x).map p.toLinearMap = space F y := by
    rw [space, Submodule.map_span, ← Set.range_comp]
    rfl
  have hy : ∑ i, algebraMap F T (b i) * y i ^ 2 = 0 := by
    have he := congrArg p hx
    simpa only [map_sum,map_mul,map_pow,map_zero,AlgHom.commutes,y] using he
  have low := bounded_fiber hdim bound (anisotropic_of_even_domain a ha hd) hb hd hf
    (space_fg x) h1 hg ht hmap hy hu hl hz hdeg
  obtain ⟨A⟩ := complex_b ha hd hb hf y hy
  obtain ⟨B⟩ := complex_a ha hd z hz
  apply EvenSection.lower (l := 13) _ hdeg (by omega)
  exact double_fiber (space_fg y) (space_fg z) hu A B _
    (support_top (space_fg x) h1 hg ht hmap (space_fg z) hu) low

end

section
variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {a : Fin 15 → F} {b : Fin 16 → F} {k : ℕ}
set_option maxHeartbeats 1300000 in
theorem parity_family (hdim : k ≤ 5) (bound : AllBounds 14 13 (k+1) F K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (ha' : Aniso (fun i => algebraMap F K (a i)))
    (x : Fin 16 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 14 (growth (space F x)) 2) :
    GrowthParity k (fun i => algebraMap F K (a i)) := by
  intro T _ _ w hw he U hu hdeg
  let : Algebra F T := Algebra.compHom T (algebraMap F K)
  let : IsScalarTower F K T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨A,hA,rfl⟩ := lift_space F hu
  obtain ⟨z,hl,hz,hs⟩ := normalize_section ha' hw he (Fin.last 14)
  have he' : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0 := hz
  rw [← hs,←extend_space (F := F)] at hdeg ⊢
  exact family_section hdim (bound T) ha hb hd hf x hx h1 hg ht z hl he' hA hdeg

set_option maxHeartbeats 1500000 in
theorem step_five (hdim : k ≤ 5) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) [Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r)]
    (bound : AllBounds 14 13 (k+1) F (Quad b)) :
    GrowthParity k (fun i => algebraMap F (Quad b) (a i)) := by
  haveI : Fact (∀ t : ChartFrac F 13, t ^ 2 ≠ radicand (m := 13) b + 0*t) :=
    (inferInstance : Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r))
  by_cases hd' : NoZeroDivisors (EvenAlg (fun i => algebraMap F (Quad b) (a i)))
  · exact parity_division (fun i => (map_ne_zero _).mpr (ha i)) hd' k
  have hf := Drop.frame_of_drop ha hd hd'
  exact parity_family hdim bound ha hb hd hf (division_step ha hb hd) (standard (m := 13) b)
    (standard_quad (m := 13) hb) (space_one (standard_last (m := 13) b))
    (standard_generates (m := 13) (a := b)) (standard_lead (m := 13) hb)

theorem growth_five (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) [Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r)] :
    GrowthParity 5 (fun i => algebraMap F (Quad b) (a i)) :=
  step_five (by decide) ha hb hd (all_bounds 13 6)

#print axioms growth_five
end

namespace Thirteen
section
variable {F : Type} [Field F] [CharZero F] {a : Fin 13 → F} {b : Fin 14 → F}
theorem fiber_of_bound {d : ℕ} (hdim : d ≤ 6) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (E : Type) [Field E] [Algebra F E]
    (hi : IndexBound E 5 (OddEven (n := 6) (fun i => algebraMap F E (a i))))
    {T : Type} [Field T] [Algebra E T] (x : Fin 14 → T)
    (hx : ∑ i, algebraMap E T (algebraMap F E (b i)) * x i ^ 2 = 0) :
    Nonempty (TailComplexN d 2 (space E x)) := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let f := algebraMap F E
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) f.injective
  let C := OddEven (n := 6) (fun i => f (a i))
  let : Algebra F C := Algebra.compHom C f
  let : IsScalarTower F E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : OddEven (n := 6) a →ₐ[F] C :=
    ((cliffordEvenBaseChange (E := E) a).symm.toAlgHom.restrictScalars F).comp
      Algebra.TensorProduct.includeRight
  have ha' i : f (a i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (ha i)
  have hb' i : f (b i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hb i)
  have hf' := frame_map14 hf f j.toRingHom (fun r => j.commutes r)
  have hr : finrank E C = 4096 :=
    (cliffordEven_finrank_and_center (n := 6) (fun i => f (a i)) ha').2.1
  haveI : Nontrivial C := Module.nontrivial_of_finrank_pos (R := E) (by rw [hr]; decide)
  exact balanced_complexN14 hb' hi hr hf' x hx (balanced_of_pairN14 hb' x hx (pair_balance_six hdim))

theorem fiber_on_chart {d : ℕ} (hdim : d ≤ 6) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a))
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    [Fact (∀ t : ChartFrac F 10, t ^ 2 ≠ radicand (m := 10) a + 0*t)] :
    ∀ {T : Type} [Field T] [Algebra (Chart (m := 10) a) T] (x : Fin 14 → T),
      (∑ i, algebraMap (Chart (m := 10) a) T (algebraMap F (Chart (m := 10) a) (b i)) * x i ^ 2 = 0) →
      Nonempty (TailComplexN d 2 (space (Chart (m := 10) a) x)) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 6) a ha
  let : Module.Finite F (OddEven (n := 6) a) := fin
  have : Nontrivial (OddEven (n := 6) a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr]; decide)
  have hi : IndexBound F 6 (OddEven (n := 6) a) := .division (le_refl 6) hr
  intro T _ _ x hx
  exact fiber_of_bound hdim ha hb hf _ (odd_bound_step (n := 6) (m := 10) a ha hi a ha
    (by decide) (by decide)) x hx

end
variable {F K T : Type} [Field F] [Field K] [Field T] [CharZero F]
    [Algebra F K] [Algebra K T] [Algebra F T] [IsScalarTower F K T]
    {a : Fin 13 → F} {b : Fin 14 → F}
    {X : Submodule F K} {U : Submodule F T} {k : ℕ}

set_option maxHeartbeats 1500000 in
theorem bounded_fiber (hdim : k ≤ 4) (bound : SwitchBound 12 11 (k+1) F K T)
    (ha : Aniso a) (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 6) a))
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (ht : Lead 12 (growth X) 2)
    {x : Fin 14 → T}
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = space F x)
    (hx : ∑ i, algebraMap F T (b i) * x i ^ 2 = 0)
    (hu : U.FG) {z : Fin 13 → T} (hl : z (Fin.last 12) = 1)
    (hz : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0)
    (hdeg : TailDeg (k+1) (sectionDim (extend K (space F z)) (extend K U))) :
    SurfaceFiber (space F x) (space F z) U := by
  by_cases hi : Function.Injective (MvPolynomial.aeval (R := F) (front (m := 10) z))
  · have ha' := anisotropic_coeff_ne_zero a ha
    haveI := chart_field (m := 10) a ha'
    obtain ⟨p,hp⟩ := standard_embedding (m := 10) ha z hl hz hi
    let E := Chart (m := 10) a
    letI : Algebra E T := p.toAlgebra
    letI : IsScalarTower F E T := IsScalarTower.of_algebraMap_eq fun y => (p.commutes y).symm
    let Z := space F (standard (m := 10) a)
    have hZ : Z.FG := space_fg _
    have hZ1 : 1 ≤ Z := space_one (standard_last _)
    have hG : Generates Z := standard_generates
    have h2 : Lead 11 (growth Z) 2 := standard_lead (m := 10) ha'
    have hxx : ∑ i, algebraMap E T (algebraMap F E (b i)) * x i ^ 2 = 0 := by
      simpa only [← IsScalarTower.algebraMap_apply F E T] using hx
    obtain ⟨C⟩ := fiber_on_chart (show k+1+1 ≤ 6 by omega) ha' hb hd hf x hxx
    have hp' : Z.map (IsScalarTower.toAlgHom F E T).toLinearMap = space F z := hp
    have hs := bound (E := E) hX h1 hg ht hV hZ hZ1 hG h2 hp' hu hdeg
    rw [extend_space] at hs
    refine ⟨_,fiber_congruence (by omega) (space_fg x) hu.span hs C,?_⟩
    intro m
    have h := section_lead hZ hZ1 hG h2 (((space_fg x).pow m).mul hu)
    rw [hp',extend_power_mul,extend_space] at h
    exact h
  · have h0 := dependent_zero (m := 10) (anisotropic_coeff_ne_zero a ha) hl hz hi
    refine ⟨0,Eventually.of_forall ?_,fun m =>
      section_zero (space_fg z) (((space_fg x).pow m).mul hu) h0⟩
    intro m
    change (8192:ℤ) ∣ tau 12 0
    rw [map_zero]
    exact dvd_zero _

set_option maxHeartbeats 1600000 in
theorem family_section (hdim : k ≤ 4) (bound : SwitchBound 12 11 (k+1) F K T)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a)) (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (x : Fin 14 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 12 (growth (space F x)) 2)
    (z : Fin 13 → T) (hl : z (Fin.last 12) = 1)
    (hz : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0)
    (hu : U.FG) (hdeg : TailDeg (k+1) (sectionDim (extend K (space F z)) (extend K U))) :
    EvenSection k (sectionDim (extend K (space F z)) (extend K U)) := by
  let p := IsScalarTower.toAlgHom F K T
  let y := fun i => p (x i)
  have hmap : (space F x).map p.toLinearMap = space F y := by
    rw [space, Submodule.map_span, ← Set.range_comp]
    rfl
  have hy : ∑ i, algebraMap F T (b i) * y i ^ 2 = 0 := by
    have he := congrArg p hx
    simpa only [map_sum,map_mul,map_pow,map_zero,AlgHom.commutes,y] using he
  have low := bounded_fiber hdim bound (anisotropic_of_even_domain a ha hd) hb hd hf
    (space_fg x) h1 hg ht hmap hy hu hl hz hdeg
  obtain ⟨A⟩ := complex_b14 ha hd hb hf y hy
  obtain ⟨B⟩ := complex_a13 ha hd z hz
  apply EvenSection.lower (l := 11) _ hdeg (by omega)
  exact double_fiber (space_fg y) (space_fg z) hu A B _
    (support_top (space_fg x) h1 hg ht hmap (space_fg z) hu) low

set_option maxHeartbeats 1300000 in
theorem parity_family (hdim : k ≤ 4) (bound : AllBounds 12 11 (k+1) F K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a)) (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (ha' : Aniso (fun i => algebraMap F K (a i)))
    (x : Fin 14 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 12 (growth (space F x)) 2) :
    GrowthParity k (fun i => algebraMap F K (a i)) := by
  intro T _ _ w hw he U hu hdeg
  let : Algebra F T := Algebra.compHom T (algebraMap F K)
  let : IsScalarTower F K T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨A,hA,rfl⟩ := lift_space F hu
  obtain ⟨z,hl,hz,hs⟩ := normalize_section ha' hw he (Fin.last 12)
  have he' : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0 := hz
  rw [← hs,←extend_space (F := F)] at hdeg ⊢
  exact family_section hdim (bound T) ha hb hd hf x hx h1 hg ht z hl he' hA hdeg

set_option maxHeartbeats 1500000 in
theorem growth_four (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a))
    [Fact (∀ t : ChartFrac F 11, t ^ 2 ≠ radicand (m := 11) b + 0*t)] :
    GrowthParity 4 (fun i => algebraMap F (Chart (m := 11) b) (a i)) := by
  by_cases hd' : NoZeroDivisors (OddEven (n := 6) (fun i => algebraMap F (Chart (m := 11) b) (a i)))
  · exact parity_division (fun i => (map_ne_zero _).mpr (ha i)) hd' 4
  have hf := Drop13.frame_of_drop ha hd hd'
  exact parity_family (by decide) (all_bounds 11 5) ha hb hd hf (division_step ha hb hd)
    (standard (m := 11) b) (standard_quad (m := 11) hb) (space_one (standard_last (m := 11) b))
    (standard_generates (m := 11) (a := b)) (standard_lead (m := 11) hb)

#print axioms growth_four
end Thirteen

end Kap15.Hilbert
end
