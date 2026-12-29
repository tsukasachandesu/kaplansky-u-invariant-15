import StableVector

/-!
# A flag field carrying two conjugate lines
-/

namespace Kap15.Line
open Subform

variable {F : Type} [Field F] {b : Fin 16 → F}

theorem star_fixed (b : Fin 16 → F) (z : Rat14 F) :
    starRingEnd (Quad b) (algebraMap (Rat14 F) _ z) = algebraMap (Rat14 F) (Quad b) z := by
  rw [starRingEnd_apply]
  apply QuadraticAlgebra.ext <;> simp

theorem star_omega (b : Fin 16 → F) :
    starRingEnd (Quad b) QuadraticAlgebra.omega = -QuadraticAlgebra.omega := by
  rw [starRingEnd_apply]
  apply QuadraticAlgebra.ext <;> simp

theorem mirrors_standard (b : Fin 16 → F)
    [Fact (∀ r : ChartFrac F 13, r^2 ≠ radicand (m := 13) b + 0*r)] :
    Mirrors (starRingEnd (Chart (m := 13) b)) (fun i => Hilbert.standard (m := 13) b i.castSucc) := by
  intro i
  dsimp only
  induction i using Fin.lastCases with
  | last =>
    rw [Hilbert.standard_root,sign,if_pos rfl,neg_one_mul]
    exact star_omega b
  | cast i =>
    rw [Hilbert.standard_front,sign,if_neg (Fin.castSucc_ne_last i),one_mul]
    exact star_fixed b (algebraMap (Poly14 F) (Rat14 F) (MvPolynomial.X i))

variable [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)]

theorem standard_ne (b : Fin 16 → F) [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)]
    (i : Fin 15) : Hilbert.standard (m := 13) b i.castSucc ≠ 0 := by
  induction i using Fin.lastCases with
  | last =>
    rw [Hilbert.standard_root]
    intro he
    exact one_ne_zero (show (1 : Rat14 F) = 0 from congrArg QuadraticAlgebra.im he)
  | cast i =>
    have : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) :=
      inferInstanceAs (Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t))
    exact (standard_indep (m := 13) b).ne_zero i

set_option maxHeartbeats 1500000 in
theorem generic_flag [CharZero F] (hb : Aniso b) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (Quad b) L) (_ : Algebra F L)
      (_ : IsScalarTower F (Quad b) L),
      ChartPath (Quad b) L (algebraMap (Quad b) L) [14] ∧
      ∃ (x y : Fin 15 → RatFunc L) (σ : RatFunc L →ₐ[F] RatFunc L)
        (φ : Quad b →ₐ[F] RatFunc (RatFunc L)),
        OnLine b x y ∧ Mirrors σ.toRingHom x ∧ Mirrors σ.toRingHom y ∧ Tracks x y φ ∧
        (∀ i : Fin 15, x i = algebraMap (Quad b) (RatFunc L) (Hilbert.standard (m := 13) b i.castSucc)) := by
  have : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) :=
    inferInstanceAs (Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t))
  let K := Quad b
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let j := starRingEnd K
  have hfix (z : F) : j (algebraMap F K z) = algebraMap F K z :=
    star_fixed b (algebraMap F (Rat14 F) z)
  let x : Fin 15 → K := fun i => Hilbert.standard (m := 13) b i.castSucc
  have hx : AlgebraicIndependent F (front x) := standard_indep (m := 13) b
  have hq : Q (fun i => algebraMap F K (diag b i)) x = algebraMap F K (-chartConst b) :=
    base_eq hb
  have hq' : Q (fun i => algebraMap F K (diag b i)) x ≠ 0 :=
    hq.symm ▸ ((map_ne_zero (algebraMap F K)).mpr (const_ne hb))
  obtain ⟨L,iL,kL,p,y,σ,ho,hy,hn,hr,hσ,hσy⟩ :=
    stable_direction (fun i => (map_ne_zero (algebraMap F K)).mpr (diag_ne hb i))
      (standard_ne b) hq' (fun i => hfix (diag b i)) (mirrors_standard b)
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let E := RatFunc L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have hcomp (z : F) : algebraMap F E z = algebraMap K E (algebraMap F K z) := rfl
  have hsfix (z : F) : σ (algebraMap F E z) = algebraMap F E z := by
    rw [hcomp,hσ,hfix]
  let τ : E →ₐ[F] E := { σ with commutes' := hsfix }
  let u := algebraMap K E ∘ x
  have hs : Mirrors τ.toRingHom u := by
    intro i
    change σ (algebraMap K E (x i)) = sign E i * algebraMap K E (x i)
    rw [hσ,show j (x i) = sign K i * x i from mirrors_standard b i,map_mul,map_sign]
  have hl : OnLine b u y := by
    refine ⟨?_,ho,hy,hn,joined hx hr⟩
    have hh := congrArg (algebraMap K E) hq
    rw [Qmap] at hh
    exact hh
  obtain ⟨φ,hφ⟩ := line_map hb hl
  exact ⟨L,iL,kL,inferInstance,inferInstance,p,u,y,τ,φ,hl,hs,hσy,hφ,fun i => rfl⟩

end Kap15.Line
#print axioms Kap15.Line.generic_flag
