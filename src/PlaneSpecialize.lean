import LineSlice
import OddPrime
import CurveSpringer

/-!
# Finite residue fields retaining a totally isotropic plane

The argument works for any polynomial path of degree not divisible by
four. A section keeps the pivot product nonzero at every root. Springer's
odd-degree theorem removes the two odd possibilities for the degree.
-/

namespace Kap15
open Polynomial Subform Translate
variable {F σ : Type} [Field F] [Infinite F]

theorem Translate.finite_residue {p z : MvPolynomial σ F}
    (hp : Prime p) (hz : ¬p ∣ z) (h : σ → F[X])
    (hd : ¬4 ∣ (path h p).natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K)
      (f : MvPolynomial σ F →+* K),
      ¬4 ∣ Module.finrank F K ∧ f p = 0 ∧ f z ≠ 0 ∧
      ∀ c : F, f (MvPolynomial.C c) = algebraMap F K c := by
  have hn : (path h p).natDegree ≠ 0 := by omega
  obtain ⟨u,hu,hz'⟩ := specialize_avoiding (path_prime h hp) hn
    (show ¬path h p ∣ path h z from fun dv => hz ((path_dvd_iff h p z).mp dv))
  obtain ⟨q,hq,hp',hd'⟩ := factor_bad_mod_four (p := (path h p).map (MvPolynomial.eval u))
    (by rwa [hu])
  have : Fact (Irreducible q) := ⟨hq⟩
  let K := AdjoinRoot q
  have he : Module.finrank F K = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  have : Module.Finite F K := Module.finite_of_finrank_pos (by rw [he];omega)
  let f := (AdjoinRoot.mk q).comp ((mapRingHom (MvPolynomial.eval u)).comp (path h))
  have hf (r : MvPolynomial σ F) : f r = 0 ↔ q ∣ (path h r).map (MvPolynomial.eval u) :=
    AdjoinRoot.mk_eq_zero
  refine ⟨K,inferInstance,inferInstance,inferInstance,f,by rwa [he],
    (hf p).mpr hp',fun hg => hz' q hq hp' ((hf z).mp hg),?_⟩
  intro c
  change AdjoinRoot.mk q (Polynomial.map (MvPolynomial.eval u) (path h (MvPolynomial.C c))) = _
  rw [path_C,map_C,MvPolynomial.eval_C,AdjoinRoot.mk_C]
  rfl

variable {a : Fin 15 → F}

def HasTwoPlane (a : Fin 15 → F) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K),
    Module.finrank F K % 4 = 2 ∧ ∃ x y : Fin 15 → K, LinearIndependent K ![x,y] ∧
      (∑ i, algebraMap F K (a i) * x i ^ 2) = 0 ∧
      (∑ i, algebraMap F K (a i) * y i ^ 2) = 0 ∧
      (∑ i, algebraMap F K (a i) * x i * y i) = 0

theorem plane_on_path {p : MvPolynomial σ F}
    (ha : Aniso a) (hp : Prime p) (plane : ReducedPlane p (fun i => MvPolynomial.C (a i)))
    (h : σ → F[X]) (hd : ¬4 ∣ (path h p).natDegree) : HasTwoPlane a := by
  obtain ⟨u,v,i,j,hi,hv,hj,hx,hy,hxy⟩ := plane
  have hn : ¬p ∣ u i*v j := fun hdv => (hp.dvd_or_dvd hdv).elim hi hj
  obtain ⟨K,_,_,_,f,he,hp',hn',hc⟩ := finite_residue hp hn h hd
  rw [map_mul] at hn'
  have hi' := left_ne_zero_of_mul hn'
  have hj' := right_ne_zero_of_mul hn'
  have kill (z) (hz : p ∣ z) : f z = 0 := by
    obtain ⟨w,rfl⟩ := hz
    rw [map_mul,hp',zero_mul]
  let x := fun k => f (u k)
  let y := fun k => f (v k)
  have li : LinearIndependent K ![x,y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    rw [Fin.sum_univ_two] at hg
    have ez : g 0 = 0 := by simpa [x,y,hv,hi'] using congrFun hg i
    have eo : g 1 = 0 := by simpa [x,y,ez,hj'] using congrFun hg j
    fin_cases t
    · exact ez
    · exact eo
  have ex := kill _ hx
  have ey := kill _ hy
  have exy := kill _ hxy
  rw [Qmap] at ex ey
  rw [Bmap] at exy
  simp only [Q,B,hc] at ex ey exy
  refine ⟨K,inferInstance,inferInstance,inferInstance,?_,x,y,li,ex,ey,exy⟩
  by_contra hn
  have ho : Odd (Module.finrank F K) := by rw [Nat.odd_iff];omega
  have hx0 : x = 0 := Curve.Springer.anisotropic_of_odd_finrank a ha ho x ex
  exact (li.ne_zero 0) hx0

theorem plane_specialize {p : Poly14 F}
    (ha : Aniso a) (hp : Prime p) (plane : ReducedPlane p (fun i => MvPolynomial.C (a i)))
    (he : p.totalDegree % 4 = 2) : HasTwoPlane a := by
  obtain ⟨h,hd⟩ := realize (fun _ => 1) hp.ne_zero
  rw [weight_total] at hd
  exact plane_on_path ha hp plane h (by omega)

end Kap15
