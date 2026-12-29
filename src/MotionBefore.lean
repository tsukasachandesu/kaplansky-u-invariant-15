import MotionWord

/-! Precomposing a homogeneous row with all earlier orthogonal changes. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial
variable {F A B σ τ : Type} [CommRing F] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [Fintype σ] [DecidableEq σ]
    (a : σ → F) (u e : τ → σ → F)
    (t : τ → σ → A) (l : List τ)

def letters (i : σ) : MvPolynomial σ A :=
  ∑ j, C (turn a u e t l (Pi.single j 1) i) * X j

theorem letters_hom (i : σ) : (letters a u e t l i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)

def before (p : MvPolynomial σ F) : MvPolynomial σ A :=
  aeval (letters a u e t l) (MvPolynomial.map (algebraMap F A) p)

theorem before_hom {p : MvPolynomial σ F} {d : ℕ} (hp : p.IsHomogeneous d) :
    (before a u e t l p).IsHomogeneous d := by
  have h := (hp.map (algebraMap F A)).aeval (letters a u e t l) (letters_hom a u e t l)
  simpa only [one_mul,before] using h

theorem letters_eval (j : A →ₐ[F] B) (x : σ → B) (i : σ) :
    eval₂Hom j.toRingHom x (letters a u e t l i) =
      turn a u e (fun k => j ∘ t k) l x i := by
  rw [turn_expand,letters,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : j ∘ (Pi.single k 1 : σ → A) = Pi.single k 1 := by
    funext z
    by_cases h : z = k <;> simp [Pi.single_apply,h]
  have hv := congrFun (turn_map a u e j t l (Pi.single k 1)) i
  rw [hs] at hv
  rw [map_mul,eval₂Hom_C,eval₂Hom_X']
  exact congrArg (· * x k) hv

theorem before_eval (j : A →ₐ[F] B) (x : σ → B) (p : MvPolynomial σ F) :
    eval₂Hom j.toRingHom x (before a u e t l p) =
      aeval (turn a u e (fun k => j ∘ t k) l x) p := by
  suffices hm : (eval₂Hom j.toRingHom x).comp
      ((aeval (letters a u e t l)).toRingHom.comp (MvPolynomial.map (algebraMap F A))) =
      (aeval (turn a u e (fun k => j ∘ t k) l x)).toRingHom from DFunLike.congr_fun hm p
  ext z
  · change eval₂Hom j.toRingHom x (aeval (letters a u e t l)
      (MvPolynomial.map (algebraMap F A) (C z))) =
      aeval (turn a u e (fun k => j ∘ t k) l x) (C z)
    rw [MvPolynomial.map_C,aeval_C,aeval_C]
    change eval₂Hom j.toRingHom x (C ((algebraMap F A) z)) = algebraMap F B z
    rw [eval₂Hom_C]
    exact j.commutes z
  · change eval₂Hom j.toRingHom x (aeval (letters a u e t l)
      (MvPolynomial.map (algebraMap F A) (X z))) =
      aeval (turn a u e (fun k => j ∘ t k) l x) (X z)
    rw [MvPolynomial.map_X,aeval_X,aeval_X,letters_eval]

theorem before_aeval [Algebra A B] [IsScalarTower F A B] (x : σ → B) (p : MvPolynomial σ F) :
    aeval x (before a u e t l p) =
      aeval (turn a u e (fun k => algebraMap A B ∘ t k) l x) p :=
  before_eval a u e t l (IsScalarTower.toAlgHom F A B) x p

end Kap15.Moving
end
