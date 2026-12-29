import MovingPatch

/-! Transvections with successive, independent blocks of parameters. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial QuadraticMap

variable {F A B σ τ : Type} [CommRing F] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [Fintype σ] [DecidableEq σ]

theorem split_of_injective {K : Type} [Field K] [Algebra K A] {h : A}
    (hh : Function.Injective (fun x : A => h*x)) : SplitMul K h := by
  obtain ⟨r,hr⟩ := (LinearMap.mulLeft K h).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hh)
  exact ⟨r,fun x => DFunLike.congr_fun hr x⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem SplitMul.poly {h : A} (hh : SplitMul F h) :
    SplitMul (MvPolynomial τ F) (C h : MvPolynomial τ A) := by
  classical
  obtain ⟨r,hr⟩ := hh
  let m : MvPolynomial τ A →ₗ[MvPolynomial τ F] MvPolynomial τ A :=
    { toFun := retractPoly r
      map_add' := by
        intro x y
        ext d
        simp
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_def]
        ext d
        simp only [coeff_retractPoly,coeff_mul,coeff_map,map_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [← Algebra.smul_def,← Algebra.smul_def,map_smul] }
  refine ⟨m,fun x => ?_⟩
  change retractPoly r (C h * x) = x
  ext d
  rw [coeff_retractPoly,coeff_C_mul,hr]

variable (a : σ → F) (u e : τ → σ → F)

def turn (t : τ → σ → A) : List τ → (σ → A) → (σ → A)
  | [], x => x
  | k :: l, x => motion (diagonal a A) (algebraMap F A ∘ u k)
      (algebraMap F A ∘ e k) (t k) (turn t l x)

theorem turn_map (j : A →ₐ[F] B) (t : τ → σ → A) (l : List τ) (x : σ → A) :
    j ∘ turn a u e t l x = turn a u e (fun k => j ∘ t k) l (j ∘ x) := by
  have hv (v : σ → F) : j ∘ (algebraMap F A ∘ v) = algebraMap F B ∘ v :=
    funext fun i => j.commutes (v i)
  induction l with
  | nil => rfl
  | cons k l ih => rw [turn,turn,motion_map,hv,hv,ih]

theorem turn_append (t : τ → σ → A) (l r : List τ) (x : σ → A) :
    turn a u e t (l ++ r) x = turn a u e t l (turn a u e t r x) := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.cons_append,turn,turn,ih]

theorem turn_congr {t t' : τ → σ → A} {l : List τ} (ht : ∀ k ∈ l, t k = t' k) (x : σ → A) :
    turn a u e t l x = turn a u e t' l x := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [turn,turn,ht k (by simp),ih (fun j hj => ht _ (List.mem_cons_of_mem _ hj))]

theorem turn_null (t : τ → σ → A) (l : List τ) (x : σ → A)
    (hu : ∀ i, diagonal a F (u i) = 0)
    (he : ∀ i, polar (diagonal a F) (u i) (e i) = 1) :
    diagonal a A (turn a u e t l x) = diagonal a A x := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have hq := (diagonal_map a (Algebra.ofId F A) (u k)).symm
    have hp := (polar_map a (Algebra.ofId F A) (u k) (e k)).symm
    rw [hu,map_zero] at hq
    rw [he,map_one] at hp
    rw [turn]
    exact (motion_q _ _ _ _ _ hq hp).trans ih

@[simp] theorem turn_zero (l : List τ) (x : σ → A) : turn a u e 0 l x = x := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [turn,ih]

theorem turn_linear (t : τ → σ → A) (l : List τ) (c d : A) (x y : σ → A) :
    turn a u e t l (c • x + d • y) = c • turn a u e t l x + d • turn a u e t l y := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [turn,turn,turn,ih,linear_motion]

def turnHom (t : τ → σ → A) (l : List τ) : (σ → A) →ₗ[A] (σ → A) where
  toFun := turn a u e t l
  map_add' x y := by simpa only [one_smul] using turn_linear a u e t l 1 1 x y
  map_smul' c x := by simpa using turn_linear a u e t l c 0 x 0

theorem turn_expand (t : τ → σ → A) (l : List τ) (x : σ → A) (i : σ) :
    turn a u e t l x i =
      ∑ j, turn a u e t l (Pi.single j 1) i * x j := by
  let f := turnHom a u e t l
  have hx : (∑ j, x j • (Pi.single j 1 : σ → A)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change f x i = ∑ j, f (Pi.single j 1) i * x j
  calc
    _ = f (∑ j, x j • (Pi.single j 1 : σ → A)) i := by rw [hx]
    _ = _ := by simp [map_sum,Finset.sum_apply,mul_comm]

end Kap15.Moving
end
