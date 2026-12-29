import StepPoly

/-!
# A finite list of polynomial columns with degree offsets

The j-th column is allowed coefficients of degree at most n + w j.
-/

noncomputable section
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded
open scoped Pointwise

variable {F R S M ι κ : Type} [Field F] [CommRing R] [Algebra F R]
    [CommRing S] [Algebra F S] [AddCommGroup M] [Module F M] [Module R M] [IsScalarTower F R M]

def scale (F : Type) [Field F] [Algebra F R] [Module F M] [IsScalarTower F R M]
    (v : M) : R →ₗ[F] M where
  toFun p := p • v
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := smul_assoc _ _ _

theorem scale_apply (v : M) (p : R) : scale F v p = p • v := rfl

theorem by_vector (U : Submodule F R) (v : M) :
    U • (F ∙ v) = U.map (scale F v) := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro p hp x hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
    exact ⟨c • p,U.smul_mem _ hp,by rw [scale_apply,smul_assoc,smul_comm p c]⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact Submodule.smul_mem_smul hp (mem_span_singleton_self v)

def band (V : Submodule F R) (w : κ → ℕ) (v : κ → M)
    (s : Finset κ) (n : ℕ) : Submodule F M :=
  ⨆ j ∈ s, V^(n+w j) • (F ∙ v j)

variable {V : Submodule F R} {w : κ → ℕ} {v : κ → M} {s : Finset κ} {n : ℕ}

theorem band_le {U : Submodule F M} :
    band V w v s n ≤ U ↔ ∀ j ∈ s, ∀ p ∈ V^(n+w j), p • v j ∈ U := by
  simp only [band,iSup_le_iff,by_vector,map_le_iff_le_comap]
  rfl

theorem into_band {j : κ} (hj : j ∈ s) {p : R} (hp : p ∈ V^(n+w j)) :
    p • v j ∈ band V w v s n := band_le.mp le_rfl j hj p hp

theorem insert_band [DecidableEq κ] (j : κ) (s : Finset κ) :
    band V w v (insert j s) n = (V^(n+w j)).map (scale F (v j)) ⊔ band V w v s n := by
  simp only [band,Finset.iSup_insert,by_vector]

theorem band_fg (hv : V.FG) : (band V w v s n).FG := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [band,Finset.notMem_empty,iSup_false,iSup_bot] using
      (fg_bot : (⊥ : Submodule F M).FG)
  | @insert j s _ ih =>
    rw [insert_band]
    exact ((hv.pow _).map _).sup ih

theorem band_action (n k : ℕ) : band V w v s (n+k) = V^n • band V w v s k := by
  simp only [band,Nat.add_assoc,pow_add,Submodule.smul_iSup]
  exact iSup_congr fun j => iSup_congr fun _ => Submodule.smul_assoc _ _ _

variable {deg : R → ℕ} {d : ℕ}

theorem band_mono (hv : LinearGrowth V deg d) (w : κ → ℕ) (v : κ → M) (s : Finset κ) :
    Monotone (band V w v s) := by
  intro n m hnm
  exact band_le.mpr fun _ hj _ hp =>
    into_band hj (power_grows hv.one (Nat.add_le_add_right hnm _) hp)

theorem band_span (V : Submodule F R) (w : κ → ℕ) (v : κ → M) (s : Finset κ) (n : ℕ) :
    band V w v s n ≤ (span R (v '' (s : Set κ))).restrictScalars F :=
  band_le.mpr fun j hj p _ => (span R _).smul_mem p (subset_span ⟨j,hj,rfl⟩)

theorem band_exhaust (hv : LinearGrowth V deg d) {x : M}
    (hx : x ∈ span R (v '' (s : Set κ))) (w : κ → ℕ) : ∃ n, x ∈ band V w v s n := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    refine ⟨0,?_⟩
    have h1 : (1 : R) ∈ V^(0+w j) := by
      exact (power_grows hv.one (Nat.zero_le _) (by change (1:R) ∈ V^0;rw [pow_zero];exact Submodule.one_le.mp le_rfl))
    simpa only [one_smul] using (into_band (w := w) (v := v) (s := s) (n := 0) hj h1)
  | zero => exact ⟨_,(band V w v s 0).zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact ⟨max i j,add_mem ((band_mono hv w v s (le_max_left i j)) hi)
      ((band_mono hv w v s (le_max_right i j)) hj)⟩
  | smul r x _ hx =>
    obtain ⟨i,hi⟩ := hx
    exact ⟨deg r+i,by rw [band_action]; exact smul_mem_smul (hv.mem.mpr le_rfl) hi⟩

def coordMap (ι : Type) (f : R →ₐ[F] S) : (ι → R) →ₗ[F] (ι → S) where
  toFun x := fun i => f (x i)
  map_add' x y := funext fun i => map_add f (x i) (y i)
  map_smul' c x := funext fun i => map_smul f c (x i)

theorem map_band (f : R →ₐ[F] S) (v : κ → ι → R) :
    (band V w v s n).map (coordMap ι f) =
      band (V.map f.toLinearMap) w (fun j i => f (v j i)) s n := by
  simp only [band,Submodule.map_iSup,by_vector,← Submodule.map_pow,← Submodule.map_comp]
  refine iSup_congr fun j => iSup_congr fun _ => congrArg (fun g : R →ₗ[F] (ι → S) => Submodule.map g (V ^ (n+w j))) ?_
  exact LinearMap.ext fun p => funext fun i => map_mul f p (v j i)

theorem band_poly [IsDomain R] [Finite ι] (hv : V.FG) (w : κ → ℕ)
    (v : κ → ι → R) (s : Finset κ) : PolyTail (fun n => dim (band V w v s n)) := by
  let L := FractionRing R
  let f := IsScalarTower.toAlgHom F R L
  have hi : Function.Injective (coordMap ι f) := fun x y h =>
    funext fun i => IsFractionRing.injective R L (congrFun h i)
  let W := V.map f.toLinearMap
  let u := fun j i => f (v j i)
  have hw : W.FG := hv.map _
  have he (n : ℕ) : dim (band V w v s n) = dim (W^n • band W w u s 0) := by
    rw [←dim_map _ hi,map_band,←band_action,Nat.add_zero]
  rw [show (fun n => dim (band V w v s n)) =
    (fun n => dim (W^n • band W w u s 0)) from funext he]
  exact power_degrees hw (band_fg hw)

end Kap15.Section
#print axioms Kap15.Section.band_poly
