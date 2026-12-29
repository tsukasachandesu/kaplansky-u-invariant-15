import TensorStep
import ConePoint
import ThreeFlags

/-! Scalar extension of the isometry splitting one hyperbolic plane
preserves the span of the coordinates over the ground field. -/
namespace Kap15.Hilbert.Cone
open Module Submodule TensorProduct QuadraticMap
open PfTenKNWittSplitting PfTenKNWittBaseChange
open scoped TensorProduct Pointwise
variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {U : Submodule F T} {m : ℕ}

theorem layer_change {W W' : Type} [AddCommGroup W] [Module F W]
    [AddCommGroup W'] [Module F W'] {p : T ⊗[F] W}
    (hp : p ∈ layer W U) (g : W →ₗ[F] W') :
    g.baseChange T p ∈ layer W' U := by
  refine layer_induction (P := fun v => g.baseChange T v ∈ layer W' U) hp ?_ ?_ ?_
  · rw [map_zero];exact zero_mem _
  · intro x hx w
    rw [LinearMap.baseChange_tmul]
    exact layer_tmul hx _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

theorem diag_iff (v : T ⊗[F] (Fin m → F)) :
    v ∈ layer (Fin m → F) U ↔ space F (piScalarRight F T T (Fin m) v) ≤ U := by
  rw [space_le]
  let e := piScalarRight F T T (Fin m)
  constructor
  · intro hv i
    refine layer_induction (P := fun z => e z i ∈ U) hv ?_ ?_ ?_
    · simp
    · intro x hx w
      simp only [e,piScalarRight_apply,piScalarRightHom_tmul]
      exact U.smul_mem _ hx
    · intro x y hx hy
      rw [map_add,Pi.add_apply]
      exact add_mem hx hy
  · intro h
    let u := ∑ i, e v i ⊗ₜ[F] (Pi.single i 1 : Fin m → F)
    have he : u = v := by
      apply e.injective
      funext j
      rw [show u = ∑ i, e v i ⊗ₜ[F] (Pi.single i 1 : Fin m → F) from rfl,map_sum,
        Finset.sum_apply]
      simp [e,piScalarRightHom_tmul,Pi.single_apply]
    rw [←he]
    exact sum_mem fun i _ => layer_tmul (h i) _

variable [Invertible (2 : F)]

noncomputable def eplane (c : Fin m → F) :=
  planeBase (E := T) (baseChangeDiagonal (E := T) c)

theorem eplane_tmul (c : Fin m → F) (x : T) (w : (Fin m → F) × F × F) :
    eplane c (x ⊗ₜ[F] w) =
      ((fun i => w.1 i • x), w.2.1 • x, w.2.2 • x) := by
  change (piScalarRight F T T (Fin m) (x ⊗ₜ[F] w.1),w.2.1 • x,w.2.2 • x) = _
  rw [piScalarRight_apply,piScalarRightHom_tmul]

theorem plane_iff (c : Fin m → F) (v : T ⊗[F] ((Fin m → F) × F × F)) :
    v ∈ layer ((Fin m → F) × F × F) U ↔
      (space F (eplane c v).1 ⊔ F ∙ (eplane c v).2.1) ⊔ F ∙ (eplane c v).2.2 ≤ U := by
  rw [sup_le_iff,sup_le_iff,space_le,span_le_iff,span_le_iff]
  let e := (eplane (T := T) c).toLinearEquiv
  constructor
  · intro hv
    refine layer_induction (P := fun t =>
      ((∀ i, (e t).1 i ∈ U) ∧ (e t).2.1 ∈ U) ∧ (e t).2.2 ∈ U) hv ?_ ?_ ?_
    · simp
    · intro x hx w
      rw [show e (x ⊗ₜ[F] w) = _ from eplane_tmul c x w]
      exact ⟨⟨fun _ => U.smul_mem _ hx,U.smul_mem _ hx⟩,U.smul_mem _ hx⟩
    · rintro x y ⟨⟨hw,hx⟩,hz⟩ ⟨⟨hw',hx'⟩,hz'⟩
      rw [map_add]
      exact ⟨⟨fun i => add_mem (hw i) (hw' i),add_mem hx hx'⟩,add_mem hz hz'⟩
  · rintro ⟨⟨hw,hx⟩,hy⟩
    let u := (∑ i, (e v).1 i ⊗ₜ[F] ((Pi.single i 1 : Fin m → F),(0:F),(0:F))) +
      (e v).2.1 ⊗ₜ[F] ((0 : Fin m → F),(1:F),(0:F)) +
      (e v).2.2 ⊗ₜ[F] ((0 : Fin m → F),(0:F),(1:F))
    have hm : u ∈ layer _ U :=
      add_mem (add_mem (sum_mem fun i _ => layer_tmul (hw i) _) (layer_tmul hx _)) (layer_tmul hy _)
    suffices hu : u = v by exact hu ▸ hm
    apply e.injective
    have ht (x : T) (a : (Fin m → F) × F × F) :
        e (x ⊗ₜ[F] a) = ((fun i => a.1 i • x),a.2.1 • x,a.2.2 • x) := eplane_tmul c x a
    unfold u
    rw [map_add,map_add,map_sum]
    ext j <;> simp [ht,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

theorem plane_value {n : ℕ} (b : Fin n → T) (p : (Fin n → T) × T × T)
    (h : addPlane (Diag b) p = 0) : (∑ i, b i * p.1 i ^ 2) + p.2.1*p.2.2 = 0 := by
  change Diag b p.1 + p.2.1*p.2.2 = 0 at h
  simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,pow_two] using h

theorem layer_change_iff {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {q : QuadraticForm F V} {r : QuadraticForm F W}
    (e : q.IsometryEquiv r) (v : T ⊗[F] V) :
    (baseChangeIsometry (E := T) e) v ∈ layer W U ↔ v ∈ layer V U := by
  let t := baseChangeIsometry (E := T) e
  constructor
  · intro h
    have hh : t.symm (t v) ∈ layer V U := layer_change h e.symm.toLinearEquiv.toLinearMap
    rwa [t.symm_apply_apply] at hh
  · exact fun h => layer_change h e.toLinearEquiv.toLinearMap

set_option maxHeartbeats 450000 in
theorem split_coordinates {a : Fin 15 → F} {c : Fin 13 → F}
    (h : SplitsOne (n := 12) a c) (z : Fin 15 → T)
    (hz : (∑ i, algebraMap F T (a i) * z i ^ 2) = 0) :
    ∃ (w : Fin 13 → T) (u v : T), (∑ i, algebraMap F T (c i) * w i ^ 2) + u*v = 0 ∧
      space F z = (space F w ⊔ F ∙ u) ⊔ F ∙ v := by
  obtain ⟨e⟩ := h
  let g := baseChangeDiagonal (E := T) a
  let v := g.symm z
  let t := baseChangeIsometry (E := T) e
  let w := t v
  obtain ⟨p,hp⟩ : ∃ p : (Fin 13 → T) × T × T, (eplane (T := T) c) w = p := ⟨_,rfl⟩
  refine ⟨p.1,p.2.1,p.2.2,?_,?_⟩
  · have hz' : Diag (fun i => algebraMap F T (a i)) z = 0 := by
      simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,pow_two] using hz
    apply plane_value (fun i => algebraMap F T (c i)) p
    have hh := (eplane (T := T) c).map_app w
    rw [hp] at hh
    exact hh.trans ((t.map_app v).trans ((g.symm.map_app z).trans hz'))
  · have he : piScalarRight F T T (Fin 15) v = z := g.apply_symm_apply z
    have iffU (U : Submodule F T) :
        ((space F p.1 ⊔ F ∙ p.2.1) ⊔ F ∙ p.2.2 ≤ U) ↔ space F z ≤ U := by
      have d := (diag_iff (U := U) v)
      rw [he] at d
      have hh := plane_iff (U := U) c w
      rw [hp] at hh
      exact (hh.symm.trans (layer_change_iff e v)).trans d
    exact le_antisymm ((iffU _).mp le_rfl) ((iffU _).mpr le_rfl)

end Kap15.Hilbert.Cone
