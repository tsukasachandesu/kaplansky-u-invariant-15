import ActionExact
import DifferentialRank
import WordSpan

/-! Clifford differentials on any stable subspace of the scalar extension. -/
noncomputable section
namespace Kap15.Hilbert
open Module
open scoped TensorProduct Pointwise

variable {F L W : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup W] [Module F W] {n : ℕ} {a : Fin n → F} {g : Fin n → End F W}
  {U : Submodule F (L ⊗[F] W)} {r : End F W}

def IsGamma (a : Fin n → F) (g : Fin n → End F W) : Prop :=
  (∀ i, a i ≠ 0) ∧ ∃ c : F, c ≠ 0 ∧
    (∀ i, g i * g i = algebraMap F (End F W) (c * a i)) ∧
    (∀ i j, i ≠ j → g i * g j + g j * g i = 0)

def ClosedBy (U : Submodule F (L ⊗[F] W)) (r : End F W) : Prop :=
  ∀ u ∈ U, r.baseChange L u ∈ U

theorem closed_layer (U : Submodule F L) (r : End F W) : ClosedBy (layer W U) r :=
  fun _ hu => layer_baseChange hu _

theorem ClosedBy.stretch (h : ClosedBy U r) (Z : Submodule F L) : ClosedBy (Z • U) r := by
  intro v hv
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha x hx
    rw [map_smul]
    exact Submodule.smul_mem_smul ha (h x hx)
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

def nextImage (U : Submodule F (L ⊗[F] W)) (g : Fin n → End F W) (x : Fin n → L) :=
  U.map ((differential g x).restrictScalars F)

theorem ClosedBy.image_weight (h : ClosedBy U r) (s : F)
    (hc : ∀ i, r * g i = s • (g i * r)) (x : Fin n → L) :
    ClosedBy (nextImage U g x) r := by
  have he : r.baseChange L * differential g x = differential g x * (s • r).baseChange L := by
    unfold differential
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,←LinearMap.baseChange_mul,
      ←LinearMap.baseChange_mul,hc,Algebra.mul_smul_comm]
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨(s • r).baseChange L w,?_,DFunLike.congr_fun he.symm w⟩
  rw [LinearMap.baseChange_smul]
  exact U.smul_mem _ (h _ hw)

theorem ClosedBy.image (h : ClosedBy U r)
    (hc : ∀ i, r * g i = g i * r) (x : Fin n → L) :
    ClosedBy (nextImage U g x) r :=
  h.image_weight 1 (fun i => by rw [one_smul,hc]) x

theorem ClosedBy.anti (h : ClosedBy U r)
    (hc : ∀ i, r * g i = -(g i * r)) (x : Fin n → L) :
    ClosedBy (nextImage U g x) r :=
  h.image_weight (-1) (fun i => by rw [neg_one_smul,hc]) x

theorem IsGamma.contracting [NeZero (2 : F)] (hg : IsGamma a g)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0)
    (hi : ∀ i, ClosedBy U (g i)) :
    Contracting (space F x) (differential g x) U := by
  obtain ⟨ha,c,hc,hs,ht⟩ := hg
  intro Z
  unfold space
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    constructor
    · change differential g x z ∈ _
      rw [differential,LinearMap.sum_apply]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem_smul (Submodule.subset_span ⟨i,rfl⟩) ((hi i).stretch Z _ hz)
    · change (differential g x * differential g x) z = 0
      rw [differential_sq hs ht x h]
      rfl
  let d := differential g x
  let N := (Z • U).map (d.restrictScalars F)
  apply Submodule.smul_le.mpr
  intro r hr w hw
  have hw₀ : d w = 0 := hw.2
  have hon (i : Fin n) : x i • w ∈ N := by
    let s : F := 2*(c*a i)
    have h₀ : s ≠ 0 := mul_ne_zero (NeZero.ne _) (mul_ne_zero hc (ha i))
    have he := DFunLike.congr_fun (differential_anti hs ht x i) w
    change d ((g i).baseChange L w) + (g i).baseChange L (d w) =
      x i • ((algebraMap F (End F W) s).baseChange L w) at he
    rw [hw₀,map_zero,add_zero,bc_scalar] at he
    change d ((g i).baseChange L w) = x i • (algebraMap F L s • w) at he
    rw [algebraMap_smul,smul_comm] at he
    refine ⟨s⁻¹ • (g i).baseChange L w,(Z • U).smul_mem _ ((hi i).stretch Z _ hw.1),?_⟩
    rw [map_smul]
    change s⁻¹ • d ((g i).baseChange L w) = _
    rw [he,inv_smul_smul₀ h₀]
  refine Submodule.span_induction (p := fun r _ => r • w ∈ N) ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨i,rfl⟩
    exact hon i
  · rw [zero_smul]; exact N.zero_mem
  · intro x y _ _ hx hy
    rw [add_smul]; exact N.add_mem hx hy
  · intro a x _ hx
    rw [smul_assoc]
    exact N.smul_mem _ hx
#print axioms IsGamma.contracting
end Kap15.Hilbert
end
