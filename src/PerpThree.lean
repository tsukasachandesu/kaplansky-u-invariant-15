import NormalFamily
import BlockCommute
import EigenIdeal
import FiberAction

/-! An index of at least 16 precludes a totally isotropic three-plane
normal to a vector whose complement has square discriminant, even after
an odd extension. -/
noncomputable section
namespace Kap15.Hilbert.OddSection
open Module QuadraticMap Index CliffordKernel CliffordAlgebra Block
open scoped TensorProduct
attribute [local instance low] familyEndAlg familyEndTower

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem nonnull_partner [NeZero (2:E)] {a : Fin 15 → E} (ha : ∀ i, a i ≠ 0)
    (u : Fin 3 → Fin 15 → E) (w : Fin 15 → E) :
    let q := Diag a
    ∃ v, q v ≠ 0 ∧ polar q w v = 0 ∧ ∀ i, polar q (u i) v = 0 := by
  intro q
  let p : Fin 4 → Fin 15 → E := Fin.cons w u
  let f : (Fin 15 → E) →ₗ[E] (Fin 4 → E) :=
    LinearMap.pi (fun i => q.polarBilin (p i))
  have h : ∃ v ∈ LinearMap.ker f, q v ≠ 0 := by
    by_contra! hn
    have hp := Subform.null_bound ha (LinearMap.ker f) (fun v hv => by
      simpa only [q,Diag,weightedSumSquares_apply,smul_eq_mul,pow_two,Subform.Q] using hn v hv)
    have hi := f.finrank_range_add_finrank_ker
    have hl := Submodule.finrank_le (LinearMap.range f)
    simp only [Module.finrank_pi,Fintype.card_fin] at hi hl
    omega
  obtain ⟨v,hv,hq⟩ := h
  have hp (i) : polar q (p i) v = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  exact ⟨v,hq,by simpa [p] using hp 0,fun i => by simpa [p] using hp i.succ⟩

set_option maxHeartbeats 1350000 in
theorem normal_three_ideal [NeZero (2:E)] {a : Fin 15 → E} (ha : ∀ i, a i ≠ 0)
    (u : Fin 3 → Fin 15 → E) (li : LinearIndependent E u)
    (hu : ∀ i, Diag a (u i) = 0) (hp : ∀ i j, polar (Diag a) (u i) (u j) = 0)
    (w : Fin 15 → E) (hw : Diag a w ≠ 0)
    (hs : IsSquare (scale (m:=7) a * Diag a w)) (hw' : ∀ i, polar (Diag a) (u i) w = 0) :
    ∃ U : Submodule E (EvenAlg a), finrank E U = 1024 ∧ ∀ c, ∀ x ∈ U, c*x ∈ U := by
  let : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  let q := Diag a
  let C := EvenAlg a
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n:=7) a ha
  let : Module.Finite E C := fin
  let W := common q w u Finset.univ
  have hW : 8 * finrank E W = 16384 := by
    have hh := common_rank q w u (diagonal_nondegenerate a ha) hw li hu hp Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at hh
    exact hh.trans hr
  obtain ⟨d,h₂,h₀⟩ := normal_letter (m:=7) ha w
  have hS (x : C) (hx : x ∈ W) : x * d ∈ W := by
    intro i hi
    have he := hx i hi
    rw [ker_iff q w (u i) hw] at he ⊢
    change (x : CliffordAlgebra q) * (d : CliffordAlgebra q) * ι q (u i) = 0
    rw [mul_assoc,h₀ (u i) (hw' i),mul_neg,←mul_assoc,he,zero_mul,neg_zero]
  obtain ⟨r,hr⟩ := hs
  have hr0 : r ≠ 0 := by
    intro h
    have hf : scale (m:=7) a ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Finset.prod_ne_zero_iff.mpr fun i _ => ha i)
    exact (mul_ne_zero hf hw) (hr.trans (by rw [h,mul_zero]))
  obtain ⟨v,hv,hp',hv'⟩ := nonnull_partner ha u w
  have he : d*d = algebraMap E C (r*r) := h₂.trans (congrArg _ hr)
  obtain ⟨U,hU,hsU⟩ := eigen_ideal (W:=W) (J:=op q w v) hr0 he
    (common_left q w u hw Finset.univ) hS (common_stable q w u _ v (fun i _ => hv' i))
    (op_inj hw hv) (op_anti w (h₀ v ((polar_comm q _ _).trans hp')))
  have height : finrank E W = 2048 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) hW
  have height' : finrank E U = 1024 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hU.trans height)
  exact ⟨U,height',hsU⟩

set_option maxHeartbeats 1200000 in
theorem normal_three [NeZero (2:K)] [FiniteDimensional K E] {a : Fin 15 → K}
    (ha : ∀ i, a i ≠ 0) (hi : IndexBound K 4 (EvenAlg a))
    (u : Fin 3 → Fin 15 → E) (li : LinearIndependent E u)
    (w : Fin 15 → E) :
    let b := algebraMap K E ∘ a
    (∀ i, Diag b (u i) = 0) → (∀ i j, polar (Diag b) (u i) (u j) = 0) →
    Diag b w ≠ 0 → IsSquare (scale (m:=7) b * Diag b w) →
    (∀ i, polar (Diag b) (u i) w = 0) → 2 ∣ finrank K E := by
  intro b hu hp hw hs hw'
  have : NeZero (2:E) := NeZero.nat_of_injective (n:=2) (algebraMap K E).injective
  have hb : ∀ i, b i ≠ 0 := fun i => (map_ne_zero _).mpr (ha i)
  let C := EvenAlg b
  obtain ⟨fin, _, _⟩ := cliffordEven_finrank_and_center (n:=7) b hb
  let : Module.Finite E C := fin
  let : Algebra K C := Algebra.compHom C (algebraMap K E)
  let : IsScalarTower K E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : EvenAlg a →ₐ[K] C :=
    ((cliffordEvenBaseChange (E:=E) a).symm.toAlgHom.restrictScalars K).comp
      Algebra.TensorProduct.includeRight
  obtain ⟨U,hU,hc⟩ := normal_three_ideal hb u li hu hp w hw hs hw'
  let : Module.Finite K C := Module.Finite.trans E C
  let ρ := ActionRank.restrict (Algebra.lmul K C) (U.restrictScalars K) (fun c x hx => hc c x hx)
  have hr := (cliffordEven_finrank_and_center (n:=7) a ha).2.1
  have h := hi.action_dvd (r:=7) hr (ρ.comp j)
  have hh : finrank K (U.restrictScalars K) = finrank K E * finrank E U :=
    (finrank_mul_finrank K E U).symm
  rw [hh,hU] at h
  norm_num at h
  omega

end Kap15.Hilbert.OddSection
end
#print axioms Kap15.Hilbert.OddSection.normal_three
