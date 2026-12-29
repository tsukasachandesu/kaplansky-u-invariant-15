import H4AffineIsometry

/-! Split off a represented nonzero value, keeping the prescribed affine coordinate. -/
noncomputable section
open QuadraticMap
namespace Kap15.H4Coordinates.Cuts.Pencil
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [CharZero F] {n : ℕ}

theorem point_basis_polar (b : Fin (n+1) → F) (hb : Aniso b) (r : F) (hr : r ≠ 0)
    (w : Fin (n+1) → F) (hw : Diag b w = r) :
    ∃ d : Fin n → F, (∀ i, d i ≠ 0) ∧ ∃ e : (Diag b).IsometryEquiv
      (Diag (Fin.cons (α := fun _ => F) r d)),
      ∀ x, polar (Diag b) w (e.symm x) = x 0 * (2 * r) := by
  let := invertibleOfNonzero (two_ne_zero (α := F))
  let q := Diag b
  let f := q.polarBilin w
  let W := LinearMap.ker f
  have hfw : f w ≠ 0 := by
    change polar (Diag b) w w ≠ 0
    rw [polar_self,hw,two_smul,← two_mul]
    exact mul_ne_zero two_ne_zero hr
  have hf : f ≠ 0 := fun e => hfw (by rw [e]; rfl)
  have hdim : Module.finrank F W = n := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    rw [Module.finrank_pi,Fintype.card_fin] at h
    exact Nat.add_right_cancel h
  let q' : QuadraticForm F W := q.comp W.subtype
  have hd := q'.equivalent_weightedSumSquares
  rw [hdim] at hd
  obtain ⟨d,⟨e⟩⟩ := hd
  let E : (Fin n → F) ≃ₗ[F] W := e.symm.toLinearEquiv
  let L : (Fin (n+1) → F) →ₗ[F] (Fin (n+1) → F) :=
    { toFun := fun x => x 0 • w + (E (x ∘ Fin.succ) : Fin (n+1) → F)
      map_add' := by
        intro x y
        rw [Pi.add_apply,add_smul,show (x+y) ∘ Fin.succ = x ∘ Fin.succ + y ∘ Fin.succ from rfl,
          map_add,Submodule.coe_add,add_add_add_comm]
      map_smul' := by
        intro a x
        rw [Pi.smul_apply,smul_eq_mul,mul_smul,
          show (a • x) ∘ Fin.succ = a • (x ∘ Fin.succ) from rfl,map_smul,Submodule.coe_smul_of_tower]
        exact (smul_add a _ _).symm }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    let v := E (x ∘ Fin.succ)
    have hv : f v = 0 := v.property
    change x 0 • w + (v : Fin (n+1) → F) = 0 at hx
    have hz := congrArg f hx
    rw [map_add,map_smul,smul_eq_mul,hv,add_zero,map_zero] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_right hfw
    rw [h0,zero_smul,zero_add] at hx
    have htail : x ∘ Fin.succ = 0 := E.injective (by rw [map_zero]; exact Subtype.ext hx)
    funext i
    exact Fin.cases h0 (fun j => congrFun htail j) i
  let l := LinearEquiv.ofBijective L ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let a := Fin.cons (α := fun _ => F) r d
  have hq (x) : Diag b (l x) = Diag a x := by
    let v := E (x ∘ Fin.succ)
    have hv : polar q w v = 0 := v.property
    have ho : polar q (x 0 • w) v = 0 := by rw [polar_smul_left,hv,smul_zero]
    have he : q v = Diag d (x ∘ Fin.succ) := e.symm.map_app _
    change q (x 0 • w + (v : Fin (n+1) → F)) = _
    rw [show q (x 0 • w + (v : Fin (n+1) → F)) = q (x 0 • w) + q v by
      unfold polar at ho; linear_combination ho,he,q.map_smul,show q w = r from hw]
    simp only [Diag,weightedSumSquares_apply,Fin.sum_univ_succ (n := n),a,Fin.cons_zero,
      Fin.cons_succ,smul_eq_mul,Function.comp_apply]
    ring
  have ha : Aniso a := by
    intro x hx
    apply l.injective
    rw [map_zero]
    apply hb
    simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,_root_.sq] using
      (hq x).trans (show Diag a x = 0 by
        simpa only [Diag,weightedSumSquares_apply,smul_eq_mul,_root_.sq] using hx)
  refine ⟨d,fun i => by simpa only [a,Fin.cons_succ] using anisotropic_coeff_ne_zero a ha i.succ,
    (show (Diag a).IsometryEquiv (Diag b) from ⟨l,hq⟩).symm,?_⟩
  intro x
  let v := E (x ∘ Fin.succ)
  have hv : f v = 0 := v.property
  change f (x 0 • w + (v : Fin (n+1) → F)) = _
  rw [map_add,map_smul,hv,add_zero,smul_eq_mul]
  change x 0 * polar (Diag b) w w = _
  rw [polar_self,hw,two_smul,two_mul]

theorem point_basis (b : Fin (n+1) → F) (hb : Aniso b) (r : F) (hr : r ≠ 0)
    (w : Fin (n+1) → F) (hw : Diag b w = r) :
    ∃ d : Fin n → F, (∀ i, d i ≠ 0) ∧ Nonempty ((Diag b).IsometryEquiv
      (Diag (Fin.cons (α := fun _ => F) r d))) := by
  obtain ⟨d,hd,e,_⟩ := point_basis_polar b hb r hr w hw
  exact ⟨d,hd,⟨e⟩⟩

#print axioms point_basis
end Kap15.H4Coordinates.Cuts.Pencil
end
