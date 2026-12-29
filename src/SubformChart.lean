import ImaginaryPoint

/-! Subform theorem for a diagonal form split over a quadric function
field. The represented scalar is arbitrary and nonzero. -/
noncomputable section
namespace Kap15.Subform
open MvPolynomial
variable {F : Type} [Field F] {m n k : ℕ} {a : Fin n → F}

theorem Gram.end_slot {w : Fin m → Fin n → F} {d : Fin (m+1) → F}
    (h : Gram a w (fun i => d i.castSucc)) (v : Fin n → F)
    (hv : Q a v = d (Fin.last m)) (ho : ∀ i, B a v (w i) = 0) :
    Gram a (Fin.lastCases v w) d := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [Bself,hv]
  · simp [ho, Ne.symm (Fin.castSucc_ne_last _)]
  · rw [Bsym]; simp [ho]
  · simpa using h _ _

theorem Gram.move_first {w : Fin (m+1) → Fin n → F} {d : Fin (m+1) → F}
    (h : Gram a w (Fin.cons (d (Fin.last m)) (fun i => d i.castSucc))) :
    Gram a (Fin.lastCases (w 0) (fun i => w i.succ)) d := by
  apply Gram.end_slot
  · intro i j
    simpa only [Fin.cons_succ,Fin.succ_inj] using h i.succ j.succ
  · simpa [Bself] using h 0 0
  · intro i
    simpa [Ne.symm (Fin.succ_ne_zero i)] using h 0 i.succ

set_option maxHeartbeats 1100000 in
theorem rad_gen {b : Fin (m+3) → F} (l : F) :
    let d := l * (b (Fin.castSucc (Fin.last (m+1))))⁻¹
    (-radicand b) * algebraMap F (ChartFrac F m) l =
      algebraMap (Poly F (m+1)) (Rat F (m+1))
        (gen (fun i : Fin (m+1) => d * b i.castSucc.castSucc) (d * b (Fin.last (m+2)))) := by
  intro d
  rw [gen_scale (fun i : Fin (m+1) => b i.castSucc.castSucc) (b (Fin.last (m+2))) d]
  simp only [radicand,gen,map_mul,map_add,map_sum,map_pow,d]
  have h (r : F) : algebraMap (Poly F (m+1)) (Rat F (m+1)) (C r) =
      algebraMap F (ChartFrac F m) r := rfl
  simp only [h,map_inv₀]
  ring

set_option maxHeartbeats 1800000 in
theorem chart_subform [NeZero (2:F)] [Infinite F] (ha : Aniso a)
    {b : Fin (m+3) → F} (hb : ∀ i, b i ≠ 0)
    [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand b + 0*t)]
    (hn : n ≤ 2*(k+1))
    (hh : ¬WittBound (Diag (algebraMap F (Chart b) ∘ a)) k)
    (x : Fin n → F) :
    let d := Q a x * (b (Fin.castSucc (Fin.last (m+1))))⁻¹
    ∃ w, Gram a w (fun i => d*b i) := by
  intro d
  let K := ChartFrac F m
  let j := algebraMap F K
  have ha' : Aniso (j ∘ a) := anisotropic_fractionRing_mvPolynomial (m+1) a ha
  have : NeZero (2:K) := NeZero.nat_of_injective (n:=2) j.injective
  let y := j ∘ x
  obtain ⟨z,hz,ho⟩ := half_quad (d:=radicand b) ha' hn hh y
  have hy : Q (j ∘ a) y = j (Q a x) := (Qmap j a x).symm
  rw [hy] at hz
  have he : Q (j ∘ a) z = algebraMap (Poly F (m+1)) (Rat F (m+1))
      (gen (fun i : Fin (m+1) => d * b i.castSucc.castSucc) (d * b (Fin.last (m+2)))) :=
    hz.trans (rad_gen (b:=b) (Q a x))
  rw [Bsym] at ho
  obtain ⟨t,u,ht,hu,htu⟩ := pair_full (m:=m+1) ha y z hy he ho
  have h0 : d*b (Fin.castSucc (Fin.last (m+1))) = Q a x := by
    unfold d
    rw [mul_assoc,inv_mul_cancel₀ (hb _),mul_one]
  let w : Fin (m+2) → Fin n → F := Fin.lastCases (u 0) (fun i => u i.succ)
  have hg : Gram a w (fun i : Fin (m+2) => d*b i.castSucc) := by
    apply Gram.move_first
    rw [h0]
    exact hu
  refine ⟨Fin.lastCases t w,Gram.end_slot hg t ht ?_⟩
  intro i
  cases i using Fin.lastCases <;> simp [w,htu]

end Kap15.Subform
end
#print axioms Kap15.Subform.chart_subform
