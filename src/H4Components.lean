import WeakQuartic

/-! The two Clifford components for the actual nine and ten dimensional forms.
The two representations agree on eight generators and differ on the ninth. -/
noncomputable section
namespace Kap15.Nine
open CliffordAlgebra Module Index

variable {K A : Type} [Field K] [NeZero (2 : K)] [Ring A] [Algebra K A]
  [Nontrivial A] [FiniteDimensional K A]

private theorem diagonal_mem (hd : finrank K A = 2 ^ 8)
    {w : Fin 9 → K} (hw : ∀ i, w i ≠ 0) {g : Fin 9 → A}
    (hs : ∀ i, g i * g i = algebraMap K A (w i))
    (ht : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (B : Subalgebra K (A × A)) (hm : ∀ j : Fin 8, (g j.succ,g j.succ) ∈ B)
    (x : A) : (x,x) ∈ B := by
  let δ : A →ₐ[K] A × A := (AlgHom.id K A).prod (AlgHom.id K A)
  let C := B.comap δ
  have bound : 2 ^ 8 ≤ finrank K C := by
    by_contra! small
    apply no_frame_below_pow (K := K) (A := C) (I := Fin 8)
      (by simp) (by simpa using small) (fun i => w i.succ) (fun i => hw _)
    refine ⟨fun i => ⟨g i.succ, hm i⟩, ?_, ?_⟩
    · intro i
      rw [pow_two]
      exact Subtype.ext (hs _)
    · intro i j hij
      exact Subtype.ext (ht _ _ (fun h => hij (Fin.succ_injective _ h)))
  have top : C.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm C.toSubmodule.finrank_le (hd ▸ bound))
  change x ∈ C.toSubmodule
  rw [top]
  exact Submodule.mem_top
omit [Nontrivial A] [FiniteDimensional K A] in
private theorem product_mem (B : Subalgebra K (A × A)) (h : ∀ x : A, (x,x) ∈ B)
    {z : A} (hz : (z,-z) ∈ B) {c : K} (hc : c ≠ 0) (sq : z * z = algebraMap K A c)
    (x y : A) : (x,y) ∈ B := by
  have e : ((1 : A),-1) ∈ B := by
    have hm := B.toSubmodule.smul_mem c⁻¹ (B.mul_mem (h z) hz)
    simpa only [Prod.mk_mul_mk,mul_neg,sq,Prod.smul_mk,smul_neg,
      show algebraMap K A c = c • (1:A) by rw [Algebra.smul_def,mul_one],
      inv_smul_smul₀ hc] using! hm
  have left (t : A) : (t,0) ∈ B := by
    have hm := B.toSubmodule.smul_mem (2 : K)⁻¹ (B.add_mem (h t) (B.mul_mem (h t) e))
    simpa only [Prod.mk_mul_mk,mul_one,mul_neg,Prod.mk_add_mk,add_neg_cancel,
      Prod.smul_mk,smul_zero,← two_smul K,inv_smul_smul₀ (NeZero.ne (2 : K))] using! hm
  simpa using B.add_mem (left (x-y)) (h y)

set_option maxHeartbeats 700000 in
private theorem frameProduct [Invertible (2 : K)] (hd : finrank K A = 2 ^ 8)
    {w : Fin 9 → K} (hw : ∀ i, w i ≠ 0) (hf : Frame (A := A) w) :
    Nonempty (CliffordAlgebra (Diag w) ≃ₐ[K] A × A) := by
  obtain ⟨g,hs,ht⟩ := hf
  let u (i : Fin 9) := (g i, if i = 0 then -g i else g i)
  have sq (i) : u i * u i = algebraMap K (A × A) (w i) := by
    refine Prod.ext (hs i) ?_
    change (if i = 0 then -g i else g i) * (if i = 0 then -g i else g i) = algebraMap K A (w i)
    split <;> simp [hs]
  have anti (i j) (h : i ≠ j) : u i * u j = -(u j * u i) := by
    refine Prod.ext (ht i j h) ?_
    simp only [u,Prod.snd_mul,Prod.snd_neg]
    split_ifs <;> simp [ht i j h]
  let f : CliffordAlgebra (Diag w) →ₐ[K] A × A :=
    CliffordAlgebra.lift _ ⟨letters u, letters_square sq anti⟩
  have mem (i) : u i ∈ f.range := by
    refine ⟨ι (Diag w) (Pi.single i 1), ?_⟩
    change (CliffordAlgebra.lift _ _) (ι (Diag w) _) = _
    rw [CliffordAlgebra.lift_ι_apply]
    change (∑ j, (Pi.single i 1 : Fin 9 → K) j • u j) = u i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  have diag := diagonal_mem hd hw hs ht f.range (fun j => by simpa [u] using mem j.succ)
  have surj : Function.Surjective f := by
    rintro ⟨x,y⟩
    exact product_mem f.range diag (by simpa [u] using mem 0) (hw 0) (hs 0) x y
  have dim : finrank K (CliffordAlgebra (Diag w)) = finrank K (A × A) := by
    rw [PfTenKNHyperbolicClifford.finrank_clifford,finrank_pi,Fintype.card_fin,finrank_prod,hd]
    decide
  have : Module.Finite K (CliffordAlgebra (Diag w)) :=
    Module.finite_of_finrank_pos (by rw [dim,finrank_prod,hd]; decide)
  exact ⟨AlgEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) dim).mpr surj,surj⟩⟩

/-- Both simple components are the original nine-form algebra over K. -/
theorem TenData.components {a : Fin 9 → K} {b : Fin 10 → K} (ht : TenData a b)
    (ha : ∀ i, a i ≠ 0) :
    Nonempty (even (Diag b) ≃ₐ[K] NineAlg a × NineAlg a) := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  have hb := anisotropic_coeff_ne_zero b ht.1
  obtain ⟨hf,hr,_⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  have : Nontrivial (NineAlg a) := Module.nontrivial_of_finrank_pos (R := K) (by rw [hr]; decide)
  obtain ⟨e⟩ := frameProduct (A := NineAlg a) hr (weights_ne hb) ht.2.2.1
  exact ⟨(removeLine (neg_ne_zero.mpr (inv_ne_zero (hb _))) (switchIso hb)).trans e⟩

#print axioms TenData.components
end Kap15.Nine
end
