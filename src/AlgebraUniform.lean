import ImageGrowth

/-! Uniform Hilbert polynomial bounds also hold in a possibly nonreduced algebra.
Lift generators to a polynomial ring, then use the rectangular stabilization
in its fraction field on the kernel of evaluation. -/
noncomputable section
namespace Kap15.Hilbert
open Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F A L R : Type} [Field F] [CommRing A] [Field L] [CommRing R]
    [Algebra F A] [Algebra F L] [Algebra F R]
    {s t : Set A} {V W U : Submodule F A}

theorem Uniform.mono {P : ℕ → Seq} {d k : ℕ} (h : Uniform d P) (hd : d ≤ k) :
    Uniform k P := by
  induction k,hd using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.next

theorem Uniform.subtract {P Q : ℕ → Seq} {d k : ℕ} (hp : Uniform d P) (hq : Uniform k Q) :
    Uniform (max d k) (fun i j => P i j - Q i j) := by
  obtain ⟨M,hM⟩ := hp.mono (le_max_left d k)
  obtain ⟨N,hN⟩ := hq.mono (le_max_right d k)
  refine ⟨max M N,fun i hi j hj => ?_⟩
  change delta (max d k) ((fun m => P m j) - (fun m => Q m j)) i = _
  rw [map_sub,Pi.sub_apply,hM _ (by omega) _ (by omega),hN _ (by omega) _ (by omega),sub_zero]

theorem mapped_dim (ι : A →ₐ[F] L) (hι : Function.Injective ι)
    (U : Submodule F A) : dim (U.map ι.toLinearMap) = dim U :=
  congrArg Int.ofNat (Submodule.equivMapOfInjective ι.toLinearMap hι U).finrank_eq.symm

theorem mul_ideal_map (ι : A →ₐ[F] L) (p : A →ₐ[F] R) (P Q : Submodule F A) :
    P.map ι.toLinearMap • ((Q ⊓ LinearMap.ker p.toLinearMap).map ι.toLinearMap) ≤
      ((P*Q ⊓ LinearMap.ker p.toLinearMap).map ι.toLinearMap) := by
  refine Submodule.smul_le.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine ⟨x*y,⟨Submodule.mul_mem_mul hx hy.1,?_⟩,map_mul ι x y⟩
  change p (x*y) = 0
  rw [map_mul,show p y = 0 from hy.2,mul_zero]

set_option maxHeartbeats 950000 in
theorem uniform_map (p : A →ₐ[F] R) (ι : A →ₐ[F] L) (hι : Function.Injective ι)
    (hv : V.FG) (hw : W.FG) (hu : U.FG) :
    ∃ d, Uniform d (fun i j => dim ((V.map p.toLinearMap)^i *
      ((W.map p.toLinearMap)^j * U.map p.toLinearMap))) := by
  let X := fun i j : ℕ => V^i * (W^j * U)
  have hX (i j) : (X i j).FG := (hv.pow i).mul ((hw.pow j).mul hu)
  let Z := fun i j => (X i j ⊓ LinearMap.ker p.toLinearMap).map ι.toLinearMap
  obtain ⟨s,hs,es⟩ := fg_def.mp (hv.map ι.toLinearMap)
  obtain ⟨t,ht,et⟩ := fg_def.mp (hw.map ι.toLinearMap)
  have hz : Stable s t Z := by
    constructor
    · intro i j
      rw [es]
      have hi : X (i+1) j = V * X i j := by unfold X; rw [pow_succ',mul_assoc]
      dsimp only [Z]
      rw [hi]
      exact mul_ideal_map _ _ _ _
    · intro i j
      rw [et]
      have hj : X i (j+1) = W * X i j := by
        unfold X
        rw [pow_succ',mul_assoc W, mul_left_comm]
      dsimp only [Z]
      rw [hj]
      exact mul_ideal_map _ _ _ _
  have he (i j) : (X i j).map ι.toLinearMap =
      Graded.layer (span F s) (span F t) (U.map ι.toLinearMap) i j := by
    unfold X
    rw [Submodule.map_mul,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow,es,et]
    rfl
  have hc (i j) : Z i j ≤ Graded.layer (span F s) (span F t) (U.map ι.toLinearMap) i j :=
    (map_mono inf_le_left).trans_eq (he i j)
  obtain ⟨n,B,hB,hrect⟩ := hz.rectangle hs ht (hu.map ι.toLinearMap) hc
  obtain ⟨d,hd⟩ := uniform_exists (fg_span hs) (fg_span ht) (hu.map ι.toLinearMap)
  obtain ⟨k,hk⟩ := uniform_exists (fg_span hs) (fg_span ht) hB
  have hZ : Uniform k (fun i j => dim (Z i j)) := by
    apply Uniform.shift (n := n)
    simp_rw [hrect]
    exact hk
  have e : (fun i j : ℕ => dim ((V.map p.toLinearMap)^i *
      ((W.map p.toLinearMap)^j * U.map p.toLinearMap))) =
      (fun i j => table (span F s) (span F t) (U.map ι.toLinearMap) i j - dim (Z i j)) := by
    funext i j
    have eq := rank_nullity p.toLinearMap _ (hX i j)
    rw [←Submodule.map_pow,←Submodule.map_pow,←Submodule.map_mul,←Submodule.map_mul]
    unfold table Z
    rw [←he,mapped_dim _ hι,mapped_dim _ hι]
    exact eq_sub_of_add_eq eq
  rw [e]
  exact ⟨_,hd.subtract hZ⟩

theorem uniform_algebra {V W U : Submodule F R} (hv : V.FG) (hw : W.FG) (hu : U.FG) :
    ∃ d, Uniform d (fun i j => dim (V^i * (W^j * U))) := by
  let A := MvPolynomial R F
  let p : A →ₐ[F] R := MvPolynomial.aeval id
  let ι := IsScalarTower.toAlgHom F A (FractionRing A)
  have expand {S : Submodule F R} (h : S.FG) :
      ∃ B : Submodule F A, B.FG ∧ B.map p.toLinearMap = S := by
    obtain ⟨s,hs,rfl⟩ := fg_def.mp h
    refine ⟨_,fg_span (hs.image (MvPolynomial.X (R := F))),?_⟩
    rw [Submodule.map_span,Set.image_image]
    have e : (fun x : R => p.toLinearMap (MvPolynomial.X x)) = id :=
      funext fun x => MvPolynomial.aeval_X (R := F) (id : R → R) x
    rw [e,Set.image_id]
  obtain ⟨V',hv',rfl⟩ := expand hv
  obtain ⟨W',hw',rfl⟩ := expand hw
  obtain ⟨U',hu',rfl⟩ := expand hu
  exact uniform_map p ι (IsFractionRing.injective _ _) hv' hw' hu'

#print axioms uniform_algebra
end Kap15.Hilbert
end
