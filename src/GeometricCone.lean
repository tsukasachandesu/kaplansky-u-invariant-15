import ConeChart

/-! Geometric integrality of a diagonal quadric of rank at least three. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial QuadraticMap Submodule
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {a : σ → F}

theorem affine_lin {p : MvPolynomial σ F} (h : p.totalDegree = 1) :
    ∃ l : (σ → F) →ₗ[F] F, ∀ x, eval x p = eval 0 p + l x := by
  have hp := sum_homogeneousComponent p
  rw [h,Finset.sum_range_succ,Finset.sum_range_one,homogeneousComponent_zero] at hp
  have hs := homogeneous_layer (homogeneousComponent_mem 1 p)
  rw [Dilation.layer,pow_one] at hs
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hs
  let l := ∑ i, c i • LinearMap.proj (R:=F) (φ:=fun _ : σ => F) i
  refine ⟨l,fun x => ?_⟩
  rw [←hc] at hp
  have he := congrArg (aeval x : MvPolynomial σ F →ₐ[F] F) hp
  change aeval x p = eval 0 p + l x
  simpa [l,LinearMap.sum_apply,←constantCoeff_eq,eval_zero] using he.symm

theorem quad_at (a : σ → F) (x : σ → F) :
    eval x (quad a) = ∑ i, a i * x i^2 := by
  change aeval x (quad a) = _
  rw [quad_eval]
  simp [diagonal,weightedSumSquares_apply,pow_two]

theorem quad_nonzero [Nonempty σ] (ha : ∀ i, a i ≠ 0) : quad a ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  intro h
  have he := quad_at a (Pi.single i 1)
  rw [h,map_zero] at he
  exact ha i (by simpa [Pi.single_apply] using he.symm)

theorem quad_prime [CharZero F] (hn : 3 ≤ Fintype.card σ) (ha : ∀ i, a i ≠ 0) :
    Prime (quad a) := by
  haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  have hne := quad_nonzero ha
  apply Irreducible.prime
  have hd := (quad_hom a).totalDegree hne
  constructor
  · intro hu
    have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  intro p q he
  have hm : p ≠ 0 ∧ q ≠ 0 := mul_ne_zero_iff.mp (he ▸ hne)
  have hs : p.totalDegree + q.totalDegree = 2 := by
    rw [he,totalDegree_mul_of_isDomain hm.1 hm.2] at hd
    exact hd
  have hunit (f : MvPolynomial σ F) (hf : f ≠ 0) (h : f.totalDegree = 0) :
      IsUnit f := by
    obtain ⟨r,hr⟩ : ∃ r, f = C r := ⟨_,totalDegree_eq_zero_iff_eq_C.mp h⟩
    have hx : r ≠ 0 := fun h0 => hf (by rw [hr,h0,map_zero])
    rw [hr]
    exact hx.isUnit.map _
  by_cases hp : p.totalDegree = 0
  · exact .inl (hunit p hm.1 hp)
  by_cases hq : q.totalDegree = 0
  · exact .inr (hunit q hm.2 hq)
  obtain ⟨l,hl⟩ := affine_lin (p:=p) (by omega)
  obtain ⟨m,hm⟩ := affine_lin (p:=q) (by omega)
  have hki : ¬Function.Injective (l.prod m) := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Module.finrank_prod,Module.finrank_self] at hle
    omega
  rw [← LinearMap.ker_eq_bot] at hki
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hki
  have h : l x = 0 ∧ m x = 0 := Prod.mk.inj (show (l x,m x) = ((0:F),0) from hx)
  have ht (y : σ → F) : (∑ i, a i * (y i + x i)^2) = ∑ i, a i * y i^2 := by
    change (∑ i, a i * ((y+x) i)^2) = _
    rw [←quad_at,←quad_at,he,map_mul,map_mul,hl,hl (y),hm,hm (y),map_add,map_add,h.1,h.2,add_zero,add_zero]
  have hxq : (∑ i, a i * x i^2) = 0 := by simpa using ht 0
  exfalso
  apply hx0
  funext j
  have hh : (∑ i, a i * (((Pi.single j 1 : σ → F) i + x i)^2 - ((Pi.single j 1 : σ → F) i)^2 - x i^2)) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,ht (Pi.single j 1),hxq,sub_self]
  have hl' : (2:F) * a j * x j = 0 := by
    rw [Finset.sum_eq_single j] at hh
    · rw [Pi.single_eq_same] at hh
      linear_combination hh
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  exact (mul_eq_zero.mp hl').resolve_left (mul_ne_zero two_ne_zero (ha j))

theorem domain_of_nonzero [CharZero F] (hn : 3 ≤ Fintype.card σ) (ha : ∀ i, a i ≠ 0) :
    IsDomain (RingOf (quad a)) := by
  haveI : (Ideal.span {quad a}).IsPrime :=
    (Ideal.span_singleton_prime (quad_prime hn ha).ne_zero).mpr (quad_prime hn ha)
  infer_instance

#print axioms domain_of_nonzero
end Kap15.Moving.Cone
end
