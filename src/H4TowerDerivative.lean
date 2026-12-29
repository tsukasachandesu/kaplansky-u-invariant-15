import H4TowerRead

/-! # 一次係数と二次関係

∑ Xᵢ yᵢ = Tx を偏微分する。T 成分の一次係数から作用を、
1 成分の二次係数から反交換と平方を得る。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}

def diag (a : Fin 5 → K) : P K := ∑ i, C (a i) * X i ^ 2

theorem diag_pure (a : Fin 5 → K) : Pure 2 (diag a) := by
  apply pure_nat (d:=2)
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_C _ _).mul ((isHomogeneous_X _ _).pow 2)

theorem deriv_vars (v : Fin 5 → P K) (i : Fin 5) :
    pderiv i (∑ j, X j * v j) = v i + ∑ j, X j * pderiv i (v j) := by
  simp only [map_sum,pderiv_mul,pderiv_X,Pi.single_apply,Finset.sum_add_distrib]
  simp [ite_mul]

theorem deriv_constant (v : Fin 5 → P K) (i : Fin 5) :
    constantCoeff (pderiv i (∑ j, X j * v j)) = constantCoeff (v i) := by
  rw [deriv_vars,map_add]
  simp

theorem deriv_twice (v : Fin 5 → P K) (i j : Fin 5) :
    constantCoeff (pderiv i (pderiv j (∑ k, X k * v k))) =
      constantCoeff (pderiv i (v j)) + constantCoeff (pderiv j (v i)) := by
  rw [deriv_vars,map_add,map_add,deriv_constant (fun k => pderiv j (v k)) i]

theorem read_coeff {v : Fin 5 → I → A q} (eq : ∑ i, xi q i • v i = T q • x) (i : Fin 5) :
    read q I (v i) = first q I i x := by
  ext j
  rw [read_apply,first_apply,←T_im x j,←eq,Finset.sum_apply]
  have sum : (∑ k, (xi q k • v k) j).im = ∑ k, X k * (v k j).im := by
    change QuadraticAlgebra.imₗ q 0 (∑ k, (xi q k • v k) j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => xi_im _ _ _)
  rw [sum,deriv_constant (fun k => (v k j).im) i]

theorem first_of_zero (h : MinimalKernel N) (sep : Separated 5 N)
    (hx : x ∈ N) (he : read q I x = 0) (i : Fin 5) : first q I i x = 0 := by
  obtain ⟨y,hy,rfl⟩ := expand_zero h sep hx he
  ext j
  rw [first_apply,Finset.sum_apply]
  have sum : (∑ k, (xi q k • y k) j).re = ∑ k, X k * (y k j).re := by
    change QuadraticAlgebra.reₗ q 0 (∑ k, (xi q k • y k) j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => xi_re _ _ _)
  rw [sum,deriv_constant (fun k => (y k j).re) i,h _ (hy i) j]
  rfl

theorem first_coeff {a : Fin 5 → K} (hq : q = diag a) {v : Fin 5 → I → A q}
    (eq : ∑ i, xi q i • v i = T q • x) (i j : Fin 5) :
    first q I i (v j) + first q I j (v i) =
      (if i = j then a i • read q I x else 0) + (if j = i then a j • read q I x else 0) := by
  ext r
  have e : ∑ k, X k * (v k r).re = ∑ k, X k * (X k * (C (a k) * (x r).im)) := by
    calc
      _ = (∑ k, (xi q k • v k) r).re := by
        change _ = QuadraticAlgebra.reₗ q 0 (∑ k, (xi q k • v k) r)
        rw [map_sum]
        exact Finset.sum_congr rfl (fun k _ => (xi_re _ _ _).symm)
      _ = _ := by
        rw [←Finset.sum_apply,eq,T_re,show q * (x r).im = diag a * (x r).im from congrArg (· * (x r).im) hq,diag,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun k _ => by ring)
  have h := congrArg (fun p => constantCoeff (pderiv i (pderiv j p))) e
  rw [deriv_twice (fun k => (v k r).re),deriv_twice (fun k => X k * (C (a k) * (x r).im))] at h
  rw [Pi.add_apply,first_apply,first_apply,h]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij,Ne.symm hij]

#print axioms read_coeff
#print axioms first_of_zero
#print axioms first_coeff
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
