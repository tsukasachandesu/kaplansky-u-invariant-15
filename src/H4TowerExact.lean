import H4TowerSpecialize

/-! # 最小斉次表示を X₀=1 に特殊化しても完全性が保たれる -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}


theorem cut_xi (hq : Pure 2 q) (i : Fin 5) (w : I → ℕ) (n : ℤ) (x : I → A q) :
    cut w n (xi q i • x) = xi q i • cut w (n-1) x := by
  ext j : 1
  change layer (n-w j) (xi q i * x j) = xi q i * layer (n-1-w j) (x j)
  rw [mul_comm (xi q i),mul_comm (xi q i),layer_mul hq _ _
    (hom_of_poly (pure_nat (isHomogeneous_X K i))),show n-w j-((1:ℕ):ℤ) = n-1-w j by omega]

theorem Graded.saturated [Fintype I] (h : Graded w N) (hq : Pure 2 q)
    (hx : (xi q 0 - 1) • x ∈ N) : x ∈ N := by
  have mem (n : ℕ) : cut w n x ∈ N := by
    induction n with
    | zero =>
      have he := h 0 _ hx
      have e : cut w ((0:ℤ)-1) x = 0 := (form_cut _ _ _).neg_degree (by decide)
      rw [sub_smul,one_smul,map_sub,cut_xi hq,e,smul_zero,zero_sub,Submodule.neg_mem_iff] at he
      exact he
    | succ n ih =>
      have he := h (n+1:ℕ) _ hx
      rw [sub_smul,one_smul,map_sub,cut_xi hq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at he
      have hh := N.sub_mem (N.smul_mem (xi q 0) ih) he
      rw [sub_sub_cancel] at hh
      simpa only [Nat.cast_add,Nat.cast_one] using hh
  obtain ⟨d,hd⟩ := cut_sum w x
  rw [←hd]
  exact N.sum_mem (fun i _ => mem _)

abbrev matrix [Fintype J] (g : J → I → A q) := Fintype.linearCombination (A q) g
abbrev affineMatrix [Fintype J] (g : J → I → A q) :=
  Fintype.linearCombination (R q) (atOne q I ∘ g)

theorem atOne_matrix [Fintype J] (g : J → I → A q) (v : J → A q) :
    atOne q I (matrix g v) = affineMatrix g (atOne q J v) := by
  simp only [matrix,affineMatrix,Fintype.linearCombination_apply,map_sum,map_smulₛₗ,
    Function.comp_apply,atOne_apply]

theorem image_matrix [Fintype J] (g : J → I → A q) :
    (matrix g).range.map (atOne q I) = (affineMatrix g).range := by
  ext x
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,(atOne_matrix g v).symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨y,rfl⟩ := atOne_surj q J v
    exact ⟨_,LinearMap.mem_range_self _ y,atOne_matrix g y⟩

theorem kernel_matrix [Fintype I] [Fintype J] (h : Graded w N) (hq : Pure 2 q)
    {g : J → I → A q} (hd : (matrix g).range = N) :
    (matrix g).ker.map (atOne q J) = (affineMatrix g).ker := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [←atOne_matrix,LinearMap.mem_ker.mp hx,map_zero]
  · obtain ⟨x,rfl⟩ := atOne_surj q J v
    intro hx
    rw [← atOne_matrix,atOne_zero] at hx
    obtain ⟨z,hz⟩ := hx
    have hm : z ∈ N := h.saturated hq (by rw [←hz,←hd]; exact LinearMap.mem_range_self _ _)
    rw [←hd] at hm
    obtain ⟨y,rfl⟩ := hm
    refine ⟨x - (xi q 0 - 1) • y,?_,?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub,map_smul,hz,sub_self]
    · rw [map_sub,map_smulₛₗ,map_sub,specialize_xi_zero,map_one,sub_self,zero_smul,sub_zero]

#print axioms Graded.saturated
#print axioms kernel_matrix
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
