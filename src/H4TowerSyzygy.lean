import H4TowerVariables

/-! # 関係加群を取るごとに零にできる変数が一つ増える -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {k : ℕ} {N : Submodule (A q) (I → A q)}

def Separated (k : ℕ) (N : Submodule (A q) (I → A q)) : Prop :=
  ∀ u : Finset (Fin 5), u.card ≤ k → ∀ x ∈ N, x ∈ vanishes q I u →
    ∃ y : Fin 5 → I → A q, (∀ i, y i ∈ N) ∧ ∑ i ∈ u, xi q i • y i = x

theorem separated_zero (N : Submodule (A q) (I → A q)) : Separated 0 N := by
  intro u hu x _ hx
  obtain rfl := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hu)
  exact ⟨0,fun _ => N.zero_mem,by rw [Finset.sum_empty,vanishes_empty hx]⟩

theorem vanishes_sum (u : Finset (Fin 5)) (y : Fin 5 → I → A q) :
    ∑ i ∈ u, xi q i • y i ∈ vanishes q I u :=
  Submodule.sum_mem _ (fun i hi => vanishes_xi hi _)

theorem vanishes_map (d : (J → A q) →ₗ[A q] (I → A q))
    {x : J → A q} (hx : x ∈ vanishes q J u) : d x ∈ vanishes q I u := by
  induction u using Finset.induction_on generalizing x with
  | empty => rw [vanishes_empty hx,map_zero]; exact Submodule.zero_mem _
  | @insert i u hi ih =>
    obtain ⟨y,hy⟩ := vanishes_split hx
    have h := vanishes_mono (Finset.subset_insert i u) (ih hy)
    rw [map_sub,map_smul] at h
    have h' := Submodule.add_mem _ h (vanishes_xi (Finset.mem_insert_self _ _) (d y))
    rwa [sub_add_cancel] at h'

theorem Separated.lift (h : Separated k N)
    {d : (J → A q) →ₗ[A q] (I → A q)} (hd : d.range = N)
    (hu : u.card ≤ k) {x : J → A q} (hx : d x ∈ vanishes q I u) :
    ∃ y ∈ vanishes q J u, d y = d x := by
  obtain ⟨v,hv,he⟩ := h u hu _ (hd ▸ LinearMap.mem_range_self d x) hx
  rw [←hd] at hv
  choose w hw using fun i => LinearMap.mem_range.mp (hv i)
  refine ⟨_,vanishes_sum u w,?_⟩
  rw [map_sum]
  simp_rw [map_smul,hw]
  exact he

theorem Separated.ker (h : Separated k N) {d : (J → A q) →ₗ[A q] (I → A q)}
    (hd : d.range = N) : Separated (k+1) d.ker := by
  intro u hu x hx he
  induction u using Finset.induction_on generalizing x with
  | empty => exact ⟨0,fun _ => d.ker.zero_mem,by rw [Finset.sum_empty,vanishes_empty he]⟩
  | @insert i u hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hu
    obtain ⟨v,hv⟩ := vanishes_split he
    have hv' := vanishes_map d hv
    rw [map_sub,map_smul,LinearMap.mem_ker.mp hx,zero_sub,Submodule.neg_mem_iff] at hv'
    obtain ⟨a,ha,ea⟩ := h.lift hd (by omega : u.card ≤ k) (vanishes_cancel hi hv')
    let z := v-a
    have hz : z ∈ d.ker := by
      rw [LinearMap.mem_ker]
      simp only [z,map_sub,ea,sub_self]
    have hvz : x - xi q i • z ∈ vanishes q J u := by
      rw [show x - xi q i • z = x - xi q i • v + xi q i • a by
        unfold z; rw [smul_sub]; abel]
      exact Submodule.add_mem _ hv (Submodule.smul_mem _ _ ha)
    obtain ⟨w,hw,ew⟩ := ih (by omega) _ (d.ker.sub_mem hx (d.ker.smul_mem _ hz)) hvz
    refine ⟨Function.update w i z,?_,?_⟩
    · intro j
      by_cases eq : j = i
      · simpa [eq] using hz
      · simpa [eq] using hw j
    · rw [Finset.sum_insert hi,Function.update_self]
      have hw' : ∑ j ∈ u, xi q j • Function.update w i z j = x - xi q i • z := by
        refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) ew
        rw [Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]
      rw [hw']
      abel

#print axioms separated_zero
#print axioms Separated.ker
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
