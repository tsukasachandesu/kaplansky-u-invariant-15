import LineEliminate

/-!
# A generic affine line on the quadric

The first fourteen coordinates of its direction are algebraically
independent. At any finite parameter value at most one of the first
fourteen coordinates can be dependent on the others.
-/

namespace Kap15.Line
open Subform Cardinal
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {b : Fin 15 → F} {c : F} {x d : Fin 15 → L}

def front {A : Type} (v : Fin 15 → A) : Fin 14 → A := fun j => v j.castSucc

structure Generic (b : Fin 15 → F) (c : F) (x d : Fin 15 → L) : Prop where
  base : Q (fun i => algebraMap F L (b i)) x = algebraMap F L c
  tangent : B (fun i => algebraMap F L (b i)) x d = 0
  ray : Q (fun i => algebraMap F L (b i)) d = 0
  nz : d ≠ 0
  large : 27 ≤ rk F (Set.range x ∪ Set.range d)

theorem range_pair {A : Type} (x d : Fin 15 → A) :
    Set.range (Sum.elim x d) = Set.range x ∪ Set.range d := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr i => exact Or.inr ⟨i,rfl⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr i,rfl⟩

theorem Generic.map (g : Generic b c x d) {K : Type} [Field K] [Algebra F K]
    (f : L →ₐ[F] K) : Generic b c (f ∘ x) (f ∘ d) := by
  constructor
  · simpa only [Q,Function.comp_apply,map_sum,map_mul,map_pow,f.commutes] using congrArg f g.base
  · simpa only [B,Function.comp_apply,map_sum,map_mul,map_zero,f.commutes] using congrArg f g.tangent
  · simpa only [Q,Function.comp_apply,map_sum,map_mul,map_pow,map_zero,f.commutes] using congrArg f g.ray
  · intro h
    exact g.nz (funext fun i => f.injective (by rw [Pi.zero_apply,map_zero];exact congrFun h i))
  · have he := rk_map F (v := Sum.elim x d) f
    rw [range_pair,show f ∘ Sum.elim x d = Sum.elim (f ∘ x) (f ∘ d) from
      funext fun i => by cases i <;> rfl,range_pair] at he
    exact g.large.trans he

theorem rk_front (hb : ∀ i, b i ≠ 0)
    (hx : Q (fun i => algebraMap F L (b i)) x = algebraMap F L c) :
    rk F (Set.range x) ≤ rk F (Set.range (front x)) := by
  let s := Set.range (front x)
  let a := fun i => algebraMap F L (b i)
  have hm (i : Fin 14) : x i.castSucc ∈ pool F s := in_pool F s ⟨i,rfl⟩
  apply rk_mono
  rintro _ ⟨i,rfl⟩
  induction i using Fin.lastCases with
  | cast i => exact hm i
  | last =>
    apply pool_root
    have hs : ∑ i : Fin 14, a i.castSucc*x i.castSucc^2 ∈ pool F s :=
      sum_mem fun i _ => mul_mem (pool_const F s _) (pow_mem (hm i) _)
    change Q a x = _ at hx
    rw [Q,Fin.sum_univ_castSucc] at hx
    have hl : a (Fin.last 14)*x (Fin.last 14)^2 ∈ pool F s := by
      rw [eq_sub_of_add_eq' hx]
      exact sub_mem (pool_const F s c) hs
    have hn : a (Fin.last 14) ≠ 0 := (map_ne_zero _).mpr (hb _)
    simpa only [mul_div_cancel_left₀ _ hn] using!
      div_mem hl (show a (Fin.last 14) ∈ pool F s from pool_const F s _)

variable [NeZero (2 : L)]

theorem rk_pair (hb : ∀ i, b i ≠ 0) (hx : x ≠ 0)
    (ho : B (fun i => algebraMap F L (b i)) x d = 0)
    (hd : Q (fun i => algebraMap F L (b i)) d = algebraMap F L c) :
    rk F (Set.range x ∪ Set.range d) ≤ rk F (Set.range x) + 13 := by
  obtain ⟨t,ht,h⟩ := omit_two b hb hx ho hd
  have h' := rk_mono F (Set.union_subset
    ((Set.subset_union_left (s := Set.range x)).trans (in_pool F _)) h)
  have he := rk_image_bound F t d
  rw [ht] at he
  exact h'.trans ((rk_union F _ _).trans (add_le_add le_rfl (by simpa using he)))

theorem Generic.infinity (g : Generic b c x d) (hb : ∀ i, b i ≠ 0) :
    14 ≤ rk F (Set.range (front d)) := by
  have hr : Q (fun i => algebraMap F L (b i)) d = algebraMap F L 0 := by rw [map_zero,g.ray]
  have h := g.large
  rw [Set.union_comm] at h
  have h' := h.trans ((rk_pair hb g.nz ((Bsym _ d x).trans g.tangent) g.base).trans
    (add_le_add (rk_front hb hr) le_rfl))
  by_contra! he
  have he' := (lt_natCast_add_one_iff (n := 13)).mp (by norm_num;exact he :
    rk F (Set.range (front d)) < (↑(13 : ℕ) : Cardinal) + 1)
  have hh := h'.trans (add_le_add he' le_rfl)
  norm_num at hh

def pt {R : Type} [CommRing R] (x d : Fin 15 → R) (t : R) := fun i => x i + t*d i

theorem Generic.on_quadric (g : Generic b c x d) (t : L) :
    Q (fun i => algebraMap F L (b i)) (pt x d t) = algebraMap F L c := by
  simpa [pt,g.base,g.ray,g.tangent,sub_eq_add_neg] using!
    Qline (fun i => algebraMap F L (b i)) x d 1 (-t)

theorem Generic.finite (g : Generic b c x d) (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0) (t : L) :
    13 ≤ rk F (Set.range (front (pt x d t))) := by
  let y := pt x d t
  have hy : y ≠ 0 := by
    intro h
    have he : Q (fun i => algebraMap F L (b i)) y = algebraMap F L c := g.on_quadric t
    rw [h] at he
    exact ((map_ne_zero (algebraMap F L)).mpr hc) (by simpa [Q] using he.symm)
  have ho : B (fun i => algebraMap F L (b i)) y d = 0 := by
    rw [Bsym]
    simpa [y,pt,Bself,g.ray,show B (fun i => algebraMap F L (b i)) d x = 0 from
      (Bsym _ _ _).trans g.tangent,sub_eq_add_neg] using!
        Bline (fun i => algebraMap F L (b i)) d x d 1 (-t)
  have hr : Q (fun i => algebraMap F L (b i)) d = algebraMap F L 0 := by rw [map_zero,g.ray]
  let s := insert t (Set.range y ∪ Set.range d)
  have hrk : rk F (Set.range x ∪ Set.range d) ≤ rk F s := by
    apply rk_mono
    have hm (i) : d i ∈ pool F s := in_pool F s (Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · have hi : y i ∈ pool F s := in_pool F s (Set.mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩))
      simpa only [y,pt,add_sub_cancel_right] using!
        sub_mem hi (mul_mem (show t ∈ pool F s from in_pool F s (Set.mem_insert _ _)) (hm i))
    · exact hm i
  have h := (g.large.trans hrk).trans ((rk_insert F _ _).trans
    (add_le_add ((rk_pair hb hy ho hr).trans (add_le_add (rk_front hb (g.on_quadric t)) le_rfl)) le_rfl))
  by_contra! he
  have he' : rk F (Set.range (front (pt x d t))) ≤ 12 :=
    (lt_natCast_add_one_iff (n := 12)).mp (by norm_num;exact he)
  have hh : (27 : Cardinal.{0}) ≤ 12+13+1 := h.trans (add_le_add (add_le_add he' le_rfl) le_rfl)
  norm_num at hh

end Kap15.Line
