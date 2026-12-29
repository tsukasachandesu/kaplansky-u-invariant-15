import CutExact

/-! A section which is a union of two linear spaces.
Project to the first component. The kernel restricts to the rows on
the other component multiplied by its equation for the intersection. -/
noncomputable section
namespace Kap15.Moving
open Submodule Kap15.Moving.Dilation Filter Kap15.Hilbert Kap15.Hilbert.Graded
open scoped Pointwise

variable {K A B C σ τ ρ ι κ : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {x : σ → A} {y : τ → B} {z : ρ → C} {g : κ → ι → A} {d : κ → ℕ}
    [Fintype ι] [Fintype κ] [IsNoetherianRing C]

theorem union_ker (D : Dilation K x) (H : Dilation K z)
    (f : A →ₐ[K] B) (p : A →ₐ[K] C) (hp : Function.Surjective p)
    (hz : ∀ i, p (x i) ∈ span K (Set.range z))
    {h : A} (hh : h ∈ layer K x 1) (hf : f h = 0)
    (he : ∀ a, f a = 0 → p h ∣ p a) (hg : ∀ j i, g j i ∈ layer K x (d j))
    (hr : RegularOffOrigin z (p h) (fun j => onRows p (g j))) :
    ∀ᶠ n : ℕ in atTop, (rows K x g (n+1) ⊓ LinearMap.ker (onRows f)).map (onRows p) =
      (rows K z (fun j => onRows p (g j)) n).map (times K (p h)) := by
  have hh' := layer_map hz hh
  have hg' : ∀ j i, onRows p (g j) i ∈ layer K z (d j) :=
    fun j i => layer_map hz (hg j i)
  filter_upwards [H.regular_high hg' hr] with n hn
  ext v
  constructor
  · rintro ⟨b,⟨hb,hb'⟩,rfl⟩
    have hi (i) : ∃ c, p (b i) = p h * c :=
      he _ (congrFun (LinearMap.mem_ker.mp hb') i)
    choose c hc using hi
    have h0 : onRows p b = p h • c := funext hc
    obtain ⟨hm,hm'⟩ := mem_rows.mp (onRows_mem hz hb)
    have hid : p h • H.part n c = onRows p b := by
      rw [← H.part_smul_piece hh',← h0,add_comm,H.part_self hm']
    have hu : ∀ i, H.part n c i ∈ layer K z n := fun i => H.piece _ _
    exact ⟨_,mem_rows.mpr ⟨hn _ hu (hid.symm ▸ hm),hu⟩,hid⟩
  · rintro ⟨c,hc,rfl⟩
    rw [← map_rows D H p hp hz hg] at hc
    obtain ⟨b,hb,rfl⟩ := hc
    refine ⟨times K h b, ⟨times_mem hh hb,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · ext i
      change f (h * b i) = 0
      rw [map_mul,hf,zero_mul]
    · ext i
      exact map_mul p h (b i)

variable [Fintype σ]

theorem union_dim (D : Dilation K x) (E : Dilation K y) (H : Dilation K z)
    (f : A →ₐ[K] B) (p : A →ₐ[K] C) (hs : Function.Surjective f)
    (hp : Function.Surjective p) (hj : ∀ a, f a = 0 → p a = 0 → a = 0)
    (hy : ∀ i, f (x i) ∈ span K (Set.range y)) (hz : ∀ i, p (x i) ∈ span K (Set.range z))
    {h : A} (hh : h ∈ layer K x 1) (hf : f h = 0)
    (hi : Function.Injective (fun a : C => p h * a))
    (he : ∀ a, f a = 0 → p h ∣ p a)
    (hg : ∀ j i, g j i ∈ layer K x (d j))
    (hr : RegularOffOrigin z (p h) (fun j => onRows p (g j))) :
    ∀ᶠ n : ℕ in atTop, dim (rows K x g (n+1)) =
      dim (rows K y (fun j => onRows f (g j)) (n+1)) +
      dim (rows K z (fun j => onRows p (g j)) n) := by
  have hmul : Function.Injective (times K (ι := ι) (p h)) :=
    fun _ _ hst => funext fun i => hi (congrFun hst i)
  filter_upwards [union_ker D H f p hp hz hh hf he hg hr] with n hn
  have hdim := Kap15.Hilbert.rank_nullity (onRows f) (rows K x g (n+1))
    (Module.Finite.iff_fg.mp inferInstance)
  let M := rows K x g (n+1) ⊓ LinearMap.ker (onRows f)
  have hdim' := Kap15.Hilbert.rank_nullity (onRows p) M
    (Module.Finite.iff_fg.mp inferInstance)
  have hzero : M ⊓ LinearMap.ker (onRows p) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro v ⟨⟨_,hu⟩,hv⟩
    change v = 0
    ext i
    exact hj _ (congrFun (LinearMap.mem_ker.mp hu) i) (congrFun (LinearMap.mem_ker.mp hv) i)
  rw [hzero,show dim (⊥ : Submodule K (ι → A)) = 0 by simp [dim],add_zero] at hdim'
  rw [map_rows D E f hs hy hg,← hdim',hn,dim_map _ hmul] at hdim
  exact hdim.symm

#print axioms union_dim
end Kap15.Moving
end

