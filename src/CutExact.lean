import CutRows
import ImageGrowth

/-! Differences of Hilbert functions under linear sections of a cone. -/
noncomputable section
namespace Kap15.Moving
open Submodule Kap15.Moving.Dilation Filter Kap15.Hilbert Kap15.Hilbert.Graded
open scoped Pointwise

variable {K A B σ τ ι κ : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {x : σ → A} {y : τ → B} {g : κ → ι → A} {d : κ → ℕ}

abbrev times (K : Type) [Field K] {A ι : Type} [CommRing A] [Algebra K A] (h : A) :=
  h • (LinearMap.id : Module.End K (ι → A))

theorem times_mem {h : A} (hh : h ∈ layer K x 1)
    {n : ℕ} {v : ι → A} (hv : v ∈ rows K x g n) :
    times K h v ∈ rows K x g (n+1) := by
  obtain ⟨hv,hv'⟩ := mem_rows.mp hv
  refine mem_rows.mpr ⟨Submodule.smul_mem _ h hv,fun i => ?_⟩
  rw [Kap15.Moving.Dilation.layer,pow_succ']
  rw [Kap15.Moving.Dilation.layer,pow_one] at hh
  exact Submodule.mul_mem_mul hh (hv' i)

variable [Fintype ι] [IsNoetherianRing A]

theorem ker_rows (D : Dilation K x) (f : A →ₐ[K] B) {h : A}
    (hh : h ∈ layer K x 1) (he : ∀ z, f z = 0 ↔ h ∣ z)
    (hg : ∀ j i, g j i ∈ layer K x (d j))
    (hr : RegularOffOrigin x h g) :
    ∀ᶠ n : ℕ in atTop, rows K x g (n+1) ⊓ LinearMap.ker (onRows f) =
      (rows K x g n).map (times K h) := by
  filter_upwards [D.regular_high hg hr] with n hn
  ext v
  constructor
  · rintro ⟨hv,hv'⟩
    have hb (i) : ∃ b, v i = h * b := (he _).mp (congrFun (LinearMap.mem_ker.mp hv') i)
    choose b hb using hb
    have h0 : v = h • b := funext hb
    obtain ⟨hm,hm'⟩ := mem_rows.mp hv
    have hid : h • D.part n b = v := by
      rw [← D.part_smul_piece hh,← h0,add_comm,D.part_self hm']
    have hu : ∀ i, D.part n b i ∈ layer K x n := fun i => D.piece _ _
    exact ⟨_,mem_rows.mpr ⟨hn _ hu (hid.symm ▸ hm),hu⟩,hid⟩
  · rintro ⟨b,hb,rfl⟩
    refine ⟨times_mem hh hb,LinearMap.mem_ker.mpr ?_⟩
    ext i
    exact (he _).mpr (dvd_mul_right h (b i))

variable [Fintype σ] [Fintype κ]

theorem cut_difference (D : Dilation K x) (E : Dilation K y) (f : A →ₐ[K] B)
    (hf : Function.Surjective f) (hx : ∀ i, f (x i) ∈ span K (Set.range y))
    {h : A} (hh : h ∈ layer K x 1) (hi : Function.Injective (fun a : A => h*a))
    (he : ∀ z, f z = 0 ↔ h ∣ z)
    (hg : ∀ j i, g j i ∈ layer K x (d j))
    (hr : RegularOffOrigin x h g) :
    ∀ᶠ n : ℕ in atTop, dim (rows K x g (n+1)) - dim (rows K x g n) =
      dim (rows K y (fun j => onRows f (g j)) (n+1)) := by
  have hmul : Function.Injective (times K (ι := ι) h) :=
    fun _ _ hst => funext fun i => hi (congrFun hst i)
  filter_upwards [ker_rows D f hh he hg hr] with n hn
  have hdim := Kap15.Hilbert.rank_nullity (onRows f) (rows K x g (n+1))
    (Module.Finite.iff_fg.mp inferInstance)
  rw [hn,map_rows D E f hf hx hg,dim_map _ hmul] at hdim
  omega

#print axioms cut_difference
end Kap15.Moving
end

