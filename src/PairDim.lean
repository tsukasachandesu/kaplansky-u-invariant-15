import PairSpan

/-!
# The single fibre correction for two intersecting lines
-/

noncomputable section
namespace Kap15.Section
open Submodule Filter Hilbert Hilbert.Graded Polynomial
open scoped Pointwise
variable {E ι κ : Type} [Field E]


theorem product_size (A B : Submodule E (ι → E[X])) (hA : A.FG) (hB : B.FG) :
    dim (A.prod B) = dim A + dim B := by
  let e : A.prod B ≃ₗ[E] A × B :=
    { toFun := fun x => (⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩)
      invFun := fun y => ⟨(y.1.1,y.2.1),y.1.2,y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := Module.Finite.iff_fg.mpr hA
  have := Module.Finite.iff_fg.mpr hB
  rw [dim,dim,dim,e.finrank_eq,Module.finrank_prod,Nat.cast_add]

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem pair_size {a b : κ → ι → E[X]} {l D : E[X]} {t : E} {σ : ι → κ} [NeZero (2 : E)] (hl : l.natDegree = 1) (ht : l.eval t = 0)
    (hd : ∀ r : E[X], r.eval t = 0 → l ∣ r) (hD : D.eval t ≠ 0)
    (ha : ∀ i, a (σ i) = Pi.single i D) (he : ∀ j i, (a j i).eval t = (b j i).eval t) :
    ∀ᶠ n in atTop, dim (together a b l n) =
      dim (lineSpace E a (n+1)) + dim (lineSpace E b (n+1)) - Fintype.card ι := by
  classical
  have hn : D ≠ 0 := fun h => hD (by rw [h,eval_zero])
  let N := Finset.univ.sup fun p : κ × ι => (a p.1 p.2).natDegree
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop D.natDegree] with n hN hDn
  have hx (j i) : (a j i).natDegree ≤ n+1 := by
    have hu : (a j i).natDegree ≤ N :=
      Finset.le_sup (f := fun p : κ × ι => (a p.1 p.2).natDegree) (Finset.mem_univ (j,i))
    omega
  let g := isolated (ι := ι) D
  have hg : Function.Injective g := isolated_inj hn
  have hs : dim (LinearMap.range g) = Fintype.card ι := by
    rw [dim,←(LinearEquiv.ofInjective g hg).finrank_eq,Module.finrank_pi]
  have hf : (together a b l n).FG :=
    (lineSpace_fg _ _ _).sup (lineSpace_fg _ _ _)
  have hr : (LinearMap.range g).FG := Module.Finite.iff_fg.mp inferInstance
  have hh := dim_sup _ _ hf hr
  have hu : together a b l n ⊔ LinearMap.range g =
      (lineSpace E a (n+1)).prod (lineSpace E b (n+1)) :=
    enlarged_eq hl hd hD ha (by omega) hx b
  rw [hu,product_size _ _ (lineSpace_fg _ _ _) (lineSpace_fg _ _ _),hs] at hh
  have hi : together a b l n ⊓ LinearMap.range g = ⊥ := isolated_inf hD ht he n
  rw [hi,show dim (⊥ : Submodule E ((ι → E[X]) × (ι → E[X]))) = 0 by simp [dim]] at hh
  omega

end Kap15.Section
#print axioms Kap15.Section.pair_size
