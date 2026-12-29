import SpinBalancedN14
import BalancedComplexN
import BPlane13

/-! Half-spin comparison on the fourteen-dimensional form. Four copies
turn the index-32 divisibility into the same numerical statement as in
rank sixteen. -/

namespace Kap15.Hilbert
open Module Index Filter
open scoped Pointwise TensorProduct

structure ScaledTail (D r : ℕ) {F L : Type} [Field F] [Field L] [Algebra F L]
    (k : ℕ) (V : Submodule F L) where
  M : Type
  [ac : AddCommGroup M]
  [fm : Module F M]
  [lm : Module L M]
  [tower : IsScalarTower F L M]
  [fin : FiniteDimensional L M]
  T : Submodule F L → Submodule F M
  d : M →ₗ[L] M
  fg : ∀ U, U.FG → (T U).FG
  rank : ∀ U, U.FG → Module.finrank F (T U) = r*k*Module.finrank F U
  action : ∀ U, T (V * U) = V • T U
  div : ∀ U, U.FG → TailDeg D (sectionDim V U) →
    ∀ᶠ m in atTop, r ∣ Module.finrank F ((T (V^m*U)).map (d.restrictScalars F))
  sub : ∀ U, (T U).map (d.restrictScalars F) ≤
    T (V * U) ⊓ LinearMap.ker (d.restrictScalars F)
  sup : ∀ U, V • (T U ⊓ LinearMap.ker (d.restrictScalars F)) ≤
    (T U).map (d.restrictScalars F)


section Scale
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {D r k : ℕ} {V : Submodule F L}

theorem double_scaled_tail (hv : V.FG) (h : ScaledTail D r k V) :
    Nonempty (ScaledTail D (2*r) k V) := by
  obtain ⟨M,T,d,fg,rank,action,div,sub,sup⟩ := h
  let D := d.prodMap d
  let f := d.restrictScalars F
  have eq : D.restrictScalars F = f.prodMap f := rfl
  refine ⟨{ M := M × M
            T := fun U => (T U).prod (T U)
            d := D
            fg := fun U hu => (fg U hu).prod (fg U hu)
            rank := ?_
            action := ?_
            div := ?_
            sub := ?_
            sup := ?_ }⟩
  · intro U hu
    rw [sq_dim (T U) (fg U hu),rank U hu]
    ring
  · intro U
    rw [action U,sq_action]
  · intro U hu hdeg
    filter_upwards [div U hu hdeg] with m hm
    have hfg := fg (V^m*U) ((hv.pow m).mul hu)
    rw [eq,LinearMap.prodMap_map_prod,sq_dim _ (hfg.map f)]
    exact Nat.mul_dvd_mul_left 2 hm
  · intro U
    rw [eq,LinearMap.prodMap_map_prod,LinearMap.ker_prodMap,Submodule.prod_inf_prod]
    exact Submodule.prod_mono (sub U) (sub U)
  · intro U
    rw [eq,LinearMap.prodMap_map_prod,LinearMap.ker_prodMap,Submodule.prod_inf_prod,← sq_action]
    exact Submodule.prod_mono (sup U) (sup U)

theorem four_tail_copies (hv : V.FG) (h : ScaledTail D 4096 k V) :
    Nonempty (TailComplexN D k V) := by
  obtain ⟨h₁⟩ := double_scaled_tail hv h
  obtain ⟨⟨M,T,d,fg,rank,action,div,sub,sup⟩⟩ := double_scaled_tail hv h₁
  exact ⟨⟨M,T,d,fg,rank,action,div,sub,sup⟩⟩

end Scale

section Rank
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup W] [Module F W] {n : ℕ}
  {a : Fin n → F} {c : F} {p q : Fin n → End F W}

variable {D : Type} [Ring D] [Algebra F D] [FiniteDimensional F W]

theorem differential_index_five (hi : IndexBound F 5 D) (hd : finrank F D = 4096)
    (ρ : D →ₐ[F] End F W) (hr : ∀ r i, ρ r * p i = p i * ρ r)
    (x : Fin n → L) (U : Submodule F L) (hu : U.FG) :
    2048 ∣ finrank F ((layer W U).map ((differential p x).restrictScalars F)) := by
  let d := differential p x
  let N := (layer W U).map (d.restrictScalars F)
  have hs (r : D) : ∀ v ∈ N, extended_action L ρ r v ∈ N := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨(ρ r).baseChange L w,layer_baseChange hw _,?_⟩
    exact DFunLike.congr_fun (differential_central ρ hr x r).symm w
  have : Module.Finite F N := Module.Finite.iff_fg.mpr ((layer_fg W U hu).map _)
  exact index_five_rank (V := ↥N) hi hd (ActionRank.restrict (extended_action L ρ) N hs)

end Rank

section Fold

variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]

set_option maxHeartbeats 750000 in
theorem fold_tail_four {D : ℕ} [FiniteDimensional L M]
    {V : Submodule F L} (T : Submodule F L → Submodule F M) (p q : End L M)
    (fg : ∀ U, U.FG → (T U).FG)
    (rank : ∀ U, U.FG → finrank F (T U) = 4096 * finrank F U)
    (action : ∀ U, T (V * U) = V • T U)
    (div : ∀ U, U.FG → TailDeg D (sectionDim V U) →
      ∀ᶠ m in atTop, 4096 ∣ finrank F ((T (V^m*U)).map (p.restrictScalars F)) +
        finrank F ((T (V^m*U)).map (q.restrictScalars F)))
    (subp : ∀ U, (T U).map (p.restrictScalars F) ≤ T (V*U) ⊓ LinearMap.ker (q.restrictScalars F))
    (subq : ∀ U, (T U).map (q.restrictScalars F) ≤ T (V*U) ⊓ LinearMap.ker (p.restrictScalars F))
    (supp : ∀ U, V • (T U ⊓ LinearMap.ker (q.restrictScalars F)) ≤ (T U).map (p.restrictScalars F))
    (supq : ∀ U, V • (T U ⊓ LinearMap.ker (p.restrictScalars F)) ≤ (T U).map (q.restrictScalars F))
    (hv : V.FG) : Nonempty (ScaledTail D 4096 2 V) := by
  refine ⟨{ M := M × M
            T := fun U => (T U).prod (T U)
            d := offDiag p q
            fg := fun U hu => (fg U hu).prod (fg U hu)
            rank := ?_
            action := ?_
            div := ?_
            sub := ?_
            sup := ?_ }⟩
  · intro U hu
    rw [sq_dim (T U) (fg U hu),rank U hu]
    ring
  · intro U
    rw [action U,sq_action]
  · intro U hu hdeg
    filter_upwards [div U hu hdeg] with m hm
    have hfg := fg (V^m*U) ((hv.pow m).mul hu)
    rw [offDiag_image,pair_dim _ _ (hfg.map _) (hfg.map _)]
    exact hm
  · intro U
    rw [offDiag_image,offDiag_kernel,Submodule.prod_inf_prod]
    exact Submodule.prod_mono (subp U) (subq U)
  · intro U
    rw [offDiag_image,offDiag_kernel,Submodule.prod_inf_prod]
    apply Submodule.smul_le.mpr
    intro r hr z hz
    exact ⟨supp U (Submodule.smul_mem_smul hr hz.1),supq U (Submodule.smul_mem_smul hr hz.2)⟩

end Fold

variable {F L A : Type} [Field F] [Field L] [Algebra F L] [Ring A] [Algebra F A]
    {b : Fin 14 → F}

set_option maxHeartbeats 900000 in
theorem balanced_complexN14 {D : ℕ} [NeZero (2 : F)] [Nontrivial A]
    (hb : ∀ i, b i ≠ 0) (hi : IndexBound F 5 A) (hr : finrank F A = 4096)
    (hf : Frame (A := A) (Drop13.weights b)) (x : Fin 14 → L)
    (hx : (∑ i, algebraMap F L (b i) * x i ^ 2) = 0) (hbal : BalancedN14 D F L b x) :
    Nonempty (TailComplexN D 2 (Submodule.span F (Set.range x))) := by
  have : FiniteDimensional F A := Module.finite_of_finrank_pos (by rw [hr]; decide)
  obtain ⟨c,hc,P,Q,hP,hQ,hP',hQ'⟩ := gamma_pair14 hb hf
  let p i := LinearMap.mulRight F (Q i)
  let q i := LinearMap.mulRight F (P i)
  let V := Submodule.span F (Set.range x)
  have hv : V.FG := Submodule.fg_span (Set.finite_range x)
  have hp (i) : p i * q i = algebraMap F (End F A) (c*b i) := right_scalar (hP i)
  have hq (i) : q i * p i = algebraMap F (End F A) (c*b i) := right_scalar (hQ i)
  have hp' (i j) (hne : i ≠ j) : p i*q j + p j*q i = 0 := right_pair_anti (F := F) (hP' i j hne)
  have hq' (i j) (hne : i ≠ j) : q i*p j + q j*p i = 0 := right_pair_anti (F := F) (hQ' i j hne)
  refine Nonempty.elim ?_ (four_tail_copies (D := D) (k := 2) hv)
  refine fold_tail_four (D := D) (layer A) (differential p x) (differential q x)
    (layer_fg A) (fun U hu => (layer_dim A U hu).trans (by rw [hr])) (layer_action A _)
    ?_ (paired_diff_image hq hq' x hx) (paired_diff_image hp hp' x hx)
    (paired_diff_kernel hc hb hp hp' x) (paired_diff_kernel hc hb hq hq' x) hv
  intro U hu hdeg
  filter_upwards [hbal A c hc p q hp hq hp' hq' U hu hdeg] with m hm
  have hd := differential_index_five (p := p) hi hr (Algebra.lsmul F F A)
    (fun r i => right_central (F := F) r (Q i)) x (V^m*U) ((hv.pow m).mul hu)
  rw [← hm,← two_mul,show (4096 : ℕ) = 2*2048 from rfl]
  exact Nat.mul_dvd_mul_left 2 hd

end Kap15.Hilbert
