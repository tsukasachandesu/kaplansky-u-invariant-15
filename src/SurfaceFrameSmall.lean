import GrowthThree
import BalancedComplexN14
import ChartParity13
import CliffordComplex13

/-! Generic regularity and a Clifford complex for the thirteen-dimensional residual form. -/
namespace Kap15.Hilbert.Thirteen
open Module Index Filter Submodule Kap15.Hilbert.Graded
open scoped TensorProduct Pointwise
section
variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L] {D : ℕ}
theorem pair_balanceN (hl : D ≤ 4) : PairBalanceN14 D F L := by
  intro M _ _ _ _ _ B g C Y V hv hg hr hs hn he hc hy hfg hd hd'
  let Z : Bool → ℕ → Submodule F M := fun _ _ => ⊥
  have hz : Invariant V C Y Z := by
    refine ⟨fun s n => ?_, fun s n => bot_le,?_⟩
    · simp [Z]
    · intro v w s n z h
      simp [Z] at h
      simp [h,Z]
  have h0 : Reduction V g.range := by
    refine ⟨0,?_⟩
    simp [he]
  have de (s n) : defect Y Z s n = dim (Y s n) := by simp [defect,Z,dim]
  have ht : TailDeg D (defect Y Z true + defect Y Z false) := by
    have h := (tail_iff.mp (hd true)).add (tail_iff.mp (hd false))
    rw [add_zero] at h
    apply tail_iff.mpr
    exact h.congr fun n => by simp only [Pi.add_apply,de]
  let d : Seq := fun n => dim (Y true n) - dim (Y false n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd'
  have hD := const_tail (f := d) (n := N) (fun i hi => sub_eq_zero.mpr (hN i hi))
  have h : d N = 0 := by
    have hr' : 2*D+D+1 ≤ finrank F (Fin 14 → F) := by simp; omega
    apply pair_defectN hv hg hy hfg D hr' hs hn h0 he.le hc hz ht
    filter_upwards [eventually_ge_atTop N] with n hn'
    rw [de,de]
    exact hD n hn'
  filter_upwards [eventually_ge_atTop N] with n hn'
  exact Int.ofNat_inj.mp (sub_eq_zero.mp ((hD n hn').trans h))

end

variable {F : Type} [Field F] [CharZero F] {a : Fin 13 → F} {b : Fin 14 → F}
theorem surfaceN_of_bound {d : ℕ} (hdim : d ≤ 4) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (E : Type) [Field E] [Algebra F E]
    (hi : IndexBound E 5 (OddEven (n := 6) (fun i => algebraMap F E (a i))))
    {T : Type} [Field T] [Algebra E T] (x : Fin 14 → T)
    (hx : ∑ i, algebraMap E T (algebraMap F E (b i)) * x i ^ 2 = 0) :
    Nonempty (TailComplexN d 2 (space E x)) := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let f := algebraMap F E
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) f.injective
  let C := OddEven (n := 6) (fun i => f (a i))
  let : Algebra F C := Algebra.compHom C f
  let : IsScalarTower F E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : OddEven (n := 6) a →ₐ[F] C :=
    ((cliffordEvenBaseChange (E := E) a).symm.toAlgHom.restrictScalars F).comp
      Algebra.TensorProduct.includeRight
  have ha' i : f (a i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (ha i)
  have hb' i : f (b i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hb i)
  have hf' := frame_map14 hf f j.toRingHom (fun r => j.commutes r)
  have hr : finrank E C = 4096 :=
    (cliffordEven_finrank_and_center (n := 6) (fun i => f (a i)) ha').2.1
  haveI : Nontrivial C := Module.nontrivial_of_finrank_pos (R := E) (by rw [hr]; decide)
  exact balanced_complexN14 hb' hi hr hf' x hx (balanced_of_pairN14 hb' x hx (pair_balanceN hdim))

theorem surfaceN_on_chart {d : ℕ} (hdim : d ≤ 4) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a))
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    [Fact (∀ t : ChartFrac F 10, t ^ 2 ≠ radicand (m := 10) a + 0*t)] :
    ∀ {T : Type} [Field T] [Algebra (Chart (m := 10) a) T] (x : Fin 14 → T),
      (∑ i, algebraMap (Chart (m := 10) a) T (algebraMap F (Chart (m := 10) a) (b i)) * x i ^ 2 = 0) →
      Nonempty (TailComplexN d 2 (space (Chart (m := 10) a) x)) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 6) a ha
  let : Module.Finite F (OddEven (n := 6) a) := fin
  have : Nontrivial (OddEven (n := 6) a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr]; decide)
  have hi : IndexBound F 6 (OddEven (n := 6) a) := .division (le_refl 6) hr
  intro T _ _ x hx
  exact surfaceN_of_bound hdim ha hb hf _ (odd_bound_step (n := 6) (m := 10) a ha hi a ha
    (by decide) (by decide)) x hx

end Kap15.Hilbert.Thirteen


