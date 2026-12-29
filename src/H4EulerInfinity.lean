import H4EulerCone

/-!
# 共通複素模型の無限遠での双曲対と第八冪の消滅

対角化した十五の切断を七組と一つに分けてスケールを変える。
同じ線形結合を全点で使い、分裂と非消滅を同時に示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.Homogeneous

namespace Coordinates
variable {K : Type} [Field K] [CharZero K] {Y : Scheme.{0}}
    (q : Y ⟶ Spec (.of K)) {L : Cycles.Frames Y}

def valueAt (x : Y) : K →+* kappa x :=
  (IsLocalRing.residue _).comp ((Y.presheaf.germ ⊤ x trivial).hom.comp (Segre.read q))

private def scale (a : K) (s : L.Section) : L.Section :=
  weighted (fun _ : Unit => Segre.read q a) (fun _ => s)

omit [CharZero K] in
private theorem evaluate (a : K) (s : L.Section) (x : Y) :
    val (scale q a s) x = valueAt q x a * val s x := by
  rw [val,scale,weighted_eqn,Fintype.sum_unique,map_mul]
  rfl

private def order : (Fin 7 ⊕ Fin 7) ⊕ Unit ≃ V :=
  Fintype.equivOfCardEq (by decide)

private abbrev p (i : Fin 7) := order (.inl (.inl i))
private abbrev m (i : Fin 7) := order (.inl (.inr i))
private abbrev last := order (.inr ())

/-- 無限遠の切断のうち、二つを足したものと引いたものがともに零なら
その二つの座標はともに零である。 -/
private theorem vanishing (x : Y) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (s t : L.Section)
    (hu : val (plus (scale q a s) (scale q b t)) x = 0)
    (hv : val (minus (scale q a s) (scale q b t)) x = 0) :
    val s x = 0 ∧ val t x = 0 := by
  have : CharZero (kappa x) := residue_char q x
  rw [val_plus,evaluate,evaluate] at hu
  rw [val_minus,evaluate,evaluate,sub_eq_zero] at hv
  have z : valueAt q x b * val t x = 0 := by
    rw [hv,← two_mul] at hu
    exact (mul_eq_zero.mp hu).resolve_left two_ne_zero
  exact ⟨(mul_eq_zero.mp (hv.trans z)).resolve_left
    ((map_ne_zero_iff _ (valueAt q x).injective).mpr ha),
    (mul_eq_zero.mp z).resolve_left ((map_ne_zero_iff _ (valueAt q x).injective).mpr hb)⟩

/-- 十五の座標に対して七つの双曲対と最後の平方を同時に選ぶ。
無限遠でだけ二次式を使う場合と、射影化の全点で使う場合に共通の計算。 -/
theorem split (a₀ : V → K) (s : V → L.Section) (A : Y → Prop)
    (plusRoot : ∀ i, ∃ a, a ^ 2 = a₀ i ∧ a ≠ 0)
    (minusRoot : ∀ i, ∃ a, a ^ 2 = -a₀ i ∧ a ≠ 0)
    (eq : ∀ x, A x → ∑ i, valueAt q x (a₀ i) * val (s i) x ^ 2 = 0)
    (gen : ∀ x, A x → ∃ i, val (s i) x ≠ 0) :
    ∃ (u v : Fin 7 → L.Section) (z : L.Section),
      (∀ x, A x → Quadric.dot u v x + val z x ^ 2 = 0) ∧
      ∀ x, A x → AllZero u x → AllZero v x → val z x ≠ 0 := by
  choose a ha na using fun i => plusRoot (p i)
  choose b hb nb using fun i => minusRoot (m i)
  obtain ⟨c,hc,nc⟩ := plusRoot last
  let u i := scale q (a i) (s (p i))
  let v i := scale q (b i) (s (m i))
  let z := scale q c (s last)
  refine ⟨fun i => plus (u i) (v i), fun i => minus (u i) (v i), z, ?_, ?_⟩
  · intro x hx
    have e := eq x hx
    rw [← Equiv.sum_comp order,Fintype.sum_sum_type,Fintype.sum_sum_type,
      Fintype.sum_unique (ι:=Unit),← Finset.sum_add_distrib] at e
    apply Eq.trans _ e
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      rw [val_plus,val_minus,← sq_sub_sq]
      change val (scale q (a i) _) x ^ 2 - val (scale q (b i) _) x ^ 2 = _
      rw [evaluate,evaluate,mul_pow,mul_pow,← map_pow,← map_pow,ha,hb,map_neg,neg_mul,sub_neg_eq_add]
    · unfold z
      rw [evaluate,mul_pow,← map_pow,hc]
  intro x hx hu hv hz
  have h (i : Fin 7) := vanishing q x _ _ (na i) (nb i) (s (p i)) (s (m i))
    (hu i) (hv i)
  obtain ⟨j,hj⟩ := gen x hx
  apply hj
  obtain ⟨k,rfl⟩ := order.surjective j
  rcases k with (i|i)|⟨⟩
  · exact (h i).1
  · exact (h i).2
  · change val (scale q c (s last)) x = 0 at hz
    rw [evaluate] at hz
    exact (mul_eq_zero.mp hz).resolve_left ((map_ne_zero_iff _ (valueAt q x).injective).mpr nc)

#print axioms split
end Coordinates

variable (τ : Symmetric.F →+* ℂ)

theorem diagonal_ne (i : V) : τ (Symmetric.d i) ≠ 0 := by
  exact (map_ne_zero_iff _ (τ.comp Symmetric.embed).injective).mpr (Kap15.coeff₀_ne i)

theorem roots {K : Type} [Field K] [IsAlgClosed K] (d : K) (hd : d ≠ 0) :
    ∃ a : K, a ^ 2 = d ∧ a ≠ 0 := by
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 2)
  exact ⟨a,rfl,fun e => hd (by rw [e]; simp)⟩

theorem split_infinity : SplitAtInfinity τ :=
  Coordinates.split (fieldτ τ) (τ ∘ Symmetric.d) (axes τ) (fun x => val (w τ) x = 0)
    (fun i => roots _ (diagonal_ne τ i))
    (fun i => roots _ (neg_ne_zero.mpr (diagonal_ne τ i)))
    (fun x _ => axes_equation τ x) (axes_nonzero τ)

theorem eighth_power (v : CH (X τ) 0) : reduce 2 ((H τ ^ 8) v) = 0 :=
  power_of_split τ (split_infinity τ) v

theorem even_cut : evenCut τ := evenCut_of_split τ (split_infinity τ)

theorem quotient_even (j : ℕ) (hj : 2 ≤ j) (x : CH (T τ) 0) :
    reduce 2 (Q τ j x) = 0 := high τ (even_cut τ) j hj x

#check split_infinity
#print axioms split_infinity
#check eighth_power
#print axioms eighth_power
#check even_cut
#print axioms even_cut
#print axioms quotient_even

end H4.Stacks433.Eighth.ComplexModel
end
