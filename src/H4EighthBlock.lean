import H4EighthReflection
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic

/-! # 双曲座標での入射条件
小さい試験では第一ブロックだけを使う。主試験では双対座標が
底点を一意に決める。いずれも任意の剰余体への拡大を許す。
-/
noncomputable section
namespace H4.CommonField.Eighth
set_option maxHeartbeats 650000

abbrev Slots := Fin 7 ⊕ Fin 7 ⊕ Unit
abbrev tailIdx : Slots := .inr (.inr ())

structure Parameters (K : Type) [Field K] where
  F : Type
  [field : Field F]
  [zero : CharZero F]
  f : MvPolynomial Slots F →+* K
  injective : Function.Injective f
  r : K
  sq : r ^ 2 = -1
attribute [instance] Parameters.field Parameters.zero

namespace Parameters
variable {K : Type} [Field K] (P : Parameters K) (v : Slots → P.F)
def coord (i : Slots) := P.f (mirror v i)
def x (i : Fin 7) := P.coord v (.inl i) + P.r * P.coord v (.inr (.inl i))
def y (i : Fin 7) := P.coord v (.inl i) - P.r * P.coord v (.inr (.inl i))
def t := P.coord v tailIdx

theorem pair (i : Fin 7) : P.x v i * P.y v i =
    P.coord v (.inl i)^2 + P.coord v (.inr (.inl i))^2 := by
  unfold x y
  rw [← sq_sub_sq,mul_pow,P.sq]
  ring

theorem t_ne (hv : v ≠ 0) : P.t v ≠ 0 := by
  have e := mirror_block P.f P.injective v hv {tailIdx} (by simp)
    ⟨.inl 0,by simp [tailIdx]⟩
  intro h
  change P.f (mirror v tailIdx) = 0 at h
  simp [h] at e

theorem block (hv : v ≠ 0) (a : ℕ) :
    ∑ i : Fin 7 with i.val ≤ a, P.x v i * P.y v i ≠ 0 := by
  let good : Slots → Prop := Sum.elim (fun i => i.val ≤ a)
    (Sum.elim (fun i => i.val ≤ a) (fun _ => False))
  let : DecidablePred good := by
    rintro (i | i | i) <;> simp only [good,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let S := Finset.univ.filter good
  have e := mirror_block P.f P.injective v hv S ⟨.inl 0,by simp [S,good]⟩
    ⟨tailIdx,by simp [tailIdx,S,good]⟩
  unfold S at e
  rw [Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  simp only [good,Sum.elim_inl,Sum.elim_inr,↓reduceIte,Finset.sum_const_zero,add_zero] at e
  simp only [pair,Finset.sum_add_distrib,Finset.sum_filter,coord]
  exact e

theorem isotropic (h : norm2 v = 0) :
    (∑ i, P.x v i * P.y v i) + P.t v ^ 2 = 0 := by
  have e : norm2 (mirror v) = 0 := by
    rw [mirror,reflect_norm]
    have eq : norm2 (fun i => MvPolynomial.C (σ:=Slots) (v i)) = 0 := by
      simpa only [norm2,map_sum,map_pow,map_zero] using
        congrArg (MvPolynomial.C (σ:=Slots)) h
    rw [eq,mul_zero]
  have eq := congrArg P.f e
  simp only [norm2,map_add,map_sum,map_pow,map_zero,Fintype.sum_sum_type,Fintype.sum_unique] at eq
  simp only [pair,Finset.sum_add_distrib,coord,t,add_assoc]
  exact eq

/-- 第一ブロックの条件 X ∈ ker(c), Y ∈ span(c) は同時に成立しない。 -/
theorem exclude (hv : v ≠ 0) (a : ℕ) {L : Type} [Field L] (ι : K →+* L)
    (c : Fin 7 → L) (d : L) (hx : ∑ i : Fin 7 with i.val ≤ a, ι (P.x v i) * c i = 0)
    (hy : ∀ i : Fin 7, i.val ≤ a → ι (P.y v i) = d * c i) : False := by
  apply P.block v hv a
  apply ι.injective
  rw [map_zero,map_sum]
  refine Eq.trans ?_ ((congrArg (d * ·) hx).trans (mul_zero _))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,hy i (Finset.mem_filter.mp hi).2]
  ring

/-- 主試験の底点。最後の座標を 1 に規格化する。 -/
def base (i : Fin 7) := P.y v i / P.t v

theorem contains (hv : v ≠ 0) (h : norm2 v = 0) :
    (∑ i, P.x v i * P.base v i) + P.t v = 0 := by
  apply mul_right_cancel₀ (P.t_ne v hv)
  rw [add_mul,Finset.sum_mul,zero_mul]
  simp only [base,mul_assoc,div_mul_cancel₀ _ (P.t_ne v hv)]
  simpa only [_root_.sq] using P.isotropic v h

theorem unique (hv : v ≠ 0) {L : Type} [Field L] (ι : K →+* L)
    (c : Fin 7 → L) (u d : L) (hy : ∀ i, ι (P.y v i) = d * c i)
    (ht : ι (P.t v) = d * u) : u ≠ 0 ∧ ∀ i, c i = u * ι (P.base v i) := by
  have nz : d * u ≠ 0 := ht ▸ (map_ne_zero ι).mpr (P.t_ne v hv)
  obtain ⟨hd,hu⟩ := mul_ne_zero_iff.mp nz
  refine ⟨hu,fun i => ?_⟩
  rw [base,map_div₀,hy,ht,← mul_div_assoc,eq_div_iff nz]
  ring

#print axioms exclude
#print axioms contains
#print axioms unique
end Parameters
end H4.CommonField.Eighth
end
