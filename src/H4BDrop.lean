import H4BCoefficients
import H4BDegrees

/-! # B1–B3　補正順像の次元と像の次元差による消滅 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [CompactSpace P]
    (M : Models p)

theorem term_degrees (W : Source p) :
    let u := (chernData M).terms
    (u W).1 ∈ Corrected.chow P (Corrected.codim W + 3) ∧
    (u W).2 ∈ Corrected.chow P (Corrected.codim W + 6) := by
  have := source_noetherian p W
  let D := chernData M
  obtain ⟨f,g⟩ := source_degrees M W
  have e (i : ℤ) : level P (Corrected.codim W + i) = (W.dim : ℤ) - i := by
    unfold level Corrected.codim
    omega
  dsimp only
  rw [chow_range p,chow_range p,e 3,e 6]
  exact ⟨push_degree W _ (D.descend W) _ f,push_degree W _ (D.descend W) _ g⟩

/-- 像の余次元と始域の余次元の差。 -/
def gap (W : Source p) : ℤ := (W.dim : ℤ) - (Order.height W.image).toNat

omit [IsIntegral P] [CharZero k] [Smooth p] [QuasiCompact p] [CompactSpace P] in
theorem degree_zero (W : Source p) (h : 0 < gap W) : W.degree = 0 := by
  apply W.degree_eq_zero
  intro e
  rw [gap,Source.dim,e,sub_self] at h
  exact lt_irrefl _ h

omit [IsIntegral P] [CharZero k] [QuasiCompact p] [CompactSpace P] in
/-- 台の次元を超える次数のサイクルは素サイクルごとに順像が零になる。 -/
theorem push_zero (W : Source p) (desc : DivisorCriterion W.f) (d : ℤ)
    (hd : ((Order.height W.image).toNat : ℤ) < d) :
    letI := source_noetherian p W
    ∀ z ∈ (inCH (W.f ≫ₘ p) 8 d).range, properPush W.f desc 8 z = 0 := by
  have := source_noetherian p W
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [inCH_mk]
  apply Low.of_primes (properPush W.f desc 8).ker
  intro x hx
  have ex : dim (W.f ≫ₘ p) x = d := (cycles (fieldBase k) _ _ b).property x hx
  have hz : residueDegree W.f x = 0 := by
    by_contra hn
    rw [dim_height,← ResidueHeight.height_image p W.f x hn] at ex
    have le : Order.height (W.f x) ≤ Order.height W.image :=
      Order.height_mono (show W.f x ≤ W.image from
        (genericPoint_specializes x).map W.f.continuous)
    have ne : Order.height W.image ≠ ⊤ := by rw [ResidueHeight.tr_point p]; simp
    have := ENat.toNat_le_toNat le ne
    omega
  change properPush W.f desc 8 (prime 8 x) = 0
  refine (properPush_single W.f desc 8 x).trans ?_
  rw [hz,Nat.cast_zero,zero_zsmul]

omit [QuasiCompact p] [CompactSpace P] in
theorem first_zero (W : Source p) (h : 3 < gap W) : ((chernData M).terms W).1 = 0 := by
  have := source_noetherian p W
  exact push_zero W ((chernData M).descend W) (W.dim - (3 : ℤ)) (by unfold gap at h; omega)
    _ (source_degrees M W).1

omit [QuasiCompact p] [CompactSpace P] in
theorem second_zero (W : Source p) (h : 6 < gap W) : ((chernData M).terms W).2 = 0 := by
  have := source_noetherian p W
  exact push_zero W ((chernData M).descend W) (W.dim - (6 : ℤ)) (by unfold gap at h; omega)
    _ (source_degrees M W).2

omit [QuasiCompact p] [CompactSpace P] in
theorem gen_zero (W : Source p) (h : 6 < gap W) :
    (corrected (chernData M).terms).gen W = 0 := by
  apply Prod.ext
  · change W.degree • prime 8 W.image = 0
    rw [degree_zero W (by omega),zero_zsmul]
  · exact Prod.ext (first_zero M W (by omega)) (second_zero M W h)

#print axioms term_degrees
#print axioms gen_zero
end H4.Stacks433.B
end
