import H4LM

/-!
# 次元が下がるときの主因子の押し出し

TauCeti/AlgebraicGeometry/AlgebraicCycle/Principal/GenericFiber.lean の
map_height_div_eq_zero の場合分けを H4 の有限台サイクルに移す。
一般ファイバーが曲線になる場合に残る整数を明示する。
参照元は Copyright (c) 2026 The Tau Ceti contributors, Apache-2.0。
H4 用に証明を書き直した。出典とライセンスは LM-Porting.md に記載。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles
open scoped Classical
namespace H4.LM

variable {T S : Scheme.{0}} (f : T ⟶ S)

/-- ファイバー上の剰余次数を重みとする和。台は有限なので収束の仮定は不要。 -/
def fiberDegree (s : S) : Z T →+ ℤ :=
  extendPoints (T := T) fun y => if f y = s then (f.residueDegree y : ℤ) else 0

/-- x の閉包上の余次元 1 のサイクルを押し出す。
次元が落ちるときに残り得るのは、差が 1 の場合の f(x) の係数だけ。 -/
theorem directImage_of_height_drop {x : T} (z : Z T)
    (hs : ∀ y, z y ≠ 0 → y ⋖ x)
    (hd : ∀ y : T, y ⋖ x → Order.height y + 1 = Order.height x)
    (drop : Order.height (f x) < Order.height x) :
    directImage f z = if Order.height (f x) + 1 = Order.height x
      then Finsupp.single (f x) (fiberDegree f (f x) z) else 0 := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add y m z hy hm ih =>
    have hxy : y ⋖ x := hs y (by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hy, add_zero]
      exact hm)
    have hz : ∀ w, z w ≠ 0 → w ⋖ x := by
      intro w hw
      have hne : w ≠ y := fun e => hw (e.symm ▸ Finsupp.notMem_support_iff.mp hy)
      apply hs w
      rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
    have hdim := hd y hxy
    have hsingle : directImage f (Finsupp.single y m) =
        if Order.height (f x) + 1 = Order.height x
        then Finsupp.single (f x) (fiberDegree f (f x) (Finsupp.single y m)) else 0 := by
      rw [directImage, extendPoints_single, fiberDegree, extendPoints_single]
      by_cases he : f y = f x
      · have iff : Order.height (f x) + 1 = Order.height x ↔
            Order.height y = Order.height (f x) :=
          ⟨fun h => WithTop.add_right_cancel ENat.one_ne_top (hdim.trans h.symm),
           fun h => by rw [← h, hdim]⟩
        simp only [he, iff, Finsupp.smul_single]
        split <;> simp
      · have le : f y ≤ f x := Specializes.map hxy.1.le f.continuous
        have lt : f y < f x := ⟨le, fun h => he (Specializes.antisymm h le).eq⟩
        have hn : Order.height y ≠ Order.height (f y) := by
          intro h
          rw [← hdim, h] at drop
          exact drop.not_ge (Order.height_add_one_le lt)
        simp [he, hn]
    rw [map_add, hsingle, ih hz, map_add]
    split <;> simp [Finsupp.single_add]

/-- 有限剰余拡大が点の次元を保つなら、H4 の Chow 側の押し出しと
Levine–Morel 側の押し出しは任意の有限台サイクルで一致する。 -/
theorem directImage_eq_pushCycle
    (hf : ∀ y, (f.residueFieldMap y).hom.Finite → Order.height y = Order.height (f y)) :
    directImage f = pushCycle f := by
  apply Finsupp.addHom_ext
  intro y m
  rw [directImage, extendPoints_single, Finsupp.smul_single, zsmul_eq_mul, Int.cast_id]
  by_cases h : Order.height y = Order.height (f y)
  · rw [if_pos h, pushCycle_single, mul_comm]
    rfl
  · rw [if_neg h, mul_zero, Finsupp.single_zero, pushCycle_infinite f y (mt (hf y) h)]

-- LevineMorelGraded.height_proper_le の特殊化の鎖を持ち上げる証明。
private theorem image_height_le [IsProper f] (x : T) :
    Order.height (f x) ≤ Order.height x := by
  refine Order.height_le_iff'.mpr fun q hq => ?_
  induction q using RelSeries.inductionOn' generalizing x with
  | singleton y => simp
  | snoc q z hz ih =>
    rw [RelSeries.last_snoc] at hq
    subst z
    have h : q.last < f x := hz
    obtain ⟨w, hw, he⟩ := f.isClosedMap.specializingMap h.le
    have hwx : w < x := ⟨hw, fun hx => h.not_ge (by
      rw [← he]; exact Specializes.map hx f.continuous)⟩
    rw [RelSeries.snoc_length, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (ih w he.symm) le_rfl).trans (Order.height_add_one_le hwx)

/-- v3 の固有押し出しの降下条件に接続する。二つの次元公式のもとで、
等次元のノルム公式と、次元差 1 の一般ファイバー上の次数零を使う。
次元差 2 以上の場合に主因子の消滅を別に仮定する必要はない。 -/
theorem divisorCriterion_of_curveDegree [IsProper f]
    (hd : ∀ x y : T, y ⋖ x → Order.height y + 1 = Order.height x)
    (hf : ∀ x, (f.residueFieldMap x).hom.Finite → Order.height x = Order.height (f x))
    (norm : ∀ (x : T) (u : kappa x) (z : Z T), DivisorAt x u z →
      Order.height x = Order.height (f x) →
      DivisorAt (f x) (residueNorm f x u) (directImage f z))
    (curve : ∀ (x : T) (u : kappa x) (z : Z T), DivisorAt x u z →
      Order.height (f x) + 1 = Order.height x → fiberDegree f (f x) z = 0) :
    DivisorCriterion f := by
  intro z hz
  obtain ⟨x, u, hu⟩ := (principal_iff_field z).mp hz
  rw [← directImage_eq_pushCycle f hf]
  rcases (image_height_le f x).eq_or_lt with eq | lt
  · exact AddSubgroup.subset_closure (Or.inl ((principal_iff_field _).mpr
      ⟨f x, residueNorm f x u, norm x u z hu eq.symm⟩))
  · rw [directImage_of_height_drop f z hu.2.1 (hd x) lt]
    split
    · rename_i h
      rw [curve x u z hu h, Finsupp.single_zero]
      exact (relations S 0).zero_mem
    · exact (relations S 0).zero_mem

#print axioms directImage_of_height_drop
#print axioms directImage_eq_pushCycle
#print axioms divisorCriterion_of_curveDegree

end H4.LM
end
