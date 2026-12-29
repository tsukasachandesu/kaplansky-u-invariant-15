import H4BShort

/-!
# B1　像との次元差と剰余体次数による二つの補正順像の絞り込み

差が補正の次数に等しいとき、順像には像の一般点だけが寄与する。
係数はその上の有限な剰余体拡大の次数が生成する部分群に属する。
一次と二次の両方に同じ議論を用いる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

/-- 像の一般点上で有限な剰余体次数の整数線形結合。 -/
def fiberDegrees (W : Source p) : AddSubgroup ℤ :=
  AddSubgroup.closure {n | ∃ x : W.Y, W.f x = W.image ∧ n = (residueDegree W.f x : ℤ)}

variable [Smooth p]

/-- 次元を保つ素サイクルについてだけ順像の所属を確かめればよい。 -/
theorem push_mem_of_points (W : Source p) (desc : DivisorCriterion W.f) (i : ℤ)
    (S : AddSubgroup (CH P 8))
    (h : ∀ x : W.Y, ((Order.height (W.f x)).toNat : ℤ) = W.dim - i →
      residueDegree W.f x ≠ 0 → (residueDegree W.f x : ℤ) • prime 8 (W.f x) ∈ S) :
    letI := source_noetherian p W
    ∀ z ∈ (inCH (W.f ≫ₘ p) 8 (W.dim - i)).range, properPush W.f desc 8 z ∈ S := by
  have := source_noetherian p W
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [inCH_mk]
  apply Low.of_primes (S.comap (properPush W.f desc 8))
  intro x hx
  rw [AddSubgroup.mem_comap]
  have e : properPush W.f desc 8 (prime 8 x) =
      (residueDegree W.f x : ℤ) • prime 8 (W.f x) := properPush_single _ _ _ _
  rw [e]
  by_cases hn : residueDegree W.f x = 0
  · rw [hn,Nat.cast_zero,zero_zsmul]
    exact S.zero_mem
  have ex : dim (W.f ≫ₘ p) x = W.dim - i := (cycles (fieldBase k) _ _ b).property x hx
  rw [dim_height,← ResidueHeight.height_image p W.f x hn] at ex
  exact h x ex hn

/-- 像の閉包の中で最大次元をもつ点は像の一般点に限る。 -/
theorem image_eq_at_gap (W : Source p) (x : W.Y)
    (h : ((Order.height (W.f x)).toNat : ℤ) = W.dim - gap W) : W.f x = W.image := by
  have le : W.f x ≤ W.image := (genericPoint_specializes x).map W.f.continuous
  by_contra hn
  have fin : Order.height W.image < ⊤ := by rw [ResidueHeight.tr_point p]; simp
  have lt : W.f x < W.image :=
    ⟨le,fun back => hn (Specializes.antisymm (show W.f x ⤳ W.image from back) le).eq⟩
  have a := ENat.toNat_le_toNat (Order.height_add_one_le lt) fin.ne
  have small := lt_of_le_of_lt (Order.height_mono le) fin
  rw [ENat.toNat_add small.ne (by simp),ENat.toNat_one] at a
  unfold gap at h
  omega

theorem push_at_gap (W : Source p) (desc : DivisorCriterion W.f) (i : ℤ) (hg : gap W = i) :
    letI := source_noetherian p W
    ∀ z ∈ (inCH (W.f ≫ₘ p) 8 (W.dim - i)).range,
      ∃ n ∈ fiberDegrees W, n • prime 8 W.image = properPush W.f desc 8 z := by
  have := source_noetherian p W
  subst i
  apply push_mem_of_points W desc (gap W)
    ((fiberDegrees W).map (zmultiplesHom _ (prime 8 W.image)))
  intro x hx _
  have e := image_eq_at_gap W x hx
  rw [e]
  exact ⟨_,AddSubgroup.subset_closure ⟨x,e,rfl⟩,rfl⟩

variable [CharZero k] [IsIntegral P] (M : Models p)

theorem first_gap_three (W : Source p) (hg : gap W = 3) :
    ∃ n ∈ fiberDegrees W, n • prime 8 W.image = ((chernData M).terms W).1 := by
  have := source_noetherian p W
  exact push_at_gap W ((chernData M).descend W) 3 hg _ (source_degrees M W).1

theorem second_gap_six (W : Source p) (hg : gap W = 6) :
    ∃ n ∈ fiberDegrees W, n • prime 8 W.image = ((chernData M).terms W).2 := by
  have := source_noetherian p W
  exact push_at_gap W ((chernData M).descend W) 6 hg _ (source_degrees M W).2

omit [CharZero k] [Smooth p] [IsIntegral P] in
theorem fiberDegrees_dvd (W : Source p) {m : ℤ}
    (h : ∀ x : W.Y, W.f x = W.image → m ∣ (residueDegree W.f x : ℤ))
    {n : ℤ} (hn : n ∈ fiberDegrees W) : m ∣ n := by
  induction hn using AddSubgroup.closure_induction with
  | mem _ e => obtain ⟨x,hx,rfl⟩ := e; exact h x hx
  | zero => exact dvd_zero _
  | add _ _ _ _ ha hb => exact dvd_add ha hb
  | neg _ _ ha => exact dvd_neg.mpr ha

omit [CharZero k] [Smooth p] [IsIntegral P] in
private theorem reduce_multiple {m n : ℤ} (hm : m ∣ 8) (hn : m ∣ n)
    (z : CH P 8) : residue m hm (n • z) = 0 := by
  obtain ⟨q,rfl⟩ := hn
  rw [mul_smul,residue_zero]

/-- 法 2 での唯一の非零候補と、その場合に必要な奇数次の点。 -/
theorem first_gap_three_cases (W : Source p) (hg : gap W = 3) :
    let z := residue 2 (by decide) ((chernData M).terms W).1
    z = 0 ∨ (z = prime 2 W.image ∧
      ∃ x : W.Y, W.f x = W.image ∧ Odd (residueDegree W.f x)) := by
  obtain ⟨n,hn,e⟩ := first_gap_three M W hg
  dsimp only
  rw [← e]
  by_cases he : 2 ∣ n
  · exact Or.inl (reduce_multiple _ he _)
  right
  constructor
  · obtain ⟨q,hq⟩ := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp he)
    rw [hq,add_zsmul,one_zsmul,map_add,reduce_multiple _ (dvd_mul_right _ _),zero_add,
      residue_prime]
  · by_contra! h
    apply he
    refine fiberDegrees_dvd W (fun x hx => ?_) hn
    exact Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp
      (Nat.not_odd_iff_even.mp (h x hx)))

theorem first_gap_three_even (W : Source p) (hg : gap W = 3)
    (h : ∀ x : W.Y, W.f x = W.image → 2 ∣ residueDegree W.f x) :
    residue 2 (by decide) ((chernData M).terms W).1 = 0 := by
  obtain ⟨n,hn,e⟩ := first_gap_three M W hg
  rw [← e]
  exact reduce_multiple _ (fiberDegrees_dvd W (fun x hx =>
    Int.natCast_dvd_natCast.mpr (h x hx)) hn) _

theorem second_gap_six_four (W : Source p) (hg : gap W = 6)
    (h : ∀ x : W.Y, W.f x = W.image → 4 ∣ residueDegree W.f x) :
    residue 4 (by decide) ((chernData M).terms W).2 = 0 := by
  obtain ⟨n,hn,e⟩ := second_gap_six M W hg
  rw [← e]
  exact reduce_multiple _ (fiberDegrees_dvd W (fun x hx =>
    Int.natCast_dvd_natCast.mpr (h x hx)) hn) _

/-- 次元差 6 で一般点上の次数がすべて 4 の倍数なら二成分とも消える。 -/
theorem short_gap_six (r : Resolution p) (d : ℤ) (W : Source p) (hg : gap W = 6)
    (h : ∀ x : W.Y, W.f x = W.image → 4 ∣ residueDegree W.f x) :
    let u := (chernData M).terms
    modFour (u W - W.degree • u (r.model W.image)) ∈ shortPairs u d := by
  dsimp only
  rw [degree_zero W (by omega),zero_zsmul,sub_zero]
  have m (x : CH P 8 × CH P 8) :
      modFour x = (x.1,residue 4 (by decide) x.2) := rfl
  rw [m,first_zero M W (by omega),second_gap_six_four M W hg h]
  exact AddSubgroup.zero_mem _

/-- 順像で残り得る点。像の余次元も係数を落とした素サイクルの値も指定する。 -/
def Contributes (W : Source p) (i m : ℤ) : Prop :=
  ∃ x : W.Y, pointCodim (W.f x) = Corrected.codim W + i ∧
    (residueDegree W.f x : ℤ) • prime m (W.f x) ≠ 0

omit [CharZero k] [Smooth p] in
theorem contributes_two (W : Source p) (i : ℤ) :
    Contributes W i 2 ↔ ∃ x : W.Y, pointCodim (W.f x) = Corrected.codim W + i ∧
      Odd (residueDegree W.f x) ∧ prime 2 (W.f x) ≠ 0 := by
  have cancel (n : ℕ) (a : CH P 2) (e : Odd n) : (n : ℤ) • a = a := by
    obtain ⟨k,hk⟩ := e
    rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,add_zsmul,
      one_zsmul,mul_smul,multiple_zero,zero_add]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  by_cases h : Odd (residueDegree W.f x)
  · rw [cancel _ _ h,and_iff_right h]
  obtain ⟨q,hq⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
  rw [hq,Nat.cast_mul,Nat.cast_ofNat,mul_smul,multiple_zero]
  simp

omit [CharZero k] in
theorem Contributes.gap_le {W : Source p} {i m : ℤ} (h : Contributes W i m) :
    gap W ≤ i := by
  obtain ⟨x,hx,_⟩ := h
  have a : W.f x ≤ W.image := (genericPoint_specializes x).map W.f.continuous
  have fin : Order.height W.image ≠ ⊤ := by rw [ResidueHeight.tr_point p]; simp
  have le := ENat.toNat_le_toNat (Order.height_mono a) fin
  unfold pointCodim Corrected.codim at hx
  unfold gap
  omega

omit [CharZero k] in
theorem contributes_at_gap (W : Source p) {i m : ℤ} (hg : gap W = i) :
    Contributes W i m ↔ ∃ x : W.Y, W.f x = W.image ∧
      (residueDegree W.f x : ℤ) • prime m W.image ≠ 0 := by
  subst i
  refine exists_congr fun x => ?_
  have e : pointCodim (W.f x) = Corrected.codim W + gap W ↔ W.f x = W.image := by
    unfold pointCodim Corrected.codim
    constructor
    · intro h
      exact image_eq_at_gap W x (by omega)
    · intro h
      rw [h,gap]
      omega
  rw [e]
  exact and_congr_right fun he => by rw [he]

omit [CharZero k] in
theorem push_zero_of_no_point (W : Source p) (desc : DivisorCriterion W.f)
    (i m : ℤ) (hm : m ∣ 8) (h : ¬ Contributes W i m) :
    letI := source_noetherian p W
    ∀ z ∈ (inCH (W.f ≫ₘ p) 8 (W.dim - i)).range,
      residue m hm (properPush W.f desc 8 z) = 0 := by
  have := source_noetherian p W
  apply push_mem_of_points W desc i (residue m hm).ker
  intro x hx _
  rw [AddMonoidHom.mem_ker,map_zsmul,residue_prime]
  exact not_not.mp (fun hn => h ⟨x,by unfold pointCodim Corrected.codim; omega,hn⟩)

theorem first_zero_of_no_point (W : Source p) (h : ¬ Contributes W 3 2) :
    residue 2 (by decide) ((chernData M).terms W).1 = 0 := by
  have := source_noetherian p W
  exact push_zero_of_no_point W ((chernData M).descend W) 3 2 (by decide) h _
    (source_degrees M W).1

theorem second_zero_of_no_point (W : Source p) (h : ¬ Contributes W 6 4) :
    residue 4 (by decide) ((chernData M).terms W).2 = 0 := by
  have := source_noetherian p W
  exact push_zero_of_no_point W ((chernData M).descend W) 6 4 (by decide) h _
    (source_degrees M W).2

variable (r : Resolution p) (d : ℤ)

/-- 次数が偶数なら、余次元 d+3 に奇数次の寄与がある始域だけを残す。 -/
theorem modTwo_iff_points :
    let u := (chernData M).terms
    ModTwo u r d ↔ ∀ W : Source p, Corrected.codim W = d → gap W ≤ 3 →
      (¬ 2 ∣ W.degree ∨ Contributes W 3 2) →
      residue 2 (by decide) (u W).1 =
        W.degree • residue 2 (by decide) (u (r.model W.image)).1 := by
  refine ⟨fun h W hw hg _ => h W hw hg,?_⟩
  intro h W hw hg
  by_cases he : 2 ∣ W.degree
  · by_cases hc : Contributes W 3 2
    · exact h W hw hg (Or.inr hc)
    obtain ⟨n,hn⟩ := he
    rw [first_zero_of_no_point M W hc,hn,mul_smul,multiple_zero]
  exact h W hw hg (Or.inl he)

/-- 次元差 4 から 6 では、法 4 で寄与する点のある始域だけが残る。 -/
theorem shortTest_iff_points :
    let u := (chernData M).terms
    ShortTest u r d ↔ ∀ W : Source p, Corrected.codim W = d → gap W ≤ 6 →
      (gap W ≤ 3 ∨ Contributes W 6 4) →
      modFour (u W - W.degree • u (r.model W.image)) ∈ shortPairs u d := by
  refine ⟨fun h W hw hg _ => h W hw hg,?_⟩
  intro h W hw hg
  by_cases lo : gap W ≤ 3
  · exact h W hw hg (Or.inl lo)
  by_cases hc : Contributes W 6 4
  · exact h W hw hg (Or.inr hc)
  rw [degree_zero W (by omega),zero_zsmul,sub_zero]
  have m (x : CH P 8 × CH P 8) :
      modFour x = (x.1,residue 4 (by decide) x.2) := rfl
  rw [m,first_zero M W (by omega),second_zero_of_no_point M W hc]
  exact AddSubgroup.zero_mem _

#print axioms first_gap_three_cases
#print axioms short_gap_six
#print axioms modTwo_iff_points
#print axioms shortTest_iff_points

end H4.Stacks433.B
end
