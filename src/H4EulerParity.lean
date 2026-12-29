import H4EulerInfinity
import H4EulerRepresentatives

/-!
# 共通複素模型での整数像と法 2 の消滅

商束の第 2 次以上の作用は 2 倍になる。階数 6 の逆級数を使い、
一次作用だけで作る積についても第 7 冪から消滅を示す。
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

open H4.CommonField H4.CommonField.Eighth H4.Generic.Cycles.Frame
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T17 H4.FlagTests
open H4.Stacks433.Two.Euler (targetWord targetPolynomial)
open H4.LM.Truncated
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar

variable (τ : Symmetric.F →+* ℂ)

abbrev sub := OnFiber.chern Projective.sixChern
abbrev toTwo := (reduce 2).comp (fromGeneric τ 0)

theorem high_zero (i : ℕ) (hi : 2 ≤ i) (x : CH Gr.fiber 0) :
    toTwo τ (quotientChern sub i x) = 0 := by
  rw [toTwo,AddMonoidHom.comp_apply,quotient_change]
  exact quotient_even τ _ hi _

theorem rank_step (n : ℕ) (x : CH Gr.fiber 0) :
    toTwo τ (rankSix sub (n+1) x) =
      reduce 2 (Q τ 1 (fromGeneric τ 0 (rankSix sub n x))) := by
  have e := congrArg (toTwo τ) (inverse_coeff sub (n+1) (by omega) x)
  rw [map_add,map_sum,map_zero,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (by omega)),Nat.add_sub_cancel] at e
  · rw [show reduce 2 (Q τ 1 (fromGeneric τ 0 (rankSix sub n x))) =
        toTwo τ (quotientChern sub 1 (rankSix sub n x)) from
        congrArg (reduce 2) (quotient_change τ 1 _).symm]
    rw [eq_neg_of_add_eq_zero_left e]
    exact neg_eq_of_add_eq_zero_left (by rw [← two_zsmul]; exact multiple_zero 2 _)
  intro j _ hj
  exact high_zero τ _ (by omega) _

theorem rank_power (n : ℕ) (x : CH Gr.fiber 0) :
    toTwo τ (rankSix sub n x) = reduce 2 ((Q τ 1)^[n] (fromGeneric τ 0 x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank_step,Function.iterate_succ_apply']
    exact Parity.mod_map _ ih

theorem power_vanish (n : ℕ) (hn : 7 ≤ n) (x : CH Gr.fiber 0) :
    reduce 2 ((Q τ 1)^[n] (fromGeneric τ 0 x)) = 0 := by
  rw [← rank_power,rankSix,if_neg (by omega),if_neg (by omega),AddMonoidHom.zero_apply,map_zero]

theorem power_word (n : ℕ) :
    targetWord τ (List.replicate n 0) =
      (Q τ 1)^[n] (fromGeneric τ 0 (prime 0 (genericPoint Gr.fiber))) := by
  have e (z : CH (Target τ) 0) :
      applyList (Q τ) (List.replicate n 0) z = (Q τ 1)^[n] z := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,Function.iterate_succ_apply]
      exact ih _
  rw [targetWord,e,Two.Euler.specialize_unit_fiber]

theorem power_zero (n : ℕ) (hn : 7 ≤ n) :
    reduce 2 (targetWord τ (List.replicate n 0)) = 0 := by
  rw [power_word]
  exact power_vanish τ n hn _

#print axioms rank_step
#print axioms power_zero

theorem word_mod_two {n : ℕ} {x : CH Gr.fiber 0} (h : Word (quotientChern sub) n x) :
    toTwo τ x = 0 ∨ toTwo τ x = reduce 2 (targetWord τ (List.replicate n 0)) := by
  rw [power_word]
  induction h with
  | unit => exact Or.inr rfl
  | @mul d x i hi _ ih =>
    by_cases e : i = 1
    · subst i
      rw [toTwo,AddMonoidHom.comp_apply,quotient_change,Function.iterate_succ_apply']
      rcases ih with hn|he
      · left
        have z : reduce 2 (fromGeneric τ 0 x) = reduce 2 (0 : CH (Target τ) 0) :=
          hn.trans (map_zero _).symm
        exact (Parity.mod_map (Q τ 1) z).trans (by rw [map_zero,map_zero])
      exact Or.inr (Parity.mod_map (Q τ 1) he)
    exact Or.inl (high_zero τ i (by omega) x)

/-- 任意の通常類は共通模型に移すと法 2 で一次作用の冪の整数倍になる。 -/
theorem cyclic {n : ℕ} {x : CH Gr.fiber 0} (hx : x ∈ degree Gr.fiber 0 n) :
    ∃ k : ℤ, toTwo τ x = k • reduce 2 (targetWord τ (List.replicate n 0)) := by
  let c := reduce 2 (targetWord τ (List.replicate n 0))
  have le : words (quotientChern sub) n ≤ (AddSubgroup.zmultiples c).comap (toTwo τ) := by
    apply (AddSubgroup.closure_le _).mpr
    intro y h
    change toTwo τ y ∈ AddSubgroup.zmultiples c
    rcases word_mod_two τ (show Word (quotientChern sub) n y from h) with e|e
    · rw [e]; exact AddSubgroup.zero_mem _
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1,by rw [one_zsmul]; exact e.symm⟩
  obtain ⟨k,h⟩ := AddSubgroup.mem_zmultiples_iff.mp (le (Projective.six_generated n hx))
  exact ⟨k,h.symm⟩

theorem degree_vanish {n : ℕ} (hn : 7 ≤ n) {x : CH Gr.fiber 0}
    (hx : x ∈ degree Gr.fiber 0 n) : fromGeneric τ 2 (reduce 2 x) = 0 := by
  obtain ⟨k,h⟩ := cyclic τ hx
  rw [power_zero τ n hn,smul_zero] at h
  rw [Two.Euler.reduce_specialize]
  exact h

theorem degree_half {n : ℕ} (hn : 7 ≤ n) {x : CH Gr.fiber 0}
    (hx : x ∈ degree Gr.fiber 0 n) :
    ∃ y ∈ degree (Target τ) 0 n, fromGeneric τ 0 x = (2 : ℤ) • y := by
  have z := degree_vanish τ hn hx
  rw [Two.Euler.reduce_specialize] at z
  exact (reduce_exact_degree (grading τ) _ _ (Sweeps.fromGeneric_degree hx)).mp z

theorem ordinary_half {n : ℕ} (hn : 7 ≤ n) {x : GrNumbers.G}
    (hx : x ∈ degree Gr.scheme 0 n) :
    ∃ y ∈ degree (Target τ) 0 n, specializeGr τ x = (2 : ℤ) • y :=
  degree_half τ hn (Sweeps.restrict_degree hx)

/-- 余次元 8 では任意の整数値の加法写像で偶数になる。 -/
theorem eighth_even (f : CH (Target τ) 0 →+ ℤ) {x : GrNumbers.G}
    (hx : x ∈ degree Gr.scheme 0 8) : 2 ∣ f (specializeGr τ x) := by
  obtain ⟨y,_,e⟩ := ordinary_half τ (by decide) hx
  rw [e,map_zsmul,zsmul_eq_mul,Int.cast_id]
  exact dvd_mul_right _ _

#print axioms word_mod_two
#print axioms cyclic
#check degree_vanish
#print axioms degree_vanish
#print axioms degree_half
#print axioms eighth_even

theorem test_iff (f : CH (Target τ) 0 →+ ℤ) (n : ℕ) :
    (∀ x ∈ degree Gr.scheme 0 n, 2 ∣ f (specializeGr τ x)) ↔
      2 ∣ f (targetWord τ (List.replicate n 0)) := by
  constructor
  · intro h
    rw [← Two.Universal.specialize_word]
    apply h
    have u := Two.listWord_degree Two.Universal.U (List.replicate n 0)
    simpa using u
  intro h x hx
  obtain ⟨k,e⟩ := cyclic τ (Sweeps.restrict_degree hx)
  change reduce 2 (specializeGr τ x) = _ at e
  rw [← map_zsmul,← sub_eq_zero,← map_sub,reduce_exact] at e
  obtain ⟨y,hy⟩ := e
  rw [sub_eq_iff_eq_add.mp hy,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,
    Int.cast_id,Int.cast_id]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

/-- 任意の試験表では二つの整数の偶性が必要十分になる。 -/
theorem even_iff (b : Direct.Tests (Target τ)) :
    EvenReads b ↔
      2 ∣ extract b.D b.word 0 (targetWord τ [0,0]) ∧
      2 ∣ extract b.D b.word 2 (targetWord τ [0,0,0,0,0]) := by
  constructor
  · intro h
    exact ⟨(test_iff τ _ 2).mp (h 0 (by decide)),(test_iff τ _ 5).mp (h 2 (by decide))⟩
  rintro ⟨h₂,h₅⟩ i (rfl|rfl|rfl) x hx
  · exact (test_iff τ _ 2).mpr h₂ x hx
  · exact (test_iff τ _ 5).mpr h₅ x hx
  exact eighth_even τ (extract b.D b.word 8) hx

theorem normalized_even {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    (S : Sweeps τ (normalized τ E)) : EvenReads S.moments.tests :=
  Eighth.even_of_line (line_of_cut S (even_cut τ))

theorem top_half {x : CH Gr.fiber 8} (hx : x ∈ Corrected.chow Gr.fiber 8) :
    ∃ y ∈ degree (Target τ) 0 8, fromGeneric τ 8 x = (2 : ℤ) • reduce 8 y := by
  obtain ⟨z,hz,rfl⟩ := Gr.chow_onto 8 hx
  obtain ⟨y,hy,e⟩ := ordinary_half τ (by decide) hz
  refine ⟨_,hy,?_⟩
  change fromGeneric τ 8 (GrNumbers.toFiber z) = _
  rw [specialize_reduce,e,map_zsmul]

theorem linear_half {x : Carrier Gr.fiber} (h : x ∈ Two.fiberGroup.M 5) :
    ∃ y ∈ degree (Target τ) 0 8, fromGeneric τ 8 x.2.1 = (2 : ℤ) • reduce 8 y :=
  top_half τ (Two.small_linear_mem 5 h)

theorem quadratic_half {x : Carrier Gr.fiber} (h : x ∈ Two.fiberGroup.M 2) :
    ∃ y ∈ degree (Target τ) 0 8, fromGeneric τ 8 x.2.2 = (2 : ℤ) • reduce 8 y :=
  top_half τ (Two.small_quadratic_mem 2 h)

#print axioms even_iff
#print axioms normalized_even
#print axioms linear_half
#print axioms quadratic_half

end H4.Stacks433.Eighth.ComplexModel
end
