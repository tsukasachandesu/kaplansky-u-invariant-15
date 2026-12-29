import H4SeedHigh

/-!
# 初期体上の通常の Chow 群の生成元

次数 9 までの斉次性を後半の各段から取り出す。
余次元 2 では c₁², c₂ の二つ、余次元 8 では高次類を含む積だけでよい。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
namespace H4.Generic.Cycles.Frame
open Product
variable {P : Scheme.{0}} [IsIntegral P] {Q : Op P} {d : ℕ} {x : CH P 0}

theorem Higher.word (h : Higher Q d x) : Word Q d x := by
  induction h with
  | hit i hi w => exact .mul i (by omega) w
  | first _ ih => exact .mul 1 (by decide) ih

theorem Word.zero (h : Word Q d x) (e : d = 0) : x = prime 0 (genericPoint P) := by
  cases h with
  | unit => rfl
  | mul => omega

theorem Word.one (h : Word Q d x) (e : d = 1) : x = Q 1 (prime 0 (genericPoint P)) := by
  cases h with
  | unit => omega
  | @mul n z i hi w => rw [w.zero (by omega),show i = 1 by omega]

theorem Word.two (h : Word Q d x) (e : d = 2) :
    x = Q 1 (Q 1 (prime 0 (genericPoint P))) ∨ x = Q 2 (prime 0 (genericPoint P)) := by
  cases h with
  | unit => omega
  | @mul n z i hi w =>
    by_cases h : i = 1
    · left; rw [w.one (by omega),h]
    · right; rw [w.zero (by omega),show i = 2 by omega]

theorem words_two (Q : Op P) :
    words Q 2 = AddSubgroup.zmultiples (Q 1 (Q 1 (prime 0 (genericPoint P)))) ⊔
      AddSubgroup.zmultiples (Q 2 (prime 0 (genericPoint P))) := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    intro z hz
    rcases Word.two hz rfl with rfl | rfl
    · exact (le_sup_left : AddSubgroup.zmultiples _ ≤ _ ⊔ _) (AddSubgroup.mem_zmultiples _)
    · exact (le_sup_right : AddSubgroup.zmultiples _ ≤ _ ⊔ _) (AddSubgroup.mem_zmultiples _)
  · refine sup_le (AddSubgroup.zmultiples_le.mpr ?_) (AddSubgroup.zmultiples_le.mpr ?_)
    · exact AddSubgroup.subset_closure (Word.mul 1 (by decide) (.mul 1 (by decide) .unit))
    · exact AddSubgroup.subset_closure (Word.mul 2 (by decide) .unit)

end H4.Generic.Cycles.Frame

namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.LM.Corrected Product
variable {P X : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of K₀)} {D : Planes p}
  {s : Stage X P} {ρ : CH P 0 →+ CH X 0} {U Q : Op P}

theorem Chain.word_degree (a : Chain D U Q 15 s ρ)
    {d : ℕ} {z : CH P 0} (hz : Word Q d z) (hd : d ≤ 9) : z ∈ degree P 0 d := by
  induction hz with
  | unit =>
    exact ⟨_,Low.single_hom (k := 0) (by rw [Nat.cast_zero]; exact Curve.generic_height),rfl⟩
  | @mul n x i hi w ih =>
    let j : I := ⟨15-i,by omega⟩
    have h := a.gradedAt j j.isLt n x (ih (by omega))
    have hj : ¬j.val < 6 := by dsimp [j]; omega
    have e : codim j = i := by rw [codim,if_neg hj]; dsimp [j]; omega
    rwa [action,if_neg hj,e] at h

theorem Chain.small (a : Chain D U Q 15 s ρ) (wh : Whitney U Q)
    (d : ℕ) (hd : d ≤ 9) : degree P 0 d = words Q d :=
  le_antisymm (a.generation wh d)
    ((AddSubgroup.closure_le _).mpr fun _ hz => a.word_degree hz hd)

theorem Chain.chow_two (a : Chain D U Q 15 s ρ) (wh : Whitney U Q)
    {x : CH P 0} :
    x ∈ degree P 0 2 ↔ ∃ m n : ℤ,
      m • Q 1 (Q 1 (prime 0 (genericPoint P))) + n • Q 2 (prime 0 (genericPoint P)) = x := by
  rw [a.small wh 2 (by decide),words_two,AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact ⟨m,n,rfl⟩
  · rintro ⟨m,n,rfl⟩
    exact ⟨_,AddSubgroup.mem_zmultiples_iff.mpr ⟨m,rfl⟩,
      _,AddSubgroup.mem_zmultiples_iff.mpr ⟨n,rfl⟩,rfl⟩

theorem Chain.chow_eight (a : Chain D (rankSix U) (quotientChern U) 15 s ρ) :
    degree P 0 8 = higher (quotientChern U) 8 :=
  le_antisymm (a.high_generation 8 (by decide))
    ((AddSubgroup.closure_le _).mpr fun _ hz => a.word_degree (Higher.word hz) (by decide))

#print axioms Chain.chow_two
#print axioms Chain.chow_eight
end H4.Generic.Cycles.Diagonal
end
