import H4LogIdeals

/-!
# 零点と極の同時主化から対数的解消へ

BSD.Plate.Resolve.Stage.mon に合わせ、同じ有限個の壁に二組の指数を付ける。
滑らかな壁が非連結の場合は既約成分のリストを使う。分数 a/b の分子と
分母に共通因子があってもよい。局所環でのイデアルの積の等式を使い、
一般点でだけ b を消去する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
namespace H4.LM.LogModel
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {W : Source p}

theorem fiberIdeal_append (A B : List (Prime W)) (y : W.Y) :
    fiberIdeal (A ++ B) y = fiberIdeal A y * fiberIdeal B y := by
  simp [fiberIdeal]

private theorem copies (D : List (Prime W)) (n : ℕ) :
    ∃ A : List (Prime W), ∀ y, fiberIdeal A y = fiberIdeal D y ^ n := by
  induction n with
  | zero => exact ⟨[],fun y => by simp [fiberIdeal]⟩
  | succ n ih =>
    obtain ⟨A,h⟩ := ih
    exact ⟨A ++ D,fun y => by rw [fiberIdeal_append,h,pow_succ]⟩

/-- 指数は点によらないので、全ての茎で同じリストが使える。 -/
theorem expand_walls (D : ℕ → List (Prime W)) (s : Finset ℕ) (w : ℕ → ℕ) :
    ∃ A : List (Prime W), ∀ y, fiberIdeal A y = ∏ i ∈ s, fiberIdeal (D i) y ^ w i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],fun y => by simp [fiberIdeal]⟩
  | @insert i s hi ih =>
    obtain ⟨A,hA⟩ := copies (D i) (w i)
    obtain ⟨B,hB⟩ := ih
    exact ⟨A ++ B,fun y => by rw [fiberIdeal_append,hA,hB,Finset.prod_insert hi]⟩

/-- 比が u であることを、まだ主化されていない二つのイデアルにも使える形で書く。 -/
def RatioAt (u : (LocalRing (genericPoint W.Y))ˣ) (y : W.Y)
    (I J : Ideal (LocalRing y)) : Prop :=
  ∃ a b : LocalRing y, atGeneric y b ≠ 0 ∧ atGeneric y a = u.val * atGeneric y b ∧
    I * Ideal.span {b} = J * Ideal.span {a}

theorem localFibers_of_ratio {u : (LocalRing (genericPoint W.Y))ˣ} {A B : List (Prime W)}
    (h : ∀ y : W.Y, RatioAt (W := W) u y (fiberIdeal A y) (fiberIdeal B y)) :
    LocalFibers u A B := by
  intro y
  obtain ⟨a,b,hb,ha,e⟩ := h y
  rw [fiberIdeal_eq,fiberIdeal_eq,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton] at e
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp e
  refine ⟨equations A y * v.val,equations B y,?_,?_,fiberIdeal_eq ..⟩
  · apply mul_right_cancel₀ hb
    rw [← map_mul,mul_right_comm, hv, map_mul, ha]
    ac_rfl
  · rw [fiberIdeal_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨v,rfl⟩

/-- 各壁の成分分解と、二つの引き戻しイデアルの等式から元の H4 の入力を得る。 -/
theorem principalization_of_walls
    (h : ∀ (x : P) (u : (LocalRing x)ˣ), ∃ (Y : Source p) (e : Y.image = x),
      birational Y ∧ ∃ (D : ℕ → List (Prime Y)) (s : Finset ℕ) (m n : ℕ → ℕ),
        ∀ y : Y.Y, RatioAt (W := Y) (pullFunction Y (e.symm ▸ u)) y
          (∏ i ∈ s, fiberIdeal (D i) y ^ m i) (∏ i ∈ s, fiberIdeal (D i) y ^ n i)) :
    Principalization p := by
  intro x u
  obtain ⟨Y,e,hy,D,s,m,n,he⟩ := h x u
  obtain ⟨A,hA⟩ := expand_walls D s m
  obtain ⟨B,hB⟩ := expand_walls D s n
  exact ⟨Y,e,hy,A,B,localFibers_of_ratio fun y => by rw [hA,hB]; exact he y⟩

#check @principalization_of_walls
#print axioms principalization_of_walls
end H4.LM.LogModel
end
