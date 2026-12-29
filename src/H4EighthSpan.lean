import H4EighthParity

/-! # 普通の Gr の法 2 の生成から初期表を作る

高次の Chern 作用について、右側のサイクルの分割ごとの計算は不要。
試験束上で既に証明した係数 2 の公式を使う。生成条件には一般ファイバー
で消える類と 2 倍の類も入れてよい。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Kaplansky
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM.Truncated H4.FlagTests H4.Work.T05.Weight
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.GrNumbers H4.Work.T10 H4.Work.T17
namespace H4.CommonField.Eighth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
attribute [local instance] integral_model model_noetherian

variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    (U : ℕ → AddMonoid.End G)

def grGenerators : Set G := {x | (∃ j, grWord U j = x) ∨
    (∃ (n p : ℕ) (y : Gr.scheme), 0 < p ∧ p < 7 ∧ n+(p+1) ≤ 8 ∧
      Order.coheight y = n ∧ shift grGrading U (p+1) (prime 0 y) = x) ∨
    (∃ y : G, (2 : ℤ) • y = x) ∨ toFiber x = 0}

def GrSpan : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 5 ∨ d = 8 →
    degree Gr.scheme 0 d ≤ AddSubgroup.closure (grGenerators U)

namespace Sweeps
variable {U} {S : Sweeps τ E}

/-- 右側が任意の素サイクルでも、全行の試験値で 2 倍公式が成立する。 -/
theorem Step.double (s : Step U S) (n p : ℕ) (hp : 0 < p) (lt : p < 7)
    (bound : n+(p+1) ≤ 8) (y : Gr.scheme) (hy : Order.coheight y = n) (i : Fin 20) :
    (sample S.moments.tests i (shift grGrading U (p+1) (prime 0 y)) : ZMod 8) =
      2 * Direct.read S.moments.tests i
        (reduce 8 (shift (grading τ) E (p+1) (specializeGr τ (prime 0 y)))) := by
  have mem : prime 0 y ∈ degree Gr.scheme 0 n := ⟨_,Low.single_hom hy,rfl⟩
  have mem' := specialize_degree τ n mem
  let x := specializeGr τ (shift grGrading U (p+1) (prime 0 y))
  let z := shift (grading τ) E (p+1) (specializeGr τ (prime 0 y))
  have hx : x ∈ degree (Target τ) 0 (n+(p+1)) :=
    specialize_degree τ _ (shift_mem _ _ _ _ _ mem)
  have hz : (2 : ℤ) • z ∈ degree (Target τ) 0 (n+(p+1)) :=
    AddSubgroup.zsmul_mem _ (shift_mem _ _ _ _ _ mem') _
  rw [← sample_cast,specialize_reduce]
  have eq : Direct.read S.moments.tests i (reduce 8 x) =
      Direct.read S.moments.tests i (reduce 8 ((2 : ℤ) • z)) := by
    apply S.read_equal
    intro j r hr
    have u : Used (index j).1 (index j).2.1 r := ⟨j,rfl,rfl,hr⟩
    rw [R,dif_pos u]
    let B := S.row _ _ (shape_used _ _ _ u)
    have same : B.move x = B.move ((2 : ℤ) • z) := by
      have e := B.chernBelow n p lt bound _ mem'
      rw [if_neg hp.ne'] at e
      exact (s _ _ _ n p bound y hy).trans e.symm
    unfold Trial.measure
    simp only [AddMonoidHom.comp_apply,project_on_degree _ _ _ hx,project_on_degree _ _ _ hz]
    split
    · rw [same]
    · rfl
  rw [map_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_ofNat] at eq
  exact eq

def evenSubgroup (b : Direct.Tests (Target τ)) (i : Fin 20) : AddSubgroup G :=
  let a := sample b i
  {
    carrier := {v | 2 ∣ a v}
    zero_mem' := by simp
    add_mem' := by
      intro u v hu hv
      change 2 ∣ a (u+v)
      rw [map_add]
      exact dvd_add hu hv
    neg_mem' := by
      intro v hv
      change 2 ∣ a (-v)
      rw [map_neg]
      exact dvd_neg.mpr hv }

theorem Step.even_on_span (s : Step U S) (i : Fin 20) (hi : i = 0 ∨ i = 2 ∨ i = 8) :
    AddSubgroup.closure (grGenerators U) ≤ evenSubgroup S.moments.tests i := by
    apply (AddSubgroup.closure_le _).mpr
    intro v hv
    change 2 ∣ sample S.moments.tests i v
    apply even_of_four
    rcases hv with ⟨j,rfl⟩ | ⟨n,p,y,hp,lt,bound,hy,rfl⟩ | ⟨y,rfl⟩ | hz
    · rw [← sample_cast,s.read_word,map_zsmul,read_col]
      by_cases h : i = j
      · subst j
        rw [if_pos rfl]
        rcases hi with rfl|rfl|rfl <;> decide
      · simp [h]
    · rw [s.double n p hp lt bound y hy,← mul_assoc,show (4 : ZMod 8)*2 = 0 by decide,zero_mul]
    · rw [map_zsmul,zsmul_eq_mul,Int.cast_id,Int.cast_mul,Int.cast_ofNat,← mul_assoc,
        show (4 : ZMod 8)*2 = 0 by decide,zero_mul]
    · rw [← sample_cast,hz,map_zero,map_zero,mul_zero]

theorem Step.even (s : Step U S) (span : GrSpan U) : EvenReads S.moments.tests := by
  intro i hi x hx
  exact s.even_on_span i hi (span _ (by rcases hi with rfl|rfl|rfl <;> decide) hx)

theorem Step.fifteen (s : Step U S) (span : GrSpan U)
    (terms : ∀ {F : Type} [Field F] (g : K₀ →+* F), Terms (Family.proj g))
    (two : TwoTests (readTests _ (s.even span)) (terms (RingHom.id K₀)))
    (five : FiveTest (readTests _ (s.even span)) (terms (RingHom.id K₀)))
    (pres : Preservation @terms S.moments.tests) : KaplanskyUInvariant.IsUInvariant 15 :=
  S.fifteen_of_table @terms _ (read_table _ (s.even span)) two five pres

#print axioms Step.double
#print axioms Step.even
#print axioms Step.fifteen
end Sweeps
end H4.CommonField.Eighth
end
