import H4SeedGrEuler

/-!
# 六段の生成に対する法 2 の判定

閉部分束上の積の像は、指定した Euler 類に等しい必要がない。
次数の合う積の和で法 2 の像を表せればよい。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Parity
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

local instance noethP : AlgebraicGeometry.IsNoetherian P := noeth fieldMap

variable {X Y : Scheme.{0}} {i : I} {a : Level i.val} (z : StageOver a)
    (hi : i.val < 6) (u : Op P)

abbrev products (u : Op P) := words (rankSix (chern u))

theorem products_degree (d : ℕ) : products u d ≤ degree P 0 d := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change Word (rankSix (chern u)) d x at hx
  induction hx with
  | unit => exact ⟨_,single_hom (by rw [Curve.generic_height,Nat.cast_zero]),rfl⟩
  | @mul n x j hj w ih =>
    by_cases h : j ≤ 6
    · rw [rankSix,if_neg hj.ne',if_pos h]
      exact Weight.shift_mem _ _ _ _ _ ih
    · rw [rankSix,if_neg hj.ne',if_neg h]
      exact AddSubgroup.zero_mem _

theorem quotient_words (d : ℕ) : products u d ≤ words (quotientChern (chern u)) d := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change Word (rankSix (chern u)) d x at hx
  induction hx with
  | unit => exact AddSubgroup.subset_closure Word.unit
  | mul j _ _ ih => exact subbundle_mem ih j

/-- 同次な引き戻しと各次数の全射性。零切断は使わない。 -/
def Onto (f : CH P 0 →+ CH X 0) : Prop :=
  (∀ {d x}, x ∈ degree P 0 d → f x ∈ degree X 0 d) ∧
  ∀ {d y}, y ∈ degree X 0 d → ∃ x ∈ degree P 0 d, f x = y

theorem next_onto (prev : Onto z.ρ) : Onto (nextPull z hi) := by
  constructor
  · intro d x hx
    obtain ⟨c,hc,e⟩ := total_degree z (prev.1 hx) hi
    refine ⟨onOpen (j i z) c,?_,?_⟩
    · intro y hy
      rw [← flat_preimmersion_height (j i z) y]
      exact hc _ hy
    · exact congrArg (openChow (j i z) 0) e
  · intro d y hy
    obtain ⟨v,hv,rfl⟩ := open_onto (j i z) hy
    obtain ⟨b,hb,rfl⟩ := total_onto z hv hi
    obtain ⟨x,hx,rfl⟩ := prev.2 hb
    exact ⟨x,hx,rfl⟩

theorem stage_surj (n : ℕ) (hn : n ≤ 6) : Onto (stage n hn).ρ :=
  ⟨fun h => stage_degree n hn h,fun h => stage_onto n hn h⟩

def image (u : Op P) (d : ℕ) (f : CH P 0 →+ CH X 0) :=
  (products u d).map ((reduce 2).comp f)

abbrev push (i : I) {a : Level i.val} (z : StageOver a) :=
  (closedPush (b i z) 0).comp ((rankSub z).pull.comp z.ρ)

abbrev ambientPull (i : I) {a : Level i.val} (z : StageOver a) (hi : i.val < 6) :=
  (rankTotal z hi).pull.comp z.ρ

/-- 束への引き戻しの核が、法 2 で既知の積の像に入ればよい。 -/
def Kernel (z : StageOver a) (hi : i.val < 6) (u : Op P) : Prop :=
  ∀ d, 0 < d → d ≤ 8 → ∀ y ∈ degree z.Y 0 d,
    reduce 2 ((rankTotal z hi).pull y) = 0 → reduce 2 y ∈ image u d z.ρ

/-- 部分束への押し出しは基本類から始まる積にのみ適用する。 -/
def Boundary (z : StageOver a) (hi : i.val < 6) (u : Op P) : Prop :=
  ∀ n, n + codim i ≤ 8 → ∀ x, Word (rankSix (chern u)) n x →
    reduce 2 (push i z x) ∈ image u (n + codim i) (ambientPull i z hi)

def Tests (u : Op P) : Prop :=
  ∀ (i : I) (hi : i.val < 6),
    Kernel (i:=i) (stage i.val hi.le) hi u ∧ Boundary (i:=i) (stage i.val hi.le) hi u

theorem mod_map (l : CH X 0 →+ CH Y 0) {x y : CH X 0}
    (h : reduce 2 x = reduce 2 y) : reduce 2 (l x) = reduce 2 (l y) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,reduce_exact]
  obtain ⟨v,hv⟩ := (reduce_exact 2 (x-y)).mp (by rw [map_sub,h,sub_self])
  exact ⟨l v,by rw [hv,map_zsmul]⟩

/-- 法 2 の生成を三度適用し、法 8 の生成へ戻す。 -/
theorem lift_eight (d : ℕ) (span : ∀ x ∈ degree P 0 d,
    reduce 2 x ∈ (products u d).map (reduce 2)) :
    chow P d ≤ (words (quotientChern (chern u)) d).map (reduce 8) := by
  have half (x : CH P 0) (hx : x ∈ degree P 0 d) :
      ∃ y ∈ products u d, ∃ t ∈ degree P 0 d, x = y + (2 : ℤ) • t := by
    obtain ⟨y,hy,ey⟩ := span x hx
    have hm := (degree P 0 d).sub_mem hx (products_degree u d hy)
    obtain ⟨t,ht,e⟩ := (reduce_exact_degree uniform 2 _ hm).mp (by rw [map_sub,ey,sub_self])
    exact ⟨y,hy,t,ht,by rw [← e,add_sub_cancel]⟩
  rw [Low.chow_eq fieldMap]
  rintro _ ⟨c,hc,rfl⟩
  let x := cl 0 c
  obtain ⟨a,ha,b,hb,h⟩ := half x ⟨c,hc,rfl⟩
  obtain ⟨e,he,f,hf,h'⟩ := half b hb
  obtain ⟨g,hg,t,_,h''⟩ := half f hf
  let y := a + (2 : ℤ) • e + (4 : ℤ) • g
  have hy : y ∈ products u d := (products u d).add_mem
    ((products u d).add_mem ha ((products u d).zsmul_mem he _)) ((products u d).zsmul_mem hg _)
  refine ⟨y,quotient_words u d hy,?_⟩
  change reduce 8 y = reduce 8 x
  symm
  rw [← sub_eq_zero,← map_sub,reduce_exact]
  refine ⟨t,?_⟩
  rw [h,h',h'']
  unfold y
  abel

#print axioms stage_surj
#print axioms lift_eight
end H4.Work.T05.OnFiber.Parity
end
