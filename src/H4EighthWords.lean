import H4EighthSpan
import H4SeedGraded
import H4Work05Parity

/-! # 商束の積を共通模型上で読む

普通の Gr と一般ファイバーの両方に適用する。試験束へ移した後の一因子の
法 2 の比較だけを使う。一次作用だけの積は余次元 2,5 では別の列となり、
余次元 8 では逆級数の恒等式で消去できる。
-/
noncomputable section
open AlgebraicGeometry TopologicalSpace Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.FlagTests
open H4.Work.T05.Weight H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
namespace H4.CommonField.Eighth.Sweeps
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
attribute [local instance] integral_model model_noetherian
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {X : Scheme.{0}} [IsIntegral X] {c : Op X}
    {ρ : CH X 0 →+ CH (Target τ) 0}

/-- 試験束に移した後に、重み 8 以下の積で一因子ずつ法 2 で比較する。
第 8 次の入力も基本類に対する同じ合同式である。 -/
def WordStep (Q : Op X) (ρ : CH X 0 →+ CH (Target τ) 0) (S : Sweeps τ E) : Prop :=
  ∀ a b (h : Shape a b), let B := S.row a b h
    ∀ n p : ℕ, n+(p+1) ≤ 8 → ∀ x, Word Q n x →
      reduce 2 (B.move (ρ (Q (p+1) x))) =
        reduce 2 (fiberC B.qp B.π B.line (p+1) (B.move (ρ x)))

theorem word_degree
    (f : ∀ j, 0 < j → j ≤ 6 → ∀ d x, x ∈ degree X 0 d → c j x ∈ degree X 0 (d+j))
    {n x} (w : Word (quotientChern c) n x) : x ∈ degree X 0 n := by
  induction w with
  | unit => exact ⟨_,Low.single_hom (k:=0) (by rw [Nat.cast_zero]; exact Curve.generic_height),rfl⟩
  | mul i _ _ ih => exact inverse_closed (degree X 0) f i _ _ ih

/-- 係数 wt は正次数ですべて偶数。第 8 次にも同じ計算を適用できる。 -/
theorem testedC_mod_two {Y : Scheme.{0}} (H K D : AddMonoid.End (CH Y 0))
    (p : ℕ) (hp : 0 < p) (x : CH Y 0) :
    reduce 2 (testedC H K D (p+1) x) = 0 := by
  have base (n : ℕ) (hn : 0 < n) : reduce 2 (baseC H K n x) = 0 := by
    let ev : AddMonoid.End (CH Y 0) →+ CH Y 0 := AddMonoidHom.mk' (fun f => f x) (by intros; rfl)
    change reduce 2 (ev (∑ j ∈ Finset.range (n+1), wt n j • (H^(n-j) * K^j))) = 0
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have even : 2 ∣ wt n j := by rw [wt,if_neg hn.ne']; split <;> decide
    obtain ⟨v,e⟩ := even
    rw [map_zsmul,e,mul_smul]
    exact (reduce_exact 2 _).mpr ⟨_,rfl⟩
  change reduce 2 (baseC H K (p+1) x + D (baseC H K p x)) = 0
  obtain ⟨v,hv⟩ := (reduce_exact 2 _).mp (base p hp)
  rw [map_add,base _ (by omega),zero_add,hv,map_zsmul]
  exact (reduce_exact 2 _).mpr ⟨_,rfl⟩

/-- 三角行列での消去は整数線形。各行の補正項は既に偶数である。 -/
private theorem even_read {d : ℕ} {x : CH (Target τ) 0}
    (hx : x ∈ degree (Target τ) 0 d)
    (eq : ∀ a b (h : Shape a b), reduce 2 ((S.row a b h).move x) = 0)
    (i : Fin 20) :
    2 ∣ extract S.moments.tests.D S.moments.tests.word i x := by
  rw [extract_apply]
  apply Finset.dvd_sum
  intro j _
  apply dvd_mul_of_dvd_right
  let r := (index j).2.2
  let A := S.R (index j).1 (index j).2.1
  have e : 2 ∣ A r x := by
    have u : Used (index j).1 (index j).2.1 r := ⟨j,rfl,rfl,le_rfl⟩
    unfold A
    rw [R,dif_pos u]
    unfold Trial.measure
    simp only [AddMonoidHom.comp_apply,project_on_degree _ _ _ hx]
    split
    · obtain ⟨v,hv⟩ := (reduce_exact 2 _).mp (eq _ _ (shape_used _ _ _ u))
      rw [hv,map_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_id]
      exact dvd_mul_right _ _
    · simp
  let f := ![A 0,A 1 - (2:ℤ) • A 0,A 2 - (2:ℤ) • A 1 + (2:ℤ) • A 0]
  change 2 ∣ f r x
  suffices ∀ k : Fin 3, 2 ∣ A k x → 2 ∣ f k x from this r e
  intro k hk
  fin_cases k
  · exact hk
  · change 2 ∣ A 1 x - (2:ℤ) • A 0 x
    exact dvd_sub hk (by simp)
  · change 2 ∣ A 2 x - (2:ℤ) • A 1 x + (2:ℤ) • A 0 x
    exact dvd_add (dvd_sub hk (by simp)) (by simp)

variable (s : WordStep (quotientChern c) ρ S)
    (unit : ρ (prime 0 (genericPoint X)) = prime 0 (genericPoint (Target τ)))
    (deg : ∀ {d x}, Word (quotientChern c) d x → ρ x ∈ degree (Target τ) 0 d)

include s in
private theorem WordStep.high {d x} (w : Higher (quotientChern c) d x) (hd : d ≤ 8) :
    Word (quotientChern c) d x ∧
      ∀ a b (h : Shape a b), reduce 2 ((S.row a b h).move (ρ x)) = 0 := by
  induction w with
  | @hit n y i hi w =>
    refine ⟨Word.mul i (by omega) w,?_⟩
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    intro a b h
    exact (s a b h n p hd y w).trans (testedC_mod_two _ _ _ p (by omega) _)
  | @first n y _ ih =>
    obtain ⟨w,e⟩ := ih (by omega)
    refine ⟨Word.mul 1 (by decide) w,?_⟩
    intro a b h
    refine (s a b h n 0 hd y w).trans ?_
    obtain ⟨z,hz⟩ := (reduce_exact 2 _).mp (e a b h)
    rw [hz,map_zsmul]
    exact (reduce_exact 2 _).mpr ⟨_,rfl⟩

private def firstPower (τ : Symmetric.F →+* ℂ) (E : ℕ → AddMonoid.End (CH (Target τ) 0))
    (n : ℕ) := (shift (grading τ) E 1)^[n] (prime 0 (genericPoint (Target τ)))

include s unit in
private theorem WordStep.split {d x} (w : Word (quotientChern c) d x) (hd : d ≤ 8) :
    Higher (quotientChern c) d x ∨
    (firstPower τ E d ∈ degree (Target τ) 0 d ∧ ∀ a b (h : Shape a b),
      reduce 2 ((S.row a b h).move (ρ x)) = reduce 2 ((S.row a b h).move (firstPower τ E d))) := by
  induction w with
  | unit =>
    rw [unit]
    exact Or.inr ⟨⟨_,Low.single_hom (k:=0) (by rw [Nat.cast_zero]; exact Curve.generic_height),rfl⟩,
      fun _ _ _ => rfl⟩
  | @mul n y i hi w ih =>
    by_cases e : i = 1
    · subst i
      rcases ih (by omega) with h|⟨hy,eq⟩
      · exact Or.inl (.first h)
      have pow : firstPower τ E (n+1) = shift (grading τ) E 1 (firstPower τ E n) :=
        Function.iterate_succ_apply' _ _ _
      rw [pow]
      refine Or.inr ⟨shift_mem _ _ _ _ _ hy,?_⟩
      intro a b h
      have u := (S.row a b h).chernBelow n 0 (by decide) hd _ hy
      rw [if_pos rfl,one_smul] at u
      rw [s a b h n 0 hd _ w,u]
      exact H4.Work.T05.OnFiber.Parity.mod_map _ (eq a b h)
    · exact Or.inl (.hit i (by omega) w)

include s unit deg in
theorem WordStep.even_words (i : Fin 20) (hi : i = 0 ∨ i = 2 ∨ i = 8)
    {x} (gen : x ∈ words (quotientChern c) (index i).1) :
    2 ∣ extract S.moments.tests.D S.moments.tests.word i (ρ x) := by
  let b := S.moments.tests
  let f := extract b.D b.word i
  let L := (AddSubgroup.zmultiples (2 : ℤ)).comap (f.comp ρ)
  have mem (y : CH X 0) : y ∈ L ↔ 2 ∣ f (ρ y) := by
    simp only [L,AddSubgroup.mem_comap,AddMonoidHom.comp_apply,AddSubgroup.mem_zmultiples_iff,
      zsmul_eq_mul,Int.cast_id,dvd_def]
    exact exists_congr fun k => by rw [mul_comm,eq_comm]
  have high (d : ℕ) (hd : d ≤ 8) : higher (quotientChern c) d ≤ L := by
    apply (AddSubgroup.closure_le _).mpr
    intro v hv
    obtain ⟨w,eq⟩ := s.high hv hd
    exact (mem v).mpr (even_read (deg w) eq i)
  have low (d : ℕ) (hd : d = 2 ∨ d = 5) : words (quotientChern c) d ≤ L := by
    apply (AddSubgroup.closure_le _).mpr
    intro v hv
    rcases s.split unit hv (by omega) with h|⟨hp,eq⟩
    · exact high d (by omega) (AddSubgroup.subset_closure h)
    apply (mem v).mpr
    have ez : 2 ∣ f (ρ v - firstPower τ E d) := by
      apply even_read (S:=S) (AddSubgroup.sub_mem _ (deg hv) hp)
      intro a b h
      rw [map_sub,map_sub,eq,sub_self]
    have zero : f (firstPower τ E d) = 0 := by
      rcases hd with rfl|rfl
      · change f (b.word 1) = 0
        exact (extract_column _ _ b.lower i 1).trans (if_neg (by omega))
      · change f (b.word 7) = 0
        exact (extract_column _ _ b.lower i 7).trans (if_neg (by omega))
    rwa [map_sub,zero,sub_zero] at ez
  apply (mem x).mp
  rcases hi with rfl|rfl|rfl
  · exact low 2 (.inl rfl) gen
  · exact low 5 (.inr rfl) gen
  · exact high 8 le_rfl (high_words c 8 (by decide) gen)

#print axioms testedC_mod_two
#print axioms WordStep.even_words
end H4.CommonField.Eighth.Sweeps
end
