import H4Work09SplitTower
import H4Work10CoordinatesIntegral
import H4Work10CoordinatesInitial
import H4FlagTests
import H4FlagTestChow

/-!
# 整数の交点次数で初期値を読む

余次元 2, 5, 8 の 2+6+12 列を順に並べる。異なる余次元の交点次数は零。
右上の成分は自由。通常の Chow 群の基底や全生成元に対する制限の式は使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Kaplansky Kap15 Kap15.LowFlag
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Initial H4.LM H4.LM.Corrected H4.LM.Truncated H4.LM.IAS
open H4.Work.T10
open H4.FlagTests H4.Work.T09.Seed
namespace H4.Work.T09.Direct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

section MatrixRead
variable {P T Y : Scheme.{0}}

/-- 順序は OpenAIFlagMoments.md に記載。-/
structure Tests (T : Scheme.{0}) where
  D : Fin 20 → CH T 0 →+ ℤ
  word : Fin 20 → CH T 0
  lower : ∀ i j, j ≤ i → D i (word j) = if i = j then 1 else 0

/-- 余次元と長さ。第三成分は同じ長さでの位置。 -/
def index : Fin 20 → ℕ × ℕ × Fin 3 :=
  ![(2,1,0),(2,2,0),
    (5,1,0),(5,2,0),(5,2,1),(5,3,0),(5,4,0),(5,5,0),
    (8,1,0),(8,2,0),(8,2,1),(8,2,2),(8,3,0),(8,3,1),(8,3,2),
    (8,4,0),(8,4,1),(8,5,0),(8,5,1),(8,6,0)]

/-- 同長のときの h^a k^b の係数。左上から必要な大きさだけ使う。 -/
def lead : Matrix (Fin 3) (Fin 3) ℤ := !![1,1,1; 2,3,4; 2,4,7]

/-- R m L k は P^(m-L-k) × P^k で測る。未使用の引数には 0 を取れる。 -/
structure Moments (T : Scheme.{0}) where
  R : ℕ → ℕ → Fin 3 → CH T 0 →+ ℤ
  word : Fin 20 → CH T 0
  short : ∀ i j : Fin 20, (index j).1 ≠ (index i).1 ∨ (index j).2.1 < (index i).2.1 →
    ∀ k ≤ (index i).2.2, R (index i).1 (index i).2.1 k (word j) = 0
  top : ∀ i j : Fin 20, (index j).1 = (index i).1 → (index j).2.1 = (index i).2.1 →
    ∀ k ≤ (index i).2.2, R (index i).1 (index i).2.1 k (word j) = lead k (index j).2.2

private theorem sorted_index : ∀ i j : Fin 20, j ≤ i →
    (index j).1 ≠ (index i).1 ∨ (index j).2.1 < (index i).2.1 ∨
    ((index j).2.1 = (index i).2.1 ∧ (index j).2.2 ≤ (index i).2.2 ∧
      ((index i).2.2 = (index j).2.2 ↔ i = j)) := by
  set_option maxRecDepth 4096 in decide

private def adjust {A : Type*} [AddCommGroup A] (p : Fin 3) (v : Fin 3 → A) : A :=
  ![v 0, v 1 - (2:ℤ) • v 0, v 2 - (2:ℤ) • v 1 + (2:ℤ) • v 0] p

private theorem adjust_eq (p : Fin 3) (R : Fin 3 → CH T 0 →+ ℤ) (x : CH T 0)
    (v : Fin 3 → ℤ) (h : ∀ k ≤ p, R k x = v k) :
    adjust p R x = adjust p v := by
  fin_cases p
  · exact h 0 le_rfl
  · change R 1 x - (2:ℤ) • R 0 x = v 1 - (2:ℤ) • v 0
    rw [h 1 (by decide), h 0 (by decide)]
  · change R 2 x - (2:ℤ) • R 1 x + (2:ℤ) • R 0 x =
      v 2 - (2:ℤ) • v 1 + (2:ℤ) • v 0
    rw [h 2 (by decide), h 1 (by decide), h 0 (by decide)]

/-- 低次の消滅と最高次だけを使い、長い列に対する値を指定しない。 -/
def Moments.tests (M : Moments T) : Tests T where
  D i := adjust (index i).2.2 (M.R (index i).1 (index i).2.1)
  word := M.word
  lower := by
    intro i j le
    by_cases hs : (index j).1 ≠ (index i).1 ∨ (index j).2.1 < (index i).2.1
    · have ne : i ≠ j := by rintro rfl; simp at hs
      rw [adjust_eq _ _ _ (fun _ => 0) (M.short i j hs), if_neg ne]
      exact (show ∀ p : Fin 3, adjust p (fun _ => (0:ℤ)) = 0 by decide) _
    · obtain ⟨hm, hl⟩ := not_or.mp hs
      obtain ⟨eq, hp, he⟩ := ((sorted_index i j le).resolve_left hm).resolve_left hl
      rw [adjust_eq _ _ _ (fun k => lead k (index j).2.2) (M.top i j (not_not.mp hm) eq)]
      have diag : ∀ p q : Fin 3, q ≤ p →
          adjust p (fun k => lead k q) = if p = q then 1 else 0 := by decide
      rw [diag _ _ hp]
      exact if_congr he rfl rfl

/-- 比較先の 20 列は定義で移す。別々に選んだ二組の列の一致は仮定しない。 -/
def Tests.move (u : Tests P) (f : CH P 0 →+ CH T 0) (D : Fin 20 → CH T 0 →+ ℤ)
    (deg : ∀ i y, D i (f y) = u.D i y) : Tests T where
  word i := f (u.word i)
  D := D
  lower i j h := (deg i (u.word j)).trans (u.lower i j h)

variable (b : Tests T)

def col (i : Fin 20) := reduce 8 (b.word i)
def read (i : Fin 20) : CH T 8 →+ Z8 := modEight (extract b.D b.word i)

theorem read_col (i j : Fin 20) :
    read b i (col b j) = if i = j then 1 else 0 := by
  simp only [read, col, modEight_reduce, extract_column _ _ b.lower]
  split <;> simp

def probe : Carrier T →+ Triple where
  toFun x := row (read b 0 x.1) (read b 1 x.1) (read b 2 x.2.1) (read b 8 x.2.2)
  map_zero' := by simp [row]
  map_add' := by
    intros
    simp only [row,Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨trivial,by ring,by ring⟩

def after (s : CH Y 8 →+ CH T 8) : Carrier Y →+ Triple :=
  (probe b).comp (restrictAll s).toAddMonoidHom

theorem probe_v (x : Carrier T) :
    probe b (timesV T x) =
      (0,-2 * read b 2 x.1, 2 * (read b 2 x.1 - read b 8 x.2.1)) := by
  simp [probe,row,timesV,map_zsmul,zsmul_eq_mul]
  ring

theorem probe_square (x : Carrier T) :
    probe b (timesV T (timesV T x)) = (0,0,4 * read b 8 x.1) := by
  rw [H4.LM.Truncated.square]
  simp [probe,row,map_zsmul,zsmul_eq_mul]

/-- 整数の交点次数が移り、列は 2 冪倍してから移れば足りる。 -/
theorem natural (u : Tests P) (r : CH P 0 →+ CH T 0) (s : CH P 8 →+ CH T 8)
    (red : ∀ x, s (reduce 8 x) = reduce 8 (r x))
    (degrees : ∀ i y, b.D i (r y) = u.D i y)
    (cols : ∀ j, ∃ k : ℕ, ((2 : ℤ)^k) • r (u.word j) = ((2 : ℤ)^k) • b.word j)
    (x : Carrier P) : probe b (restrictAll s x) = probe u x := by
  have e (i : Fin 20) (y : CH P 8) : read b i (s y) = read u i y := by
    unfold read
    apply modEight_map _ _ r s red
    apply AddMonoidHom.ext
    intro a
    exact extract_map _ _ _ _ r degrees cols i a
  change row (read b 0 (s x.1)) (read b 1 (s x.1)) (read b 2 (s x.2.1))
    (read b 8 (s x.2.2)) = _
  rw [e,e,e,e]
  rfl

section
variable (L : AddMonoid.End (Carrier T)) (G : ℕ → AddMonoid.End (Carrier T)) (e : Carrier T)
variable {k : Type} [Field k] [IsIntegral P] {p : P ⟶ Spec (.of k)}
  [Smooth p] [QuasiCompact p] {qp : QuasiProjective p}
  {u : Terms p} {Q U : Op P} {a : Operators u Q}
  (s : CH P 8 →+ CH T 8)
  (one : restrictAll s ((corrected u).gen (baseSource qp)) = e)
  (act : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x : Carrier P, x ∈ (corrected u).M n →
    restrictAll s (a.op i x) = action L G i (restrictAll s x))
  (comm : ∀ j, 2 ≤ j → j ≤ 8 → Function.Commute (G j) L)


/- 低次数では通常の四つの係数だけを計算する。 -/
variable
  (square0 : ((L^2) e).1 = col b 1)
  (square1 : ((L^2) e).2.1 = (2 : ℕ) • col b 7)
  (square2 : read b 8 ((L^2) e).2.2 = 4)
  (second0 : (G 2 e).1 = col b 0)
  (second1 : read b 2 (G 2 e).2.1 = 1)
  (second2 : 2 * read b 8 (G 2 e).2.2 = 0)
  (power0 : ((L^5) e).1 = col b 7)
  (power1 : 2 * read b 8 ((L^5) e).2.1 = 0)
  (mixed0 : ∀ k i : ℕ, 2 ≤ i → k+i = 5 →
    read b 2 ((L^k) (G i e)).1 = if k = 0 then 1 else 0)
  (mixed1 : ∀ k i : ℕ, 2 ≤ i → k+i = 5 →
    4 * read b 8 ((L^k) (G i e)).2.1 = 0)

include square0 square1 square2 second0 second1 second2 in
private theorem low_two {x : Carrier T} (low : x = (L^2) e ∨ x = (2 : ℕ) • G 2 e) :
    probe b x ∈ seedGroup := by
  rcases low with rfl | rfl
  · have h : probe b ((L^2) e) = 0 := by
      change row (read b 0 _) (read b 1 _) (read b 2 _)
        (read b 8 _) = _
      rw [square0,square1,square2,map_nsmul,read_col,read_col,read_col]
      decide
    rw [h]
    exact seedGroup.zero_mem
  · refine ⟨1,0,?_⟩
    rw [map_nsmul]
    change (2 : ℕ) • row (read b 0 _) (read b 1 _) (read b 2 _)
      (read b 8 _) = _
    rw [second0,second1,read_col,read_col]
    exact (show ∀ z : Z8, 2*z = 0 → (2 : ℕ) • row 1 0 1 z = encode (generated 1 0)
      by decide) _ second2

include power0 power1 mixed0 mixed1 in
private theorem low_five {x : Carrier T} (hx : shape L G e 5 x) :
    probe b (timesV T x) ∈ seedGroup := by
  rcases hx with rfl | ⟨k,i,hi,hk,rfl⟩ | ⟨_,w,rfl⟩
  · rw [probe_v,power0,read_col,if_neg (show (2 : Fin 20) ≠ 7 by decide)]
    have zero : ∀ z : Z8, 2*z = 0 →
        ((0,-2*(0:Z8),2*(0-z)) : Triple) = 0 := by decide
    rw [zero _ power1]
    exact seedGroup.zero_mem
  · rw [map_nsmul,map_nsmul,probe_v,mixed0 _ _ hi hk]
    have ev := mixed1 _ _ hi hk
    split
    · refine ⟨0,1,?_⟩
      exact (show ∀ z : Z8, 4*z = 0 → (2 : ℕ) • ((0,-2*1,2*(1-z)) : Triple) =
        encode (generated 0 1) by decide) _ ev
    · have zero : ∀ z : Z8, 4*z = 0 →
          (2 : ℕ) • ((0,-2*0,2*(0-z)) : Triple) = 0 := by decide
      rw [zero _ ev]
      exact seedGroup.zero_mem
  · rw [map_nsmul,map_nsmul,probe_v]
    have zero : ∀ a c : Z8, (4 : ℕ) • ((0,-2*a,2*(a-c)) : Triple) = 0 := by decide
    rw [zero]
    exact seedGroup.zero_mem


include one act comm in
private theorem span_direct {n : ℕ} (hn : n ≤ 8) (f : Carrier T →+ Triple)
    (test : ∀ (x : Carrier T), shape L G e n x →
      (n = 8 → ∃ z, x = (2 : ℕ) • z) → f x ∈ seedGroup)
    {x : Carrier P} (hx : x ∈ a.products qp n) : f (restrictAll s x) ∈ seedGroup := by
  have h : a.products qp n ≤ seedGroup.comap (f.comp (restrictAll s).toAddMonoidHom) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro y ⟨t,m,ht⟩
    obtain ⟨hw,he⟩ := monomial L G e s one act comm m hn
    exact test _ hw (fun h => he (ht h))
  exact h hx

variable {r : Resolution p} {c : Operators u (quotientChern U)}

include one comm square0 square1 square2 second0 second1 second2 power0 power1 mixed0 mixed1 in
private theorem on_fiber_direct
    (restrict : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x : Carrier P, x ∈ (corrected u).M n →
      restrictAll s (c.op i x) = action L G i (restrictAll s x))
    (h : Operators.InitialSpan (quotientChern U))
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) : after b s x.val ∈ seedGroup := by
  obtain ⟨y,hy,z,hz,w,hw,hx⟩ := c.decompose qp h h₂ h₅ x.property
  have lo := span_direct L G e s one restrict comm (n:=2) (by decide) (probe b) (by
    intro a ha _
    apply low_two b L G e square0 square1 square2 second0 second1 second2
    rcases ha with h | ⟨k,i,hi,hk,h⟩ | ⟨h,_⟩
    · exact .inl h
    · have : k = 0 := by omega
      have : i = 2 := by omega
      subst k; subst i
      exact .inr h
    · omega) hy
  have mi : probe b (timesV T (restrictAll s z)) ∈ seedGroup :=
    span_direct L G e s one restrict comm (n:=5) (by decide)
      ((probe b).comp (timesV T).toAddMonoidHom)
      (fun _ hd _ => low_five b L G e power0 power1 mixed0 mixed1 hd) hz
  have up : probe b (timesV T (timesV T (restrictAll s w))) ∈ seedGroup :=
    span_direct L G e s one restrict comm (n:=8) (by decide)
      (((probe b).comp (timesV T).toAddMonoidHom).comp (timesV T).toAddMonoidHom)
      (by
        intro j _ ht
        obtain ⟨k,rfl⟩ := ht rfl
        change probe b (timesV T (timesV T ((2 : ℕ) • k))) ∈ seedGroup
        rw [map_nsmul,map_nsmul,map_nsmul,probe_square]
        have zero : ∀ a : Z8, (2 : ℕ) • ((0,0,4*a) : Triple) = 0 := by decide
        rw [zero]
        exact seedGroup.zero_mem) hw
  have nat (a : Carrier P) :
      restrictAll s (timesV P a) = timesV T (restrictAll s a) := by
    change (s 0,s ((-2 : ℤ) • a.1),s ((-2 : ℤ) • a.2.1)) =
      (0,(-2 : ℤ) • s a.1,(-2 : ℤ) • s a.2.1)
    rw [map_zero,map_zsmul,map_zsmul]
  change probe b (restrictAll s x.val) ∈ seedGroup
  rw [hx,map_add,nat,map_add (restrictAll s),nat,map_add (timesV T),map_add,map_add]
  exact seedGroup.add_mem lo (seedGroup.add_mem mi up)

end

section
variable {W : Type*} [CommRing W] (j : W ≃+ CH T 8) (c : W) (E U : ℕ → W)
    (d z : W) (R S : ℕ → W)

/-- 余次元 8 で二因子の列を使うのは行列の構成だけで、以下の同定は不要。 -/
structure Names : Prop where
  pc : j (c^2) = col b 1
  pf : j (c^5) = col b 7
  p2 : j (E 2) = col b 0
  p5 : j (E 5) = col b 2
  p8 : j (E 8) = col b 8
  p23 : j (E 2 * E 3) = col b 4
  s52 : j (c^3*E 2) = col b 6
  s53 : j (c^2*E 3) = col b 5
  s54 : j (c*E 4) = col b 3
  s83 : j (c^5*E 3) = col b 19
  s84 : j (c^4*E 4) = col b 17
  s85 : j (c^3*E 5) = col b 15
  s86 : j (c^2*E 6) = col b 12
  s87 : j (c*E 7) = col b 9

variable {k : Type} [Field k] [IsIntegral P] {p : P ⟶ Spec (.of k)}
    [Smooth p] [QuasiCompact p] {qp : QuasiProjective p}
    {u : Terms p} {V : Op P} {r : Resolution p}
    {a : Operators u (quotientChern V)}
    (name : Names b j c E)
    (w : Whitney c E U)

include name w in
theorem from_tests (s : CH P 8 →+ CH T 8)
    (one : restrictAll s ((corrected u).gen (baseSource qp)) = unit j)
    (act : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x : Carrier P, x ∈ (corrected u).M n →
      restrictAll s (a.op i x) = action (first j c d z) (high j c E R S) i (restrictAll s x))
    (h : Operators.InitialSpan (quotientChern V))
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) : after b s x.val ∈ seedGroup := by
  obtain ⟨pc,pf,p2,p5,p8,p23,s52,s53,s54,s83,s84,s85,s86,s87⟩ := name
  have proj : read b 8 (j (c^8)) = 4 := by
    rw [whitney_eight c (E 2) (E 3) (E 4) (E 5) (E 6) (E 7) (E 8)
      (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) (eight_zero j)
      w.w1 w.w2 w.w3 w.w4 w.w5 w.w6 w.w7 w.w8 w.orth]
    rw [show (2:W) = (↑(2:ℕ) : W) by norm_num,show (4:W) = (↑(4:ℕ) : W) by norm_num,
      ← nsmul_eq_mul,← nsmul_eq_mul]
    simp only [map_add,map_nsmul,s83,s84,s85,s86,s87,p8,read_col]
    decide
  have second : high j c E R S 2 (unit j) =
      send j (E 2,c^3*E 2+c^2*E 3+c*E 4+E 5+2*(E 2*E 3),0) := by
    simp only [high,unit,mult_send]
    norm_num
  refine on_fiber_direct b (first j c d z) (high j c E R S) (unit j) s one
    (fun i _ _ => mult_commute j _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ act h h₂ h₅ x
  · rw [Seed.square]; exact pc
  · rw [Seed.square]
    change j (2*c^5) = _
    rw [← pf,← map_nsmul,two_smul,two_mul]
  · rw [Seed.square]; exact proj
  · rw [second]; exact p2
  · rw [second]
    simp only [send,two_mul,map_add,s52,s53,s54,p5,p23,read_col]
    decide
  · rw [second]
    simp [send]
  · exact (fifth j c d z).1.trans pf
  · rw [(fifth j c d z).2,map_add,map_nsmul,proj]
    exact (show ∀ a : Z8, 2*(4+(4:ℕ) • a) = 0 by decide) _
  · intro m i hi hm
    rw [(mixed_expansion j c E d z R S m i hi hm).1]
    have cases : m = 0 ∧ i = 5 ∨ m = 1 ∧ i = 4 ∨ m = 2 ∧ i = 3 ∨ m = 3 ∧ i = 2 := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [pow_zero,one_mul,pow_one,p5,s52,s53,s54,read_col] <;> decide
  · intro m i hi hm
    obtain ⟨y,hy⟩ := (mixed_expansion j c E d z R S m i hi hm).2
    rw [hy,map_add,map_nsmul]
    have hz : ∀ t v : Z8, t = 0 → 4*(t+(2:ℕ) • v) = 0 := by decide
    apply hz
    split <;> simp only [map_add,s83,s84,s85,s86,s87,read_col] <;> decide

end

end MatrixRead

open H4.Work.T05.OnFiber H4.Work.T10.Family
local notation "ι₀" => RingHom.id K₀

variable
    (terms : ∀ {F : Type} [Field F] (f : K₀ →+* F), Terms (Family.proj f))
    (split : ∀ {F : Type} [Field F], (K₀ →+* F) → Scheme.{0})
    (tests : ∀ {F : Type} [Field F] (f : K₀ →+* F), Moments (split f))
    (res : ∀ {F : Type} [Field F] (f : K₀ →+* F), CH (Family.model f) 8 →+ CH (split f) 8)

def coord {F : Type} [Field F] (f : K₀ →+* F) (x : Family.M₂ @terms f) : Coeff :=
  decode (after (tests f).tests (res f) x.val)

variable
    {T : Scheme.{0}}
    (h : CH (Family.model ι₀) 8 →+ CH Gr.fiber 8)
    (s : CH Gr.fiber 8 →+ CH T 8)
    (lift : CH (split ι₀) 0 →+ CH T 0)
    (D : Fin 20 → CH T 0 →+ ℤ)
    (degrees : ∀ i y, D i (lift y) = (tests ι₀).tests.D i y)
    (sq : ∀ y, s (h y) = T10.mod8 lift (res ι₀ y))
    {u : Op Gr.fiber} (zero : PrincipalDescent)
    (higher : ∀ (k : I) (hk : k.val < 6), 0 < k.val →
      H4.Work.T05.OnFiber.Top (i:=k) (stage k.val hk.le) hk u)
    {t : Terms (genericMap Gr.π)}
    (src : ∀ a : Source (Family.proj ι₀), codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll h ((corrected (terms ι₀)).gen a) ∈ (corrected t).M (codim a))
    {a : Operators t (quotientChern (H4.Work.T05.OnFiber.chern (withSixth zero u)))}
    (h₂ : (corrected t).Formula (resolution (genericMap Gr.π) model_qp) 2)
    (h₅ : (corrected t).Formula (resolution (genericMap Gr.π) model_qp) 5)
    {W : Type*} [CommRing W] (j : W ≃+ CH T 8) (c : W) (E U : ℕ → W)
    (d z : W) (R S : ℕ → W)
    (name : Names ((tests ι₀).tests.move lift D degrees) j c E)
    (w : Whitney c E U)
    (one : restrictAll s ((corrected t).gen (baseSource model_qp)) = unit j)
    (act : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x : Carrier Gr.fiber,
      x ∈ (corrected t).M n → restrictAll s (a.op i x) =
        action (first j c d z) (high j c E R S) i (restrictAll s x))

include degrees sq zero higher src h₂ h₅ name w one act

theorem initial (x : Family.M₂ @terms ι₀) :
    Valid (after (tests ι₀).tests (res ι₀) x.val) ∧
    ∃ m n, same (Direct.coord @terms @split @tests @res ι₀ x) (generated m n) := by
  let y := Family.baseChange @terms t h src x
  let b := (tests ι₀).tests.move lift D degrees
  have mem := from_tests b j c E U d z R S name w s one act
    (H4.Work.T05.OnFiber.initial_span (six_laws zero higher)) h₂ h₅ y
  have eq : after b s y.val = after (tests ι₀).tests (res ι₀) x.val := by
    change probe b (s (h x.val.1),s (h x.val.2.1),s (h x.val.2.2)) = _
    rw [sq,sq,sq]
    exact Direct.natural b (tests ι₀).tests lift (T10.mod8 lift) (T10.mod8_reduce lift)
      degrees (fun _ => ⟨0,rfl⟩) (restrictAll (res ι₀) x.val)
  rw [eq] at mem
  exact seed_valid mem

def inputs (ext : ExtensionLaw (fun {_} [_] f => Family.M₂ @terms f)
    (fun {_} [_] f => Direct.coord @terms @split @tests @res f)) :
    AnisoInputs where
  M₂ := fun {_} [_] f => Family.M₂ @terms f
  coord := fun {_} [_] f => Direct.coord @terms @split @tests @res f
  seed x := (H4.Work.T09.Direct.initial @terms @split @tests @res h s lift D degrees sq zero higher src h₂ h₅
    j c E U d z R S name w one act x).2
  extend := ext

#print axioms natural
#print axioms from_tests
#print axioms H4.Work.T09.Direct.initial
#print axioms H4.Work.T09.Direct.inputs
end H4.Work.T09.Direct

namespace H4.Work.T09.Direct
open H4.Work.T10.Family
local notation "ι₀" => RingHom.id K₀

/-- D2 の射と正方形を固定した入口。比較先での整数次数の一致は D4 の入力。 -/
abbrev fieldInputs
    (terms : ∀ {F : Type} [Field F] (f : K₀ →+* F), Terms (Family.proj f))
    (tests : ∀ {F : Type} [Field F] (f : K₀ →+* F), Moments (splitModel f))
    (D : Fin 20 → CH Initial.target 0 →+ ℤ)
    (degrees : ∀ i y, D i (Initial.lift y) = (tests ι₀).tests.D i y) :=
  @H4.Work.T09.Direct.inputs @terms (fun {_} [_] f => splitModel f) @tests
    (fun {_} [_] f => restriction f 8) Initial.target
    (Initial.h 8) (Initial.s 8) Initial.lift D degrees Initial.sq

#print axioms fieldInputs
end H4.Work.T09.Direct
end
