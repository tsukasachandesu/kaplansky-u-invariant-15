import H4EulerInitialDegrees

/-!
# 六つの補正超平面の係数をそのまま初期値で読む

各変数の置換は H(h) = h + t h⁴ + 4 t² h⁷。t³ = 0。
入力 p + t u + t² w の係数には置換対称性を仮定しない。
-/
open H4.LM.Corrected H4.LM.Truncated H4.Work.T09.Seed
namespace H4.Work.T09.GrNumbers.Ordered
set_option maxHeartbeats 1200000

/-- 指数を先頭から並べ、末尾の零を省く。 -/
abbrev Coeff := List ℕ → ℤ

/-- H(h)^m の一次項の係数は m。目標の指数 n に寄与する m は n-3。 -/
def first (p u : Coeff) : List ℕ → ℤ
  | [] => u []
  | n :: l => first (fun a => p (n::a)) (fun a => u (n::a)) l +
      (↑(n-3):ℤ) * p ((n-3)::l)

/-- 二次項は同じ変数から 4m + choose m 2、異なる二変数から一次項の積。
    係数は Cuts.cut_power と同じ。 -/
def second (p u w : Coeff) : List ℕ → ℤ
  | [] => w []
  | n :: l => second (fun a => p (n::a)) (fun a => u (n::a)) (fun a => w (n::a)) l +
      (↑(n-3):ℤ) * first (fun a => p ((n-3)::a)) (fun a => u ((n-3)::a)) l +
      (↑(4*(n-6) + (n-6).choose 2):ℤ) * p ((n-6)::l)

def five (u : Coeff) : Fin 7 → ℤ :=
  ![u [1,1,1,1,1], u [1,1,1,2], u [1,1,3], u [1,2,2], u [1,4], u [2,3], u [5]]

def eight (w : Coeff) : Fin 14 → ℤ :=
  ![w [1,1,1,1,1,3], w [1,1,1,1,4], w [1,1,1,5], w [1,1,2,4], w [1,1,3,3],
    w [1,2,2,3], w [1,2,5], w [1,3,4], w [1,7], w [2,2,2,2], w [2,2,4],
    w [2,3,3], w [4,4], w [8]]

/-- 1121 と 1112、14 と 41 を区別する。 -/
def cross (u : Coeff) : ℤ :=
  u [1,1,1,1,1] + u [1,1,1,2] + u [1,1,2,1] + u [1,3,1] +
    u [2,2,1] + u [1,4] + u [4,1] + u [5]

theorem first_iff (p u : Coeff) :
    4 ∣ B (five (first p u)) - (4*p [2] - 2*p [1,1]) ↔ 2 ∣ sum5 (five u) := by
  simp [B,five,first,sum5]
  omega

theorem second_iff (p u w : Coeff) :
    8 ∣ Z (eight (second p u w)) + 4*(p [1,1] - p [2]) ↔
      8 ∣ Z (eight w) + 4 * cross u := by
  simp [Z,eight,second,first,cross]
  omega

def result (p u w : Coeff) : Triple :=
  row (↑(4*p [2] - 2*p [1,1])) (↑(p [1,1] - p [2]))
    (↑(B (five (first p u)))) (↑(Z (eight (second p u w))))

private theorem integer_row (a b y z : ℤ) :
    row (↑(4*b-2*a)) (↑(a-b)) (↑y) (↑z) ∈ seedGroup ↔
      4 ∣ y - (4*b-2*a) ∧ 8 ∣ z + 4*(a-b) := by
  rw [mem_seed_iff,obstruction_row]
  simp only [Prod.mk_eq_zero]
  rw [show (4:ZMod 8) = ↑(4:ℤ) by decide,show (2:ZMod 8) = ↑(2:ℤ) by decide]
  simp only [← Int.cast_mul,← Int.cast_sub,← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat]
  omega

/-- 二つの読み取りの障害は補正超平面の定数係数 p に依存しない。 -/
theorem result_iff (p u w : Coeff) :
    result p u w ∈ seedGroup ↔
      2 ∣ sum5 (five u) ∧ 8 ∣ Z (eight w) + 4 * cross u := by
  unfold result
  rw [integer_row,first_iff,second_iff]

/-- 点の係数 1, v, v² から来る任意の整係数列に対して両式が成立。 -/
theorem seed (p u w : Coeff) :
    result p (fun a => -2 * u a) (fun a => 4 * w a) ∈ seedGroup := by
  rw [result_iff]
  simp [sum5,five,Z,eight,cross]
  omega

/-- 任意の列に一様に掛けられる二つの整数を決定する。
    必要性には指数 5 と 17 の一項ずつで足りる。 -/
theorem scalar_iff (a b : ℤ) :
    (∀ p u w : Coeff, result p (fun i => a*u i) (fun i => b*w i) ∈ seedGroup) ↔
      2 ∣ a ∧ 4 ∣ b := by
  constructor
  · intro h
    have ha := ((result_iff _ _ _).mp (h 0 (fun l => if l = [5] then 1 else 0) 0)).1
    have hb := ((result_iff _ _ _).mp (h 0 0 (fun l => if l = [1,7] then 1 else 0))).2
    simp [sum5,five] at ha
    simp [Z,eight,cross] at hb
    omega
  · rintro ⟨⟨c,rfl⟩,⟨d,rfl⟩⟩ p u w
    simpa only [neg_mul_neg,mul_assoc] using
      seed p (fun l => -(c*u l)) (fun l => d*w l)

#check result_iff
#check seed
#check scalar_iff
#print axioms first_iff
#print axioms second_iff
#print axioms result_iff
#print axioms seed
#print axioms scalar_iff

end H4.Work.T09.GrNumbers.Ordered
