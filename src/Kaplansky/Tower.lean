import Kaplansky.Persistence

/-! ## 旗による偶奇判定と、各段で型が変わる塔 -/
namespace Kaplansky
universe u v

/-- 補題 4 の二つの候補のうち、eₜ の係数が奇数である場合を排除する。
    small は c₁ᵗ の倍数を表す。cut は q の旗を固定した後の制限。 -/
structure FlagTest (G : Type u) (tail : G → Coeff) where
  V : Type u
  W : Type u
  zero : V
  add : V → V → V
  rational : V → Prop
  last : W → Prop
  special : V
  cut : V → W
  image : G → V
  small : G → V
  imageRat : ∀ x, rational (image x)
  smallRat : ∀ x, rational (small x)
  addRat : ∀ x y, rational x → rational y → rational (add x y)
  cancel₂ : ∀ a b, add (add a b) a = b
  expansion : ∀ x, image x = add (small x) (if (tail x).b % 2 = 0 then zero else special)
  restrictRat : ∀ y, rational y → last (cut y)
  prop5 : ¬ last (cut special)

theorem flag_even {G : Type u} {tail : G → Coeff} (P : FlagTest G tail) (x : G) :
    (tail x).b % 2 = 0 := by
  by_cases h : (tail x).b % 2 = 0
  · exact h
  · have hr := P.addRat _ _ (P.imageRat x) (P.smallRat x)
    simp only [P.expansion, h, ↓reduceIte, P.cancel₂] at hr
    exact False.elim (P.prop5 (P.restrictRat _ hr))

/-- 一段の実際の Chow 群・補正順像から構成するデータ。 -/
structure Stage {A L : Type u} (base : A → Coeff) (next : L → Coeff) where
  CM : Type u
  CL : Type u
  CK : Type u
  K : Type u
  G : Type u
  Gk : Type u
  T : Type u
  B : Type u
  addition : Add B
  m : Int
  X : Layer A L G CM CL base
  P : Layer A K Gk CM CK base
  transfer : @Transfer.{v,u} A G K T B addition m base X.tail P.coord
  flag : FlagTest Gk P.tail
  target : X.coord = next

theorem stage_good {A L : Type u} {base : A → Coeff} {next : L → Coeff}
    (D : Stage base next) (h : Good base) : Good next := by
  letI : Add D.B := D.addition
  rw [← D.target]
  exact preserve D.X D.P D.transfer (flag_even D.flag) h

/-- 初期生成、各段の幾何学的データ、等方点からの類の三つを仮定し、
    任意の有限段での異方性を導く。保存則そのものは引数に取らない。 -/
theorem anisotropic_tower {M : Nat → Type u} (c : (n : Nat) → M n → Coeff)
    (isotropic : Nat → Prop)
    (gen : ∀ x, ∃ r s, same (c 0 x) (generated r s))
    (data : ∀ n, Stage (c n) (c (n+1)))
    (point : ∀ n, isotropic n → ∃ x, same (c n x) ⟨0,0,1⟩)
    (n : Nat) : ¬ isotropic n := by
  intro hi
  exact tower c (initial _ gen) (fun i => stage_good (data i)) n (point n hi)

/-- 旗を一段進むときに余次元 2 で必要な次元条件。 -/
theorem range_j2 (N g i : Nat) (hg : 3 ≤ g) (hj : N = 2*g+1) (hi : i ≤ g) :
    10 ≤ 2*N + 2 - 2*i := by omega

example : (List.range 4).map (fun i => 16 - 2*i) = [16,14,12,10] := by decide
end Kaplansky
