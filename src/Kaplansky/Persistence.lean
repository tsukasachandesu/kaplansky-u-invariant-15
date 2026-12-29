import Std

/-!
# 命題 9 の Chow 群による書き換え
整数の代表元で計算し、成分ごとに合同関係を使う。
Layer と Transfer は実際の多様体について別途示すべき仮定を区別する。
-/
namespace Kaplansky
universe u

/-- Eⱼ, vEₜ, v²E_(N+1) の係数。j < 2 の場合は a = 0 とする。 -/
structure Coeff where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

def same (x y : Coeff) : Prop :=
  x.a % 8 = y.a % 8 ∧ x.b % 4 = y.b % 4 ∧ x.c % 2 = y.c % 2

def plus (x y : Coeff) : Coeff := ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩
def twice (x : Coeff) : Coeff := plus x x
def shift (x : Coeff) : Coeff := ⟨0,x.b,x.c⟩
def weight (x : Coeff) : Int := x.a - 2*x.b + 4*x.c
def H (x : Coeff) : Prop := weight x % 8 = 0
def weak (x : Coeff) : Prop := weight x % 4 = 0

theorem weight_congr {x y : Coeff} (h : same x y) :
    weight x % 8 = weight y % 8 := by
  unfold same at h
  unfold weight
  omega

/-- B = (ℤ/8)[u]/(u³) の 1,u,u² の係数に送ったときの等しさ。 -/
theorem embed_iff (x y : Coeff) :
    (x.a % 8 = y.a % 8 ∧ (-2*x.b) % 8 = (-2*y.b) % 8 ∧
      (4*x.c) % 8 = (4*y.c) % 8) ↔ same x y := by
  unfold same
  omega

/-- C₂ と vCₜ の整数係数の一次結合。 -/
def generated (r s : Int) : Coeff := ⟨2*r, r + 2*s, s⟩

theorem kernel (x : Coeff) : H x ↔ ∃ r s, same x (generated r s) := by
  simp only [H, weight, same, generated]
  constructor
  · intro h
    exact ⟨x.b - 2*x.c, x.c, by omega⟩
  · rintro ⟨r,s,h⟩
    omega

theorem kernel_without_first (x : Coeff) (ha : x.a = 0) :
    H x ↔ same x (generated 0 x.c) := by
  simp only [H, weight, same, generated]
  simp only [and_true]
  omega

def Good {A : Type _} (coord : A → Coeff) := ∀ w, H (coord w)

theorem initial {A : Type _} (coord : A → Coeff)
    (generation : ∀ x, ∃ r s, same (coord x) (generated r s)) : Good coord :=
  fun x => (kernel _).mpr (generation x)

theorem no_point {A : Type _} {coord : A → Coeff} (h : Good coord) :
    ¬ ∃ x, same (coord x) ⟨0,0,1⟩ := by
  rintro ⟨x,hx⟩
  have t := weight_congr hx
  have z := h x
  unfold H at z
  rw [z] at t
  exact (by decide : ¬ ((0:Int) = weight ⟨0,0,1⟩ % 8)) t

/-- 基礎体上の Mʲ が A、拡大体上の Mʲ が L、Mᵗ が G。
    CM と CL は法 8 の Chow 群。fiber は M/vM の単射性を使う。
    tail は vγ の二つの係数を b,c に記録し、a は読まない。 -/
structure Layer (A L G CM CL : Type _) (base : A → Coeff) where
  red : L → CL
  red₀ : A → CM
  res : CM → CL
  extend : A → L
  surj : ∀ y, ∃ x, res x = y
  lift : ∀ x, ∃ a, red₀ a = x
  commute : ∀ a, red (extend a) = res (red₀ a)
  coord : L → Coeff
  tail : G → Coeff
  stable : ∀ a, same (coord (extend a)) (base a)
  fiber : ∀ w y, red w = red y → ∃ γ, same (coord w) (plus (coord y) (shift (tail γ)))

variable {A L G CM CL : Type _} {base : A → Coeff}

/-- ガイド A。低次項は基礎体の元の制限として選べる。 -/
theorem decompose (D : Layer A L G CM CL base) (w : L) :
    ∃ a γ, same (D.coord w) (plus (base a) (shift (D.tail γ))) := by
  obtain ⟨x,hx⟩ := D.surj (D.red w)
  obtain ⟨a,ha⟩ := D.lift x
  obtain ⟨γ,hγ⟩ := D.fiber w (D.extend a) (by rw [D.commute,ha,hx])
  refine ⟨a,γ,?_⟩
  have st := D.stable a
  simp only [same, plus] at st hγ ⊢
  omega

/-- ガイド B。et の係数の偶数性だけを使う。 -/
theorem flag_bound (D : Layer A L G CM CL base) (h : Good base)
    (even : ∀ γ, (D.tail γ).b % 2 = 0) (w : L) : weak (D.coord w) := by
  obtain ⟨a,γ,t⟩ := decompose D w
  have h₀ := h a
  have hb := even γ
  simp only [weak, H, weight, same, plus, shift] at h₀ t ⊢
  omega

/-- 通常の Chow 群の ℓ_g と uℓ₀ の二成分。m = dim X − g。 -/
structure Slice where
  plane : Int
  point : Int
  deriving DecidableEq, Repr

def addSlice (x y : Slice) : Slice := ⟨x.plane+y.plane, x.point+y.point⟩
def sectionClass (m : Int) : Slice := ⟨2,2*m⟩
def planeClass (m : Int) : Slice := ⟨1,m+1⟩
def vPoint : Slice := ⟨0,-2⟩

theorem section_identity (m : Int) :
    sectionClass m = addSlice (addSlice (planeClass m) (planeClass m)) vPoint := by
  simp only [sectionClass, planeClass, addSlice, vPoint, Slice.mk.injEq]
  omega

example : sectionClass 11 = ⟨2,22⟩ ∧ planeClass 11 = ⟨1,12⟩ := by decide

/-- ガイド C。T は X×V 上の類、B は分裂後の通常の Chow 群を
    拡大係数で見た加法群。λ を B 全体には定義しない。
    read は分裂後の Mʲ を B に埋め込む写像。
    eval は α と指定した二成分の積を取って押し出す写像。 -/
structure Transfer (A G K T B : Type _) [Add B] (m : Int)
    (base : A → Coeff) (tail : G → Coeff) (flag : K → Coeff) where
  Special : Type u
  read : Special → B
  coord : Special → Coeff
  z : T → A
  p : T → K
  atBase : A → Special
  atFlag : K → Special
  atPoint : G → Special
  base_eq : ∀ a, coord (atBase a) = base a
  flag_eq : ∀ w, coord (atFlag w) = flag w
  point_eq : ∀ γ, coord (atPoint γ) = shift (tail γ)
  eval : T → Slice → B
  add : ∀ α x y, eval α (addSlice x y) = eval α x + eval α y
  section_push : ∀ α, eval α (sectionClass m) = read (atBase (z α))
  plane_push : ∀ α, eval α (planeClass m) = read (atFlag (p α))
  spread : ∀ γ, ∃ α, eval α vPoint = read (atPoint γ)
  /-- B での等式を分裂基底の係数に戻す。 -/
  reflect : ∀ x y z w, read x = read y + read z + read w →
    same (coord x) (plus (plus (coord y) (coord z)) (coord w))

variable {K T B CK Gk : Type _} [Add B] {m : Int} {tail : G → Coeff} {flag : K → Coeff}

theorem eq10 (D : Transfer A G K T B m base tail flag) (γ : G) :
    ∃ z u, same (base z) (plus (twice (flag u)) (shift (tail γ))) := by
  obtain ⟨α,hα⟩ := D.spread γ
  refine ⟨D.z α, D.p α, ?_⟩
  rw [← D.base_eq, ← D.flag_eq, ← D.point_eq]
  apply D.reflect
  rw [← D.section_push, section_identity, D.add, D.add, D.plane_push, hα]

/-- ガイド A–D の合成。抽象的な幾何学的データを仮定した一段の保存。 -/
theorem preserve (X : Layer A L G CM CL base) (P : Layer A K Gk CM CK base)
    (D : Transfer A G K T B m base X.tail P.coord)
    (even : ∀ γ, (P.tail γ).b % 2 = 0) (h : Good base) : Good X.coord := by
  intro w
  obtain ⟨a,γ,hw⟩ := decompose X w
  obtain ⟨z,u,hz⟩ := eq10 D γ
  have ha := h a
  have h₀ := h z
  have hu := flag_bound P h even u
  have ew := weight_congr hw
  have ez := weight_congr hz
  simp only [H, weak, weight, plus, twice, shift] at ha h₀ hu ew ez ⊢
  omega

/-- 各段で加群の型自体が変わってよい。 -/
theorem tower {M : Nat → Type _} (c : (n : Nat) → M n → Coeff)
    (h₀ : Good (c 0)) (step : ∀ n, Good (c n) → Good (c (n+1))) (n : Nat) :
    ¬ ∃ x, same (c n x) ⟨0,0,1⟩ := by
  apply no_point
  induction n with
  | zero => exact h₀
  | succ n ih => exact step n ih

end Kaplansky
