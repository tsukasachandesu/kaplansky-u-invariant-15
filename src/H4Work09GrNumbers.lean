import H4Work09Direct
import H4Work10CoordinatesGround
import H4SeedGrChow

/-!
# 普通の Gr 上の交点次数から初期条件へ

GrNumbers.md の順序で射影空間の積に対する次数を並べる。
table は通常の Chow 群での比較、spread は一つの源から取った三成分に
対する特性数の整除性を含む。どちらも未証明の幾何入力。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.IAS H4.LM.Corrected H4.LM.Truncated H4.Work.T10
open H4.Work.T09.Seed
namespace H4.Work.T09.GrNumbers
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

-- a, b は P¹ × P¹, P² 上の定数成分の次数。
-- y と z は t と t² の成分。次数の組は昇順の分割を連結して表す。
-- 11111, 1112, 113, 122, 14, 23, 5
def I5 (a b : ℤ) (y : Fin 7 → ℤ) : Fin 7 → ℤ :=
  ![y 0, y 1, y 2 - 4*a, y 3, y 4 - 5*a, y 5 - 4*b, y 6 - 6*b]

-- 111113, 11114, 1115, 1124, 1133, 1223, 125, 134, 17, 2222, 224, 233, 44, 8
def I8 (a b : ℤ) (y : Fin 7 → ℤ) (z : Fin 14 → ℤ) : Fin 14 → ℤ :=
  ![z 0 - 4*y 0, z 1 - 5*y 0, z 2 - 6*y 1, z 3 - 5*y 1,
    z 4 - 8*y 2 + 16*a, z 5 - 4*y 3, z 6 - 6*y 3,
    z 7 - 4*y 4 - 5*y 2 + 20*a, z 8 - 8*y 4 + 4*a,
    z 9, z 10 - 5*y 3, z 11 - 8*y 5 + 16*b, z 12 - 10*y 4 + 25*a,
    z 13 - 9*y 6 + 9*b]

def B (y : Fin 7 → ℤ) : ℤ :=
  2*y 0 + 6*y 1 + 2*y 2 + 2*y 3 + 6*y 4 + 6*y 5 + 2*y 6

def Z (z : Fin 14 → ℤ) : ℤ :=
  2*z 0 + 4*z 1 + 6*z 2 + 4*z 3 + 6*z 4 + 6*z 5 + 4*z 6 +
  4*z 7 + 2*z 8 + 4*z 9 + 4*z 10 + 4*z 11 + 4*z 12 + 4*z 13

variable (a b : ℤ) (y : Fin 7 → ℤ) (z : Fin 14 → ℤ)

theorem middle (h : ∀ i, 2 ∣ I5 a b y i) : 4 ∣ B y - (4*b - 2*a) := by
  have e : B y - (4*b - 2*a) =
      2*(I5 a b y 0 + I5 a b y 1 + I5 a b y 2 + I5 a b y 3 +
        I5 a b y 4 + I5 a b y 5 + I5 a b y 6) + 4*(y 1 + y 4 + y 5 + 5*a + 4*b) := by
    simp [B,I5]
    ring
  rw [e]
  refine dvd_add (mul_dvd_mul (dvd_refl (2:ℤ)) (?_ : (2:ℤ) ∣ _)) (dvd_mul_right _ _)
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
    (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)

theorem weight_zero (h : ∀ i, 2 ∣ I5 a b y i) (k : ∀ i, 4 ∣ I8 a b y z i) :
    8 ∣ Z z + 4*(a-b) := by
  have e : Z z + 4*(a-b) =
      Z (I8 a b y z) - 4*(I5 a b y 0 + I5 a b y 2 + I5 a b y 3 + I5 a b y 6) +
      8*(4*y 0 + 7*y 1 + 9*y 2 + 9*y 3 + 9*y 4 + 4*y 5 + 5*y 6 - 37*a - 16*b) := by
    simp [Z,I5,I8]
    ring
  rw [e]
  refine dvd_add (dvd_sub ?_ (mul_dvd_mul (dvd_refl (4:ℤ)) (?_ : (2:ℤ) ∣ _))) (dvd_mul_right _ _)
  · have term (c : ℤ) (i : Fin 14) (hc : 2 ∣ c) : 8 ∣ c * I8 a b y z i := by
      simpa only [show (2:ℤ)*4 = 8 by decide] using mul_dvd_mul hc (k i)
    unfold Z
    repeat' first | apply dvd_add | exact term _ _ (by decide)
  · exact dvd_add (dvd_add (dvd_add (h 0) (h 2)) (h 3)) (h 6)

theorem seed_row (h : ∀ i, 2 ∣ I5 a b y i) (k : ∀ i, 4 ∣ I8 a b y z i) :
    row (↑(4*b - 2*a)) (↑(a-b)) (↑(B y)) (↑(Z z)) ∈ seedGroup := by
  obtain ⟨s,hs⟩ := middle a b y h
  obtain ⟨r,hr⟩ := weight_zero a b y z h k
  refine ⟨2*b-a, -s, ?_⟩
  rw [show B y = 4*s + (4*b - 2*a) by omega, show Z z = 8*r - 4*(a-b) by omega]
  simp only [row, encode, generated, Prod.mk.injEq, Int.cast_add, Int.cast_mul,
    Int.cast_sub, Int.cast_neg, Int.cast_ofNat, show (8:ZMod 8) = 0 by decide]
  exact ⟨by ring, by ring, by ring⟩

abbrev G := CH Gr.scheme 0
abbrev Total := CH Gr.atlas.total 0
def toFiber (x : G) := reduce 8 (Gr.restrictCH x)
def fromTotal (x : Total) := reduce 8 (Low.openChow (inclusion Gr.π) 0 x)

/-- 選んだ閉包上の類を固定したまま Gr に戻す。一般ファイバー上だけで
    一致する任意の持ち上げを選ぶと、特性数の計算には使えない。 -/
theorem lift_total {d : ℕ} {v : Total} (h : v ∈ degree Gr.atlas.total 0 d) :
    ∃ x ∈ degree Gr.scheme 0 d, Gr.atlas.rank.pull x = v ∧ toFiber x = fromTotal v := by
  have := Gr.atlas.rank.integral
  obtain ⟨x,hx,e⟩ := Frame.pull_onto Gr.atlas.bundle (Flag.conditions_of_geometricallyReduced _)
    (Low.graded_of_finiteType (Gr.atlas.bundle ≫ Gr.structureMap)) Gr.atlas.rank.affine h
  change Gr.atlas.rank.pull x = v at e
  exact ⟨x,hx,e,congrArg fromTotal e⟩

structure Tests where
  p11 : G →+ ℤ
  p2 : G →+ ℤ
  p5 : Fin 7 → G →+ ℤ
  p8 : Fin 14 → G →+ ℤ

def degrees (m : Tests) (x y z : G) : Triple :=
  row (↑(4*m.p2 x - 2*m.p11 x)) (↑(m.p11 x - m.p2 x))
    (↑(B (fun i => m.p5 i y))) (↑(Z (fun i => m.p8 i z)))

def integral (m : Tests) (x y z : G) : Prop :=
  (∀ i, 2 ∣ I5 (m.p11 x) (m.p2 x) (fun j => m.p5 j y) i) ∧
  (∀ i, 4 ∣ I8 (m.p11 x) (m.p2 x) (fun j => m.p5 j y) (fun j => m.p8 j z) i)

variable (m : Tests) (read : Carrier Gr.fiber →+ Triple) {t : Terms (genericMap Gr.π)}
  (table : ∀ x ∈ degree Gr.scheme 0 2, ∀ y ∈ degree Gr.scheme 0 5,
    ∀ z ∈ degree Gr.scheme 0 8, read (toFiber x, toFiber y, toFiber z) = degrees m x y z)
  (spread : ∀ (w : Source (genericMap Gr.π)) (i : ℕ), i < 3 → codim w = 2 + 3*i →
    ∃ u ∈ degree Gr.atlas.total 0 2, ∃ v ∈ degree Gr.atlas.total 0 5,
    ∃ l ∈ degree Gr.atlas.total 0 8,
      ((corrected t).v ^ i) ((corrected t).gen w) = (fromTotal u, fromTotal v, fromTotal l) ∧
      ∀ x ∈ degree Gr.scheme 0 2, ∀ y ∈ degree Gr.scheme 0 5, ∀ z ∈ degree Gr.scheme 0 8,
        Gr.atlas.rank.pull x = u → Gr.atlas.rank.pull y = v →
        Gr.atlas.rank.pull z = l → integral m x y z)

include table spread

/-- 閉性・還元公式を通らず、定義上の三種類の源に直接適用する。 -/
theorem on_fiber (x : (corrected t).M 2) : read x.val ∈ seedGroup := by
  have all : ((corrected t).M 2).toAddSubgroup ≤ seedGroup.comap read := by
    intro u hu
    change u ∈ (corrected t).M 2 at hu
    unfold M at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w,i,hi,he,rfl⟩ := hu
      obtain ⟨v,hv,l,hl,o,ho,e,check⟩ := spread w i hi he
      obtain ⟨p,hp,ep,fp⟩ := lift_total hv
      obtain ⟨q,hq,eq,fq⟩ := lift_total hl
      obtain ⟨r,hr,er,fr⟩ := lift_total ho
      obtain ⟨h,k⟩ := check p hp q hq r hr ep eq er
      rw [AddSubgroup.mem_comap, e, ← fp, ← fq, ← fr, table p hp q hq r hr]
      exact seed_row _ _ _ _ h k
    | zero => exact (seedGroup.comap read).zero_mem
    | add _ _ _ _ hx hy => exact (seedGroup.comap read).add_mem hx hy
    | smul r u _ hu =>
      rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
      exact (seedGroup.comap read).nsmul_mem hu _
  exact all x.property

open H4.Work.T10.Family
local notation "ι₀" => RingHom.id K₀

theorem initial
    (terms : ∀ {L : Type} [Field L] (f : K₀ →+* L), Terms (proj f))
    (h : CH (model ι₀) 8 →+ CH Gr.fiber 8)
    (src : ∀ w : Source (proj ι₀), codim w = 2 ∨ codim w = 5 ∨ codim w = 8 →
      restrictAll h ((corrected (terms ι₀)).gen w) ∈ (corrected t).M (codim w))
    (base : Carrier (model ι₀) →+ Triple)
    (compare : ∀ x, read (restrictAll h x) = base x) (x : Family.M₂ @terms ι₀) :
    Valid (base x.val) ∧ ∃ r s, same (decode (base x.val)) (generated r s) := by
  rw [← compare]
  exact seed_valid (on_fiber m read table spread (Family.baseChange @terms t h src x))

omit table spread in
/-- Direct.initial と同じ分裂体の比較。通常の整数交点だけを移す。 -/
theorem compare_direct {P T : Scheme.{0}} (b : Direct.Tests P)
    (h : CH (model ι₀) 8 →+ CH Gr.fiber 8) (s : CH Gr.fiber 8 →+ CH T 8)
    (r : CH (model ι₀) 8 →+ CH P 8) (lift : CH P 0 →+ CH T 0)
    (D : Fin 20 → CH T 0 →+ ℤ) (deg : ∀ i y, D i (lift y) = b.D i y)
    (sq : ∀ y, s (h y) = T10.mod8 lift (r y)) (x : Carrier (model ι₀)) :
    Direct.after (b.move lift D deg) s (restrictAll h x) = Direct.after b r x := by
  change Direct.probe _ (s (h x.1),s (h x.2.1),s (h x.2.2)) = _
  rw [sq,sq,sq]
  exact Direct.natural _ b lift (T10.mod8 lift) (T10.mod8_reduce lift)
    deg (fun _ => ⟨0,rfl⟩) (restrictAll r x)

#print axioms seed_row
#print axioms lift_total
#print axioms compare_direct
#print axioms on_fiber
#print axioms H4.Work.T09.GrNumbers.initial
end H4.Work.T09.GrNumbers
end
