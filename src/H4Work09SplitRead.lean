import H4Work10Coordinates

/-!
# 通常の Chow 基底の四係数から命題 9 の周囲の読み取りを作る

基底は通常の CH にだけ取る。補正された持ち上げ、補正環の積、
部分加群への所属を使わず、一般ファイバーと旗の体に同じ写像を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Kaplansky
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected
open H4.LM.Truncated H4.Initial H4.Work.T10
namespace H4.Work.T09
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def cSq : Label := ⟨(2,∅),by decide⟩
def cFive : Label := ⟨(5,∅),by decide⟩

variable {P T Y : Scheme.{0}}

abbrev Ordinary (P : Scheme.{0}) := Basis Label Z8 (CH P 8)

variable (b : Ordinary P)

def coeff (i : Label) : CH P 8 →+ Z8 :=
  AddMonoidHom.mk' (fun x => b.equivFun x i) (by intros; simp)

@[simp] theorem coeff_basis (i j : Label) :
    coeff b i (b j) = if j = i then 1 else 0 := by
  classical
  simp [coeff,Basis.equivFun_apply, Finsupp.single_apply, eq_comm]

def row (A D B Z : Z8) : Triple :=
  (A, B - 2*A, Z + 4*D + A - B)

theorem row_sum (A D B Z : Z8) :
    (row A D B Z).1 + (row A D B Z).2.1 + (row A D B Z).2.2 = Z + 4*D := by
  simp only [row]
  ring

def probe : Carrier P →+ Triple where
  toFun x := row (coeff b (factor 6) x.1) (coeff b cSq x.1)
    (coeff b (factor 3) x.2.1) (coeff b (factor 0) x.2.2)
  map_zero' := by simp [row]
  map_add' := by
    intros
    simp only [row,Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨trivial,by ring,by ring⟩

/-- 一つ一つの補正類の等式を要求しない。 -/
theorem coeff_natural (d : Ordinary T) (r : CH P 8 →+ CH T 8)
    (h : ∀ i, r (b i) = d i) (i : Label) (x : CH P 8) :
    coeff d i (r x) = coeff b i x := by
  have e : (AddMonoidHom.toZModLinearMap 8 (coeff d i)).comp
      (AddMonoidHom.toZModLinearMap 8 r) = AddMonoidHom.toZModLinearMap 8 (coeff b i) := by
    apply b.ext
    intro j
    change coeff d i (r (b j)) = coeff b i (b j)
    rw [h,coeff_basis,coeff_basis]
  exact DFunLike.congr_fun e x

theorem natural (d : Ordinary T) (r : CH P 8 →+ CH T 8)
    (h : ∀ i, r (b i) = d i) (x : Carrier P) :
    probe d (restrictAll r x) = probe b x := by
  change row (coeff d _ (r x.1)) (coeff d _ (r x.1)) (coeff d _ (r x.2.1))
    (coeff d _ (r x.2.2)) = _
  simp only [coeff_natural b d r h]
  rfl

theorem probe_v (x : Carrier P) :
    probe b (timesV P x) =
      (0,-2 * coeff b (factor 3) x.1,
        2 * (coeff b (factor 3) x.1 - coeff b (factor 0) x.2.1)) := by
  simp [probe,row,timesV,map_zsmul,zsmul_eq_mul]
  ring

theorem probe_square (x : Carrier P) :
    probe b (timesV P (timesV P x)) = (0,0,4 * coeff b (factor 0) x.1) := by
  rw [square]
  simp [probe,row,map_zsmul,zsmul_eq_mul]

theorem valid_v_iff (x : Carrier P) :
    Valid (probe b (timesV P x)) ↔
    (coeff b (factor 0) x.2.1).val % 2 = (coeff b (factor 3) x.1).val % 2 := by
  rw [probe_v]
  exact (show ∀ a c : Z8, Valid (0, -2*a, 2*(a-c)) ↔
    c.val % 2 = a.val % 2 by unfold Valid; decide) _ _

theorem tail_odd (x : Carrier P) :
    bit (down (coeff b (factor 3) x.1)) ≠ 0 ↔
    (decode (probe b (timesV P x))).b % 2 ≠ 0 := by
  rw [probe_v]
  exact tail_parity_raw (coeff b (factor 3) x.1,0,0)

/-- 体拡大してから三つの通常の Chow 群を読む。 -/
def after (s : CH Y 8 →+ CH P 8) : Carrier Y →+ Triple :=
  (probe b).comp (restrictAll s).toAddMonoidHom

theorem after_v (s : CH Y 8 →+ CH P 8) (x : Carrier Y) :
    after b s (timesV Y x) = probe b (timesV P (restrictAll s x)) := by
  apply congrArg (probe b)
  change (s 0,s ((-2 : ℤ) • x.1),s ((-2 : ℤ) • x.2.1)) =
    (0,(-2 : ℤ) • s x.1,(-2 : ℤ) • s x.2.1)
  rw [map_zero,map_zsmul,map_zsmul]

theorem after_natural (d : Ordinary T) (s : CH Y 8 →+ CH P 8)
    (r : CH P 8 →+ CH T 8) (h : ∀ i, r (b i) = d i) (x : Carrier Y) :
    after d (r.comp s) x = after b s x :=
  natural b d r h (restrictAll s x)

variable {k : Type} [Field k] {q : Y ⟶ Spec (.of k)}

/-- 終端の読み取り。任意の補正項を持つ次数 1 の源で成立する。 -/
theorem top (s : CH Y 8 →+ CH P 8) (t : Terms q) (a : Source q) (ha : a.degree = 1) :
    after b s ((corrected t).v ((corrected t).v ((corrected t).gen a))) =
      (0,0,4 * coeff b (factor 0) (s (prime 8 a.image))) := by
  change after b s (timesV Y (timesV Y ((corrected t).gen a))) = _
  rw [square]
  change probe b (s 0,s 0,s ((4 : ℤ) • (a.degree • prime 8 a.image))) = _
  rw [ha,one_smul,map_zero,map_zsmul]
  simp [probe,row,map_zsmul,zsmul_eq_mul]

/-- 通常の体拡大の可換性だけで比較を行う。 -/
theorem compare {V : Scheme.{0}} (d : Ordinary T) (s : CH Y 8 →+ CH P 8)
    (s' : CH V 8 →+ CH T 8) (g : CH Y 8 →+ CH V 8)
    (r : CH P 8 →+ CH T 8) (h : ∀ i, r (b i) = d i)
    (sq : ∀ y, s' (g y) = r (s y)) (x : Carrier Y) :
    after d s' (restrictAll g x) = after b s x := by
  rw [← after_natural b d s r h x]
  change probe d (s' (g x.1),s' (g x.2.1),s' (g x.2.2)) =
    probe d (r (s x.1),r (s x.2.1),r (s x.2.2))
  rw [sq,sq,sq]

#print axioms valid_v_iff
#print axioms top
#print axioms compare
end H4.Work.T09
end
