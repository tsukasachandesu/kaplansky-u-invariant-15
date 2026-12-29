import H4Work09SplitSeed
import H4Work09SplitWhitney

/-!
# 通常の単項式と入射の展開から初期値の全係数を計算する

W は分裂後の通常の Chow 環、j はその加法群の同定。
第一作用の t, t² の剰余と高次作用の偶数倍の剰余は任意でよい。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Kaplansky
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected
open H4.LM.Truncated H4.Initial H4.Work.T10
namespace H4.Work.T09.Seed
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

variable {T P : Scheme.{0}} {W : Type*} [CommRing W]
    (b : Ordinary T) (j : W ≃+ CH T 8) (c : W) (E U : ℕ → W)

def ordinaryWord (p : Label) : W :=
  c^p.val.1.val * ∏ l ∈ p.val.2, E (8-l.val)

def send (x : W × W × W) : Carrier T := (j x.1,j x.2.1,j x.2.2)

def mult (a : W × W × W) : AddMonoid.End (Carrier T) :=
  AddMonoidHom.mk' (fun y =>
    send j (a.1*j.symm y.1, a.1*j.symm y.2.1 + a.2.1*j.symm y.1,
       a.1*j.symm y.2.2 + a.2.1*j.symm y.2.1 + a.2.2*j.symm y.1)) (by
      intro x y
      ext <;> simp [send,mul_add] <;> abel)

theorem mult_send (a x : W × W × W) :
    mult j a (send j x) = send j (a.1*x.1, a.1*x.2.1+a.2.1*x.1,
      a.1*x.2.2+a.2.1*x.2.1+a.2.2*x.1) := by
  change send j (a.1*j.symm (j x.1), a.1*j.symm (j x.2.1)+a.2.1*j.symm (j x.1),
    a.1*j.symm (j x.2.2)+a.2.1*j.symm (j x.2.1)+a.2.2*j.symm (j x.1)) = _
  simp only [AddEquiv.symm_apply_apply]

theorem mult_commute (a d : W × W × W) :
    Function.Commute (mult j a) (mult j d) := by
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, send j y = x :=
    ⟨(j.symm x.1,j.symm x.2.1,j.symm x.2.2),by simp [send]⟩
  simp only [mult_send]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> ring

def unit : Carrier T := send j (1,0,0)

variable (d z : W) (R S : ℕ → W)

def first : AddMonoid.End (Carrier T) := mult j (c,c^4+4*d,4*z)

/-- i ≥ 2 の実際の作用はこの 2 倍。 -/
def high (i : ℕ) : AddMonoid.End (Carrier T) :=
  mult j (E i, c^3*E i + c^2*E (i+1) + c*E (i+2) +
    (if i%2 = 0 then E (i+3) else 0) + 2*(if i = 2 then E 2*E 3 else R i),
    if i = 2 then 0 else S i)

include j in
theorem eight_zero : (8 : W) = 0 := by
  apply j.injective
  rw [← Nat.cast_ofNat (R:=W) (n:=8), ← nsmul_one, map_nsmul, map_zero,
    ← Nat.cast_smul_eq_nsmul Z8, show ((8 : ℕ) : Z8) = 0 by decide,zero_smul]

theorem square :
    ((first j c d z)^2) (unit j) = send j (c^2,2*c^5,c^8) := by
  change first j c d z (first j c d z (unit j)) = _
  simp only [first,unit,mult_send]
  congr 1
  refine Prod.ext (by dsimp; ring) (Prod.ext ?_ ?_) <;> dsimp
  · linear_combination c*d * eight_zero j
  · linear_combination (c*z+c^4*d+2*d^2) * eight_zero j

theorem fifth :
    (((first j c d z)^5) (unit j)).1 = j (c^5) ∧
    (((first j c d z)^5) (unit j)).2.1 = j (c^8) + (4:ℕ) • j (c^8 + 5*c^4*d) := by
  let L := first j c d z
  change (L (L (L (L (L (unit j)))))).1 = _ ∧ (L (L (L (L (L (unit j)))))).2.1 = _
  simp only [L,first,unit,mult_send]
  simp only [send]
  rw [← map_nsmul,← map_add]
  simp only [nsmul_eq_mul]
  constructor <;> congr 1 <;> ring

/-- k + i = 5 で中央成分の法 2 の剰余は二種類に限られる。 -/
theorem mixed_expansion (k i : ℕ) (hi : 2 ≤ i) (hk : k+i = 5) :
    let a := ((first j c d z)^k) (high j c E R S i (unit j))
    a.1 = j (c^k * E i) ∧ ∃ y : W, a.2.1 =
      j (if k ≤ 1 then c^3*E 5+c^2*E 6+c*E 7 else c^5*E 3+c^4*E 4+c^3*E 5)
        + (2:ℕ) • j y := by
  have m : k = 0 ∧ i = 5 ∨ k = 1 ∧ i = 4 ∨ k = 2 ∧ i = 3 ∨ k = 3 ∧ i = 2 := by omega
  let y := if k = 0 then R 5 else if k = 1 then c^4*E 4+c*R 4+2*d*E 4
    else if k = 2 then c^5*E 3+c^2*R 3+4*c*d*E 3
    else 2*c^6*E 2+c^3*E 2*E 3+6*c^2*d*E 2
  have ma : ∀ (f g : AddMonoid.End (Carrier T)) (x : Carrier T), (f*g) x = f (g x) :=
    fun _ _ _ => rfl
  refine ⟨?_, y, ?_⟩
  all_goals
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      simp only [show ∀ l : AddMonoid.End (Carrier T), l^3 = l * (l*l) from
        fun l => by rw [show 3 = 2+1 by rfl,pow_succ',pow_two],
        pow_two,pow_one,pow_zero,ma,AddMonoid.End.one_apply]
      simp only [first,high,unit,mult_send]
      simp only [send]
      try rw [← map_nsmul,← map_add]
      apply congrArg j
      norm_num [y,nsmul_eq_mul] <;> ring

/-- 普遍完全列の次数 1〜8 と階数 3 の直交束の次数 6。 -/
structure Whitney : Prop where
  w1 : U 1 + c = 0
  w2 : U 2 + c*U 1 + 2*E 2 = 0
  w3 : U 3 + c*U 2 + 2*(E 2*U 1 + E 3) = 0
  w4 : U 4 + c*U 3 + 2*(E 2*U 2 + E 3*U 1 + E 4) = 0
  w5 : U 5 + c*U 4 + 2*(E 2*U 3 + E 3*U 2 + E 4*U 1 + E 5) = 0
  w6 : U 6 + c*U 5 + 2*(E 2*U 4 + E 3*U 3 + E 4*U 2 + E 5*U 1 + E 6) = 0
  w7 : c*U 6 + 2*(E 2*U 5 + E 3*U 4 + E 4*U 3 + E 5*U 2 + E 6*U 1 + E 7) = 0
  w8 : 2*(E 2*U 6 + E 3*U 5 + E 4*U 4 + E 5*U 3 + E 6*U 2 + E 7*U 1 + E 8) = 0
  orth : -4*c*E 5 + 8*E 2*E 4 - 4*E 3^2 + 4*E 6 = 0

variable {k : Type} [Field k] [IsIntegral P] {p : P ⟶ Spec (.of k)}
    [Smooth p] [QuasiCompact p] {qp : QuasiProjective p}
    {u : Terms p} {V : Op P} {r : Resolution p}
    {a : Operators u (quotientChern V)}
    (name : ∀ l, j (ordinaryWord c E l) = b l)
    (w : Whitney c E U)

include name w in
theorem from_ordinary (s : CH P 8 →+ CH T 8)
    (one : restrictAll s ((corrected u).gen (baseSource qp)) = unit j)
    (act : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x : Carrier P, x ∈ (corrected u).M n →
      restrictAll s (a.op i x) = action (first j c d z) (high j c E R S) i (restrictAll s x))
    (h : Operators.InitialSpan (quotientChern V))
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) : after b s x.val ∈ seedGroup := by
  have pc : j (c^2) = b cSq := by simpa [ordinaryWord,cSq] using name cSq
  have pf : j (c^5) = b cFive := by simpa [ordinaryWord,cFive] using name cFive
  have p2 : j (E 2) = b (factor 6) := by simpa [ordinaryWord,factor] using name (factor 6)
  have p5 : j (E 5) = b (factor 3) := by simpa [ordinaryWord,factor] using name (factor 3)
  have p8 : j (E 8) = b (factor 0) := by simpa [ordinaryWord,factor] using name (factor 0)
  have p23 : j (E 2 * E 3) = b ⟨(0,{6,5}),by decide⟩ := by
    simpa [ordinaryWord,show (6:Fin 7) ≠ 5 by decide] using name ⟨(0,{6,5}),by decide⟩
  have s52 : j (c^3*E 2) = b ⟨(3,{6}),by decide⟩ := by
    simpa [ordinaryWord] using name ⟨(3,{6}),by decide⟩
  have s53 : j (c^2*E 3) = b ⟨(2,{5}),by decide⟩ := by
    simpa [ordinaryWord] using name ⟨(2,{5}),by decide⟩
  have s54 : j (c*E 4) = b ⟨(1,{4}),by decide⟩ := by
    simpa [ordinaryWord] using name ⟨(1,{4}),by decide⟩
  have s83 : j (c^5*E 3) = b ⟨(5,{5}),by decide⟩ := by
    simpa [ordinaryWord] using name ⟨(5,{5}),by decide⟩
  have s84 : j (c^4*E 4) = b ⟨(4,{4}),by decide⟩ := by
    simpa [ordinaryWord] using name ⟨(4,{4}),by decide⟩
  have s85 : j (c^3*E 5) = b ⟨(3,{3}),by decide⟩ := by
    simpa [ordinaryWord] using name ⟨(3,{3}),by decide⟩
  have s86 : j (c^2*E 6) = b ⟨(2,{2}),by decide⟩ := by
    simpa [ordinaryWord] using name ⟨(2,{2}),by decide⟩
  have s87 : j (c*E 7) = b ⟨(1,{1}),by decide⟩ := by
    simpa [ordinaryWord] using name ⟨(1,{1}),by decide⟩
  have proj : coeff b (factor 0) (j (c^8)) = 4 :=
    project_eight c (E 2) (E 3) (E 4) (E 5) (E 6) (E 7) (E 8)
      (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) (eight_zero j)
      w.w1 w.w2 w.w3 w.w4 w.w5 w.w6 w.w7 w.w8 w.orth b j.toAddMonoidHom
      s83 s84 s85 s86 s87 p8
  have second : high j c E R S 2 (unit j) =
      send j (E 2,c^3*E 2+c^2*E 3+c*E 4+E 5+2*(E 2*E 3),0) := by
    simp only [high,unit,mult_send]
    norm_num
  refine on_fiber b (first j c d z) (high j c E R S) (unit j) s one
    (fun i _ _ => mult_commute j _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ act h h₂ h₅ x
  · rw [square]; exact pc
  · rw [square]
    change j (2*c^5) = _
    rw [← pf,← map_nsmul,two_smul,two_mul]
  · rw [square]; exact proj
  · rw [second]; exact p2
  · rw [second]
    simp only [send,two_mul,map_add,s52,s53,s54,p5,p23,coeff_basis]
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
      simp only [pow_zero,one_mul,pow_one,p5,s52,s53,s54,coeff_basis] <;> decide
  · intro m i hi hm
    obtain ⟨y,hy⟩ := (mixed_expansion j c E d z R S m i hi hm).2
    rw [hy,map_add,map_nsmul]
    have hz : ∀ t v : Z8, t = 0 → 4*(t+(2:ℕ) • v) = 0 := by decide
    apply hz
    split <;> simp only [map_add,s83,s84,s85,s86,s87,coeff_basis] <;> decide

#print axioms from_ordinary
#check @from_ordinary

end H4.Work.T09.Seed
end
