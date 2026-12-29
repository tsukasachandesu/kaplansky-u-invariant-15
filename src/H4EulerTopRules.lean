import H4EulerPointNumber

/-!
# 最高次数の積を決める九つの関係

指数は Q₁,…,Q₈ の順。sᵢ は直交関係、r₇ と r₈ は階数 6 の束の逆級数から来る。
Q₁ の平方は消さない。交点数の基準は六つの射影束上の点切断で与える。
-/
noncomputable section
namespace H4.Stacks433.Two.Ground.TopNumbers
set_option maxHeartbeats 600000

structure Expo where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ
  deriving DecidableEq

instance : Add Expo := ⟨fun v w =>
  ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d,v.e+w.e,v.f+w.f,v.g+w.g,v.h+w.h⟩⟩

def point : Expo := ⟨0,0,1,1,1,1,1,1⟩

inductive Rule
  | s2 | s3 | s4 | s5 | s6 | s7 | s8 | r7 | r8

def terms : Rule → List (ℤ × Expo)
  | .s2 => [(1,⟨0,2,0,0,0,0,0,0⟩),
            (-2,⟨1,0,1,0,0,0,0,0⟩),
            (2,⟨0,0,0,1,0,0,0,0⟩)]
  | .s3 => [(1,⟨0,0,2,0,0,0,0,0⟩),
            (-2,⟨0,1,0,1,0,0,0,0⟩),
            (2,⟨1,0,0,0,1,0,0,0⟩),
            (-2,⟨0,0,0,0,0,1,0,0⟩)]
  | .s4 => [(1,⟨0,0,0,2,0,0,0,0⟩),
            (-2,⟨0,0,1,0,1,0,0,0⟩),
            (2,⟨0,1,0,0,0,1,0,0⟩),
            (-2,⟨1,0,0,0,0,0,1,0⟩),
            (2,⟨0,0,0,0,0,0,0,1⟩)]
  | .s5 => [(1,⟨0,0,0,0,2,0,0,0⟩),
            (-2,⟨0,0,0,1,0,1,0,0⟩),
            (2,⟨0,0,1,0,0,0,1,0⟩),
            (-2,⟨0,1,0,0,0,0,0,1⟩)]
  | .s6 => [(1,⟨0,0,0,0,0,2,0,0⟩),
            (-2,⟨0,0,0,0,1,0,1,0⟩),
            (2,⟨0,0,0,1,0,0,0,1⟩)]
  | .s7 => [(1,⟨0,0,0,0,0,0,2,0⟩),
            (-2,⟨0,0,0,0,0,1,0,1⟩)]
  | .s8 => [(1,⟨0,0,0,0,0,0,0,2⟩)]
  | .r7 => [(1,⟨0,0,0,0,0,0,1,0⟩),
            (-2,⟨0,1,0,0,1,0,0,0⟩),
            (1,⟨2,0,0,0,1,0,0,0⟩),
            (4,⟨0,2,1,0,0,0,0,0⟩),
            (-4,⟨2,1,1,0,0,0,0,0⟩),
            (-8,⟨1,3,0,0,0,0,0,0⟩),
            (1,⟨4,0,1,0,0,0,0,0⟩),
            (12,⟨3,2,0,0,0,0,0,0⟩),
            (-6,⟨5,1,0,0,0,0,0,0⟩),
            (1,⟨7,0,0,0,0,0,0,0⟩)]
  | .r8 => [(1,⟨0,0,0,0,0,0,0,1⟩),
            (-2,⟨0,1,0,0,0,1,0,0⟩),
            (1,⟨2,0,0,0,0,1,0,0⟩),
            (4,⟨0,2,0,1,0,0,0,0⟩),
            (-4,⟨2,1,0,1,0,0,0,0⟩),
            (8,⟨0,4,0,0,0,0,0,0⟩),
            (1,⟨4,0,0,1,0,0,0,0⟩),
            (-20,⟨2,3,0,0,0,0,0,0⟩),
            (18,⟨4,2,0,0,0,0,0,0⟩),
            (-7,⟨6,1,0,0,0,0,0,0⟩),
            (1,⟨8,0,0,0,0,0,0,0⟩)]

def pairing (v : Expo → ℤ) (w : Expo) : List (ℤ × Expo) → ℤ
  | [] => 0
  | (c,m) :: t => c * v (w+m) + pairing v w t

structure Laws (v : Expo → ℤ) : Prop where
  base : v point = 64
  rel (r : Rule) (w : Expo) : pairing v w (terms r) = 0

/-- 一つの関係で m が奇数回残れば、ほかの奇係数の項を先に決められる。 -/
def delta (m : Expo) : Expo → ℤ := fun x => if x = m then 1 else 0

theorem extract {v u : Expo → ℤ} (m w : Expo) (l : List (ℤ × Expo)) {d : ℤ}
    (h : ∀ z ∈ l, w + z.2 ≠ m → d ∣ z.1 * (v (w+z.2) - u (w+z.2))) :
    d ∣ (pairing v w l - pairing u w l) - pairing (delta m) w l * (v m - u m) := by
  induction l with
  | nil => simp [pairing]
  | cons z t ih =>
    obtain ⟨c,x⟩ := z
    specialize ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [pairing,add_mul]
    by_cases he : w + x = m
    · rw [he,show delta m m = 1 from if_pos rfl]
      convert ih using 1
      ring
    · have h' : d ∣ c * (v (w+x) - u (w+x)) := h (c,x) List.mem_cons_self he
      rw [show delta m (w+x) = 0 from if_neg he]
      convert dvd_add h' ih using 1 <;> first | rfl | ring

def checked (u : Expo → ℤ) (level : Expo → ℕ) (m : Expo) (r : Rule) (w : Expo) : Bool :=
  if m = point then decide (u m = 64)
  else decide (pairing u w (terms r) = 0) &&
    decide (Int.gcd 2 (pairing (delta m) w (terms r)) = 1) &&
    (terms r).all fun z =>
      let x := w + z.2
      decide (x = m ∨ (0 < level x ∧ (2 ∣ z.1 ∨ level x < level m)))

theorem determine_mod {v : Expo → ℤ} (hv : Laws v) (u : Expo → ℤ) (level : Expo → ℕ)
    (hc : ∀ m, 0 < level m → ∃ r w, checked u level m r w = true)
    (n : ℕ) : ∀ m, 0 < level m → (2:ℤ)^n ∣ v m - u m := by
  induction n with
  | zero => simp
  | succ n prev =>
    intro m
    induction m using WellFounded.induction (measure level).wf with
    | h m ih =>
      intro hm
      obtain ⟨r,w,h⟩ := hc m hm
      unfold checked at h
      split at h
      · rename_i e
        rw [e] at *
        rw [hv.base,of_decide_eq_true h,sub_self]
        exact dvd_zero _
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
      obtain ⟨⟨hu,hg⟩,ht⟩ := h
      have hd := extract (v:=v) (u:=u) m w (terms r) (d:=(2:ℤ)^(n+1)) (by
        intro z hz ne
        obtain ⟨hl,he|ho⟩ := (ht z hz).resolve_left ne
        · rw [pow_succ']
          exact mul_dvd_mul he (prev _ hl)
        · exact dvd_mul_of_dvd_right (ih (w+z.2) ho hl) _)
      rw [hv.rel,hu,sub_self,zero_sub,dvd_neg] at hd
      exact ((Int.isCoprime_iff_gcd_eq_one.mpr hg).pow_left).dvd_of_dvd_mul_left hd

/-- すべての 2 冪での一致から整数の等式を得る。 -/
theorem determine {v : Expo → ℤ} (hv : Laws v) (u : Expo → ℤ) (level : Expo → ℕ)
    (hc : ∀ m, 0 < level m → ∃ r w, checked u level m r w = true)
    (m : Expo) (hm : 0 < level m) : v m = u m := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (determine_mod hv u level hc (v m-u m).natAbs m hm)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

#print axioms determine

end H4.Stacks433.Two.Ground.TopNumbers
end
