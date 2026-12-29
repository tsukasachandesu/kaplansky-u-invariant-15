import H4SeedAmbientWords
import H4SeedModuleBasis
import H4SeedCoordinates

/-!
# 初期条件 (H) を部分加群の座標で証明する

分裂写像の値域は周囲の環でよい。余次元 2 の像が選んだ持ち上げの
部分加群に入ることも、座標の合同式と同時に導く。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky
namespace H4.LM.Truncated.Operators
open Generic.Cycles Generic.Cycles.Frame Generic.Cycles.Diagonal Corrected IAS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
  [Smooth p] [QuasiCompact p] {qp : QuasiProjective p}
  {u : Terms p} {Q U : Op P} {a : Operators u Q} {s : H4.Initial.Incidence}

structure AmbientSpecialization (a : Operators u Q) (qp : QuasiProjective p) (s : H4.Initial.Incidence) where
  res : ∀ d : ℤ, (corrected u).M d →+ s.A
  unit : res 0 ⟨_,(baseSource_unit qp u).1⟩ = 1
  v : ∀ d : ℤ, d = 2 ∨ d = 5 → ∀ x : (corrected u).M (d+3),
    res d ⟨_,(corrected u).v_mem d x.property⟩ = s.A.v * res (d+3) x
  chern : ∀ (n i : ℕ), 0 < i → n+i ≤ 8 → ∀ x : (corrected u).M n,
    ∀ h : a.op i x ∈ (corrected u).M (↑(n+i) : ℤ),
    res (↑(n+i) : ℤ) ⟨_,h⟩ = s.chernClass i * res n x

namespace AmbientSpecialization
variable (f : AmbientSpecialization a qp s)

theorem specialize {n x t} (m : a.Monomial qp n x t) (hn : n ≤ 8) :
    s.Shape n (f.res n ⟨x,m.mem hn⟩) ∧
    (t → s.A.v ^ 2 * f.res n ⟨x,m.mem hn⟩ = 0) := by
  induction m with
  | unit =>
    refine ⟨Or.inl ?_,False.elim⟩
    rw [pow_zero]; exact f.unit
  | @mul n x t i hi w ih =>
    have le : n ≤ 8 := by omega
    obtain ⟨hw,ht⟩ := ih le
    rw [f.chern n i hi hn ⟨x,w.mem le⟩]
    refine ⟨s.next_shape hw i hi,?_⟩
    rintro (lo | h)
    · rw [← mul_assoc,s.kill_one i lo (by omega),zero_mul]
    · rw [mul_left_comm,ht h,mul_zero]

private theorem span {n : ℕ} (hn : n ≤ 8) (g : s.A →+ s.A) (B : AddSubgroup s.A)
    (read : ∀ y, s.Shape n y → (n = 8 → s.A.v ^ 2 * y = 0) → g y ∈ B)
    {x : Carrier P} (hx : x ∈ a.products qp n) :
    g (f.res n ⟨x,products_mem hn hx⟩) ∈ B := by
  let M := (corrected u).M n
  let K := B.comap (g.comp (f.res n))
  have incl : a.products qp n ≤ K.map M.subtype.toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro z ⟨t,m,h⟩
    obtain ⟨hw,ht⟩ := f.specialize m hn
    exact ⟨⟨z,m.mem hn⟩,read _ hw (fun e => ht (h e)),rfl⟩
  obtain ⟨⟨y,hy⟩,h,e⟩ := incl hx
  change y = x at e
  subst y
  exact h

variable {r : Resolution p} {c : Operators u (quotientChern U)}

/-- 初期像を含むには次数 2 の形と、次数 5 の形の v 倍を含めばよい。 -/
theorem image_le (f : AmbientSpecialization c qp s) (B : AddSubgroup s.A)
    (two_mem : ∀ x, s.Shape 2 x → x ∈ B)
    (five_mem : ∀ x, s.Shape 5 x → s.A.v * x ∈ B)
    (h : InitialSpan (quotientChern U))
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) : f.res 2 x ∈ B := by
  obtain ⟨y,hy,z,hz,w,hw,e⟩ := c.decompose qp h h₂ h₅ x.property
  let y' : (corrected u).M 2 := ⟨y,products_mem (by decide) hy⟩
  let z' : (corrected u).M 5 := ⟨z,products_mem (by decide) hz⟩
  let w' : (corrected u).M 8 := ⟨w,products_mem (by decide) hw⟩
  let vm (d : ℤ) (t : (corrected u).M (d+3)) : (corrected u).M d :=
    ⟨_,(corrected u).v_mem d t.property⟩
  have ve (d : ℤ) (hd : d = 2 ∨ d = 5) (t : (corrected u).M (d+3)) :
      f.res d (vm d t) = s.A.v * f.res (d+3) t := f.v d hd t
  have two : f.res 2 y' ∈ B :=
    f.span (n:=2) (by decide) (AddMonoidHom.id _) B (fun x a _ => two_mem x a) hy
  have five : s.A.v * f.res 5 z' ∈ B :=
    f.span (n:=5) (by decide) (AddMonoidHom.mulLeft s.A.v) B (fun x a _ => five_mem x a) hz
  have eight : s.A.v ^ 2 * f.res 8 w' ∈ B :=
    f.span (n:=8) (by decide) (AddMonoidHom.mulLeft (s.A.v ^ 2)) B (by
      intro t _ ht
      change s.A.v ^ 2 * t ∈ B
      rw [ht rfl]; exact B.zero_mem) hw
  have ex : x = y' + vm 2 (z' + vm 5 w') := Subtype.ext e
  rw [ex,map_add,ve 2 (.inl rfl)]
  change f.res 2 y' + s.A.v * f.res 5 (z' + vm 5 w') ∈ B
  rw [map_add (f.res 5),ve 5 (.inr rfl),mul_add,← mul_assoc,← pow_two]
  exact B.add_mem two (B.add_mem five eight)

theorem good (f : AmbientSpecialization c qp s) (d : s.ModuleFrame)
    (h : InitialSpan (quotientChern U))
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) : f.res 2 x ∈ d.good :=
  f.image_le d.good (fun _ => d.two) (fun _ => d.five) h h₂ h₅ x

theorem seed (f : AmbientSpecialization c qp s) (d : s.ModuleFrame)
    (h : InitialSpan (quotientChern U))
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) :
    ∃ y : d.M, y.val = f.res 2 x ∧ ∃ m n, same (splitCoeff (d.single y)) (generated m n) := by
  obtain ⟨y,hy,eq⟩ := f.good d h h₂ h₅ x
  refine ⟨y,eq,(Kaplansky.kernel _).mp ?_⟩
  have z : (weight (splitCoeff (d.single y)) : ZMod 8) = ((0 : ℤ) : ZMod 8) := by
    rw [splitCoeff_weight,Int.cast_zero]
    exact hy
  rw [ZMod.intCast_eq_intCast_iff'] at z
  simpa [H] using z

#print axioms good
#print axioms seed
end AmbientSpecialization
end H4.LM.Truncated.Operators
end
