import H4SeedProducts
import H4SeedWeights

/-!
# 初期体上の二つの係数

分裂準同型の定義域は次数別の M に限る。補正した三成分群全体の
分裂写像も、周囲の群からの重みの延長も使わず、二つの整数倍を分けて得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Kaplansky
namespace H4.LM.Truncated.Operators
open Generic.Cycles Generic.Cycles.Frame Generic.Cycles.Diagonal Corrected IAS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
  [Smooth p] [QuasiCompact p] {qp : QuasiProjective p}
  {u : Terms p} {Q U : Op P} {a : Operators u Q} {s : Split}

/-- 補正部分群上だけで使う分裂後の等式。 -/
structure Specialization (a : Operators u Q) (qp : QuasiProjective p) (s : Split) where
  res : ∀ d : ℤ, (corrected u).M d →+ s.A
  unit : res 0 ⟨_,(baseSource_unit qp u).1⟩ = 1
  v : ∀ d : ℤ, d = 2 ∨ d = 5 → ∀ x : (corrected u).M (d+3),
    res d ⟨_,(corrected u).v_mem d x.property⟩ = s.A.v * res (d+3) x
  chern : ∀ (n i : ℕ), 0 < i → n+i ≤ 8 → ∀ x : (corrected u).M n,
    ∀ h : a.op i x ∈ (corrected u).M (↑(n+i) : ℤ),
    res (↑(n+i) : ℤ) ⟨_,h⟩ = (if i = 1 then s.C₁ else s.C i) * res n x

namespace Specialization
variable (f : Specialization a qp s)

theorem specialize {n x t} (m : a.Monomial qp n x t) (hn : n ≤ 8) :
    s.Word n (f.res n ⟨x,m.mem hn⟩) ∧
    (t → s.A.v ^ 2 * f.res n ⟨x,m.mem hn⟩ = 0) := by
  induction m with
  | unit =>
    exact ⟨f.unit.symm ▸ Split.Word.unit,False.elim⟩
  | @mul n x t i hi w ih =>
    have le : n ≤ 8 := by omega
    obtain ⟨hw,ht⟩ := ih le
    rw [f.chern n i hi hn ⟨x,w.mem le⟩]
    by_cases e : i = 1
    · subst i
      rw [if_pos rfl]
      refine ⟨.first hw,fun h => ?_⟩
      rw [mul_left_comm,ht (h.resolve_left (by decide)),mul_zero]
    · have lo : 2 ≤ i := by omega
      rw [if_neg e]
      refine ⟨.higher i lo hw,fun _ => ?_⟩
      rw [← mul_assoc,s.chern i lo (by omega),s.kill_one,zero_mul]

/-- 部分群上の読み取りを、積からその整数一次結合へ延長。 -/
private theorem span_read {n : ℕ} (hn : n ≤ 8) (g : s.A →+ H4.R) (B : AddSubgroup H4.R)
    (read : ∀ y, s.Word n y → (n = 8 → s.A.v ^ 2 * y = 0) → g y ∈ B)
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

/-- 初期値の二つの生成元の係数。第 3 項は分裂後の群そのもので消える。 -/
theorem coordinates (f : Specialization c qp s)
    (h : InitialSpan (quotientChern U))
    (b : s.Five) (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) :
    ∃ m n : ℤ, s.single (f.res 2 x) =
      m • (2 + H4.R.v) + n • (H4.R.v * (2 + H4.R.v)) := by
  obtain ⟨y,hy,z,hz,w,hw,e⟩ := c.decompose qp h h₂ h₅ x.property
  let y' : (corrected u).M 2 := ⟨y,products_mem (by decide) hy⟩
  let z' : (corrected u).M 5 := ⟨z,products_mem (by decide) hz⟩
  let w' : (corrected u).M 8 := ⟨w,products_mem (by decide) hw⟩
  let vm (d : ℤ) (t : (corrected u).M (d+3)) : (corrected u).M d :=
    ⟨_,(corrected u).v_mem d t.property⟩
  have ve (d : ℤ) (hd : d = 2 ∨ d = 5) (t : (corrected u).M (d+3)) :
      f.res d (vm d t) = s.A.v * f.res (d+3) t := f.v d hd t
  let read (v : s.A) : s.A →+ H4.R := s.single.comp (AddMonoidHom.mulLeft v)
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (f.span_read (n:=2) (by decide)
    s.single (AddSubgroup.zmultiples (2 + H4.R.v)) (fun _ a _ => a.single_two) hy)
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (f.span_read (n:=5) (by decide)
    (read s.A.v) (AddSubgroup.zmultiples (H4.R.v * (2 + H4.R.v)))
    (fun _ a _ => b.single_five a) hz)
  have zero := f.span_read (n:=8) (by decide) (read (s.A.v ^ 2)) ⊥ (by
    intro t _ ht
    change s.single (s.A.v ^ 2 * t) = 0
    rw [ht rfl,map_zero]) hw
  change s.single (s.A.v ^ 2 * f.res 8 w') = 0 at zero
  change m • (2 + H4.R.v) = s.single (f.res 2 y') at hm
  change n • (H4.R.v * (2 + H4.R.v)) = s.single (s.A.v * f.res 5 z') at hn
  refine ⟨m,n,?_⟩
  have ex : x = y' + vm 2 (z' + vm 5 w') := Subtype.ext e
  rw [ex,map_add,ve 2 (.inl rfl)]
  change s.single (f.res 2 y' + s.A.v * f.res 5 (z' + vm 5 w')) = _
  rw [map_add (f.res 5),ve 5 (.inr rfl),mul_add,← mul_assoc,← pow_two,
    map_add,map_add,hm,hn]
  change _ + (_ + s.single (s.A.v ^ 2 * f.res 8 w')) = _
  rw [zero,add_zero]

theorem seed (f : Specialization c qp s)
    (h : InitialSpan (quotientChern U))
    (b : s.Five) (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) :
    ∃ m n, same (splitCoeff (s.single (f.res 2 x))) (generated m n) := by
  obtain ⟨m,n,e⟩ := f.coordinates h b h₂ h₅ x
  have z : (weight (splitCoeff (s.single (f.res 2 x))) : ZMod 8) = ((0 : ℤ) : ZMod 8) := by
    rw [splitCoeff_weight,e,map_add,map_zsmul,map_zsmul,H4.R.killed_C₂,H4.R.killed_vC₅]
    simp
  rw [ZMod.intCast_eq_intCast_iff'] at z
  exact (Kaplansky.kernel _).mp (by simpa [H] using z)

#print axioms coordinates
#print axioms seed
end Specialization
end H4.LM.Truncated.Operators
end
