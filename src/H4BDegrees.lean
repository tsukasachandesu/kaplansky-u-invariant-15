import H4BModelPairs

/-! # B1　Segre 作用から得た一次と二次の補正項の余次元 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.Stacks433.A3 H4.Work.T06
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 760000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {G : Type} [AddCommGroup G] {L : ℤ → AddSubgroup G}

private def Shift (L : ℤ → AddSubgroup G) (n : ℕ) (f : AddMonoid.End G) : Prop :=
  ∀ d : ℤ, ∀ x ∈ L d, f x ∈ L (d-n)

variable {i j : ℕ} {a b : AddMonoid.End G}

private theorem Shift.mul (ha : Shift L i a) (hb : Shift L j b) : Shift L (i+j) (a*b) := by
  intro d x hx
  rw [show d-↑(i+j : ℕ) = d-j-i by omega]
  exact ha _ _ (hb d x hx)

private theorem Shift.add (ha : Shift L i a) (hb : Shift L i b) : Shift L i (a+b) :=
  fun d x hx => (L _).add_mem (ha d x hx) (hb d x hx)

private theorem Shift.sub (ha : Shift L i a) (hb : Shift L i b) : Shift L i (a-b) :=
  fun d x hx => (L _).sub_mem (ha d x hx) (hb d x hx)

private theorem Shift.scale (ha : Shift L i a) (n : ℕ) : Shift L i (n*a) := by
  rw [← nsmul_one,smul_mul_assoc,one_mul]
  intro d x hx
  rw [AddMonoidHom.nsmul_apply]
  exact (L _).nsmul_mem (ha d x hx) n

private theorem Shift.pow (ha : Shift L i a) (n : ℕ) : Shift L (i*n) (a^n) := by
  induction n with
  | zero => intro d x hx; simpa using hx
  | succ n ih => rw [Nat.mul_succ,pow_succ]; exact ih.mul ha

private theorem shifts {c : ℕ → AddMonoid.End G} (h : ∀ i, Shift L i (c i)) :
    Shift L 3 (Todd.t c) ∧ Shift L 6 (Todd.t2 c) := by
  have s : Shift L 3 (Todd.s3 c) :=
    (((h 1).pow 3).sub (((h 1).scale 3).mul (h 2))).add ((h 3).scale 3)
  have b : Shift L 6 (Todd.pairCubes c) := by
    have b1 := ((h 2).pow 3).sub ((((h 1).scale 3).mul (h 2)).mul (h 3))
    have b2 := b1.add (((h 3).pow 2).scale 3)
    have b3 := b2.add ((((h 1).pow 2).scale 3).mul (h 4))
    have b4 := b3.sub (((h 2).scale 3).mul (h 4))
    exact (b4.sub (((h 1).scale 3).mul (h 5))).add ((h 6).scale 3)
  exact ⟨fun d x hx => (L _).neg_mem (s d x hx),(b.scale 7).sub ((s.pow 2).scale 3)⟩

end

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [CompactSpace P]

theorem push_degree (W : Source p) (d : ℤ) (desc : DivisorCriterion W.f) :
    letI := source_noetherian p W
    ∀ z ∈ (inCH (W.f ≫ₘ p) 8 d).range, properPush W.f desc 8 z ∈ (inCH p 8 d).range := by
  have := source_noetherian p W
  rintro _ ⟨a,rfl⟩
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨QuotientAddGroup.mk (properPushforward (fieldBase k) (W.f ≫ₘ p) p W.f rfl d z),?_⟩
  rw [← inCH_reduce p 8,← inCH_reduce (W.f ≫ₘ p) 8,properPush_reduce]
  exact congrArg (reduce 8) (push_commutes (fieldBase k) _ p p W.f z)

variable (M : Models p)

omit [QuasiCompact p] [CompactSpace P] in
theorem source_degrees (W : Source p) :
    letI := source_noetherian p W
    let z := prime 8 (genericPoint W.Y)
    let a := cap M projections W
    Todd.t a z ∈ (inCH (W.f ≫ₘ p) 8 (W.dim - (3 : ℤ))).range ∧
    Todd.t2 a z ∈ (inCH (W.f ≫ₘ p) 8 (W.dim - (6 : ℤ))).range := by
  have := source_noetherian p W
  let D := chernData M
  let q := W.f ≫ₘ p
  let L := fun d => (inCH q 8 d).range
  have h : ∀ i, Shift L i (D.cap W i) := by
    change ∀ i, Shift L i (cap M projections W i)
    rw [← A4.cap_act M (Cotangent.smooth_dimensions p M)]
    rintro i d _ ⟨a,rfl⟩
    exact ⟨_,(act_on q 8 (A4.virtualTangent M W) i d a).symm⟩
  let z := prime 8 (genericPoint W.Y)
  have top : z ∈ L (W.dim : ℤ) := by
    have e : (W.dim : ℤ) = dim q (genericPoint W.Y) := (dim_height q _).symm
    rw [e]
    exact ⟨_,inCH_point q 8 _⟩
  obtain ⟨f,g⟩ := shifts h
  exact ⟨f _ _ top,g _ _ top⟩

#print axioms source_degrees
end H4.Stacks433.B
end
