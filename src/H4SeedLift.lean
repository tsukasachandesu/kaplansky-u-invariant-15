import H4Refined

/-!
# 改訂案 §7 の分裂基底の持ち上げ

H4Refined.LiftBasis の生成の議論を使う。独立性は B での三成分を
順に読み、R ↪ B を使って示す。補正側の自由性や双対な汎関数は仮定しない。
-/
noncomputable section
namespace H4.Initial
open Module
set_option backward.isDefEq.respectTransparency false
variable {ι M C : Type*} [Fintype ι]
  [AddCommGroup M] [Module R M] [AddCommGroup C] [Module Z8 C]

/-- 分裂後の M ⊂ CH(ℤ/8)[t]/t³ の三成分。
    定数項が消えるときの主張は改訂案の還元補題 (K)。 -/
structure Components (M C : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup C] [Module Z8 C] where
  red : M →+ C
  t : M →+ C
  tt : M →+ C
  v₀ : ∀ x, red (R.v • x) = 0
  v₁ : ∀ x, t (R.v • x) = (-2 : ℤ) • red x
  v₂ : ∀ x, tt (R.v • x) = (-2 : ℤ) • t x
  ker : ∀ x, red x = 0 → ∃ y, x = R.v • y

namespace Components

variable (q : Components M C) (b : Basis ι Z8 C) (e : ι → M)
    (lift : ∀ i, q.red (e i) = b i)

theorem scalars (r : R) (x : M) : q.red (r • x) = R.aug r • q.red x := by
  rw [R.expansion r]
  simp only [map_add,map_nsmul,map_one,map_mul,add_smul,one_smul,smul_assoc,
    sq, mul_smul, q.v₀, show R.aug R.v = 0 from rfl,zero_mul,smul_zero,add_zero]

def synth : (ι → R) →ₗ[R] M where
  toFun a := ∑ i, a i • e i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,mul_smul]

include lift in
theorem constant (a : ι → R) :
    q.red (synth e a) = b.equivFun.symm (fun i => R.aug (a i)) := by
  change q.red (∑ i, a i • e i) = _
  simp only [map_sum,q.scalars,lift,b.equivFun_symm_apply]

include lift in
theorem scalar_zero (a : ι → R) (m : ℤ) (h : m • q.red (synth e a) = 0) (i : ι) :
    m • R.aug (a i) = 0 := by
  rw [q.constant b e lift,← map_zsmul] at h
  have g := b.equivFun.symm.injective (h.trans (map_zero _).symm)
  exact congrFun g i

include lift in
theorem independent : Function.Injective (synth e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have h₀ (i : ι) : R.v ∣ a i := by
    apply (R.aug_exact _).mp
    simpa using q.scalar_zero b e lift a 1 (by rw [ha,map_zero,smul_zero]) i
  choose c hc using h₀
  have ea : a = R.v • c := funext hc
  have h₁ : (-2 : ℤ) • q.red (synth e c) = 0 := by
    rw [← q.v₁,← map_smul,← ea,ha,map_zero]
  have div (r : R) (h : (-2 : ℤ) • R.aug r = 0) :
      R.v * r = R.v * (R.v * R.mk r.b.val 0 0) := by
    exact (show ∀ z : R, (-2 : ℤ) • R.aug z = 0 →
      R.v * z = R.v * (R.v * R.mk z.b.val 0 0) by decide) r h
  let d : ι → R := fun i => R.mk (c i).b.val 0 0
  have ed : a = R.v • (R.v • d) :=
    ea.trans (funext fun i => div _ (q.scalar_zero b e lift _ _ h₁ i))
  have h₂ : (4 : ℤ) • q.red (synth e d) = 0 := by
    rw [show (4:ℤ) = -2 * -2 by decide,mul_smul,← q.v₁,← q.v₂,
      ← map_smul,← map_smul,← ed,ha,map_zero]
  have last : ∀ z : R, (4 : ℤ) • R.aug z = 0 → R.v * (R.v * z) = 0 := by decide
  exact ed.trans (funext fun i => last _ (q.scalar_zero b e lift d 4 h₂ i))

include lift in
theorem generate : Function.Surjective (synth e) := by
  let l : Generic.Lift _ _ (synth e).toAddMonoidHom := {
    vS := (LinearMap.lsmul R (ι → R) R.v).toAddMonoidHom
    vT := (LinearMap.lsmul R M R.v).toAddMonoidHom
    comm := fun a => map_smul (synth e) R.v a
    nil := by
      intro y
      change R.v • (R.v • (R.v • y)) = 0
      rw [← mul_smul,← mul_smul,← sq,← pow_succ,R.cube,zero_smul]
    modV := by
      intro y
      let a := fun i => R.constants (b.equivFun (q.red y) i)
      have hy : q.red (synth e a) = q.red y := by
        rw [q.constant b e lift]
        exact b.equivFun.symm_apply_apply _
      obtain ⟨z,hz⟩ := q.ker (y - synth e a) (by rw [map_sub,hy,sub_self])
      exact ⟨a,z,by change y = synth e a + R.v • z; rw [← hz,add_sub_cancel]⟩ }
  exact l.surj

/-- 既存の LiftBasis へ戻す。対写像は上で得た基底の座標で与える。 -/
def liftBasis [DecidableEq ι] (h : ∀ i, q.red (e i) = b i) : LiftBasis ι M C := by
  let f := LinearEquiv.ofBijective (synth e)
    ⟨q.independent b e h,q.generate b e h⟩
  refine ⟨q.red,q.scalars,q.ker,b,e,h,f.symm.toLinearMap,?_⟩
  intro i j
  have hi : f (Pi.single i 1) = e i := by
    change (∑ k, (Pi.single i (1 : R) : ι → R) k • e k) = e i
    simp [Pi.single_apply]
  change R.aug (f.symm (e i) j) = _
  rw [← hi,f.symm_apply_apply]
  simp [Pi.single_apply,eq_comm]

#print axioms liftBasis
end Components
end H4.Initial
end
