import H4D5Direction

/-!
# 接方向の計算を局所環上の Leibniz 則に帰着する

環の同型と基礎体の拡大を同時に扱うため、接方向を各関数の微分の値で表す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka
open scoped TensorProduct
variable {R S C : Type} [CommRing R] [CommRing S] [CommRing C]

/-- 相対接方向を値で記す。 -/
structure Rule (a : R →+* C) (δ : R → C) : Prop where
  add : ∀ x y, δ (x + y) = δ x + δ y
  mul : ∀ x y, δ (x * y) = a x * δ y + a y * δ x

variable (k) [Algebra k R] [Algebra R C]

def read (D : Module.Dual C (Forms k R C)) (x : R) := D (df k C x)

theorem read_rule (D : Module.Dual C (Forms k R C)) :
    Rule (algebraMap R C) (read k D) := by
  let t := TensorProduct.mk R C (KaehlerDifferential k R) 1
  let m := (D.restrictScalars R).comp t
  constructor
  · intro x y
    change m ((KaehlerDifferential.D k R) (x+y)) = _
    rw [map_add,map_add]
    rfl
  intro x y
  change m ((KaehlerDifferential.D k R) (x*y)) = _
  rw [Derivation.leibniz,map_add,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def]
  rfl

theorem read_const (D : Module.Dual C (Forms k R C)) (x : k) :
    read k D (algebraMap k R x) = 0 := by
  rw [read,df,Derivation.map_algebraMap,TensorProduct.tmul_zero,map_zero]

theorem rule_read (δ : R → C) (rule : Rule (algebraMap R C) δ)
    (zero : ∀ x, δ (algebraMap k R x) = 0) :
    ∃ D : Module.Dual C (Forms k R C), read k D = δ := by
  let := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R C := .of_algebraMap_eq fun _ => rfl
  let l : R →ₗ[k] C :=
    { toFun := δ
      map_add' := rule.add
      map_smul' := by
        intro c x
        change δ (c • x) = c • δ x
        rw [Algebra.smul_def,rule.mul,zero,mul_zero,add_zero,Algebra.smul_def]
        rfl }
  let d : Derivation k R C := Derivation.mk' l (by
    intro x y
    rw [Algebra.smul_def,Algebra.smul_def]
    exact rule.mul x y)
  let h := TensorProduct.isBaseChange R (KaehlerDifferential k R) C
  refine ⟨h.lift d.liftKaehlerDifferential,?_⟩
  funext x
  exact (h.lift_eq d.liftKaehlerDifferential (KaehlerDifferential.D k R x)).trans
    (d.liftKaehlerDifferential_comp_D x)

#print axioms read_rule
#print axioms rule_read


section
variable {ι : Type} {a : K →+* C} {δ : K → C}

omit [Algebra R C] in
theorem Rule.pre {f : R →+* C} {d : R → C} (r : Rule f d) (u : S →+* R) :
    Rule (f.comp u) (d ∘ u) where
  add x y := by simp only [Function.comp_apply,map_add,r.add]
  mul x y := by simp only [Function.comp_apply,map_mul,r.mul,RingHom.comp_apply]

theorem Rule.zero (r : Rule a δ) : δ 0 = 0 := by
  simpa using r.mul 0 0

theorem Rule.one (r : Rule a δ) : δ 1 = 0 := by
  have h := r.mul 1 1
  simp only [one_mul,map_one] at h
  exact (add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 by rw [add_zero]; exact h.symm))

def Rule.constants (r : Rule a δ) : Subfield K where
  carrier := {x | δ x = 0}
  zero_mem' := r.zero
  one_mem' := r.one
  add_mem' := by
    intro x y hx hy
    exact (r.add x y).trans (by rw [show δ x = 0 from hx,show δ y = 0 from hy,add_zero])
  mul_mem' := by
    intro x y hx hy
    exact (r.mul x y).trans (by rw [show δ x = 0 from hx,show δ y = 0 from hy,mul_zero,mul_zero,add_zero])
  neg_mem' := by
    intro x hx
    have := r.add (-x) x
    rw [neg_add_cancel,r.zero,show δ x = 0 from hx,add_zero] at this
    exact this.symm
  inv_mem' := by
    intro x hx
    by_cases e : x = 0
    · exact show δ x⁻¹ = 0 by rw [e,inv_zero,r.zero]
    have h := r.mul x x⁻¹
    rw [mul_inv_cancel₀ e,r.one,show δ x = 0 from hx,mul_zero,add_zero] at h
    exact (IsUnit.mul_right_eq_zero ((isUnit_iff_ne_zero.mpr e).map a)).mp h.symm

structure Parameters (φ : k →+* K) (ι : Type) where
  val : ι → K
  generate : ∀ F : Subfield K, (∀ c, φ c ∈ F) → (∀ i, val i ∈ F) → ∀ c, c ∈ F

variable {k} {φ : k →+* K}

theorem Rule.vanish (r : Rule a δ) (b : Parameters k φ ι)
    (h : ∀ c, δ (φ c) = 0) (u : ∀ i, δ (b.val i) = 0) (x : K) : δ x = 0 :=
  b.generate r.constants h u x

#print axioms Rule.vanish
end


section
variable {k : Type} [Field k] {K : Type} [Field K] {R S C : Type}
    [CommRing R] [CommRing S] [CommRing C] [Algebra k R] [Algebra R C] [Algebra K S] [Algebra S C]
    {ι : Type} {φ : k →+* K} (b : Parameters k φ ι)
    (f : S →+* R) (base : ∀ x, f (algebraMap K S (φ x)) = algebraMap k R x)
    (scalar : ∀ y, algebraMap R C (f y) = algebraMap S C y)

include base scalar in
theorem lift_iff (D : Module.Dual C (Forms k R C)) :
    (∃ E : Module.Dual C (Forms K S C), ∀ x, read K E x = read k D (f x)) ↔
      ∀ j, read k D (f (algebraMap K S (b.val j))) = 0 := by
  constructor
  · rintro ⟨E,h⟩ j
    rw [← h,read_const]
  intro h
  have r := (read_rule k D).pre f
  have hc := r.pre (algebraMap K S)
  have hu (x : K) : read k D (f (algebraMap K S x)) = 0 :=
    hc.vanish b (fun a => by simp only [Function.comp_apply,base,read_const]) h x
  rw [show (algebraMap R C).comp f = algebraMap S C from RingHom.ext scalar] at r
  obtain ⟨E,e⟩ := rule_read K _ r hu
  exact ⟨E, fun x => congrFun e x⟩

#print axioms lift_iff
end

end H4.Stacks433.EulerGeometry.Spread
end
