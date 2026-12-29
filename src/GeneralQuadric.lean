import Mathlib

/-!
# Two independent coordinates on an isotropic quadric

When there is no rational totally isotropic plane, each nonzero vector
orthogonal to an isotropic vector and its partner has nonzero norm.
This gives a two-parameter family with a linear left inverse.
-/

namespace Kap15.Curve.General
open Module
variable {D : ℕ}
variable {E : Type} [Field E]

def PlaneParity (b : Fin D → E) : Prop :=
  ∀ (K : Type) [Field K] [Algebra E K] [FiniteDimensional E K] (x y : Fin D → K),
    LinearIndependent K ![x,y] →
    (∑ i, algebraMap E K (b i) * x i ^ 2) = 0 →
    (∑ i, algebraMap E K (b i) * y i ^ 2) = 0 →
    (∑ i, algebraMap E K (b i) * x i * y i) = 0 → 2 ∣ finrank E K

def quad (b x : Fin D → E) := ∑ i, b i * x i ^ 2
def polar (b x y : Fin D → E) := ∑ i, b i * x i * y i

theorem polar_comm (b x y : Fin D → E) : polar b x y = polar b y x := by
  unfold polar
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem polar_self (b x : Fin D → E) : polar b x x = quad b x := by
  simp only [polar,quad,pow_two,mul_assoc]

theorem polar_add (b x y z : Fin D → E) :
    polar b x (y+z) = polar b x y + polar b x z := by
  simp [polar,mul_add,Finset.sum_add_distrib]

theorem polar_sub (b x y z : Fin D → E) :
    polar b x (y-z) = polar b x y - polar b x z := by
  simp [polar,mul_sub,Finset.sum_sub_distrib]

theorem polar_scale (b x y : Fin D → E) (c : E) :
    polar b x (c • y) = c * polar b x y := by
  simp only [polar,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem polar_first (b x y : Fin D → E) (c : E) :
    polar b (c • x) y = c * polar b x y := by
  rw [polar_comm,polar_scale,polar_comm b y x]

theorem perpendicular {m : ℕ} (b : Fin D → E) (u : Fin m → Fin D → E) (hm : m < D) :
    ∃ v : Fin D → E, v ≠ 0 ∧ ∀ i, polar b (u i) v = 0 := by
  let f : (Fin D → E) →ₗ[E] (Fin m → E) :=
    { toFun := fun v i => polar b (u i) v
      map_add' := fun x y => funext fun i => polar_add _ _ _ _
      map_smul' := fun c x => funext fun i => polar_scale _ _ _ _ }
  by_contra h
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    by_contra hx₀
    exact h ⟨x,hx₀,fun i => congrFun hx i⟩))
  have he := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi,Fintype.card_fin] at he
  omega

variable {b v z : Fin D → E}

theorem partner (hb : ∀ i, b i ≠ 0) (hv : v ≠ 0) :
    ∃ z : Fin D → E, polar b v z = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  refine ⟨fun j => if j = i then (b i * v i)⁻¹ else 0,?_⟩
  simp [polar, hb i, hi, ← mul_assoc]

theorem PlaneParity.perp_ne (hp : PlaneParity b) (hv : quad b v = 0)
    (hz : polar b v z = 1) {e : Fin D → E} (he : e ≠ 0)
    (hve : polar b v e = 0) (hze : polar b z e = 0) : quad b e ≠ 0 := by
  intro qe
  have li : LinearIndependent E ![v,e] := by
    refine linearIndependent_fin2.mpr ⟨he,?_⟩
    intro a ha
    change a • e = v at ha
    have h := polar_comm b v z
    rw [hz,←ha,polar_scale,hze,mul_zero] at h
    exact one_ne_zero h
  have h := hp E v e li hv qe hve
  simp at h

theorem isotropic_project [NeZero (2 : E)] (hv : quad b v = 0) (hz : polar b v z = 1) :
    quad b (z - (quad b z / 2) • v) = 0 := by
  rw [← polar_self,polar_sub,polar_scale,polar_comm b _ z,polar_sub,polar_scale,
    polar_self,polar_comm b z v,hz,polar_comm b _ v,polar_sub,polar_scale,polar_self,hv,hz]
  field_simp
  ring

theorem two_parameters [NeZero (2 : E)] (hD : 4 ≤ D) (hb : ∀ i, b i ≠ 0) (hp : PlaneParity b)
    (hv₀ : v ≠ 0) (hv : quad b v = 0) :
    ∃ l m n : Fin D → E, ∀ s t : E, ∃ u : Fin D → E, quad b u = 0 ∧
      polar b l u = 1 ∧ polar b m u = s ∧ polar b n u = t := by
  obtain ⟨z,hz⟩ := partner hb hv₀
  obtain ⟨e,he,he'⟩ := perpendicular b ![v,z] (by omega)
  obtain ⟨f,hf,hf'⟩ := perpendicular b ![v,z,e] (by omega)
  have hve : polar b v e = 0 := he' 0
  have hze : polar b z e = 0 := he' 1
  have hvf : polar b v f = 0 := hf' 0
  have hzf : polar b z f = 0 := hf' 1
  have hef : polar b e f = 0 := hf' 2
  have qe := hp.perp_ne hv hz he hve hze
  have qf := hp.perp_ne hv hz hf hvf hzf
  refine ⟨v,(quad b e)⁻¹ • e,(quad b f)⁻¹ • f,?_⟩
  intro s t
  let w := z + s • e + t • f
  have hw : polar b v w = 1 := by simp [w,polar_add,polar_scale,hz,hve,hvf]
  refine ⟨_,isotropic_project hv hw,?_,?_,?_⟩
  · simp [polar_sub,polar_scale,hw,polar_self,hv]
  · rw [polar_first,polar_sub,polar_scale,polar_comm b e v,hve]
    simp [w,polar_add,polar_scale,polar_self,polar_comm b e z,hze,hef]
    field_simp
  · rw [polar_first,polar_sub,polar_scale,polar_comm b f v,hvf]
    simp [w,polar_add,polar_scale,polar_self,polar_comm b f z,hzf,polar_comm b f e,hef]
    field_simp

end Kap15.Curve.General
