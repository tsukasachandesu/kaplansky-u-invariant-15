import Mathlib

/-! # 二次拡大で斜体が保たれる場合の表現の分解

単位元で作用する斜体の表現と、それと可換な平方根 J を考える。
斜体の中に同じ平方根がなければ、不変空間 W を U と JU に分けられる。
-/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil
open Module
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {D : Type} [DivisionRing D] [Algebra K D]

def Stable {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A] [Algebra R (End K V)]
    (ρ : A →ₐ[R] End K V) (U : Submodule K V) : Prop :=
  ∀ a x, x ∈ U → ρ a x ∈ U

def IndependentPair (J : End K V) (U : Submodule K V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x + J y = 0 → x = 0 ∧ y = 0

def PairSpans (J : End K V) (U W : Submodule K V) : Prop :=
  ∀ v ∈ W, ∃ x ∈ U, ∃ y ∈ U, x + J y = v

variable (ρ : D →ₐ[K] End K V) (J : End K V) {δ : K}
  (hJ : ∀ x, J (J x) = δ • x) (hc : ∀ a x, J (ρ a x) = ρ a (J x))
  (ns : ∀ a : D, a * a ≠ algebraMap K D δ)

include hJ hc ns in
theorem orbit_independent {S : Submodule K V} (hs : Stable ρ S)
    (hj : ∀ v ∈ S, J v ∈ S) {v : V} (hv : v ∉ S)
    (a b : D) (h : ρ a v + J (ρ b v) ∈ S) : a = 0 ∧ b = 0 := by
  have inj (d : D) (hd : ρ d v ∈ S) : d = 0 := by
    by_contra ne
    apply hv
    have ha := hs d⁻¹ _ hd
    rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel₀ ne,map_one,Module.End.one_apply] at ha
  rw [hc] at h
  by_cases hb : b = 0
  · subst b
    exact ⟨inj _ (by simpa using h),rfl⟩
  let t := b⁻¹ * a
  have ht : ρ t v + J v ∈ S := by
    have ht := hs b⁻¹ _ h
    rwa [map_add,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,
      ← map_mul,inv_mul_cancel₀ hb,map_one,Module.End.one_apply] at ht
  exfalso
  apply ns t
  apply sub_eq_zero.mp
  apply inj
  have hw := S.sub_mem (hs t _ ht) (hj _ ht)
  rw [map_add,map_add,hc,hJ,add_comm _ (δ • v),add_sub_add_right_eq_sub] at hw
  rw [map_sub,map_mul,AlgHom.commutes,LinearMap.sub_apply,Module.End.mul_apply]
  exact hw

include hJ hc ns in
theorem stable_half [FiniteDimensional K V] (W : Submodule K V) (hw : Stable ρ W) :
    ∃ U : Submodule K V, U ≤ W ∧ Stable ρ U ∧ IndependentPair J U ∧ PairSpans J U W := by
  let family : Set (Submodule K V) := {U | U ≤ W ∧ Stable ρ U ∧ IndependentPair J U}
  have bot : (⊥ : Submodule K V) ∈ family := by
    refine ⟨bot_le,?_,?_⟩
    · intro a x hx
      simp at hx
      simp [hx]
    · intro x hx y hy _
      exact ⟨hx,hy⟩
  obtain ⟨U,⟨le,st,ind⟩,max⟩ := WellFoundedGT.exists_maximal
    (inferInstance : WellFoundedGT (Submodule K V)) family ⟨⊥,bot⟩
  refine ⟨U,le,st,ind,fun v hv => ?_⟩
  let S := U ⊔ U.map J
  have spans (x : V) : x ∈ S ↔ ∃ a ∈ U, ∃ b ∈ U, a + J b = x := by
    constructor
    · intro hx
      obtain ⟨a,ha,z,hz,hx⟩ := Submodule.mem_sup.mp hx
      obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hz
      exact ⟨a,ha,b,hb,hx⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact Submodule.mem_sup.mpr ⟨a,ha,_,Submodule.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩
  apply (spans v).mp
  by_contra outside
  have hs : Stable ρ S := by
    intro d x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := (spans x).mp hx
    exact (spans _).mpr ⟨_,st d a ha,_,st d b hb,by rw [hc,map_add]⟩
  have hj (x : V) (hx : x ∈ S) : J x ∈ S := by
    obtain ⟨a,ha,b,hb,rfl⟩ := (spans x).mp hx
    exact (spans _).mpr ⟨_,U.smul_mem δ hb,a,ha,by rw [map_add,hJ,add_comm]⟩
  let orbit : D →ₗ[K] V := (LinearMap.applyₗ (R:=K) (M₂:=V) v).comp ρ.toLinearMap
  let L := U ⊔ LinearMap.range orbit
  have entry (z : V) : z ∈ L ↔ ∃ x ∈ U, ∃ a, x + ρ a v = z := by
    constructor
    · intro hz
      obtain ⟨x,hx,_,⟨a,rfl⟩,eq⟩ := Submodule.mem_sup.mp hz
      exact ⟨x,hx,a,eq⟩
    · rintro ⟨x,hx,a,rfl⟩
      exact Submodule.mem_sup.mpr ⟨x,hx,_,⟨a,rfl⟩,rfl⟩
  have good : L ∈ family := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,a,rfl⟩ := (entry z).mp hz
      exact W.add_mem (le hx) (hw a v hv)
    · intro d z hz
      obtain ⟨x,hx,a,rfl⟩ := (entry z).mp hz
      exact (entry _).mpr ⟨_,st d x hx,d*a,by rw [map_mul,Module.End.mul_apply,map_add]⟩
    · intro x hx y hy eq
      obtain ⟨p,hp,a,rfl⟩ := (entry x).mp hx
      obtain ⟨q,hq,b,rfl⟩ := (entry y).mp hy
      have h : ρ a v + J (ρ b v) ∈ S := by
        rw [map_add] at eq
        have he : ρ a v + J (ρ b v) = -(p + J q) := by
          apply eq_neg_of_add_eq_zero_left
          rw [add_add_add_comm,add_comm _ p,add_comm _ (J q)]
          exact eq
        rw [he]
        exact S.neg_mem ((spans _).mpr ⟨_,hp,_,hq,rfl⟩)
      obtain ⟨rfl,rfl⟩ := orbit_independent ρ J hJ hc ns hs hj outside a b h
      simp only [map_zero,LinearMap.zero_apply,add_zero] at eq ⊢
      exact ind p hp q hq eq
  have hU : v ∈ U := max good le_sup_left
    ((entry _).mpr ⟨0,U.zero_mem,1,by rw [map_one,Module.End.one_apply,zero_add]⟩)
  exact outside ((show U ≤ S from le_sup_left) hU)

#print axioms stable_half
#print axioms orbit_independent
end Kap15.H4Coordinates.Cuts.Pencil
end
