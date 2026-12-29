import Mathlib

/-! A basis with scalar square in a quadratic extension. -/

namespace Kap15.Binary
open Module
variable {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E]

omit [FiniteDimensional F E] in
theorem coords_unique {t : E} (ht : ∀ c, t ≠ algebraMap F E c) (a b : F)
    (h : algebraMap F E a + algebraMap F E b * t = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hz
    apply ht (-a/b)
    rw [map_div₀,map_neg]
    apply (eq_div_iff ((map_ne_zero _).mpr hz)).mpr
    linear_combination h
  refine ⟨(map_eq_zero_iff _ (algebraMap F E).injective).mp ?_,hb⟩
  simpa only [hb,map_zero,zero_mul,add_zero] using h

theorem coords (h : finrank F E = 2) {t : E} (ht : ∀ c, t ≠ algebraMap F E c) (z : E) :
    ∃ a b : F, z = algebraMap F E a + algebraMap F E b * t := by
  let f := algebraMap F E
  let m : F × F →ₗ[F] E :=
    { toFun := fun p => f p.1 + f p.2 * t
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,map_add]
        ring
      map_smul' := by
        intro c x
        change f (c*x.1) + f (c*x.2) * t = c • (f x.1 + f x.2 * t)
        rw [map_mul,map_mul,Algebra.smul_def]
        unfold f
        ring }
  have hi : Function.Injective m := by
    apply (injective_iff_map_eq_zero m).mpr
    intro p hp
    have e := coords_unique ht p.1 p.2 hp
    exact Prod.ext e.1 e.2
  have hs : Function.Surjective m :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod,finrank_self,h])).mp hi
  obtain ⟨p,hp⟩ := hs z
  exact ⟨p.1,p.2,hp.symm⟩

theorem generator [NeZero (2 : F)] (h : finrank F E = 2) :
    ∃ (d : F) (t : E), d ≠ 0 ∧ t^2 = algebraMap F E d ∧
      (∀ a, t ≠ algebraMap F E a) := by
  have ex : ∃ x : E, ∀ c, x ≠ algebraMap F E c := by
    by_contra! bad
    have hs : Function.Surjective (Algebra.linearMap F E) := fun y => by
      obtain ⟨c,hc⟩ := bad y
      exact ⟨c,hc.symm⟩
    have hn := LinearMap.finrank_le_finrank_of_surjective hs
    rw [h,finrank_self] at hn
    omega
  obtain ⟨x,hx⟩ := ex
  obtain ⟨a,b,he⟩ := coords h hx (x^2)
  let f := algebraMap F E
  let t := 2*x - f b
  have h₂ : (2:E) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero f).mpr (NeZero.ne (2:F))
  have ht (u : F) : t ≠ f u := by
    intro hu
    apply hx ((u+b)/2)
    rw [map_div₀,map_ofNat,map_add]
    apply (eq_div_iff h₂).mpr
    unfold t at hu
    linear_combination hu
  let d := b^2 + 4*a
  have hs : t^2 = f d := by
    unfold d t f
    rw [map_add,map_mul,map_ofNat,map_pow]
    linear_combination 4 * he
  refine ⟨d,t,?_,hs,ht⟩
  intro hd
  rw [hd,map_zero] at hs
  exact ht 0 (by rw [map_zero];exact by_contra fun hn => pow_ne_zero 2 hn hs)

end Kap15.Binary
