import LineChart

/-!
# The local ring at a quadratic branch point

Writing ω² = -p, a denominator coprime to the prime p gives a
representative that is integral on both lines at their intersection.
For any nonzero element, it or its inverse admits such a representative.
-/

namespace Kap15.Section
variable {R K : Type} [CommRing R] [Field K]
    {j : R →+* K} {p : R} {z x y : K}

def Regular (j : R →+* K) (p : R) (z x : K) : Prop :=
  ∃ d : R, ¬p ∣ d ∧ ∃ a b : R, x * j d = j a + z * j b

structure Branch (j : R →+* K) (p : R) (z : K) : Prop where
  inj : Function.Injective j
  prime : Prime p
  root : z ^ 2 = -j p
  clear : ∀ x : K, ∃ d : R, d ≠ 0 ∧ ∃ a b : R, x * j d = j a + z * j b

namespace Branch

theorem basic (h : Branch j p z) (a : R) : Regular j p z (j a) :=
  ⟨1,fun h1 => h.prime.not_isUnit (isUnit_of_dvd_one h1),a,0,by simp⟩

theorem zero (h : Branch j p z) : Regular j p z 0 := by simpa only [map_zero] using h.basic 0
theorem one (h : Branch j p z) : Regular j p z 1 := by simpa only [map_one] using h.basic 1

theorem mul (h : Branch j p z) (hx : Regular j p z x) (hy : Regular j p z y) :
    Regular j p z (x*y) := by
  obtain ⟨d,hd,a,b,ha⟩ := hx
  obtain ⟨e,he,c,f,hc⟩ := hy
  refine ⟨d*e,fun hv => (h.prime.dvd_or_dvd hv).elim hd he,a*c-p*(b*f),a*f+b*c,?_⟩
  rw [map_mul,mul_mul_mul_comm,ha,hc,map_sub,map_add,map_mul,map_mul,map_mul,map_mul,map_mul]
  linear_combination (j b * j f) * h.root

theorem inv_norm (h : Branch j p z) (hx : x ≠ 0) {a b d m D : R}
    (hm : m ≠ 0) (hd : x * j (m*d) = j a + z * j b)
    (he : a^2 + p*b^2 = m*D) (hD : ¬p ∣ D) : Regular j p z x⁻¹ := by
  refine ⟨D,hD,a*d,-(b*d),?_⟩
  apply mul_left_cancel₀ hx
  rw [←mul_assoc,mul_inv_cancel₀ hx,one_mul]
  apply mul_left_cancel₀ ((map_ne_zero_iff _ h.inj).mpr hm)
  calc
    j m * j D = j a ^ 2 + j p * j b ^ 2 := by
      rw [←map_mul,←he,map_add,map_mul,map_pow,map_pow]
    _ = (j a + z * j b) * (j a - z * j b) := by
      linear_combination (j b)^2 * h.root
    _ = _ := by rw [←hd,map_mul,map_mul,map_neg,map_mul]; ring

theorem norm_prime (h : Branch j p z) {a b : R} (ha : ¬p ∣ a) :
    ¬p ∣ a^2 + p*b := by
  intro hd
  have : p ∣ a^2 := (dvd_add_left (dvd_mul_right p b)).mp hd
  exact ha (h.prime.dvd_of_dvd_pow this)

theorem comparable [WfDvdMonoid R] [Nontrivial R] (h : Branch j p z) (x : K) :
    Regular j p z x ∨ Regular j p z x⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0];exact Or.inl h.zero
  let T := {d : R | d ≠ 0 ∧ ∃ a b : R, x * j d = j a + z * j b}
  obtain ⟨d,⟨hd,a,b,he⟩,hmin⟩ := wellFounded_dvdNotUnit.has_min T (h.clear x)
  by_cases hp : p ∣ d
  · right
    obtain ⟨d,rfl⟩ := hp
    by_cases ha : p ∣ a
    · obtain ⟨a,rfl⟩ := ha
      have hb : ¬p ∣ b := by
        rintro ⟨b,rfl⟩
        have hn : d ≠ 0 := fun h => hd (by rw [h,mul_zero])
        refine hmin d ⟨hn,a,b,?_⟩ ⟨hn,p,h.prime.not_isUnit,mul_comm p d⟩
        apply mul_left_cancel₀ ((map_ne_zero_iff _ h.inj).mpr h.prime.ne_zero)
        rw [map_mul,map_mul,map_mul] at he
        linear_combination he
      exact h.inv_norm h0 h.prime.ne_zero he
        (D := b^2+p*a^2) (by ring) (h.norm_prime hb)
    · exact h.inv_norm h0 one_ne_zero (d := p*d) (by rw [one_mul];exact he)
        (a := a) (b := b) (D := a^2+p*b^2) (one_mul _).symm (h.norm_prime ha)
  · exact Or.inl ⟨d,hp,a,b,he⟩

theorem best [WfDvdMonoid R] [Nontrivial R] (h : Branch j p z) {ι : Type} (a : ι → K) (s : Finset ι)
    (ha : ∃ i ∈ s, a i ≠ 0) :
    ∃ i ∈ s, a i ≠ 0 ∧ ∀ k ∈ s, Regular j p z (a k / a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert i s _ ih =>
    by_cases hn : ∃ k ∈ s, a k ≠ 0
    · obtain ⟨k,hk,hk',hh⟩ := ih hn
      by_cases hr : Regular j p z (a i / a k)
      · refine ⟨k,Finset.mem_insert_of_mem hk,hk',fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact hr
        · exact hh _ hl
      have hi : a i ≠ 0 := by intro hz;apply hr;rw [hz,zero_div];exact h.zero
      have hr' := (h.comparable _).resolve_left hr
      rw [inv_div] at hr'
      refine ⟨i,Finset.mem_insert_self _ _,hi,fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl|hl
      · rw [div_self hi];exact h.one
      · rw [←div_mul_div_cancel₀ hk']
        exact h.mul (hh _ hl) hr'
    · push Not at hn
      have hi : a i ≠ 0 := by
        obtain ⟨l,hl,he⟩ := ha
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact he
        · exact (he (hn _ hl)).elim
      refine ⟨i,Finset.mem_insert_self _ _,hi,fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl|hl
      · rw [div_self hi];exact h.one
      · rw [hn _ hl,zero_div];exact h.zero

theorem common (h : Branch j p z) {ι : Type} (a : ι → K) (ha : ∀ i, Regular j p z (a i))
    (s : Finset ι) : ∃ d : R, ¬p ∣ d ∧ ∀ i ∈ s, ∃ u v : R, a i * j d = j u + z * j v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun h1 => h.prime.not_isUnit (isUnit_of_dvd_one h1),by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d,hd,hh⟩ := ih
    obtain ⟨e,he,u,v,hv⟩ := ha i
    refine ⟨d*e,fun h0 => (h.prime.dvd_or_dvd h0).elim hd he,fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ⟨u*d,v*d,by rw [mul_comm d e,map_mul,← mul_assoc,hv,map_mul,map_mul];ring⟩
    · obtain ⟨u,v,he'⟩ := hh l hl
      exact ⟨u*e,v*e,by rw [map_mul,← mul_assoc,he',map_mul,map_mul];ring⟩

end Branch
end Kap15.Section
#print axioms Kap15.Section.Branch.best
