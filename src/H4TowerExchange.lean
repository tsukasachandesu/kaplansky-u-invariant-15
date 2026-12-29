import H4TowerMixed

/-! # 一元を加えた二つのイデアルの比較

I = p(G), J = r(ker p), Q = q(G) と置く。a=p(v), c=p(w), b=q(w)。
Q:a=J と (a)+cQ=(a)+bI の二式だけで、Q と J の消滅から I の消滅を得る。
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
variable [UniqueFactorizationMonoid R] {N : Ideal R → Prop}

def scaled (a b : R) (I : Ideal R) := Ideal.span {a} ⊔ Ideal.span {b} * I

theorem scaled_colon {a b : R} (h : IsRelPrime a b) (I : Ideal R) :
    (scaled a b I).colon {b} = I ⊔ Ideal.span {a} := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_colon_singleton,smul_eq_mul,scaled,Submodule.mem_sup] at hx
    obtain ⟨y,hy,z,hz,e⟩ := hx
    obtain ⟨t,ht,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
    refine Submodule.mem_sup.mpr ⟨t,ht,x-t,Ideal.mem_span_singleton.mpr ?_,by abel⟩
    apply h.dvd_of_dvd_mul_left
    rw [mul_sub,mul_comm b x,← e,add_sub_cancel_right]
    exact Ideal.mem_span_singleton.mp hy
  · apply sup_le
    · intro x hx
      rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm]
      apply (show Ideal.span {b} * I ≤ scaled a b I from le_sup_right)
      exact Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
    · intro x hx
      rw [Submodule.mem_colon_singleton,smul_eq_mul]
      exact (show Ideal.span {a} ≤ scaled a b I from le_sup_left)
        ((Ideal.span {a}).mul_mem_right b hx)

theorem NullLaws.scaled_iff (laws : NullLaws N) {a b : R} (h : IsRelPrime a b)
    (I : Ideal R) : N (scaled a b I) ↔ N (I ⊔ Ideal.span {a}) := by
  have hsup : scaled a b I ⊔ Ideal.span {b} = Ideal.span {a,b} := by
    rw [scaled,sup_assoc,sup_eq_right.mpr (show Ideal.span {b} * I ≤ Ideal.span {b} from Ideal.mul_le_left),Ideal.span_insert]
  have hn := laws.pair a b h
  rw [←hsup] at hn
  rw [←scaled_colon h]
  exact ⟨fun hx => laws.colon _ _ hx hn,fun hx => laws.add _ _ hx hn⟩

variable {G : Type} [AddCommGroup G] [Module R G]
variable {p : G →ₗ[R] R} (r : p.ker →ₗ[R] R) {v w : G}

theorem mixed_colon (hv : p v ≠ 0) (hp : IsRelPrime (p v) (mixed p r v w)) :
    (mixed p r v).range.colon {p v} = r.range := by
  ext t
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,hu⟩ := mixed_dvd r hp (x:=x) ⟨_,hx⟩
    have hk : x - u • v ∈ p.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,hu,smul_eq_mul,mul_comm,sub_self]
    refine ⟨⟨_,hk⟩,mul_left_cancel₀ hv ?_⟩
    rw [←mixed_ker r v]
    change mixed p r v (x - u • v) = _
    rw [map_sub,map_smul,mixed_self,smul_zero,sub_zero,hx]
  · rintro ⟨x,rfl⟩
    exact ⟨_,mixed_ker r v x⟩

theorem scaled_congr {p q : G →ₗ[R] R} {a b c : R}
    (h : ∀ x, a ∣ b * p x - c * q x) : scaled a b p.range ≤ scaled a c q.range := by
  apply sup_le le_sup_left
  intro x hx
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
  exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr (h v),_,
    Ideal.mem_span_singleton_mul.mpr ⟨_,⟨v,rfl⟩,rfl⟩,sub_add_cancel _ _⟩

theorem mixed_scaled (v w : G) :
    scaled (p v) (mixed p r v w) p.range =
      scaled (p v) (p w) (mixed p r v).range := by
  have h (x) : p v ∣ mixed p r v w * p x - p w * mixed p r v x := by
    rw [mul_comm (mixed p r v w),mixed_id]
    exact dvd_mul_right _ _
  exact le_antisymm (scaled_congr h) (scaled_congr (fun x => by
    rw [←neg_sub]; exact dvd_neg.mpr (h x)))

theorem NullLaws.exchange (laws : NullLaws N) (hv : p v ≠ 0)
    (hb : IsRelPrime (p v) (mixed p r v w)) (hc : IsRelPrime (p v) (p w))
    (hj : N r.range) (hq : N (mixed p r v).range) : N p.range := by
  have h := laws.quotient _ (p v) hq ((mixed_colon r hv hb).symm ▸ hj)
  have he := (laws.scaled_iff hc _).mpr h
  rw [← mixed_scaled r v w,laws.scaled_iff hb,
    sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (LinearMap.mem_range_self _ v))] at he
  exact he

#print axioms mixed_colon
#print axioms NullLaws.exchange
end H4.Tower
end
