import H4TowerExchange
import H4TowerFewer

/-! # 核が自由な表示の消滅

一座標を除くとまた自由な核が得られる。表示の座標数で帰納する。
-/
noncomputable section
namespace H4.Tower
open Module
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsDomain R]
variable [UniqueFactorizationMonoid R]
variable {G : Type} [AddCommGroup G] [Module R G]

theorem primitive_mixed {p : G →ₗ[R] R} {r : p.ker →ₗ[R] R} {v w : G}
    (hr : Primitive r.range) (nb : mixed p r v w ≠ 0)
    (hb : IsRelPrime (p v) (mixed p r v w)) :
    Primitive (mixed p r v).range := by
  refine ⟨(Submodule.ne_bot_iff _).mpr ⟨_,⟨w,rfl⟩,nb⟩,?_⟩
  intro d hd
  by_contra! h
  obtain ⟨_,⟨y,rfl⟩,ny⟩ := hr.2 d hd
  have hmul : d ∣ p v * r y := h _ ⟨_,mixed_ker r v y⟩
  exact hd.not_isUnit (hb ((hd.dvd_or_dvd hmul).resolve_right ny) (h _ ⟨w,rfl⟩))

variable {I : Type} {p : (I → R) →ₗ[R] R}

theorem primitive_injective (hp : Primitive p.range) (hk : p.ker = ⊥) :
    p.range = ⊤ := by
  classical
  obtain ⟨_,⟨x,rfl⟩,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.1
  have n : x ≠ 0 := fun e => nx (by rw [e,map_zero])
  obtain ⟨i,_⟩ := Function.ne_iff.mp n
  let v : I → R := Pi.single i 1
  apply Ideal.eq_top_of_isUnit_mem p.range (LinearMap.mem_range_self p v)
  apply hp.unit_of_common
  rintro _ ⟨y,rfl⟩
  have e : p y • v = p v • y := (LinearMap.ker_eq_bot.mp hk)
    (by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm])
  exact ⟨y i,by simpa [v] using congrFun e i⟩

variable [Algebra ℚ R] {N : Ideal R → Prop}

theorem NullLaws.drop (laws : NullLaws N) [Fintype I]
    (hp : Primitive p.range) (r : p.ker →ₗ[R] R) [Free R r.ker]
    (hr : Primitive r.range) (nr : N r.range)
    (smaller : ∀ (J : Type) [Fintype J], Fintype.card J < Fintype.card I →
      ∀ q : (J → R) →ₗ[R] R, Primitive q.range → Free R q.ker → N q.range) :
    N p.range := by
  classical
  obtain ⟨v,w,i,hu,hv,nb,hb,hc⟩ := free_directions hp r hr.1
  obtain ⟨q,he,hf⟩ := present_mixed r (coordinateSplit i) hu hv hb
  apply laws.exchange r hv hb hc nr
  rw [← he]
  have lt := Fintype.card_subtype_lt (p:=fun j => j ≠ i) (x:=i) (not_not.mpr rfl)
  exact smaller _ lt q (he.symm ▸ primitive_mixed hr nb hb) hf

theorem NullLaws.free [IsNoetherianRing R] (laws : NullLaws N) [Fintype I]
    (hp : Primitive p.range) (hf : Free R p.ker) : N p.range := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases hk : p.ker = ⊥
    · rw [primitive_injective hp hk]
      exact laws.top
    have : Nontrivial p.ker := Submodule.nontrivial_iff_ne_bot.mpr hk
    obtain ⟨r,hr,hfr⟩ := free_project (R:=R) (G:=p.ker)
    apply laws.drop hp r (by rw [hr]; exact primitive_top) (by rw [hr]; exact laws.top)
    intro J _ lt q hq hfq
    exact ih _ (lt.trans_eq hn) hq hfq rfl

#print axioms primitive_injective
#print axioms NullLaws.drop
#print axioms NullLaws.free
end H4.Tower
end
