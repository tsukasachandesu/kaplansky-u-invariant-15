import H4EighthAvoid

/-! # 円錐曲線 xy + z² = 0 に沿う切断の重複度

余次元一の点で x が可逆なら、y を切ったときの余長は z の余長の二倍。
正規性や滑らかさは不要で、被約閉包上の消滅位数だけを使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Stacks433.Eighth.Quadric
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {W : Scheme.{0}} {L : Frames W} {x y : W}

private theorem length_eq (r : x ⤳ y) {a b : LocalRing y}
    (e : toField r a = toField r b) : colength r a = colength r b := by
  rw [colength_ord,colength_ord]
  have he : Ideal.Quotient.mk (vanishing r) a = Ideal.Quotient.mk (vanishing r) b := by
    rw [Ideal.Quotient.eq,← ker_field,RingHom.mem_ker,map_sub,e,sub_self]
  rw [he]

private theorem conic_at (r : x ⤳ y) (s t z : L.Section)
    (e : val s x * val t x + val z x ^ 2 = 0) :
    toField r (s.eqn y * (-t.eqn y)) = toField r (z.eqn y * z.eqn y) := by
  let w := IsLocalRing.residue (LocalRing x) (W.presheaf.germ (L.U y ⊓ L.U x) x
    ⟨r.mem_open (L.U y).isOpen (L.mem y), L.mem x⟩ (L.transition y x).val)
  have tr (a : L.Section) : toField r (a.eqn y) = w * val a x := by
    rw [toField,RingHom.comp_apply,a.at_generic r,map_mul]
    rfl
  rw [map_mul,map_mul,map_neg,tr,tr,tr]
  linear_combination -w^2 * e

variable [AlgebraicGeometry.IsNoetherian W]

theorem support_cut (s : L.Section) (h : IsUnit (s.eqn x)) (v : (s.data x h).cycle y ≠ 0) :
    y ⋖ x ∧ val s y = 0 := by
  have c : y ⋖ x := Classical.byContradiction fun hn => v ((s.data x h).away hn)
  refine ⟨c,Classical.byContradiction fun hn => v ?_⟩
  rw [(s.data x h).atPoint c]
  have one : Ideal.span {(s.data x h).eqn y} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr ((nz s y).mp hn)
  simp [colength,one]

private theorem multiplicity (r : y ⋖ x) (s t z : L.Section)
    (e : val s x * val t x + val z x ^ 2 = 0) (hs : IsUnit (s.eqn x))
    (ht : val t y ≠ 0) : (2 : ℤ) ∣ (s.data x hs).cycle y := by
  let h := r.1.le
  have u : IsUnit (-t.eqn y) := ((nz t y).mp ht).neg
  have hg : IsUnit (germ h (z.eqn y)) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    change toField h (z.eqn y) ≠ 0
    have good : toField h (s.eqn y * (-t.eqn y)) ≠ 0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (by
        rw [map_mul]
        exact ((s.data x hs).generic y r).mul (u.map _))
    rw [conic_at h s t z e,map_mul] at good
    exact left_ne_zero_of_mul good
  have zero : colength h (-t.eqn y) = 0 := by
    simp [colength,Ideal.span_singleton_eq_top.mpr u]
  have a := length_eq h (conic_at h s t z e)
  rw [colength_mul h _ _ (u.map _),zero,add_zero,colength_mul h _ _ hg] at a
  rw [(s.data x hs).atPoint r]
  change (2 : ℤ) ∣ ((colength h (s.eqn y)).toNat : ℤ)
  rw [a,ENat.toNat_add (colength_finite r hg) (colength_finite r hg),Int.natCast_add,← two_mul]
  exact dvd_mul_right _ _

/-- 部分群の中で 2 倍をとった像。半分の類に対する切断条件を保つ。 -/
def doubles {G : Type} [AddCommGroup G] (N : AddSubgroup G) : AddSubgroup G :=
  N.map ((2 : ℤ) • AddMonoidHom.id G)

theorem mem_doubles {G : Type} [AddCommGroup G] {N : AddSubgroup G} {x : G} :
    x ∈ doubles N ↔ ∃ z ∈ N, x = (2 : ℤ) • z := by
  constructor
  · rintro ⟨z,h,e⟩
    exact ⟨z,h,e.symm⟩
  rintro ⟨z,h,e⟩
  exact ⟨z,h,e.symm⟩

theorem conic_double (N : AddSubgroup (CH W 0)) (s t z : L.Section) (hs : val s x ≠ 0)
    (e : val s x * val t x + val z x ^ 2 = 0)
    (unit : ∀ y : W, y ⋖ x → val s y = 0 → val t y ≠ 0)
    (keep : ∀ y : W, y ⋖ x → val s y = 0 → prime 0 y ∈ N) :
    L.firstPrime 0 x ∈ doubles N := by
  let h := (nz s x).mp hs
  let c := (s.data x h).cycle
  rw [← L.firstPrime_eq 0 s h]
  change cl 0 c ∈ doubles N
  have rep : c = ∑ y ∈ c.support, Finsupp.single y (c y) := (Finsupp.sum_single c).symm
  rw [rep,map_sum]
  apply AddSubgroup.sum_mem
  intro y hy
  obtain ⟨r,hv⟩ := support_cut s h (Finsupp.mem_support_iff.mp hy)
  obtain ⟨k,hk⟩ := multiplicity r s t z e h (unit _ r hv)
  rw [cl_single,show c y = 2 * k from hk,mul_smul]
  exact mem_doubles.mpr ⟨_,N.zsmul_mem (keep y r hv) k,rfl⟩

theorem conic (s t z : L.Section) (hs : val s x ≠ 0)
    (e : val s x * val t x + val z x ^ 2 = 0)
    (unit : ∀ y : W, y ⋖ x → val s y = 0 → val t y ≠ 0) :
    L.firstPrime 2 x = 0 := by
  obtain ⟨a,_,ha⟩ := mem_doubles.mp
    (conic_double ⊤ s t z hs e unit (fun _ _ _ => trivial))
  change reduce 2 (L.firstPrime 0 x) = 0
  rw [ha,map_zsmul,multiple_zero]

#print axioms conic_double
#print axioms conic
end H4.Stacks433.Eighth.Quadric
end
