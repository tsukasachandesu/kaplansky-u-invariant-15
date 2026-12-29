import H4EulerLocalParameter
import H4SurfaceMultiplicity
import H4SurfaceSection
import H4LowCover
import H4EtalePoints

/-!
# パラメータの冪で切る重複度

共通零点 z の茎だけで計算する。z を含む素成分の上で、次の切断が
パラメータの n 乗と同じイデアルを生成すれば、z を通る次の枝は一つで係数は n。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Bertini H4.Work.T04.Surface H4.Work.T06
namespace H4.Stacks433.EulerGeometry.LocalCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {X : Scheme.{0}} [IsIntegral X] {x y z w : X} {L : Line X} {s : Values X}

omit [IsIntegral X] in
theorem vanish_comap (h : x ⤳ y) (k : y ⤳ z) :
    Ideal.comap (germ k) (vanishing h) = vanishing (h.trans k) := by
  have e : (germ h).comp (germ k) = germ (h.trans k) :=
    congrArg CommRingCat.Hom.hom (X.presheaf.stalkSpecializes_comp h k)
  rw [vanishing,vanishing,← e]
  rfl

theorem vanish_map (h : x ⤳ y) (k : y ⤳ z) :
    Ideal.map (germ k) (vanishing (h.trans k)) = vanishing h := by
  let := (germ k).toAlgebra
  let : IsLocalization (vanishing k).primeCompl (LocalRing y) := branch_localization k
  rw [← vanish_comap h k]
  exact IsLocalization.map_under (vanishing k).primeCompl (LocalRing y) (vanishing h)

theorem vanish_max (k : y ⤳ z) :
    Ideal.map (germ k) (vanishing k) = maximalIdeal (LocalRing y) := by
  rw [← (point_max (specializes_refl y)).mpr rfl]
  exact vanish_map (specializes_refl y) k

omit [IsIntegral X] in
theorem power_length (h : x ⤳ y) {b t : LocalRing y} {n : ℕ}
    (hb : b ∉ vanishing h)
    (hm : vanishing h ⊔ Ideal.span {b} = maximalIdeal (LocalRing y))
    (he : vanishing h ⊔ Ideal.span {t} = vanishing h ⊔ Ideal.span {b^n}) :
    colength h t = n := by
  let R := LocalRing y
  have h1 : colength h b = 1 := by
    rw [colength,hm,← Module.length_quotient]
    have : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal _,inferInstance,⟨LinearEquiv.refl _ _⟩⟩
    exact Module.length_eq_one (R:=R) (M:=R ⧸ maximalIdeal R)
  have ht : colength h t = colength h (b^n) := by rw [colength,colength,he]
  have hu : Ideal.Quotient.mk (vanishing h) b ∈ nonZeroDivisors _ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hb)
  rw [ht,colength_ord,map_pow,Ring.ord_pow hu,← colength_ord,h1,nsmul_eq_mul,mul_one]

#print axioms power_length

omit [IsIntegral X] in
theorem section_mem (hs : L.IsSection s) (h : x ⤳ z) :
    s z ∈ vanishing h ↔ ¬ IsUnit (s x) := by
  change ¬ IsUnit (germ h (s z)) ↔ _
  rw [← Ideal.span_singleton_eq_top,span_germ hs h,Ideal.span_singleton_eq_top]

omit [IsIntegral X] in
theorem test_power {a : LocalRing z} {n : ℕ} (hn : 0 < n)
    (h : x ⤳ z) (k : w ⤳ z) (t : x ⤳ w)
    (hs : L.IsSection s)
    (eq : vanishing h ⊔ Ideal.span {s z} = vanishing h ⊔ Ideal.span {a^n}) :
    ¬ IsUnit (s w) ↔ vanishing h ⊔ Ideal.span {a} ≤ vanishing k := by
  have le := (H4.Etale.van_le h k).mpr t
  rw [← section_mem hs k,← Ideal.span_singleton_le_iff_mem,
    ← (show vanishing h ⊔ Ideal.span {s z} ≤ vanishing k ↔
      Ideal.span {s z} ≤ vanishing k from sup_le_iff.trans (and_iff_right le)),
    eq,sup_le_iff,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem,
    (vanishing_prime k).pow_mem_iff_mem n hn]

theorem step_length {a : LocalRing z} {n : ℕ}
    (h : x ⤳ z) (k : y ⤳ z) (t : x ⤳ y)
    (hs : L.IsSection s) (p : a ∉ vanishing h)
    (J : vanishing h ⊔ Ideal.span {a} = vanishing k)
    (eq : vanishing h ⊔ Ideal.span {s z} = vanishing h ⊔ Ideal.span {a^n}) :
    colength t (s y) = n := by
  apply power_length t (b := germ k a)
  · change a ∉ Ideal.comap (germ k) (vanishing t)
    rw [vanish_comap]
    exact p
  · have hm := congrArg (Ideal.map (germ k)) J
    rw [Ideal.map_sup,vanish_max,Ideal.map_span,Set.image_singleton] at hm
    rwa [← vanish_map t k]
  · have he := congrArg (Ideal.map (germ k)) eq
    rw [Ideal.map_sup,Ideal.map_sup,Ideal.map_span,Ideal.map_span,
      Set.image_singleton,Set.image_singleton,map_pow,span_germ hs k] at he
    rwa [← vanish_map t k]

#print axioms step_length

variable [AlgebraicGeometry.IsNoetherian X]

/-- 切断で生じる z を通る成分 y を決定する。z から離れた成分は拘束しない。 -/
theorem one_step {a : LocalRing z} {n : ℕ} (hn : 0 < n)
    (h : x ⤳ z) [IsRegularLocalRing (LocalRing z ⧸ vanishing h)]
    (hs : L.IsSection s) (p : Parameter (vanishing h) a)
    (eq : vanishing h ⊔ Ideal.span {s z} = vanishing h ⊔ Ideal.span {a^n}) :
    IsUnit (s x) ∧ ∃ y : X, ∃ k : y ⤳ z, vanishing k = vanishing h ⊔ Ideal.span {a} ∧
      y ⋖ x ∧ ¬ IsUnit (s y) ∧ slice hs x y = n ∧
      ∀ w : X, w ⤳ z → w ⋖ x → ¬ IsUnit (s w) → w = y := by
  have u : IsUnit (s x) := by
    by_contra bad
    have le := (test_power hn h h (specializes_refl x) hs eq).mp bad
    exact p.notMem (le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton a))))
  have reg := p.regular
  have hp : (vanishing h ⊔ Ideal.span {a}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (IsRegularLocalRing.isDomain _)
  obtain ⟨y,k,hk⟩ := of_prime (vanishing h ⊔ Ideal.span {a})
  have xy : y ≤ x := (H4.Etale.van_le h k).mp (hk.symm ▸ le_sup_left)
  have bad : ¬ IsUnit (s y) := (test_power hn h k xy hs eq).mpr hk.ge
  have lt : y < x := ⟨xy,fun yx => bad (by
    have e : y = x := (Specializes.antisymm yx xy).eq
    rw [e]
    exact u)⟩
  have len := step_length h k xy hs p.notMem hk.symm eq
  have adj : y ⋖ x :=
    H4.Generic.Cycles.Flag.cover_of_colength lt (a := s y) bad (by rw [len]; simp)
  refine ⟨u,y,k,hk,adj,bad,?_,?_⟩
  · rw [slice_at hs u,coefficient,dif_pos adj,len]
    simp
  intro w g hw v
  have le : w ≤ y := (H4.Etale.van_le k g).mp (hk ▸ (test_power hn h g hw.1.le hs eq).mp v)
  exact (Specializes.antisymm (by
    by_contra q
    exact hw.2 (show w < y from ⟨le,q⟩) lt) le).eq

#print axioms one_step

end H4.Stacks433.EulerGeometry.LocalCut
end
