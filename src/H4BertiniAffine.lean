import H4BertiniDifferential
import H4BertiniQuotient

/-!
# 滑らかなアフィン開集合上の Bertini

普遍切断とその縦方向の微分が生成するイデアルを係数環に縮約する。
零イデアルなら係数が代数的に独立な特異点ができるので generic に反する。
-/
noncomputable section
open MvPolynomial
namespace H4.LM.Bertini
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k R ι : Type} [Field k] [CommRing R] [Algebra k R] [Fintype ι]

def mix (s : ι → R) (b : ι → k) : R := ∑ j, algebraMap k R (b j) * s j

private def universal (s : ι → R) : MvPolynomial ι R := ∑ j, X j * C (s j)

private def bad (k : Type) [Field k] [Algebra k R] (s : ι → R) : Ideal (MvPolynomial ι R) :=
  Ideal.span (insert (universal s) (Set.range fun d : Derivation k R R => universal (d ∘ s)))

private theorem eliminate [CharZero k] [Algebra.Smooth k R] (s : ι → R)
    (gen : Ideal.span (Set.range s) = ⊤) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ MvPolynomial.map (algebraMap k R) P ∈ bad k s := by
  classical
  let α : MvPolynomial ι k →+* MvPolynomial ι R := MvPolynomial.map (algebraMap k R)
  let S := (nonZeroDivisors (MvPolynomial ι k)).map α
  by_contra! nh
  have hS : Disjoint (bad k s : Set (MvPolynomial ι R)) (S : Set (MvPolynomial ι R)) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨P,hP,rfl⟩
    exact nh P (nonZeroDivisors.ne_zero hP) hx
  obtain ⟨p,hp,hle,dis⟩ := Ideal.exists_le_prime_disjoint _ _ hS
  let A := MvPolynomial ι R ⧸ p
  let K := FractionRing A
  let v := (algebraMap A K).comp (Ideal.Quotient.mk p)
  let u := v.comp (C : R →+* MvPolynomial ι R)
  let b : ι → K := fun j => v (X j)
  have hv (x : MvPolynomial ι R) : v x = 0 ↔ x ∈ p := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective A K),
      Ideal.Quotient.eq_zero_iff_mem]
  have inj : Function.Injective (eval₂Hom (u.comp (algebraMap k R)) b) := by
    have he : eval₂Hom (u.comp (algebraMap k R)) b = v.comp α := by
      apply MvPolynomial.ringHom_ext <;> intro l <;> simp [α,u,b]
    rw [he,RingHom.injective_iff_ker_eq_bot,RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    by_contra hne
    exact Set.disjoint_left.mp dis ((hv (α x)).mp hx)
      ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hne,rfl⟩
  have vanish (t : ι → R) (ht : universal t ∈ bad k s) :
      ∑ l, b l * u (t l) = 0 := by
    have e := (hv _).mpr (hle ht)
    simpa only [universal,map_sum,map_mul,u,b,RingHom.comp_apply] using e
  have basepoint := generic (k:=k) s u b inj (vanish s (Ideal.subset_span (Set.mem_insert _ _)))
    (fun d => vanish (d ∘ s) (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨d,rfl⟩)))
  have le : Ideal.span (Set.range s) ≤ RingHom.ker u :=
    Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact basepoint j)
  rw [gen] at le
  exact one_ne_zero ((map_one u).symm.trans (show u 1 = 0 from le trivial))

private theorem specialize (s : ι → R) (b : ι → k) {P : MvPolynomial ι R} (hP : P ∈ bad k s) :
    ∃ (a : R) (d : Derivation k R R),
      a * mix s b + d (mix s b) = MvPolynomial.eval (algebraMap k R ∘ b) P := by
  let ev := MvPolynomial.eval (algebraMap k R ∘ b)
  have he (t : ι → R) : ev (universal t) = mix t b := by simp [ev,universal,mix]
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨d,rfl⟩
    · exact ⟨1,0,by rw [he]; simp⟩
    · refine ⟨0,d,?_⟩
      rw [he,zero_mul,zero_add]
      simp [mix,Derivation.leibniz]
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,d,hd⟩ := hx
    obtain ⟨c,e,he⟩ := hy
    exact ⟨a+c,d+e,by rw [map_add,← hd,← he,Derivation.add_apply]; ring⟩
  | smul c x _ hx =>
    obtain ⟨a,d,hd⟩ := hx
    exact ⟨ev c * a,ev c • d,by
      rw [smul_eq_mul,map_mul,← hd,Derivation.smul_apply,smul_eq_mul]
      unfold ev
      ring⟩

/-- 滑らかさと切断の非零性を同時に保証する係数多項式。 -/
theorem affine [CharZero k] [Algebra.Smooth k R] [Nontrivial R] (s : ι → R)
    (gen : Ideal.span (Set.range s) = ⊤) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ b : ι → k, MvPolynomial.eval b P ≠ 0 →
      mix s b ≠ 0 ∧ Algebra.Smooth k (R ⧸ Ideal.span {mix s b}) := by
  obtain ⟨P,hP,h⟩ := eliminate (k:=k) s gen
  refine ⟨P,hP,fun b hb => ?_⟩
  obtain ⟨a,d,e⟩ := specialize s b h
  rw [eval_map,← eval₂_comp] at e
  let t := algebraMap k R (MvPolynomial.eval b P)⁻¹
  have ht : (t * a) * mix s b + (t • d) (mix s b) = 1 := by
    rw [Derivation.smul_apply,smul_eq_mul,mul_assoc,← mul_add,e]
    unfold t
    rw [← map_mul,inv_mul_cancel₀ hb,map_one]
  exact ⟨fun hz => by simp [hz] at ht,smooth_quotient _ _ _ ht⟩

#print axioms affine
end H4.LM.Bertini
end
