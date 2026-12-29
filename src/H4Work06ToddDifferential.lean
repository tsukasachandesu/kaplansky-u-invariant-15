import Mathlib.RingTheory.Smooth.Basic

/-!
# 主イデアルで切った滑らかな商の接完全列

I/I² の生成元 f を 1 ⊗ df に送る。双対写像は法方向の微分で、
方程式を取り替えたときの単元を商環上で計算する。
-/
noncomputable section
open scoped TensorProduct
open KaehlerDifferential
namespace H4.Work.T06
set_option maxHeartbeats 600000
variable (k : Type) [Field k] {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra A B]

abbrev Forms (A B : Type) [CommRing A] [CommRing B] [Algebra k A] [Algebra A B] :=
  B ⊗[A] KaehlerDifferential k A

def df (B : Type) [CommRing B] [Algebra A B] (f : A) : Forms k A B :=
  1 ⊗ₜ[A] D k A f

theorem df_mul {f : A} (hf : algebraMap A B f = 0) (u : A) :
    df k B (f * u) = algebraMap A B u • df k B f := by
  unfold df
  rw [Derivation.leibniz,TensorProduct.tmul_add,TensorProduct.tmul_smul,
    TensorProduct.smul_tmul',Algebra.smul_def,hf,zero_mul,TensorProduct.zero_tmul,zero_add,
    TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one]

section
variable [IsDomain A] [Algebra k B] [IsScalarTower k A B]
    [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k B]
    {f : A} (surj : Function.Surjective (algebraMap A B))
    (ker : RingHom.ker (algebraMap A B) = Ideal.span {f}) (ne : f ≠ 0)

include surj ker ne in
theorem conormal :
    Function.Injective (LinearMap.toSpanSingleton B _ (df k B f)) ∧
    Function.Exact (LinearMap.toSpanSingleton B _ (df k B f)) (mapBaseChange k A B) ∧
    Function.Surjective (mapBaseChange k A B) := by
  let I := RingHom.ker (algebraMap A B)
  have hf : f ∈ I := by rw [show I = _ from ker]; exact Ideal.mem_span_singleton_self f
  let δ := kerCotangentToTensor k A B
  let g := LinearMap.toSpanSingleton B _ (df k B f)
  have value (a : A) : g (algebraMap A B a) =
      δ (I.toCotangent (a • (⟨f,hf⟩ : I))) := by
    rw [map_smul,map_smul]
    exact (algebraMap_smul B a (df k B f))
  obtain ⟨r,hr⟩ := (Algebra.FormallySmooth.iff_split_injection (R:=k) surj).mp inferInstance
  have inj : Function.Injective δ := Function.LeftInverse.injective (g:=r)
    (fun x => DFunLike.congr_fun hr x)
  refine ⟨(injective_iff_map_eq_zero g).mpr ?_,?_,mapBaseChange_surjective k A B surj⟩
  · intro b h
    obtain ⟨a,rfl⟩ := surj b
    rw [value] at h
    have m := (I.toCotangent_eq_zero _).mp (inj (h.trans (map_zero δ).symm))
    change a * f ∈ RingHom.ker (algebraMap A B) ^ 2 at m
    rw [ker,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_two,mul_comm a] at m
    obtain ⟨b,hb⟩ := m
    rw [mul_assoc] at hb
    apply RingHom.mem_ker.mp
    rw [ker,Ideal.mem_span_singleton]
    exact ⟨b,mul_left_cancel₀ ne hb⟩
  · intro y
    rw [exact_kerCotangentToTensor_mapBaseChange k A B surj y]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := I.toCotangent_surjective x
      have m := z.property
      change z.val ∈ RingHom.ker (algebraMap A B) at m
      rw [ker,Ideal.mem_span_singleton] at m
      obtain ⟨a,ha⟩ := m
      refine ⟨algebraMap A B a,(value a).trans ?_⟩
      have hz : a • (⟨f,hf⟩ : I) = z := Subtype.ext ((mul_comm a f).trans ha.symm)
      rw [hz]
    · rintro ⟨b,rfl⟩
      obtain ⟨a,rfl⟩ := surj b
      exact ⟨_,(value a).symm⟩

include surj ker ne in
/-- 双対の完全列 0 → T_D → i* T_W → O_D → 0 を微分で表示する。 -/
theorem tangent :
    Function.Injective (mapBaseChange k A B).dualMap ∧
    Function.Exact (mapBaseChange k A B).dualMap
      (fun v : Module.Dual B (Forms k A B) => v (df k B f)) ∧
    Function.Surjective (fun v : Module.Dual B (Forms k A B) => v (df k B f)) := by
  obtain ⟨hi,he,ho⟩ := conormal k surj ker ne
  let q := mapBaseChange k A B
  obtain ⟨s,hs⟩ := Module.projective_lifting_property q LinearMap.id ho
  have right (x) : q (s x) = x := DFunLike.congr_fun hs x
  have zero : q (df k B f) = 0 := (he _).mpr ⟨1,one_smul _ _⟩
  refine ⟨?_,?_,?_⟩
  · intro x y h
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := ho z
    exact DFunLike.congr_fun h a
  · intro v
    constructor
    · intro hv
      change v (df k B f) = 0 at hv
      refine ⟨v.comp s,LinearMap.ext fun z => ?_⟩
      obtain ⟨a,ha⟩ := (he (z - s (q z))).mp (by rw [map_sub,right,sub_self])
      have e := congrArg v ha
      rw [LinearMap.toSpanSingleton_apply,map_smul,hv,smul_zero,map_sub] at e
      exact (sub_eq_zero.mp e.symm).symm
    · rintro ⟨x,rfl⟩
      exact (congrArg x zero).trans (map_zero x)
  · obtain ⟨e,hin,_⟩ := (he.splitSurjectiveEquiv hi) ⟨s,hs⟩
    have a := DFunLike.congr_fun hin 1
    change (1 : B) • df k B f = e.symm (1,0) at a
    rw [one_smul] at a
    intro b
    refine ⟨b • ((LinearMap.fst B B _).comp e.toLinearMap),?_⟩
    change b * (e (df k B f)).1 = b
    rw [a,LinearEquiv.apply_symm_apply,mul_one]

end
#print axioms tangent
end H4.Work.T06
end
