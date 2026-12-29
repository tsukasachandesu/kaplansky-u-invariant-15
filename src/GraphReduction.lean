import Weighted

/-!
# Reducing the graph of a rational linear map at an irreducible polynomial

Use an integral basis of the graph with source determinant of minimum
degree. A nontrivial dependence modulo the prime would replace one row
by the divided lift of this dependence and strictly lower that degree.
-/

namespace Kap15.Subform

variable {n m : ℕ}
section Combinations
variable {R S : Type*} [CommRing R] [CommRing S]

def combine (u : Fin m → Fin n → R) : (Fin m → R) →ₗ[R] (Fin n → R) where
  toFun x := ∑ i, x i • u i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem combine_apply (u : Fin m → Fin n → R) (x : Fin m → R) (j : Fin n) :
    combine u x j = ∑ i, x i * u i j := by
  change (∑ i, x i • u i) j = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem combine_map (f : R →+* S) (u : Fin m → Fin n → R) (x : Fin m → R) :
    (fun j => f (combine u x j)) =
      combine (fun i j => f (u i j)) (fun i => f (x i)) := by
  funext j
  simp only [combine_apply,map_sum,map_mul]

theorem combine_eq {L : (Fin m → R) →ₗ[R] (Fin n → R)}
    {s : R} {U : Fin m → Fin n → R} {V : Fin m → Fin m → R}
    (h : ∀ i, L (V i) = s • U i) (x : Fin m → R) :
    L (combine V x) = s • combine U x := by
  change L (∑ i, x i • V i) = s • ∑ i, x i • U i
  simp only [map_sum,map_smul,h,Finset.smul_sum,smul_comm s]

theorem lift_zero {p : R} {f : R →+* S} (hf : ∀ z, f z = 0 ↔ p ∣ z)
    {U : Fin m → Fin n → R} {x : Fin m → R} {c : Fin m → S}
    (hc : ∀ i, f (x i) = c i) (h : combine (fun i j => f (U i j)) c = 0) :
    ∃ u, combine U x = p • u := by
  have he := combine_map f U x
  simp only [hc,h] at he
  have hd (j) : p ∣ combine U x j := (hf _).mp (congrFun he j)
  choose u hu using hd
  exact ⟨u,funext hu⟩

end Combinations

open Polynomial

theorem reduce_graph {K E : Type} [Field K] [Field E] {p : K[X]} (hp : p ≠ 0)
    (f : K[X] →+* E) (hf : ∀ z, f z = 0 ↔ p ∣ z)
    (lift : ∀ z : E, ∃ w : K[X], f w = z ∧ w.natDegree < p.natDegree)
    (L : (Fin m → K[X]) →ₗ[K[X]] (Fin n → K[X])) (s : K[X]) (hs : s ≠ 0) :
    ∃ (U : Fin m → Fin n → K[X]) (V : Matrix (Fin m) (Fin m) K[X]),
      (∀ i, L (V i) = s • U i) ∧ ∀ c : Fin m → E,
        combine (fun i j => f (U i j)) c = 0 →
        combine (fun i j => f (V i j)) c = 0 → c = 0 := by
  classical
  let T : Set K[X] := {d | d ≠ 0 ∧ ∃ (U : Fin m → Fin n → K[X])
    (V : Matrix (Fin m) (Fin m) K[X]), (∀ i, L (V i) = s • U i) ∧ V.det = d}
  let I : Matrix (Fin m) (Fin m) K[X] := 1
  have hn : T.Nonempty := by
    refine ⟨(s • I).det,?_,fun i => L (I i),s • I,?_,rfl⟩
    · simp [I,hs]
    · intro i
      change L (s • I i) = _
      rw [map_smul]
  obtain ⟨_,⟨hV,U,V,hL,rfl⟩,hmin⟩ :=
    (measure (fun a : K[X] => a.natDegree)).wf.has_min T hn
  change ∀ d : K[X], d ∈ T → ¬ d.natDegree < V.det.natDegree at hmin
  refine ⟨U,V,hL,?_⟩
  intro c h₁ h₂
  by_contra hc
  obtain ⟨l,hl⟩ : ∃ l, c l ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  choose x hx hdeg using fun i => lift (c i)
  have hx₀ : x l ≠ 0 := by intro e; exact hl (by rw [← hx,e,map_zero])
  obtain ⟨u,hu⟩ := lift_zero hf hx h₁
  obtain ⟨v,hv⟩ := lift_zero hf hx h₂
  have hnew : L v = s • u := by
    have he := combine_eq hL x
    rw [hv,hu,map_smul,smul_comm s] at he
    exact smul_right_injective _ hp he
  have hdet : p * (V.updateRow l v).det = x l * V.det := by
    have e := Matrix.det_updateRow_sum V l x
    change (V.updateRow l (combine (fun i => V i) x)).det = _ at e
    rw [hv,Matrix.det_updateRow_smul] at e
    exact e
  have hd₀ : (V.updateRow l v).det ≠ 0 :=
    fun hz => mul_ne_zero hx₀ hV (by rw [← hdet,hz,mul_zero])
  have hnew' (i) : L (V.updateRow l v i) = s • Function.update U l u i := by
    by_cases h : i = l
    · subst i; simpa using hnew
    · simpa [h,Matrix.updateRow_apply] using hL i
  apply hmin _ ⟨hd₀,_,_,hnew',rfl⟩
  have hd := congrArg natDegree hdet
  rw [natDegree_mul hp hd₀,natDegree_mul hx₀ hV] at hd
  have := hdeg l
  omega

end Kap15.Subform
