import H4Eq8Mixed
import H4DeformWeights

/-! # Fixed centre on an affine chart of the original row

Construct the involution in the chart algebra by decomposing the images of
its elements in the specified field. No action on the chart algebra is assumed.
-/
namespace H4.LM.Corrected.Pencil.Diagonal
open Parity
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {k A L : Type} [Field k] [CommRing A] [Field L] [Algebra k A] [Algebra k L]
    {ρ : L →ₐ[k] L} {u : k} {i : A →ₐ[k] L} {x y z t : A}

def Sign (ρ : L →ₐ[k] L) (u : k) (i : A →ₐ[k] L) (x y : A) : Prop :=
  ∃ e ∈ weights ρ u 0, ∃ o ∈ weights ρ u 1, i x = e + o ∧ i y = e - o

theorem Sign.unique (h : Sign ρ u i x y) (g : Sign ρ u i x z)
    (hi : Function.Injective i) (inj : Function.Injective fun a : ℤ => u ^ a) : y = z := by
  obtain ⟨e,he,o,ho,ex,ey⟩ := h
  obtain ⟨f,hf,p,hp,fx,fz⟩ := g
  have eq : e - f = p - o := by rw [sub_eq_sub_iff_add_eq_add, ← ex, fx, add_comm f]
  have h0 : e - f = 0 := by
    change e - f ∈ (⊥ : Submodule k L)
    apply (distinct ρ u inj).le_bot
    exact ⟨sub_mem he hf, by rw [eq]; exact sub_mem hp ho⟩
  have h1 := sub_eq_zero.mp h0
  have h2 := sub_eq_zero.mp (eq.symm.trans h0)
  exact hi (by rw [ey, fz, h1, h2])

theorem Sign.mul (h : Sign ρ u i x y) (g : Sign ρ u i z t) (hu : u ≠ 0) :
    Sign ρ u i (x*z) (y*t) := by
  obtain ⟨e,he,o,ho,ex,ey⟩ := h
  obtain ⟨f,hf,p,hp,fz,ft⟩ := g
  refine ⟨e*f + o*p, ?_, e*p + o*f, ?_, ?_, ?_⟩
  · have a := weights_mul ρ u hu he hf
    have b := weights_mul ρ u hu ho hp
    rw [show (0+0:ℤ)%2 = 0 by decide] at a
    rw [show (1+1:ℤ)%2 = 0 by decide] at b
    exact add_mem a b
  · have a := weights_mul ρ u hu he hp
    have b := weights_mul ρ u hu ho hf
    rw [show (0+1:ℤ)%2 = 1 by decide] at a
    rw [show (1+0:ℤ)%2 = 1 by decide] at b
    exact add_mem a b
  · rw [map_mul, ex, fz]; ring
  · rw [map_mul, ey, ft]; ring

theorem Sign.add (h : Sign ρ u i x y) (g : Sign ρ u i z t) : Sign ρ u i (x+z) (y+t) := by
  obtain ⟨e,he,o,ho,ex,ey⟩ := h
  obtain ⟨f,hf,p,hp,fz,ft⟩ := g
  refine ⟨e+f,add_mem he hf,o+p,add_mem ho hp,?_,?_⟩
  · rw [map_add,ex,fz]; abel
  · rw [map_add,ey,ft]; abel

theorem sign_even (h : i x ∈ weights ρ u 0) : Sign ρ u i x x :=
  ⟨i x,h,0,zero_mem _,(add_zero _).symm,(sub_zero _).symm⟩

theorem sign_odd (h : i x ∈ weights ρ u 1) : Sign ρ u i x (-x) :=
  ⟨0,zero_mem _,i x,h,(zero_add _).symm,by rw [map_neg,zero_sub]⟩

theorem sign_algebraMap (ρ : L →ₐ[k] L) (u : k) (i : A →ₐ[k] L) (c : k) :
    Sign ρ u i (algebraMap k A c) (algebraMap k A c) :=
  sign_even (eigen_mem ρ u (i := 0) rfl (by simp))

/-- Keep the congruence modulo the proposed centre throughout the induction. -/
theorem sign_exists (hu : u ≠ 0) (J : Ideal A) (S : Set A) (gen : Algebra.adjoin k S = ⊤)
    (hs : ∀ a ∈ S, i a ∈ weights ρ u 0 ∨ i a ∈ weights ρ u 1 ∧ a ∈ J) (x : A) :
    ∃ y, Sign ρ u i x y ∧ Ideal.Quotient.mk J x = Ideal.Quotient.mk J y := by
  have hx : x ∈ Algebra.adjoin k S := by rw [gen]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases hs x h with he | ⟨ho,hj⟩
    · exact ⟨x, sign_even he, rfl⟩
    · refine ⟨-x,sign_odd ho,?_⟩
      rw [map_neg,Ideal.Quotient.eq_zero_iff_mem.mpr hj,neg_zero]
  | algebraMap c => exact ⟨_,sign_algebraMap ρ u i c,rfl⟩
  | add x z _ _ a b =>
    obtain ⟨y,h,e⟩ := a
    obtain ⟨t,g,d⟩ := b
    exact ⟨_,h.add g,by rw [map_add,map_add,e,d]⟩
  | mul x z _ _ a b =>
    obtain ⟨y,h,e⟩ := a
    obtain ⟨t,g,d⟩ := b
    exact ⟨_,h.mul g hu,by rw [map_mul,map_mul,e,d]⟩

theorem sign_involution (hi : Function.Injective i) (hu : u ≠ 0)
    (inj : Function.Injective fun a : ℤ => u ^ a) (J : Ideal A) (S : Set A)
    (gen : Algebra.adjoin k S = ⊤)
    (hs : ∀ a ∈ S, i a ∈ weights ρ u 0 ∨ i a ∈ weights ρ u 1 ∧ a ∈ J) :
    ∃ τ : A →ₐ[k] A, Function.Involutive τ ∧ fixedIdeal τ ≤ J ∧
      ∀ x, i x ∈ weights ρ u 1 → τ x = -x := by
  choose f h e using sign_exists hu J S gen hs
  have fc (c : k) := (h _).unique (sign_algebraMap ρ u i c) hi inj
  let τ : A →ₐ[k] A := {
    toFun := f
    map_zero' := by simpa using fc 0
    map_one' := by simpa using fc 1
    map_add' := fun a b => (h _).unique ((h a).add (h b)) hi inj
    map_mul' := fun a b => (h _).unique ((h a).mul (h b) hu) hi inj
    commutes' := fc }
  refine ⟨τ,?_,?_,fun x hx => (h x).unique (sign_odd hx) hi inj⟩
  · intro x
    refine (h (f x)).unique ?_ hi inj
    obtain ⟨a,ha,b,hb,ex,ey⟩ := h x
    exact ⟨a,ha,-b,neg_mem hb,by rw [ey,sub_eq_add_neg],by rw [ex,sub_neg_eq_add]⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Ideal.Quotient.eq.mp (e x)

variable {ι : Type} {p : ι → L} {w : ι → ℤ} {a : ι}

def products (q : ι → A) (w : ι → ℤ) : Ideal A :=
  Ideal.span (Set.range (fun r : Pair w => q r.1 * q r.2))

theorem mem_products {q : ι → A} (ha : q a = 1) {l : ι} (hl : w l % 2 ≠ w a % 2) :
    q l ∈ products q w := by
  apply Ideal.subset_span
  by_cases e : w l % 2 = 0
  · exact ⟨(⟨l,e⟩,⟨a,by omega⟩),by simp [ha]⟩
  · exact ⟨(⟨a,by omega⟩,⟨l,by omega⟩),by simp [ha]⟩

theorem pull_generators (hi : Function.Injective i) {U : Set L} (gen : i.range = Algebra.adjoin k U) :
    Algebra.adjoin k (i ⁻¹' U) = ⊤ := by
  have sub : U ⊆ Set.range i := by
    rw [← AlgHom.coe_range,gen]
    exact Algebra.subset_adjoin
  apply Subalgebra.map_injective hi
  rw [i.map_adjoin,Set.image_preimage_eq_of_subset sub, ← gen]
  exact (Algebra.map_top i).symm

/-- The actual product ideal cuts out a smooth scheme, without taking its radical. -/
theorem Scaled.fixed_chart [CharZero k] [Algebra.Smooth k A]
    (h : Scaled ρ p u w) (hu : u ≠ 0) (inj : Function.Injective fun a : ℤ => u ^ a)
    (ha : p a ≠ 0) (S : Set L) (hs : ∀ s ∈ S, ρ s = s)
    (i : A →ₐ[k] L) (hi : Function.Injective i) (q : ι → A) (hq : ∀ l, i (q l) = p l / p a)
    (gen : i.range = Algebra.adjoin k (S ∪ Set.range (fun l => p l / p a))) :
    Algebra.Smooth k (A ⧸ products q w) := by
  have pivot : q a = 1 := hi (by rw [hq, div_self ha, map_one])
  have eig (l : ι) : i (q l) ∈ weights ρ u ((w l - w a) % 2) := by
    rw [hq]
    exact eigen_mem ρ u rfl (h.divide hu a l)
  have odd (l : ι) (hl : w l % 2 ≠ w a % 2) : i (q l) ∈ weights ρ u 1 := by
    rw [← show (w l - w a) % 2 = 1 by omega]
    exact eig l
  have gens := pull_generators hi gen
  have ch : ∀ x ∈ i ⁻¹' (S ∪ Set.range (fun l => p l / p a)),
      i x ∈ weights ρ u 0 ∨ i x ∈ weights ρ u 1 ∧ x ∈ products q w := by
    intro x hx
    rcases hx with hx | ⟨l,hl⟩
    · exact Or.inl (eigen_mem ρ u (i := 0) rfl (by simp [hs _ hx]))
    · obtain rfl := hi ((hq l).trans hl)
      by_cases e : w l % 2 = w a % 2
      · left
        rw [← show (w l - w a) % 2 = 0 by omega]
        exact eig l
      · exact Or.inr ⟨odd l e,mem_products pivot e⟩
  obtain ⟨τ,ht,le,htau⟩ := sign_involution hi hu inj _ _ gens ch
  have kill (l : ι) (hl : w l % 2 ≠ w a % 2) : q l ∈ fixedIdeal τ := by
    have unit : IsUnit (2 : A) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:k) ≠ 0)).map (algebraMap k A)
    rw [← (fixedIdeal τ).unit_mul_mem_iff_mem unit, two_mul, ← sub_neg_eq_add, ← htau _ (odd l hl)]
    exact Ideal.subset_span ⟨q l,rfl⟩
  have eq : products q w = fixedIdeal τ := by
    refine le_antisymm (Ideal.span_le.mpr ?_) le
    rintro _ ⟨⟨⟨l,hl⟩,⟨m,hm⟩⟩,rfl⟩
    change q l * q m ∈ fixedIdeal τ
    by_cases h0 : w l % 2 = w a % 2
    · exact Ideal.mul_mem_left _ _ (kill m (by omega))
    · exact Ideal.mul_mem_right _ _ (kill l h0)
  rw [eq]
  exact fixed_smooth τ ht

#print axioms sign_involution
#print axioms Scaled.fixed_chart
end H4.LM.Corrected.Pencil.Diagonal
