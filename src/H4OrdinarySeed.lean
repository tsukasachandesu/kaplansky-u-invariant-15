import H4CorrectedLayer

/-! 初期値の最後の段を、通常の余次元 8 の生成に帰着させる。
    v² の係数では v³ が消えるため、次数 8 の核の公式を使わずに済む。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky
namespace H4.LM.Corrected.Generators
open H4.Generic.Cycles H4.Generic.Cycles.Product
variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
  {A : Type*} [AddCommGroup A] [Module (ZMod 8) A] {C : Corrected p A}
  {R : Reduction C} {r : Resolution p} {w : A →+ ZMod 8}

/-- φ は分裂後の係数に 4 を掛けた値。生成元での読み取りと、
    通常の Chow 群の生成系での消滅だけを使う。 -/
theorem seed_of_ordinary
    (h₂ : C.Formula r 2) (h₅ : C.Formula r 5)
    (g₂ : Generators R 2 w) (g₅ : Generators R 5 (w.comp C.v.toAddMonoidHom))
    (φ : CH P 8 →+ ZMod 8)
    (read : ∀ a : Source p, codim a = 8 →
      w (C.v (C.v (C.gen a))) = φ (a.degree • prime 8 a.image))
    (classes : Set (CH P 8)) (span : chow P 8 ≤ AddSubgroup.closure classes)
    (zero : ∀ z ∈ classes, φ z = 0)
    (coord : C.M 2 → Coeff)
    (hw : ∀ x : C.M 2, w x = (weight (coord x) : ZMod 8))
    (x : C.M 2) : ∃ a b, same (coord x) (generated a b) := by
  have kill : chow P 8 ≤ φ.ker :=
    span.trans ((AddSubgroup.closure_le _).mpr (fun z hz => zero z hz))
  let f := (w.comp C.v.toAddMonoidHom).comp C.v.toAddMonoidHom
  have top : (C.M 8).toAddSubgroup ≤ f.ker := by
    refine C.M_le 8 f.ker ?_ ?_
    · intro a ha
      have mem : C.gen a ∈ C.M 8 :=
        Submodule.subset_span ⟨a,0,by decide,by simp [ha],by simp⟩
      have h := R.red_mem 8 mem
      rw [R.on_gen] at h
      exact (read a ha).trans (kill h)
    · rintro _ ⟨y,_,rfl⟩
      change w ((C.v ^ 3) y) = 0
      rw [C.cube]
      exact w.map_zero
  obtain ⟨y,hy⟩ := g₂.split h₂ x
  obtain ⟨z,hz⟩ := g₅.split h₅ y
  have hx : w x = 0 := hy.trans (hz.trans (top z.property))
  apply (Kaplansky.kernel _).mp
  have h : (weight (coord x) : ZMod 8) = ((0 : ℤ) : ZMod 8) := by
    rw [← hw,hx,Int.cast_zero]
  rw [ZMod.intCast_eq_intCast_iff'] at h
  simpa [H] using h

#print axioms seed_of_ordinary
end H4.LM.Corrected.Generators
end
