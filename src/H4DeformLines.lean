import H4DeformTransform

/-! # From the ideal of the total transform to a comparison of the actual H4 lines -/
open AlgebraicGeometry CategoryTheory Hironaka
open H4.LM H4.LM.LogModel H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {X Y : Scheme.{0}}

/-- The pointwise unit ratios respect the frames: on a common chart their
adjusted ratio has the constant generic value `G/F`. -/
theorem equiv_of_span [IsIntegral X] {a b : Line X} {s t : ∀ z : X, LocalRing z}
    (ha : a.IsSection s) (hb : b.IsSection t) (hs : IsUnit (s (genericPoint X)))
    (he : ∀ z : X, Ideal.span {s z} = Ideal.span {t z}) : a.Equiv b := by
  choose u hu using fun z => Ideal.span_singleton_eq_span_singleton.mp (he z)
  refine ⟨u, fun x => ?_⟩
  obtain ⟨U,hU,f,hf⟩ := ha x
  obtain ⟨V,hV,g,hg⟩ := hb x
  dsimp only at hf hg
  let η := genericPoint X
  have hη := (genericPoint_spec X).specializes (Set.mem_univ x)
  let F := X.presheaf.germ U η (hη.mem_open U.isOpen hU) f
  let G := X.presheaf.germ V η (hη.mem_open V.isOpen hV) g
  have hF : IsUnit F := by unfold F; rw [hf]; exact hs.mul (Units.isUnit _)
  let v := u * (a.frame x / b.frame x)
  have ratio (z : X) (hz : z ∈ U ⊓ V) : F * atGeneric z (v z).val = G := by
    have hz' := (genericPoint_spec X).specializes (Set.mem_univ z)
    have e : F = atGeneric z (s z * ((a.frame x z)⁻¹).val) := by
      rw [← hf z hz.1]; exact (germ_of_section hz' hz.1 f).symm
    have e' : G = atGeneric z (t z * ((b.frame x z)⁻¹).val) := by
      rw [← hg z hz.2]; exact (germ_of_section hz' hz.2 g).symm
    rw [e, e', ← map_mul, ← hu z]
    congr 1
    change _ * ((u z).val * ((a.frame x z).val * ((b.frame x z)⁻¹).val)) = _
    rw [mul_mul_mul_comm, mul_assoc, ← mul_assoc ((a.frame x z)⁻¹).val, Units.inv_mul,
      one_mul, mul_assoc]
  refine regular_of_constant v x (U ⊓ V) ⟨hU,hV⟩ (atGenericUnit x (v x)) ?_
  intro z hz
  exact Units.ext (hF.mul_right_inj.mp ((ratio z hz).trans (ratio x ⟨hU,hV⟩).symm))

theorem section_pull (π : X ⟶ Y) {a : Line Y} {s : ∀ z : Y, LocalRing z}
    (ha : a.IsSection s) : (Line.pull π a).IsSection
      (fun z => (π.stalkMap z).hom (s (π z))) := by
  intro x
  have h := GermAt.pull π (x := x) (ha (π x))
  simp only [map_mul] at h
  exact h

theorem section_tensor {a b : Line X} {s t : ∀ z : X, LocalRing z}
    (ha : a.IsSection s) (hb : b.IsSection t) :
    (a.tensor b).IsSection (fun z => s z * t z) := by
  intro x
  have h := (ha x).mul (hb x)
  simp only [Line.tensor, Pi.mul_apply, mul_inv, Units.val_mul]
  convert h using 1
  funext z
  exact mul_mul_mul_comm _ _ _ _

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {W M : Source p}

theorem prime_stalk (d : Prime W) (x : W.Y) :
    stalkIdeal d.c.i.ker x = Ideal.span {d.sectionValue x} := by
  have := d.c.closed
  by_cases h : x ∈ Set.range d.c.i
  · obtain ⟨t,rfl⟩ := h
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
      (show d.c.i t ∈ (⊤ : W.Y.Opens) from trivial)
    rw [stalkIdeal_eq_map_germ _ _ ⟨U,hU⟩ hx, ← IAS.ker_germ]
    exact d.inside _ _ (d.mem _)
  · rw [Ideal.span_singleton_eq_top.mpr
      (show IsUnit (d.sectionValue x) from d.outside _ _ (d.mem _) h)]
    apply not_ne_iff.mp
    rw [← mem_support_iff_stalkIdeal_ne_top]
    change x ∉ (d.c.i.ker.support : Set W.Y)
    rw [Scheme.Hom.support_ker, d.c.i.isClosedMap.isClosed_range.closure_eq]
    exact h

theorem pull_stalk (π : M.Y ⟶ W.Y) (d : Prime W) (z : M.Y) :
    Ideal.span {(π.stalkMap z).hom (d.sectionValue (π z))} = stalkIdeal (d.c.i.ker.comap π) z := by
  rw [stalkIdeal_comap, prime_stalk, Ideal.map_span, Set.image_singleton]

theorem pull_prime (π : M.Y ⟶ W.Y) (d : Prime W) (a : Prime M)
    (h : d.c.i.ker.comap π = a.c.i.ker) : a.line.Equiv (Line.pull π d.line) := by
  apply equiv_of_span a.isSection (section_pull π d.isSection) a.nonzero
  intro z
  rw [pull_stalk (M := M) (W := W), h, prime_stalk]

/-- No disjointness between the two factors of the special fibre is required. -/
theorem pull_prime_mul (π : M.Y ⟶ W.Y) (d : Prime W) (b e : Prime M)
    (h : d.c.i.ker.comap π = b.c.i.ker * e.c.i.ker) :
    (b.line.tensor e.line).Equiv (Line.pull π d.line) := by
  apply equiv_of_span (section_tensor b.isSection e.isSection) (section_pull π d.isSection)
    (b.nonzero.mul e.nonzero)
  intro z
  rw [pull_stalk (M := M) (W := W), h, stalkIdeal_mul, prime_stalk, prime_stalk,
    Ideal.span_singleton_mul_span_singleton]

#check @pull_prime_mul
#print axioms pull_prime
#print axioms pull_prime_mul
end H4.LM.Corrected.Pencil.Deformation
