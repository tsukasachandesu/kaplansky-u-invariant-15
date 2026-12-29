import H4EulerSpreadGerm

/-! # パラメータの微分と拡大体上の接方向の同一視 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka
variable {ι : Type} {φ : k →+* K} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)}
    (d : Y ⟶ X) [IsPreimmersion d] [Flat d]
variable {g : T ⟶ Y} {L : Line T} (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))

def value {f : T ⟶ X} {t : T} (a : vector p f t) (u : LocalRing (f t)) : LocalRing t :=
  letI := stalkAlgebra k p (f t)
  letI := (f.stalkMap t).hom.toAlgebra
  read k a u

def onField (q : Y ⟶ Spec (.of K)) {t : T} (a : vector p (g ≫ₘ d) t) (c : K) :=
  value a (back d (g t) (stalkAlgebraMap K q (g t) c))

include base in
theorem is_relative (b : Parameters k φ ι) (t : T) (a : vector p (g ≫ₘ d) t) :
    (∃ e : vector q g t, ∀ u : LocalRing (g t), value e u = value a (back d (g t) u)) ↔
      ∀ i, onField d q a (b.val i) = 0 := by
  let _ := stalkAlgebra k p (d (g t))
  let _ := stalkAlgebra K q (g t)
  let _ : Algebra (LocalRing (d (g t))) (LocalRing t) := ((g ≫ₘ d).stalkMap t).hom.toAlgebra
  let _ := (g.stalkMap t).hom.toAlgebra
  exact lift_iff (R:=LocalRing (d (g t))) (S:=LocalRing (g t)) (C:=LocalRing t)
    b (back d (g t)) (back_scalar d base _) (back_comp d g t) a

theorem relative_const (t : T) (e : vector q g t) (c : K) :
    value e (stalkAlgebraMap K q (g t) c) = 0 := by
  let _ := stalkAlgebra K q (g t)
  let _ := (g.stalkMap t).hom.toAlgebra
  exact read_const K (R:=LocalRing (g t)) (C:=LocalRing t) e c

include base in
theorem in_total (t : T) (e : vector q g t) :
    ∃ a : vector p (g ≫ₘ d) t, ∀ u : LocalRing (g t),
      value a (back d (g t) u) = value e u := by
  obtain ⟨a,ha⟩ := Cotangent.restrict_vector base g t e
  refine ⟨a,fun u => ?_⟩
  obtain ⟨W,h,f,hf⟩ := X.presheaf.exists_germ_eq (back d (g t) u)
  have eq : Y.presheaf.germ (d ⁻¹ᵁ W) (g t) h (d.app W f) = u := by
    rw [← d.germ_stalkMap_apply W (g t) h f,hf,map_back]
  have h' : value a (X.presheaf.germ W (d (g t)) h f) =
      value e (Y.presheaf.germ (d ⁻¹ᵁ W) (g t) h (d.app W f)) := ha W f h
  rw [hf,eq] at h'
  exact h'

theorem eval_base {a : ∀ t, vector p (g ≫ₘ d) t} {e : ∀ t, vector q g t}
    (h : ∀ t (x : LocalRing (g t)), value (a t) (back d (g t) x) = value (e t) x)
    (U : X.Opens) (s : Γ(X,U)) (t : T) (ht : (g ≫ₘ d) t ∈ U) :
    evaluate p _ a U s t ht = evaluate q g e (d ⁻¹ᵁ U) (d.app U s) t ht := by
  have eq := h t (Y.presheaf.germ (d ⁻¹ᵁ U) (g t) ht (d.app U s))
  rw [back_germ] at eq
  exact eq

#print axioms is_relative
#print axioms in_total


theorem extend_form (v : Direction p (g ≫ₘ d) L)
    (U : Y.Opens) (a : Γ(Y,U)) (t : T) (ht : g t ∈ U) :
    ∃ (W : T.Opens) (_ : t ∈ W) (e : W ≤ g ⁻¹ᵁ U) (b : Γ(T,W)), ∀ z (hz : z ∈ W),
      T.presheaf.germ W z hz b =
        value (v.d z) (back d (g z) (Y.presheaf.germ U (g z) (e hz) a)) * ((L.frame t z)⁻¹).val := by
  obtain ⟨V,c,B,hB,i,l,h⟩ := extend_germ d U a (g t) ht
  obtain ⟨W,hw,e,b,hb⟩ := v.localForm V c t (l hB)
  let R := W ⊓ g ⁻¹ᵁ B
  let j := TopologicalSpace.Opens.infLELeft W (g ⁻¹ᵁ B)
  refine ⟨R,⟨hw,hB⟩,fun _ h => i h.2,T.presheaf.map j.op b,fun z hz => ?_⟩
  rw [T.presheaf.germ_res_apply,hb,h _ hz.2]
  rfl

theorem regular_field (q : Y ⟶ Spec (.of K)) (v : Direction p (g ≫ₘ d) L) (c : K) :
    L.IsSection (fun t => onField d q (v.d t) c) := by
  intro t
  obtain ⟨W,h,_,b,e⟩ := extend_form d v ⊤ (sectionsAlgebraMap K q ⊤ c) t trivial
  exact ⟨W,h,b,e⟩

include base in
theorem descend_direction (b : Parameters k φ ι) (v : Direction p (g ≫ₘ d) L)
    (h : ∀ t i, onField d q (v.d t) (b.val i) = 0) :
    ∃ w : Direction q g L, w.scalar = v.scalar ∧
      ∀ t (u : LocalRing (g t)), value (v.d t) (back d (g t) u) = value (w.d t) u := by
  choose e he using fun t => (is_relative d base b t (v.d t)).mpr (h t)
  have m (t : T) (u : LocalRing (g t)) : value (v.d t) (back d (g t) u) = value (e t) u :=
    (he t u).symm
  refine ⟨⟨v.scalar,v.regular,e,?_,?_⟩,rfl,m⟩
  · intro U s t ht
    obtain ⟨W,hW,e',c,hc⟩ := extend_form d v U s t ht
    refine ⟨W,hW,e',c,fun z hz => ?_⟩
    rw [hc,m]
    rfl
  intro t
  rcases v.onto t with a|⟨U,s,ht,hu⟩
  · exact .inl a
  exact .inr ⟨d ⁻¹ᵁ U,d.app U s,ht,(eval_base d m U s t ht) ▸ hu⟩

include base in
theorem ascend_direction (w : Direction q g L) :
    ∃ v : Direction p (g ≫ₘ d) L, v.scalar = w.scalar ∧
      ∀ t (u : LocalRing (g t)), value (v.d t) (back d (g t) u) = value (w.d t) u := by
  choose a ha using fun t => in_total d base t (w.d t)
  refine ⟨⟨w.scalar,w.regular,a,?_,?_⟩,rfl,ha⟩
  · intro U s t ht
    obtain ⟨W,hW,e,c,hc⟩ := w.localForm (d ⁻¹ᵁ U) (d.app U s) t ht
    refine ⟨W,hW,e,c,fun z hz => ?_⟩
    rw [eval_base d ha]
    exact hc _ _
  intro t
  rcases w.onto t with u|⟨U,s,ht,hu⟩
  · exact .inl u
  obtain ⟨V,f,B,hB,i,l,hb⟩ := extend_germ d U s (g t) ht
  refine .inr ⟨V,f,l hB,?_⟩
  change IsUnit (value (a t) (X.presheaf.germ V (d (g t)) (l hB) f))
  rw [← hb _ hB,ha]
  exact hu

#print axioms regular_field
#print axioms descend_direction
#print axioms ascend_direction

end H4.Stacks433.EulerGeometry.Spread
end
