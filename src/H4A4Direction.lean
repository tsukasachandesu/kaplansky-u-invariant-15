import H4A4DifferentialFrame
import H4A3LocalFrames

/-! # 微分の局所枠で商 O ⊕ Ω ↠ L を n+1 個の切断に書き換える -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T06 Hironaka
open H4.LM (Line)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {k : Type} [Field k] {X T Y : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)} (F : Frame p n) {g : T ⟶ X}

theorem Frame.evaluate_sum (d : ∀ t, vector p g t)
    {U W : X.Opens} {b : Γ(X,U)} {c : Fin n → Γ(X,W)}
    (t : T) (hu : g t ∈ U) (hv : g t ∈ F.V) (hw : g t ∈ W)
    (eq : letI := stalkAlgebra k p (g t)
          KaehlerDifferential.D k (LocalRing (g t)) (X.presheaf.germ U (g t) hu b) =
            ∑ i, X.presheaf.germ W (g t) hw (c i) •
              KaehlerDifferential.D k (LocalRing (g t)) (X.presheaf.germ F.V (g t) hv (F.a i))) :
    evaluate p g d U b t hu = ∑ i,
      (g.stalkMap t).hom (X.presheaf.germ W _ hw (c i)) * evaluate p g d F.V (F.a i) t hv := by
  let _ := stalkAlgebra k p (g t)
  let _ := (g.stalkMap t).hom.toAlgebra
  exact tensor_expansion (k:=k) (R:=LocalRing (g t)) (S:=LocalRing t)
    (a:=fun i => X.presheaf.germ F.V (g t) hv (F.a i))
    (c:=fun i => X.presheaf.germ W (g t) hw (c i)) eq (d t)

theorem Frame.choose_vector (t : T) (hv : g t ∈ F.V) (a : Fin n → LocalRing t) :
    ∃ d : vector p g t, ∀ i,
      letI := stalkAlgebra k p (g t)
      letI := (g.stalkMap t).hom.toAlgebra
      d (df k (LocalRing t) (X.presheaf.germ F.V (g t) hv (F.a i))) = a i := by
  let _ := stalkAlgebra k p (g t)
  let _ := (g.stalkMap t).hom.toAlgebra
  obtain ⟨b,hb⟩ := F.at_stalk (g t) hv
  let B := b.baseChange (LocalRing t)
  refine ⟨B.constr (LocalRing t) a,fun i => ?_⟩
  have e : B i = df k (LocalRing t) (X.presheaf.germ F.V (g t) hv (F.a i)) := by
    rw [show B = b.baseChange (LocalRing t) from rfl,Module.Basis.baseChange_apply,hb]
    rfl
  exact (congrArg (B.constr (LocalRing t) a) e.symm).trans (B.constr_basis _ a i)

variable {L : Line T} (q : Direction p g L)

/-- 茎上の全射性は一つの微分基底で検出できる。 -/
theorem Frame.unit_at (t : T) (hv : g t ∈ F.V) :
    IsUnit (q.scalar t) ∨ ∃ i, IsUnit (evaluate p g q.d F.V (F.a i) t hv) := by
  rcases q.onto t with h|⟨U,b,hu,e⟩
  · exact Or.inl h
  right
  obtain ⟨W,hw,eu,ev,c,hc⟩ := F.expand U b (g t) hv hu
  by_contra! bad
  apply (IsLocalRing.mem_maximalIdeal _).mp _ e
  rw [F.evaluate_sum q.d (c:=c) t hu hv hw (hc _ hw)]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr (bad i))

def Frame.values (h : ∀ t, g t ∈ F.V) : Family T n :=
  Fin.cons q.scalar (fun i t => evaluate p g q.d F.V (F.a i) t (h t))

theorem Frame.regular (h : ∀ t, g t ∈ F.V) (i : Fin (n+1)) :
    L.IsSection (F.values q h i) := by
  cases i using Fin.cases with
  | zero => exact q.regular
  | succ i =>
    intro t
    obtain ⟨V,ht,e,b,hb⟩ := q.localForm F.V (F.a i) t (h t)
    refine ⟨V,ht,b,fun z hz => ?_⟩
    simpa only [Frame.values,Fin.cons_succ] using hb z hz

theorem Frame.spans (h : ∀ t, g t ∈ F.V) : Spans (F.values q h) := by
  intro t
  rcases F.unit_at q t (h t) with hz|⟨i,hi⟩
  · exact ⟨0,hz⟩
  · exact ⟨i.succ,by simpa only [Frame.values,Fin.cons_succ] using hi⟩

/-- 逆に切断から商直線を作る。主開での微分の展開により正則性を確認する。 -/
theorem Frame.make_direction (h : ∀ t, g t ∈ F.V) {v : Family T n}
    (sec : ∀ i, L.IsSection (v i)) (gen : Spans v) :
    ∃ q : Direction p g L, F.values q h = v := by
  choose d hd using fun t => F.choose_vector (g:=g) t (h t) (fun i => v i.succ t)
  have eq (i : Fin n) (t : T) : evaluate p g d F.V (F.a i) t (h t) = v i.succ t := hd t i
  have reg : ∀ (U : X.Opens) (a : Γ(X,U)) (t : T) (_ : g t ∈ U),
      ∃ (V : T.Opens) (_ : t ∈ V) (e : V ≤ g ⁻¹ᵁ U) (b : Γ(T,V)),
        ∀ z (hz : z ∈ V), T.presheaf.germ V z hz b =
          evaluate p g d U a z (e hz) * ((L.frame t z)⁻¹).val := by
    intro U a t ht
    obtain ⟨W,hw,eu,ev,c,hc⟩ := F.expand U a (g t) (h t) ht
    choose w ew using fun i : Fin n => coordinates L (sec i.succ)
    let V := (g ⁻¹ᵁ W) ⊓ L.chart t
    let j : V ≤ g ⁻¹ᵁ W := inf_le_left
    let l : V ≤ L.chart t := inf_le_right
    let b : Γ(T,V) := ∑ i, g.appLE W V j (c i) *
      T.presheaf.map (homOfLE l).op ((w i).coord t)
    refine ⟨V,⟨hw,L.mem t⟩,fun _ hz => eu (j hz),b,fun z hz => ?_⟩
    rw [F.evaluate_sum d (c:=c) z _ (h z) (j hz) (hc _ (j hz)),Finset.sum_mul]
    unfold b
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have t1 : T.presheaf.germ V z hz (g.appLE W V j (c i)) =
        (g.stalkMap z).hom (X.presheaf.germ W (g z) (j hz) (c i)) := by
      rw [Scheme.Hom.germ_stalkMap_apply]
      exact T.presheaf.germ_res_apply (homOfLE j) z hz _
    rw [map_mul,t1,T.presheaf.germ_res_apply,ew,eq,mul_assoc]
  have onto : ∀ t : T, IsUnit (v 0 t) ∨
      ∃ (U : X.Opens) (a : Γ(X,U)) (ht : g t ∈ U), IsUnit (evaluate p g d U a t ht) := by
    intro t
    obtain ⟨i,hi⟩ := gen t
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ i => exact Or.inr ⟨F.V,F.a i,h t,by rw [eq]; exact hi⟩
  refine ⟨⟨v 0,sec 0,d,reg,onto⟩,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    funext t
    simp only [Frame.values,Fin.cons_succ]
    exact eq _ _

/-- 一つの微分基底に対する評価の比較を全ての局所関数に拡張する。 -/
theorem Frame.transfer {r : Y ⟶ X} (u : T ⟶ Y) (w : u ≫ₘ r = g)
    (d : ∀ t, vector p g t) (a : ∀ y, vector p r y)
    (t : T) (ht : g t ∈ F.V) (hy : r (u t) ∈ F.V) (c : (LocalRing t)ˣ)
    (e : ∀ i, evaluate p g d F.V (F.a i) t ht =
      c.val * u.stalkMap t (evaluate p r a F.V (F.a i) (u t) hy))
    (U : X.Opens) (b : Γ(X,U)) (h : g t ∈ U) (h' : r (u t) ∈ U) :
    evaluate p g d U b t h =
      c.val * u.stalkMap t (evaluate p r a U b (u t) h') := by
  subst g
  obtain ⟨W,hw,eu,ev,z,hz⟩ := F.expand U b (r (u t)) hy h'
  rw [F.evaluate_sum d (c:=z) t h ht hw (hz _ hw),
    F.evaluate_sum a (c:=z) (u t) h' hy hw (hz _ hw),map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [e,map_mul,mul_left_comm,Scheme.Hom.stalkMap_comp]
  rfl

#print axioms Frame.make_direction
#print axioms Frame.transfer
end H4.Stacks433.Cotangent
end
