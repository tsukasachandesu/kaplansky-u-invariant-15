import H4CommonRead
import H4Work17EndpointModel

/-! # 一段と旗の両方に使う四係数の保存
Along の CH² の全射と D2 を使う。補正生成元については D5、余次元 5 の
偶性については D6–D7、核については Formula 2 を入力とする。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15 Kap15.LowFlag
open H4.Generic.Cycles H4.Generic.Cycles.Diagonal H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Initial H4.Work.T10 H4.Work.T10.Family H4.Work.T09.Direct
namespace H4.CommonField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F} {g : F →+* E}
    {τ : Symmetric.F →+* ℂ} {ρ : E →+* ℂ}
    {Y : Scheme.{0}} [IsIntegral Y] {q : Y ⟶ Spec (.of E)}
    [LocallyOfFiniteType q] {t : Terms q}
    (terms : ∀ {L : Type} [Field L] (k : K₀ →+* L), Terms (proj k))
    (b : Tests (Target τ))

def via (e : Y ≅ model (g.comp f)) (h : ρ.comp (g.comp f) = root τ) :=
  (toTarget h 8).comp (chowIso e 8).toAddMonoidHom

def change (e : Y ≅ model (g.comp f)) :=
  (chowIso e 8).symm.toAddMonoidHom.comp (baseRes f g 8)

omit [IsIntegral Y] in
theorem via_change (e : Y ≅ model (g.comp f)) (h : ρ.comp (g.comp f) = root τ)
    (x : Carrier (model f)) :
    after b (via e h) (restrictAll (change e) x) =
      after b (toTarget (f:=f) (σ:=ρ.comp g) h 8) x := by
  have he (z : CH (model f) 8) : via e h (change e z) = toTarget h 8 (baseRes f g 8 z) :=
    congrArg (toTarget h 8) ((chowIso e 8).apply_symm_apply _)
  change probe b (via e h (change e x.1),via e h (change e x.2.1),via e h (change e x.2.2)) = _
  rw [he,he,he]
  exact congrArg (probe b) (natural g ρ h x)

def alongStep [IsIntegral (model f)] {ds : List ℕ} {r : Two (model f) →+ Two Y}
    (path : Along g ds (proj f) q r)
    (e : Y ≅ model (g.comp f)) (eq : ∀ y, (r y).val = change e y.val)
    (h : ρ.comp (g.comp f) = root τ)
    (base : ∀ x : Family.M₂ @terms f, Valid (raw @terms b (σ:=ρ.comp g) h x))
    (src : ∀ a : Source (proj f), codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll (change e) ((corrected (terms f)).gen a) ∈ (corrected t).M (codim a))
    {s : Resolution q} (ker : (corrected t).Formula s 2)
    (par : ∀ a : Source q, codim a = 5 →
      (H4.Work.T09.Direct.read b 8 (via e h ((corrected t).gen a).2.1)).val % 2 =
      (H4.Work.T09.Direct.read b 2 (via e h ((corrected t).gen a).1)).val % 2) :
    Kap15.LowFlag.Reduction (corrected t) (coords @terms b (f:=f) (σ:=ρ.comp g) h)
      (twoMap (reduction (terms f)) ∘ identify (terms f))
      (H4.Work.T10.coord t (after b (via e h))) r := by
  let a := Family.baseChange @terms t (change e) src
  refine H4.Work.T10.step (after b (via e h)) _ r (Equiv.refl _) a _ ?_ ?_ ?_ ?_ ?_
    ((twoMap_onto (reduction (terms f)) (H4.Work.T17.resolve f)).comp (identify (terms f)).surjective)
    path.onto ker
  · intro x
    exact (via_change b e h x.val).trans ((valid_iff _).mp (base x)).symm
  · intro w hw
    change Valid (probe b (restrictAll _ (timesV Y _)))
    rw [restrict_v,probe_v]
    exact (show ∀ u v : Z8, v.val % 2 = u.val % 2 →
      Valid (0,-2*u,2*(u-v)) by unfold Valid; decide) _ _ (par w hw)
  · intro x
    change (probe b (restrictAll _ (timesV Y x))).1 = 0
    rw [restrict_v,probe_v]
  · intro x
    change Valid (probe b (restrictAll _ (timesV Y (timesV Y x))))
    rw [restrict_v,restrict_v,probe_square]
    exact ⟨rfl,(show ∀ u : Z8, ((4 : Z8)*u).val % 4 = 0 by decide) _⟩
  · intro x
    exact Subtype.ext (eq (twoMap (reduction (terms f)) (identify (terms f) x))).symm

omit [LocallyOfFiniteType q] in
theorem read_identify (e : Y ≅ model (g.comp f)) (h : ρ.comp (g.comp f) = root τ)
    (l : Family.M₂ @terms (g.comp f) ≃ (corrected t).M 2)
    (hl : ∀ x, (l x).val = restrictAll (chowIso e 8).symm.toAddMonoidHom x.val)
    (x : Family.M₂ @terms (g.comp f)) :
    after b (via e h) (l x).val = raw @terms b h x := by
  rw [hl]
  apply congrArg (probe b)
  change (toTarget h 8 (chowIso e 8 ((chowIso e 8).symm x.val.1)),
    toTarget h 8 (chowIso e 8 ((chowIso e 8).symm x.val.2.1)),
    toTarget h 8 (chowIso e 8 ((chowIso e 8).symm x.val.2.2))) = _
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  rfl

/-- 一段の出力を塔の次段に合わせる。alongStep で作った d では hd は rfl。 -/
theorem onModel [IsIntegral (model f)] {r : Two (model f) →+ Two Y}
    (e : Y ≅ model (g.comp f)) (h : ρ.comp (g.comp f) = root τ)
    (l : Family.M₂ @terms (g.comp f) ≃ (corrected t).M 2)
    (hl : ∀ x, (l x).val = restrictAll (chowIso e 8).symm.toAddMonoidHom x.val)
    (d : Kap15.LowFlag.Reduction (corrected t) (coords @terms b (f:=f) (σ:=ρ.comp g) h)
      (twoMap (reduction (terms f)) ∘ identify (terms f))
      (H4.Work.T10.coord t (after b (via e h))) r)
    (hd : ∀ x, d.read (d.identify x).val = after b (via e h) x.val) :
    ∃ d' : Kap15.LowFlag.Reduction (corrected t) (coords @terms b (f:=f) (σ:=ρ.comp g) h)
      (twoMap (reduction (terms f)) ∘ identify (terms f))
      (coords @terms b (f:=g.comp f) (σ:=ρ) h) r,
      ∀ x, d'.read (d'.identify x).val = raw @terms b (f:=g.comp f) (σ:=ρ) h x := by
  have eq := read_identify @terms b e h l hl
  refine ⟨Family.reindex d (Equiv.refl _) l (fun x => congrArg decode (eq x)),?_⟩
  exact fun x => (hd (l x)).trans (eq x)

#print axioms onModel
#print axioms alongStep
#print axioms read_identify
end H4.CommonField
end
