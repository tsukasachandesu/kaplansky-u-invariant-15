import H4Work10CoordinatesFamily
import H4FlagBaseChange

/-! # 塔と旗の模型を同じ体準同型の上で比較する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kaplansky Kap15 Kap15.LowFlag
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.LM H4.LM.Corrected H4.LM.Truncated
namespace H4.Work.T10.Family
open H4.Work.T09
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}
    {g : F →+* E} {Z : Scheme.{0}} {z : Z ⟶ Spec (.of E)}

/-- 一段の nextBase_pullback でも、旗の終点でも使える。 -/
theorem model_iso {j : Z ⟶ model f}
    (h : IsPullback j z (proj f) (Spec.map (CommRingCat.ofHom g))) :
    ∃ e : Z ≅ model (g.comp f), e.hom ≫ₛ proj (g.comp f) = z ∧
      e.hom ≫ₛ pullback.snd (toBase (g.comp f)) Gr.groundMap =
        j ≫ₛ pullback.snd (toBase f) Gr.groundMap := by
  have a := (h.paste_horiz (IsPullback.of_hasPullback (toBase f) Gr.groundMap).flip).flip
  unfold toBase at a
  rw [← Spec.map_comp] at a
  exact ⟨a.isoPullback,a.isoPullback_hom_fst,a.isoPullback_hom_snd⟩

theorem along_iso {ds : List ℕ} {r : Two (model f) →+ Two Z}
    (h : Along g ds (proj f) z r) :
    ∃ e : Z ≅ model (g.comp f), e.hom ≫ₛ proj (g.comp f) = z := by
  obtain ⟨j,hj⟩ := h.base_change
  obtain ⟨e,he,_⟩ := model_iso (f:=f) (g:=g) hj
  exact ⟨e,he⟩

variable {V : Scheme.{0}} [IsIntegral Z] [LocallyOfFiniteType z] {t : Terms z}
    {A B A' B' : Type} {base : A → Coeff} {red : A → Two V}
    {next : B → Coeff} {res : Two V →+ Two Z}

/-- Geometry.generic と Geometry.flag へ同じ基礎体の座標を渡す。
旗では右の同値を恒等に取れる。 -/
def reindex (d : Kap15.LowFlag.Reduction (corrected t) base red next res)
    (e : A' ≃ A) (l : B' ≃ B) {c : B' → Coeff}
    (hc : ∀ x, next (l x) = c x) :
    Kap15.LowFlag.Reduction (corrected t) (base ∘ e) (red ∘ e) c res where
  identify := l.trans d.identify
  extend x := l.symm (d.extend (e x))
  constant := d.constant
  commute x := by
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,Function.comp_apply]
    exact d.commute (e x)
  formula := d.formula
  stable x := by
    rw [← hc,Equiv.apply_symm_apply]
    exact d.stable (e x)
  read := d.read
  coords x := (d.coords (l x)).trans (congrArg encode (hc x))
  tail := d.tail
  vread := d.vread

variable (terms : ∀ {L : Type} [Field L] (f : K₀ →+* L), Terms (proj f))
    (split : ∀ {L : Type} [Field L], (K₀ →+* L) → Scheme.{0})
    (basis : ∀ {L : Type} [Field L] (f : K₀ →+* L), Ordinary (split f))
    (s : ∀ {L : Type} [Field L] (f : K₀ →+* L), CH (model f) 8 →+ CH (split f) 8)
    {k : K₀ →+* E} [IsIntegral (model k)]

omit [LocallyOfFiniteType z] in
/-- 模型の同型から得る Chow 同型が生成元を保つ場合の identify。 -/
def identifyAt (u : Terms z) (e : CH (model k) 8 ≃+ CH Z 8)
    (forward : ∀ a : Source (proj k), codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll e.toAddMonoidHom ((corrected (terms k)).gen a) ∈ (corrected u).M (codim a))
    (back : ∀ a : Source z, codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll e.symm.toAddMonoidHom ((corrected u).gen a) ∈ (corrected (terms k)).M (codim a)) :
    M₂ @terms k ≃ (corrected u).M 2 where
  toFun := baseChange @terms u e.toAddMonoidHom forward
  invFun x := (identify (terms k)).symm
    ⟨_,maps_two e.symm.toAddMonoidHom back x.property⟩
  left_inv x := by
    apply Subtype.ext
    change (e.symm (e x.val.1),e.symm (e x.val.2.1),e.symm (e x.val.2.2)) = x.val
    simp
  right_inv x := by
    apply Subtype.ext
    change (e (e.symm x.val.1),e (e.symm x.val.2.1),e (e.symm x.val.2.2)) = x.val
    simp

/-- 通常の Chow 群の可換性から次段を実際の Family.coord に合わせる。 -/
def on_models [IsIntegral (model f)] [LocallyOfFiniteType (proj f)]
    {T : Scheme.{0}} (b : Ordinary T) (a : CH Z 8 →+ CH T 8)
    (r : CH (split k) 8 →+ CH T 8) (h : CH (model k) 8 →+ CH Z 8)
    (hr : ∀ i, r (basis k i) = b i) (sq : ∀ y, a (h y) = r (s k y))
    (l : M₂ @terms k ≃ (corrected t).M 2)
    (hl : ∀ x, (l x).val = restrictAll h x.val)
    {R : Two (model f) →+ Two Z}
    (d : Kap15.LowFlag.Reduction (corrected t)
      (T10.coord (terms f) (after (basis f) (s f))) (twoMap (reduction (terms f)))
      (T10.coord t (after b a)) R) :
    Kap15.LowFlag.Reduction (corrected t) (coord @terms @split @basis @s f)
      (twoMap (reduction (terms f)) ∘ identify (terms f))
      (coord @terms @split @basis @s k) R := by
  refine reindex d (identify (terms f)) l ?_
  intro x
  change decode (after b a (l x).val) = decode (after (basis k) (s k) x.val)
  rw [hl,T09.compare (basis k) b (s k) a h r hr sq]

#print axioms along_iso
#print axioms identifyAt
#print axioms on_models
end H4.Work.T10.Family
end
