import H4SeedPull

/-!
# 部分束の補集合から Frame.Cut を作る

アフィン束の階数差から閉埋め込みの余次元を計算する。閉部分束の側では
引き戻しの単射性を使わない。全空間側で必要な零切断と最高 Chern 類の
公式はいずれも素サイクル上に限って入力する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.Generic.Cycles.Frame
open H4.LM H4.LM.Corrected Product Low H4.Generic.Cycles.Flag
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {P E B X Y : Scheme.{0}} {k : Type} [Field k] {m n i : ℕ}

def Rank (p : E ⟶ X) (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] (a : Spec (.of K) ⟶ X),
    Nonempty (pullback a p ≅ Spec (.of (MvPolynomial (Fin n) K)))

variable {p : E ⟶ X} {q : B ⟶ X}

theorem Rank.affine (h : Rank p n) : AffineFibers p :=
  fun K _ a => ⟨n,h K a⟩

theorem Rank.integral (h : Rank p n) : GeometricallyIntegral p := by
  constructor
  intro K _ a Z l r s
  obtain ⟨e⟩ := h K a
  exact IsIntegral.of_isIso (e.inv ≫ s.flip.isoPullback.inv)

private theorem affine_dim (K : Type) [Field K] (n : ℕ) :
    (Order.height (genericPoint (Spec (.of (MvPolynomial (Fin n) K))))).toNat = n := by
  let A := CommRingCat.of (MvPolynomial (Fin n) K)
  have e : (Order.height (⊤ : Spec A) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    rw [Order.height_top_eq_krullDim,Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum A),
      Order.krullDim_orderDual]
    change ringKrullDim (MvPolynomial (Fin n) K) = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]
    simp
  change (Order.height (⊤ : Spec A)).toNat = n
  rw [← WithBot.coe_natCast] at e
  rw [WithBot.coe_injective e,ENat.toNat_natCast]

variable [IsIntegral X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]

include s in
theorem Rank.dimension [IsIntegral E] [LocallyOfFiniteType p] (h : Rank p n) :
    (Order.height (genericPoint E)).toNat = (Order.height (genericPoint X)).toNat + n := by
  obtain ⟨e⟩ := h X.functionField (eta X)
  have : Flat (eta X) := flatStalk X _
  rw [← affine_dim X.functionField n]
  refine generic_dimension s (p ≫ s) (e.inv ≫ pullback.fst (eta X) p)
    (e.inv ≫ pullback.snd (eta X) p) ?_
  simp only [Category.assoc,pullback.condition_assoc]

include s in
theorem Rank.shift [IsIntegral E] [IsIntegral B] [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] [IsLocallyNoetherian B] (he : Rank p (m+i)) (hb : Rank q m)
    (b : B ⟶ E) [IsClosedImmersion b] (z : B) :
    Order.coheight (b z) = Order.coheight z + (i : ℕ∞) := by
  have fin := finite_height B z
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp fin
  have a := (codim_iff (q ≫ s) z d).mpr hd.symm
  rw [← hd,← Nat.cast_add]
  apply (codim_iff (p ≫ s) _ _).mp
  rw [pointCodim,closed_height,he.dimension s]
  rw [pointCodim,hb.dimension s] at a
  omega

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian E]
  [AlgebraicGeometry.IsNoetherian B] [Flat p] [LocallyOfFinitePresentation p]
  [Flat q] [LocallyOfFinitePresentation q]

def Rank.pull (h : Rank p n) : CH X 0 →+ CH E 0 := by
  have := h.integral
  exact pullCH p (conditions_of_geometricallyReduced p) 0

omit [IsIntegral X] in
/-- 零切断への制限が各ファイバーの閉包を元の素サイクルに戻す場合。 -/
theorem Rank.injective (h : Rank p n) (back : CH E 0 →+ CH X 0)
    (zero : ∀ x, back (h.pull (prime 0 x)) = prime 0 x) : Function.Injective h.pull := by
  have eq : back.comp h.pull = AddMonoidHom.id (CH X 0) := ext_prime zero
  exact Function.LeftInverse.injective (g:=back) (fun x => DFunLike.congr_fun eq x)

/-- 階数 m+i の束と階数 m の部分束を用いる一段。
    商束の最高 Chern 類について必要な等式は元の P の素サイクル上で指定する。 -/
def bundleCut {ρ : CH P 0 →+ CH X 0} {c : CH P 0 →+ CH P 0}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (he : Rank p (m+i)) (hb : Rank q m)
    (b : B ⟶ E) [IsClosedImmersion b] (j : Y ⟶ E) [IsOpenImmersion j]
    (cover : ∀ t : E, t ∉ Set.range j → t ∈ Set.range b)
    (back : CH E 0 →+ CH X 0) (zero : ∀ x, back (he.pull (prime 0 x)) = prime 0 x)
    (hc : ∀ n v, v ∈ degree P 0 n → c v ∈ degree P 0 (n+i))
    (top : ∀ z : P, closedPush b 0 (hb.pull (ρ (prime 0 z))) =
      he.pull (ρ (c (prime 0 z)))) : Cut ρ Y i c := by
  have := he.integral
  have := hb.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q
  have ge := graded_of_finiteType (p ≫ s)
  have gb := graded_of_finiteType (q ≫ s)
  have e : (closedPush b 0).comp (hb.pull.comp ρ) = he.pull.comp (ρ.comp c) :=
    ext_prime top
  exact {
    E := E, B := B, graded := ge, b := b, j := j, cover := cover
    codim := he.shift s hb b
    ambient := affinePull p he.affine ge (he.injective back zero)
    sub := hb.pull
    onto := pull_onto q (conditions_of_geometricallyReduced q) gb hb.affine
    homogeneous := fun n v hv _ h => h ▸ hc n v hv
    euler := fun x => DFunLike.congr_fun e x }

#print axioms bundleCut
end H4.Generic.Cycles.Frame
end
