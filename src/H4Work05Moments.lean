import H4Work05Infinity
import H4ProjectiveMoments

/-!
# 無限遠の旗による七つの順像の降下

超平面作用の 0 から 6 乗までの順像だけを読み取る。
無限遠については各閉部分の一般ファイバーにある 6 個の線形空間を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.LM
namespace H4.Work.T05.Infinity
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section Operators
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (L : A →+ B) (H : AddMonoid.End B) (π : B →+ A)

/-- 7 乗から 12 乗の順像はこの定義で与える。 -/
def series (t : ℕ) : AddMonoid.End A := π.comp ((H ^ (6+t)).comp L)

def evaluate : B →+ A where
  toFun y := Moments.read (series L H π) (fun j => π ((H ^ j) y))
  map_zero' := by simp [show (fun _ : ℕ => (0 : A)) = 0 from rfl]
  map_add' x y := by
    simp only [map_add]
    exact map_add (Moments.read (series L H π)) (fun j => π ((H ^ j) x))
      (fun j => π ((H ^ j) y))

theorem read_congr (S : ℕ → AddMonoid.End A) (m n : ℕ → A)
    (h : ∀ j, j ≤ 6 → m j = n j) : Moments.read S m = Moments.read S n := by
  rw [Moments.read_apply,Moments.read_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (h (6-j) (by omega))

def Normalized : Prop :=
  ∀ j, j ≤ 6 → ∀ x, π ((H ^ j) (L x)) = if j = 6 then x else 0

theorem evaluate_power (norm : Normalized L H π) (t : ℕ) (ht : t ≤ 6) (x : A) :
    evaluate L H π ((H ^ t) (L x)) = if t = 0 then x else 0 := by
  rw [← Moments.read_column (series L H π) t ht x]
  refine read_congr (series L H π) (fun j => π ((H ^ j) ((H ^ t) (L x))))
    (Moments.column (series L H π) t x) ?_
  intro j hj
  change π (((H ^ j) * (H ^ t)) (L x)) = _
  rw [← pow_add,Moments.column]
  rcases lt_trichotomy (j+t) 6 with h|h|h
  · rw [norm _ h.le,if_neg h.ne,if_neg (not_le.mpr h)]
  · rw [h,norm _ le_rfl,if_pos rfl,if_pos le_rfl,Moments.segre,Todd.totalSix,
      PowerSeries.coeff_mk,if_pos (by decide)]
    rfl
  · rw [if_pos h.le,Moments.segre,Todd.totalSix,PowerSeries.coeff_mk,if_neg (by omega),
      if_pos (by omega),series,show 6+(j+t-6) = j+t by omega]
    rfl

theorem evaluate_plane (v : B) (i : ℕ) (hi : i ≤ 6) (x : A)
    (h : ∀ j, j ≤ 6 → π ((H ^ j) v) = if j = i then x else 0) :
    evaluate L H π v = Moments.chern (series L H π) (6-i) x :=
  (read_congr _ _ _ h).trans (Moments.read_subspace _ i hi x)

end Operators

variable {U X B E : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
  (b : B ⟶ X) [IsClosedImmersion b] (p : B ⟶ E)
  (L : CH E 0 →+ CH X 0) (H : AddMonoid.End (CH X 0))

/-- 各ファイバーの旗の各項を、超平面 t 乗の制限として表す。
    無限遠の全ての素サイクルでの計算は要らない。 -/
def Flags : Prop :=
  ∀ {D : Scheme.{0}} [IsIntegral D] (i : D ⟶ E) [IsClosedImmersion i],
    ∃ F, Cells (fiber i p) F 6 ∧ ∀ y ∈ F,
      ∃ c : H4.Generic.Cycles.Cycle (total i p), cl 0 (restrict i p c) = prime 0 y ∧
        ∃ (t : ℕ) (_ : 0 < t) (_ : t ≤ 6) (x : CH E 0),
          closedPush b 0 (closedPush (pullback.snd i p) 0 (cl 0 c)) = (H ^ t) (L x)

variable [AlgebraicGeometry.IsNoetherian E] [LocallyOfFiniteType p] [QuasiCompact p]
    (π : CH X 0 →+ CH E 0)

theorem infinity_zero (norm : Normalized L H π) (flags : Flags b p L H) (v : B) :
    evaluate L H π (prime 0 (b v)) = 0 := by
  let N := (evaluate L H π).ker.comap (closedPush b 0)
  have gen : ∀ {D : Scheme.{0}} [IsIntegral D] (i : D ⟶ E) [IsClosedImmersion i],
      ∃ F, Cells (fiber i p) F 6 ∧ ∀ y ∈ F, prime 0 y ∈ reachable p N i := by
    intro D _ i _
    obtain ⟨F,cell,lift⟩ := flags i
    refine ⟨F,cell,fun y hy => ?_⟩
    obtain ⟨c,hc,t,ht,h6,x,e⟩ := lift y hy
    refine ⟨c,?_,hc⟩
    change evaluate L H π (closedPush b 0 (closedPush (pullback.snd i p) 0 (cl 0 c))) = 0
    rw [e,evaluate_power L H π norm t h6,if_neg ht.ne']
  have h := from_fibers p N 6 gen v
  change evaluate L H π (closedPush b 0 (prime 0 v)) = 0 at h
  rwa [show closedPush b 0 (prime 0 v) = prime 0 (b v) from closedPush_single _ _ _ _] at h

theorem descends [AlgebraicGeometry.IsNoetherian X]
    (cover : ∀ x : X, x ∉ Set.range j → x ∈ Set.range b)
    (norm : Normalized L H π) (flags : Flags b p L H) :
    ∃ r : CH U 0 →+ CH E 0, ∀ x, r (openChow j 0 x) = evaluate L H π x := by
  have ker (x : CH X 0) (hx : openChow j 0 x = 0) : evaluate L H π x = 0 := by
    apply boundary j (evaluate L H π).ker _ x hx
    intro y hy
    obtain ⟨v,rfl⟩ := cover y hy
    exact infinity_zero b p L H π norm flags v
  have lift (y : CH U 0) : ∃ x, openChow j 0 x = y := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨cl 0 (closedCycle j z),?_⟩
    rw [openChow_cl]
    change cl 0 _ = cl 0 z
    apply congrArg (cl 0)
    ext t
    exact Finsupp.mapDomain_apply j.isEmbedding.injective z t
  choose f hf using lift
  have eq (x : CH X 0) : evaluate L H π (f (openChow j 0 x)) = evaluate L H π x := by
    rw [← sub_eq_zero,← map_sub]
    exact ker _ (by rw [map_sub,hf,sub_self])
  refine ⟨⟨⟨fun y => evaluate L H π (f y),?_⟩,?_⟩,eq⟩
  · exact ker _ (hf 0)
  · intro y z
    have h := eq (f y + f z)
    rw [map_add,hf,hf,map_add] at h
    exact h

#print axioms descends
#print axioms evaluate_plane
end H4.Work.T05.Infinity
end
