import H4EulerBelow
import H4Work10CoordinatesIntegral

/-!
# 超平面による切断と底の変更

同じ相対次元で通常の Segre 作用を比較すれば、相対次元に達する前も含め、
一次・二次補正を入れた切断の全成分を比較できる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06 H4.Work.T10
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p]
    {q : Y ⟶ Spec (.of K)} [Smooth q] [QuasiCompact q]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    (C : Source q) [Smooth C.f] [GeometricallyIntegral C.f] (u : Line C.Y)
    {r : ℕ} (b : Fiber.Charts p B.f (frames l) r) (c : Fiber.Charts q C.f (frames u) r)
    (f : CH X 0 →+ CH Y 0)
    (h : ∀ i x, f (A3.act p 0 (A4.segreSeries B l r) i x) =
      A3.act q 0 (A4.segreSeries C u r) i (f x))

include b c h in
theorem transport_cutValue (n : ℕ) (x : CH X 0) :
    let z := cutValue 0 B l n x
    (f z.1,f z.2.1,f z.2.2) = cutValue 0 C u n (f x) := by
  dsimp only
  rcases lt_or_ge n r with hn|hn
  · rw [residual_cuts 0 B l b hn,residual_cuts 0 C u c hn]
    have w := transport_residual f _ _ h (r-n) x
    exact Prod.ext (map_zero _) (Prod.ext w.1 w.2)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [cut_value 0 B l b,cut_value 0 C u c]
  have w := transport_polynomials f _ _ h r i x
  exact Prod.ext (h i x) (Prod.ext w.1 w.2)

variable (M : Models p) (N : Models q)

include b c h in
theorem transport_constant (n : ℕ) (x : CH X 8) :
    restrictAll (mod8 f) (cuts B l (chernData M) n (constTerm X x)) =
      cuts C u (chernData N) n (constTerm Y (mod8 f x)) := by
  obtain ⟨y,rfl⟩ := reduce_surjective 8 x
  rw [all_cuts_eight,all_cuts_eight,all_cuts_reduce,mod8_reduce,all_cuts_reduce,
    ← transport_cutValue B l C u b c f h]
  let z := cutValue 0 B l n y
  exact Prod.ext (mod8_reduce f z.1)
    (Prod.ext (mod8_reduce f z.2.1) (mod8_reduce f z.2.2))

include b c h in
theorem transport_cuts (n : ℕ) (z : Carrier X) :
    restrictAll (mod8 f) (cuts B l (chernData M) n z) =
      cuts C u (chernData N) n (restrictAll (mod8 f) z) := by
  have ct (x : CH X 8) :
      restrictAll (mod8 f) (constTerm X x) = constTerm Y (mod8 f x) :=
    Prod.ext rfl (Prod.ext (map_zero _) (map_zero _))
  have shift (x : Carrier X) :
      restrictAll (mod8 f) (timesT x) = timesT (restrictAll (mod8 f) x) :=
    Prod.ext (map_zero _) rfl
  obtain ⟨x,y,w⟩ := z
  have dec : (x,y,w) = constTerm X x + timesT (constTerm X y) +
      timesT (timesT (constTerm X w)) := by simp [constTerm,timesT]
  rw [dec]
  simp only [map_add,cuts_shift,shift,ct,transport_constant B l C u b c f h M N n]

#print axioms transport_cutValue
#print axioms transport_constant
#print axioms transport_cuts
end H4.Stacks433.EulerGeometry
end
