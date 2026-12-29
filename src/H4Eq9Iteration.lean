import H4Eq9Choose

/-! # 式 (9)　六列を順に選び、十二列から十五列へ延長する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM H4.LM.Bertini H4.Work.T06 H4.Stacks433.Homogeneous
open H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] [CharZero k] {V : Scheme.{0}} {p : V ⟶ Spec (.of k)}
    {A D : Source p} {L : Line A.Y} {H : Line D.Y} {S : Place p}
    {I : Type} [Fintype I] [DecidableEq I]

def Rows.reindex {X : Scheme.{0}} {J : Type} [DecidableEq J] (F : Rows X I)
    (e : J → I) (inj : Function.Injective e) : Rows X J where
  L := F.L ∘ e
  a := F.a ∘ e
  b := F.b ∘ e
  col i := F.col _
  row i := F.row _
  pair := by
    intro i j x
    simp only [Function.comp_apply,F.pair,inj.eq_iff]

/-- Membership in a varying linear subspace, phrased on the original base. -/
structure LinearRule (V : Scheme.{0}) where
  holds : ∀ {X : Scheme.{0}}, (X ⟶ V) → Vec X → Prop
  pull : ∀ {X Y : Scheme.{0}} {f : X ⟶ V} {u : Vec X}, holds f u →
    ∀ g : Y ⟶ X, holds (g ≫ₘ f) (Homogeneous.read g u)
  sub : ∀ {X : Scheme.{0}} {f : X ⟶ V} {v : Vec X} {n : ℕ} (a b : Fin n → Vec X),
    holds f v → (∀ i, holds f (a i)) → holds f (project a b v)

variable (w : Witness L H S) (P : LinearRule V)

include w in
theorem six (chart : Fiber.Charts p A.f (frames L) 5)
    (v : Vec A.Y) (hv : ∀ i, L.IsSection (v i)) (gv : Spans v) (pv : P.holds A.f v)
    (n : ℕ) (le : n ≤ 6) :
    ∃ (T : Place p) (_ : Witness L H T) (F : Rows T.X (Fin n)), ∀ i, P.holds T.g (F.a i) := by
  induction n with
  | zero =>
    exact ⟨S,w,⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩,
      fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨R,t,F,mem⟩ := ih (by omega)
    let a := t.six
    let B := a.space
    let y := Homogeneous.read a.top v
    have reg (i) : (L.pull a.top).IsSection (y i) := section_read (hv i) _
    obtain ⟨T,g,z,G,eg,new,old⟩ := choose_pair F B reg (gv.base a.top) t
      (chart.base_change_line R.t a.sq) (by rw [Fintype.card_fin]; omega)
    have all (i) : P.holds T.g (G.a i) := by
      rw [← eg,Category.assoc]
      cases i with
      | none =>
        rw [new]
        apply P.pull
        apply P.sub
        · rw [← a.sq.w]; exact P.pull pv a.top
        · exact fun i => P.pull (mem i) B.f
      | some i =>
        rw [(old i).1,← Category.assoc]
        exact P.pull (mem i) _
    exact ⟨T,z,G.reindex _ (finSuccEquiv n).injective,fun i => all _⟩

include w in
theorem grow (F : Rows S.X I) (le : Fintype.card I ≤ 14) :
    ∃ (T : Place p) (g : T.X ⟶ S.X) (_ : Witness L H T) (G : Rows T.X (Option I)),
      g ≫ₘ S.g = T.g ∧ ∀ i, G.a (some i) = Homogeneous.read g (F.a i) ∧
        G.b (some i) = Homogeneous.read g (F.b i) ∧ G.L (some i) = (F.L i).pull g := by
  obtain ⟨B,M,v,c,h,g,_⟩ := ambient S
  have := c.smooth
  have := c.integral
  obtain ⟨T,f,z,G,e,_,h⟩ := choose_pair F B h g w c.fibers le
  exact ⟨T,_,z,G,e,h⟩

include w in
theorem fifteen (F : Rows S.X I) (le : Fintype.card I = 12) :
    ∃ (T : Place p) (g : T.X ⟶ S.X) (_ : Witness L H T) (G : Rows T.X (I ⊕ Fin 3)),
      g ≫ₘ S.g = T.g ∧ ∀ i, G.a (.inl i) = Homogeneous.read g (F.a i) ∧
        G.b (.inl i) = Homogeneous.read g (F.b i) ∧ G.L (.inl i) = (F.L i).pull g := by
  obtain ⟨T,g,t,G,eg,hg⟩ := grow w F (by omega)
  obtain ⟨R,h,r,J,eh,hh⟩ := grow t G (by simp [le])
  obtain ⟨U,j,z,K,ej,hj⟩ := grow r J (by simp [le])
  let e : I ⊕ Fin 3 → Option (Option (Option I)) :=
    Sum.elim (fun i => some (some (some i))) ![none,some none,some (some none)]
  have inj : Function.Injective e := by
    rintro (a | a) (b | b) he
    · simpa [e] using he
    · fin_cases b <;> simp [e] at he
    · fin_cases a <;> simp [e] at he
    · fin_cases a <;> fin_cases b <;> first | rfl | simp [e] at he
  refine ⟨U,j ≫ₘ h ≫ₘ g,z,K.reindex e inj,?_,?_⟩
  · simp only [Category.assoc,eg,eh,ej]
  intro i
  change K.a (some (some (some i))) = _ ∧ K.b (some (some (some i))) = _ ∧ K.L (some (some (some i))) = _
  simp only [(hj _).1,(hj _).2.1,(hj _).2.2,(hh _).1,(hh _).2.1,(hh _).2.2,
    (hg _).1,(hg _).2.1,(hg _).2.2,Homogeneous.read_comp,Line.pull_comp,and_self]

#print axioms Rows.reindex
#print axioms six
#print axioms grow
#print axioms fifteen
end H4.Stacks433.Eq9
end
