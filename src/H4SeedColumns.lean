import H4SeedStiefel

/-!
# 一列の追加と初期体での生成

基底の列を選ぶ幾何学的な一段に、Chow 群の局所化計算を適用する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Matrix
namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {P X Y E Z : Scheme.{0}} {p : P ⟶ Spec (.of K₀)} {D : Planes p}
  {s : Stage X P} {j : Y ⟶ E} {i : I}

/-- 一つのベクトルを選ぶ全空間とその開部分。 -/
structure Selection (D : Planes p) (s : Stage X P) (i : I) (j : Y ⟶ E) where
  q : E ⟶ X
  v : I → Γ(E, ⊤)
  mem : ∀ {Z : Scheme.{0}} (f : Z ⟶ E), i.val < 6 →
    D.contains ((f ≫ q) ≫ s.π) (f.appTop.hom ∘ v)
  vector : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (w : I → Γ(Z, ⊤)),
    (i.val < 6 → D.contains (f ≫ s.π) w) →
    ∃! a : Z ⟶ E, (a ≫ q) = f ∧ a.appTop.hom ∘ v = w
  locus : ∀ {Z : Scheme.{0}} (a : Z ⟶ E) (z : Z),
    a z ∈ Set.range j ↔ Fresh (s.cols (a ≫ q)) i (a.appTop.hom ∘ v) z

namespace Selection
variable (r : Selection D s i j)

def next : Stage Y P where
  π := (j ≫ r.q) ≫ s.π
  T := s.upper (j ≫ r.q)
  G := Matrix.of fun l k =>
    if k = i then j.appTop.hom (r.v l) else s.cols (j ≫ r.q) l k

def prev (f : Z ⟶ Y) := (f ≫ j) ≫ r.q

theorem proj (f : Z ⟶ Y) : (f ≫ r.next.π) = (r.prev f ≫ s.π) := by
  simp [next,prev]

theorem aux (f : Z ⟶ Y) : r.next.upper f = s.upper (r.prev f) := by
  simp only [next,Stage.upper,prev,Scheme.Hom.comp_appTop]; rfl

theorem old (f : Z ⟶ Y) (k : I) (hk : k ≠ i) :
    (r.next.cols f).col k = (s.cols (r.prev f)).col k := by
  funext l
  change f.appTop.hom (if k = i then _ else _) = _
  rw [if_neg hk]
  simp only [Stage.cols,prev,Scheme.Hom.comp_appTop]; rfl

theorem last (f : Z ⟶ Y) :
    (r.next.cols f).col i = (f ≫ j).appTop.hom ∘ r.v := by
  funext l
  change f.appTop.hom (if i = i then _ else _) = _
  rw [if_pos rfl,Scheme.Hom.comp_appTop]; rfl

theorem agree {k : I} (hk : k.val ≤ i.val) (f : Z ⟶ Y)
    (w : I → Γ(Z, ⊤)) (z : Z) :
    Fresh (r.next.cols f) k w z ↔ Fresh (s.cols (r.prev f)) k w z :=
  fresh_congr (fun l hl => r.old f l ((mt (congrArg Fin.val) (ne_of_lt (lt_of_lt_of_le hl hk))))) w z

theorem match_iff (u : Z ⟶ P) (g t : Mat Γ(Z, ⊤)) (f : Z ⟶ Y) :
    Match r.next (i.val+1) u g t f ↔ Match s i.val u g t (r.prev f) ∧
      (f ≫ j).appTop.hom ∘ r.v = g.col i := by
  unfold Match
  rw [r.proj,r.aux,← r.last]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b,fun k hk => (r.old f k ((mt (congrArg Fin.val) (ne_of_lt hk)))).symm.trans (c k (by omega))⟩,
      c i (by omega)⟩
  · rintro ⟨⟨a,b,c⟩,d⟩
    refine ⟨a,b,fun k hk => ?_⟩
    by_cases e : k = i
    · exact e.symm ▸ d
    · exact (r.old f k e).trans (c k (lt_of_le_of_ne (Nat.le_of_lt_succ hk) (mt Fin.ext e)))


theorem good [IsOpenImmersion j] (h : Good D s i.val) : Good D r.next (i.val+1) := by
  constructor
  · intro Z f
    rw [r.aux]; exact h.upper _
  · intro Z f k hk hl
    rw [r.proj]
    by_cases e : k = i
    · subst k
      rw [r.last]
      exact r.mem (f ≫ j) hl
    · rw [r.old f k e]
      exact h.mem _ k (lt_of_le_of_ne (Nat.le_of_lt_succ hk) (mt Fin.ext e)) hl
  · intro Z f k hk z
    rw [r.agree (by omega)]
    by_cases e : k = i
    · subst k
      rw [r.last]
      exact (r.locus (f ≫ j) z).mp ⟨f z,rfl⟩
    · rw [r.old f k e]
      exact h.fresh _ _ (lt_of_le_of_ne (Nat.le_of_lt_succ hk) (mt Fin.ext e)) z
  · intro Z u g t hg ht hm
    obtain ⟨f,hf,un⟩ := h.lift u g t hg ht hm
    obtain ⟨a,⟨ha,hv⟩,uniq⟩ := r.vector f (g.col i) (fun hi => by rw [hf.1]; exact hm i hi)
    have range : Set.range a ⊆ Set.range j := by
      rintro _ ⟨z,rfl⟩
      rw [r.locus,ha,hv,fresh_congr (g':=g) hf.2.2]
      exact fresh_unit hg i z
    let k := IsOpenImmersion.lift j a range
    have e : (k ≫ j) = a := IsOpenImmersion.lift_fac j a range
    refine ⟨k,(r.match_iff u g t _).mpr ?_,?_⟩
    · unfold prev; rw [e,ha]; exact ⟨hf,hv⟩
    · intro y hy
      obtain ⟨hp,he⟩ := (r.match_iff u g t y).mp hy
      exact (cancel_mono j).mp ((uniq _ ⟨un _ hp,he⟩).trans e.symm)

end Selection
#print axioms Selection.good
end H4.Generic.Cycles.Diagonal
end
