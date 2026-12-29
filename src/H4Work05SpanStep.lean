import H4Work05SpanColumns

/-!
# 一列の追加
既に選んだ列の係数空間を閉埋め込みし、補集合で独立性と枠の持ち上げを示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {X E Z : Scheme.{0}} {s : Diagonal.Stage X scheme} {i : I}

structure Choice (s : Diagonal.Stage X scheme) (i : I) (q : E ⟶ X) where
  v : I → Γ(E, ⊤)
  mem : ∀ {Z : Scheme.{0}} (a : Z ⟶ E),
    Contains ((a ≫ q) ≫ s.π) (a.appTop.hom ∘ v)
  vector : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (w : I → Γ(Z, ⊤)),
    Contains (f ≫ s.π) w →
    ∃! a : Z ⟶ E, (a ≫ q) = f ∧ a.appTop.hom ∘ v = w
  b : Small i X ⟶ E
  [closed : IsClosedImmersion b]
  project : (b ≫ q) = (𝔸(Fin i.val; X) ↘ X)
  coeff : b.appTop.hom ∘ v =
    combination s i (𝔸(Fin i.val; X) ↘ X) (AffineSpace.coord X)

attribute [instance] Choice.closed
namespace Choice
variable {q : E ⟶ X} (r : Choice s i q)

def complement : E.Opens :=
  ⟨(Set.range r.b)ᶜ,r.b.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem coeff_pull (k : Z ⟶ Small i X) :
    (k ≫ r.b).appTop.hom ∘ r.v = combination s i ((k ≫ r.b) ≫ q)
      (k.appTop.hom ∘ AffineSpace.coord X) := by
  rw [Category.assoc,r.project,combination_pull,← r.coeff,Scheme.Hom.comp_appTop]
  rfl

theorem factors (a : Z ⟶ E) :
    (∃ k : Z ⟶ Small i X, (k ≫ r.b) = a) ↔
      ∃ c, combination s i (a ≫ q) c = a.appTop.hom ∘ r.v := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,(r.coeff_pull k).symm⟩
  · rintro ⟨c,hc⟩
    let k := AffineSpace.homOfVector (a ≫ q) c
    have hq : ((k ≫ r.b) ≫ q) = (a ≫ q) := by
      rw [Category.assoc,r.project]; exact AffineSpace.homOfVector_over _ _
    have hv : k.appTop.hom ∘ AffineSpace.coord X = c :=
      funext fun j => AffineSpace.homOfVector_appTop_coord _ _ j
    refine ⟨k,(r.vector _ _ (r.mem a)).unique ⟨hq,?_⟩ ⟨rfl,rfl⟩⟩
    rw [r.coeff_pull,hq,hv,hc]

theorem locus (a : Z ⟶ E) (z : Z) :
    a z ∈ Set.range r.complement.ι ↔ Fresh (s.cols (a ≫ q)) i (a.appTop.hom ∘ r.v) z := by
  rw [Scheme.Opens.range_ι]
  change a z ∉ Set.range r.b ↔ _
  rw [← not_iff_not,not_not,factor_residue,r.factors,fresh_iff,
    Category.assoc,Scheme.Hom.comp_appTop]
  rfl

def next : Diagonal.Stage r.complement.toScheme scheme where
  π := (r.complement.ι ≫ q) ≫ s.π
  T := s.upper (r.complement.ι ≫ q)
  G := Matrix.of fun l k =>
    if k = i then r.complement.ι.appTop.hom (r.v l) else s.cols (r.complement.ι ≫ q) l k

def prev (f : Z ⟶ r.complement.toScheme) := (f ≫ r.complement.ι) ≫ q

theorem proj (f : Z ⟶ r.complement.toScheme) : (f ≫ r.next.π) = (r.prev f ≫ s.π) := by
  simp [next,prev]

theorem old (f : Z ⟶ r.complement.toScheme) (k : I) (hk : k ≠ i) :
    (r.next.cols f).col k = (s.cols (r.prev f)).col k := by
  funext l
  change f.appTop.hom (if k = i then _ else _) = _
  rw [if_neg hk]
  simp only [Diagonal.Stage.cols,prev,Scheme.Hom.comp_appTop]; rfl

theorem last (f : Z ⟶ r.complement.toScheme) :
    (r.next.cols f).col i = (f ≫ r.complement.ι).appTop.hom ∘ r.v := by
  funext l
  change f.appTop.hom (if i = i then _ else _) = _
  rw [if_pos rfl,Scheme.Hom.comp_appTop]; rfl

theorem agree {k : I} (hk : k.val ≤ i.val) (f : Z ⟶ r.complement.toScheme)
    (w : I → Γ(Z, ⊤)) (z : Z) :
    Fresh (r.next.cols f) k w z ↔ Fresh (s.cols (r.prev f)) k w z :=
  fresh_congr (fun l hl => r.old f l ((mt (congrArg Fin.val) (ne_of_lt (lt_of_lt_of_le hl hk))))) w z

theorem match_iff (u : Z ⟶ scheme) (g : Diagonal.Mat Γ(Z, ⊤)) (f : Z ⟶ r.complement.toScheme) :
    Matches r.next (i.val+1) u g f ↔ Matches s i.val u g (r.prev f) ∧
      (f ≫ r.complement.ι).appTop.hom ∘ r.v = g.col i := by
  unfold Matches
  rw [r.proj,← r.last]
  constructor
  · rintro ⟨a,c⟩
    exact ⟨⟨a,fun k hk => (r.old f k ((mt (congrArg Fin.val) (ne_of_lt hk)))).symm.trans (c k (by omega))⟩,
      c i (by omega)⟩
  · rintro ⟨⟨a,c⟩,d⟩
    refine ⟨a,fun k hk => ?_⟩
    by_cases e : k = i
    · exact e.symm ▸ d
    · exact (r.old f k e).trans (c k (lt_of_le_of_ne (Nat.le_of_lt_succ hk) (mt Fin.ext e)))


theorem advance (hi : i.val < 6) (h : Prefix s i.val) : Prefix r.next (i.val+1) := by
  constructor
  · intro Z f k hk
    rw [r.proj]
    by_cases e : k = i
    · subst k
      rw [r.last]
      exact r.mem (f ≫ r.complement.ι)
    · rw [r.old f k e]
      exact h.mem _ k (lt_of_le_of_ne (Nat.le_of_lt_succ hk) (mt Fin.ext e))
  · intro Z f k hk z
    rw [r.agree (by omega)]
    by_cases e : k = i
    · subst k
      rw [r.last]
      exact (r.locus (f ≫ r.complement.ι) z).mp ⟨f z,rfl⟩
    · rw [r.old f k e]
      exact h.fresh _ _ (lt_of_le_of_ne (Nat.le_of_lt_succ hk) (mt Fin.ext e)) z
  · intro Z u g hg
    obtain ⟨f,hf,un⟩ := h.lift u g hg
    obtain ⟨a,⟨ha,hv⟩,uniq⟩ := r.vector f (g.col i) (by rw [hf.1]; exact basis_mem hg i hi)
    have range : Set.range a ⊆ Set.range r.complement.ι := by
      rintro _ ⟨z,rfl⟩
      rw [r.locus,ha,hv,fresh_congr (g':=g) hf.2]
      exact basis_fresh hg i hi z
    let k := IsOpenImmersion.lift r.complement.ι a range
    have e : (k ≫ r.complement.ι) = a := IsOpenImmersion.lift_fac r.complement.ι a range
    refine ⟨k,(r.match_iff u g _).mpr ?_,?_⟩
    · unfold prev; rw [e,ha]; exact ⟨hf,hv⟩
    · intro y hy
      obtain ⟨hp,he⟩ := (r.match_iff u g y).mp hy
      exact (cancel_mono r.complement.ι).mp ((uniq _ ⟨un _ hp,he⟩).trans e.symm)

end Choice

/-- 一列を表現する束から、従属な列の張る閉部分束を構成する。 -/
theorem makeChoice_spec (h : Prefix s i.val)
    (q : E ⟶ X) [IsSeparated q] (v : V → Γ(E, ⊤))
    (mem : ∀ {Z : Scheme.{0}} (a : Z ⟶ E),
      Contains ((a ≫ q) ≫ s.π) (a.appTop.hom ∘ v))
    (vec : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (w : V → Γ(Z, ⊤)),
      Contains (f ≫ s.π) w → ∃! a : Z ⟶ E, (a ≫ q) = f ∧ a.appTop.hom ∘ v = w) :
    ∃ c : Choice s i q, c.v = v := by
  let p := (𝔸(Fin i.val; X) ↘ X)
  have hm : combination s i p (AffineSpace.coord X) ∈ sections (p ≫ s.π) :=
    (sections _).sum_mem fun l _ => (sections _).smul_mem _ (h.mem p (prior i l) l.isLt)
  obtain ⟨b,⟨hb,hv⟩,_⟩ := vec p _ hm
  have := closed_combination_of_fresh h.fresh q v b hb hv
  exact ⟨{ v := v, mem := mem, vector := vec, b := b, project := hb, coeff := hv },rfl⟩

theorem makeChoice (h : Prefix s i.val)
    (q : E ⟶ X) [IsSeparated q] (v : V → Γ(E, ⊤))
    (mem : ∀ {Z : Scheme.{0}} (a : Z ⟶ E),
      Contains ((a ≫ q) ≫ s.π) (a.appTop.hom ∘ v))
    (vec : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (w : V → Γ(Z, ⊤)),
      Contains (f ≫ s.π) w → ∃! a : Z ⟶ E, (a ≫ q) = f ∧ a.appTop.hom ∘ v = w) :
    Nonempty (Choice s i q) :=
  ⟨(makeChoice_spec h q v mem vec).choose⟩

#print axioms makeChoice
#print axioms Choice.advance
end H4.Work.T05
end
