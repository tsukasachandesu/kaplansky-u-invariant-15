import H4A4Smooth

/-! # 局所射影空間における余接束の商直線の表現 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

section
variable {g : Y ⟶ X} {r : Z ⟶ X} {l : Line Y} {h : Line Z}
    (a : Direction p g l) (b : Direction p r h) (u : Y ⟶ Z)

/-- 二つの商の比較。任意の局所関数を同じ単元で読み替える。 -/
def Fits : Prop :=
  ∀ y : Y, ∃ c : (LocalRing y)ˣ,
    a.scalar y = c.val * u.stalkMap y (b.scalar (u y)) ∧
    ∀ (O : X.Opens) (v : Γ(X,O)) (hy : g y ∈ O) (hu : r (u y) ∈ O),
      evaluate p _ a.d O v y hy = c.val * u.stalkMap y (evaluate p _ b.d O v (u y) hu)

theorem Fits.rows {a : Direction p g l} {b : Direction p r h} {u : Y ⟶ Z}
    (e : Fits a b u) (w : u ≫ₘ r = g) (F : Frame p n) :
    Same (F.entries a) (Homogeneous.read u (F.entries b)) := by
  subst g
  intro y
  obtain ⟨c,hc,he⟩ := e y
  refine ⟨c,fun j => ?_⟩
  cases j using Fin.cases with
  | zero => exact hc
  | succ j =>
    by_cases hy : r (u y) ∈ F.V
    · rw [F.entry a j y hy,Homogeneous.read,F.entry b j (u y) hy]
      exact he _ _ hy hy
    · have h₀ : (u ≫ₘ r) y ∉ F.V := hy
      simp only [Frame.entries,Fin.cons_succ,dif_neg h₀,dif_neg hy,
        Homogeneous.read,map_zero,mul_zero]

theorem Frame.fits (F : Frame p n) (w : u ≫ₘ r = g) (m : ∀ y, g y ∈ F.V)
    (s : Same (F.entries a) (Homogeneous.read u (F.entries b))) : Fits a b u := by
  subst g
  intro y
  obtain ⟨c,hc⟩ := s y
  refine ⟨c,hc 0,?_⟩
  apply F.transfer u rfl a.d b.d y (m y) (m y) c
  intro j
  have e := hc j.succ
  rw [F.entry a j y (m y),Homogeneous.read,F.entry b j (u y) (m y)] at e
  exact e

theorem Frame.entries_eq (F : Frame p n) (m : ∀ y, g y ∈ F.V) :
    F.entries a = F.values a m := by
  funext j y
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simpa only [Frame.values,Fin.cons_succ] using F.entry a j y (m y)

theorem Frame.pull_direction (F : Frame p n) (w : u ≫ₘ r = g) (m : ∀ y, g y ∈ F.V) :
    ∃ d : Direction p g (h.pull u), Fits d b u := by
  subst g
  obtain ⟨d,hd⟩ := F.make_direction (g:=u ≫ₘ r) m (F.read_regular b u m) (F.read_spans b u m)
  refine ⟨d,F.fits d b u rfl m ?_⟩
  rw [F.entries_eq d m,hd]
  exact Same.refl _
end

/-- 微分基底が与えられた開集合上の標準模型。 -/
structure Piece (p : X ⟶ Spec (.of k)) (q : U ⟶ Spec (.of k)) (i : U ⟶ X) (n : ℕ) where
  F : Frame p n
  mem : ∀ y, i y ∈ F.V
  L : Line (pullback (projectiveMap k n) q)
  d : Direction p (pullback.snd (projectiveMap k n) q ≫ₘ i) L
  eq : F.entries d = std (pullback.fst (projectiveMap k n) q)

namespace Piece
variable {q : U ⟶ Spec (.of k)} {i : U ⟶ X}

theorem exists_piece (q : U ⟶ Spec (.of k)) (i : U ⟶ X) (F : Frame p n)
    (m : ∀ y, i y ∈ F.V) : Nonempty (Piece p q i n) := by
  let f := pullback.fst (projectiveMap k n) q
  let r := pullback.snd (projectiveMap k n) q
  have hm := fun z => m (r z)
  obtain ⟨d,e⟩ := F.make_direction (g:=r ≫ₘ i) hm (std_regular f) (std_spans f)
  exact ⟨⟨F,m,_,d,(F.entries_eq d hm).trans e⟩⟩

variable (A : Piece p q i n)
abbrev space (_ : Piece p q i n) := pullback (projectiveMap k n) q
abbrev fst (A : Piece p q i n) : A.space ⟶ projectiveSpace k n := pullback.fst _ _
abbrev π (A : Piece p q i n) : A.space ⟶ U := pullback.snd _ _
abbrev base (A : Piece p q i n) := A.π ≫ₘ i

theorem ext {u v : T ⟶ A.space} (w : u ≫ₘ A.π = v ≫ₘ A.π)
    (s : Same (Homogeneous.read u (A.F.entries A.d)) (Homogeneous.read v (A.F.entries A.d))) :
    u = v := by
  apply pullback.hom_ext
  · apply Homogeneous.hom_ext
    · rw [Category.assoc,pullback.condition,← Category.assoc,w,
        Category.assoc,Category.assoc,pullback.condition]
    · rw [A.eq,std_read,std_read] at s
      exact s
  · exact w

theorem universal {g : T ⟶ X} {H : Line T} (a : Direction p g H)
    (f : T ⟶ U) (e : f ≫ₘ i = g) :
    ∃! u : T ⟶ A.space, u ≫ₘ A.π = f ∧ Fits a A.d u := by
  subst g
  have m := fun z => A.mem (f z)
  obtain ⟨u,⟨hu,hs⟩,_⟩ := classify (f ≫ₘ q) (A.F.regular a m) (A.F.spans a m)
  let v := pullback.lift u f hu
  have hv : v ≫ₘ A.π = f := pullback.lift_snd ..
  have w : v ≫ₘ A.base = f ≫ₘ i := by rw [base,← Category.assoc,hv]
  have s : Same (A.F.entries a) (Homogeneous.read v (A.F.entries A.d)) := by
    rw [A.F.entries_eq a m,A.eq,std_read,show v ≫ₘ pullback.fst _ _ = u from pullback.lift_fst ..]
    exact hs
  refine ⟨v,⟨hv,A.F.fits a A.d v w m s⟩,?_⟩
  rintro t ⟨ht,he⟩
  exact A.ext (ht.trans hv.symm)
    ((he.rows (by rw [← Category.assoc]; exact congrArg (· ≫ₘ i) ht) A.F).symm.trans s)

theorem represents : Work.T06.represents p i A.π A.L A.d :=
  fun _ f _ a => A.universal a f rfl

end Piece
#print axioms Piece.represents

end H4.Stacks433.Cotangent
end
