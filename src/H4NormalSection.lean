import H4BertiniClosure

/-!
# 法束の完全列と通常の切断公式から補正切断公式を導く

theta(x) * Todd(x) = 1 と x * theta(x) = f(x) を再利用する。
成分が複数ある場合も、空の零点集合も同時に扱う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Corrected.Raw
open _root_.Kaplansky.Twist
variable {K : Type} [Field K] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of K)}
    {A : Type*} [AddCommGroup A] [Module (ZMod 8) A] {C : Corrected p A}
    (D : ∀ W : Source p, Raw C W)
set_option backward.isDefEq.respectTransparency false

/-- send は次数成分を取った通常の順像。td は相対接束の特性類。 -/
structure OrdinaryData where
  send : ∀ W : Source p, ℤ → (D W).R →+ A
  td : ∀ W : Source p, (D W).R
  corrected : ∀ (W : Source p) d x, (D W).push d x = send W d (td W * x)
  pull : ∀ {Y W : Source p}, (Y.Y ⟶ W.Y) → (D W).R →+* (D Y).R
  param : ∀ {Y W : Source p} (i : Y.Y ⟶ W.Y), pull (Y := Y) (W := W) i (D W).u = (D Y).u
  chern : ∀ {Y W : Source p} (i : Y.Y ⟶ W.Y) (l : Line W.Y),
    pull (Y := Y) (W := W) i ((D W).c l) = (D Y).c (Line.pull i l)

namespace OrdinaryData
variable {D} (G : OrdinaryData D)

theorem pull_product {Y W : Source p} (i : Y.Y ⟶ W.Y) (ls : List (Line W.Y)) :
    G.pull (Y := Y) (W := W) i ((D W).product ls) =
      (D Y).product (ls.map (Line.pull i)) := by
  induction ls with
  | nil => exact map_one _
  | cons a ls ih =>
    have e : G.pull (Y := Y) (W := W) i ((D W).first a) =
        (D Y).first (Line.pull i a) := by
      rw [first,first,fourth_coordinate,fourth_coordinate]
      simp only [map_add,map_mul,map_pow,map_ofNat,G.chern,G.param]
    simp only [product,List.map_cons,List.prod_cons,map_mul,e] at ih ⊢
    rw [ih]

/-- 通常の切断公式と、各成分の法束が l の制限であることによる Todd 類の式。 -/
def SmoothCuts : Prop :=
  ∀ {W : Source p} {l : Line W.Y} {ds : Pieces p W}, Cut p W l ds →
    ∃ cs : List (Component p W), ds = cs.map (fun c => ⟨c.D,Line.pull c.i⟩) ∧
      (∀ d x, G.send W d ((D W).c l * x) =
        (cs.map fun c => G.send c.D d (G.pull (Y := c.D) (W := W) c.i x)).sum) ∧
      ∀ c ∈ cs, G.pull (Y := c.D) (W := W) c.i (G.td W) =
        G.td c.D * todd 4 (D c.D).u ((D c.D).c (Line.pull c.i l))

theorem sections (h : G.SmoothCuts) : Sections D := by
  intro d W l ds ls hc
  obtain ⟨cs,rfl,cut,normal⟩ := h hc
  have e : G.td W * (D W).product (l :: ls) =
      (D W).c l * (G.td W * theta 4 (D W).u ((D W).c l) * (D W).product ls) := by
    change G.td W * (f 4 _ _ * (D W).product ls) = _
    rw [← theta_scale 4 (by decide)]
    ring
  rw [act,G.corrected,e,cut,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  change G.send c.D d (G.pull (Y := c.D) (W := W) c.i _) =
    (D c.D).act d (ls.map (Line.pull c.i))
  rw [act,G.corrected,map_mul (G.pull (Y:=c.D) (W:=W) c.i),
    map_mul (G.pull (Y:=c.D) (W:=W) c.i),normal c hc,G.pull_product]
  have he : G.pull (Y := c.D) (W := W) c.i (theta 4 (D W).u ((D W).c l)) =
      theta 4 (D c.D).u ((D c.D).c (Line.pull c.i l)) := by
    simp only [theta,map_add,map_one,map_mul,map_natCast,map_pow,G.param,G.chern]
  rw [he,mul_assoc (G.td c.D),mul_comm (todd _ _ _),theta_todd _ _ _ (D c.D).cube,mul_one]

def charts [CharZero K] (h : G.SmoothCuts) (W : Source p) : Chart C W :=
  chart D (G.sections h) W

#print axioms sections
#print axioms charts
end OrdinaryData
end H4.LM.Corrected.Raw
end
