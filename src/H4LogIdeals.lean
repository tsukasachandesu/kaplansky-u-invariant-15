import H4LogDivisor

/-!
# 局所イデアルの積による零点・極の分解

滑らかな余次元一成分について、その閉埋め込みのイデアルを茎で使う。
成分の重複度はリスト中の反復で表す。一般点での単元の選択と
LevineMorelGraded の Factors への変換を行う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
namespace H4.LM.LogModel
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {W : Source p}

def idealAt (D : Component p W) (y : W.Y) : Ideal (LocalRing y) :=
  ⨅ x : D.D.Y, ⨅ h : D.i x = y, h ▸ (RingHom.ker (D.i.stalkMap x).hom : Ideal (LocalRing (D.i x)))

theorem idealAt_eq (d : Prime W) (y : W.Y) :
    idealAt d.c y = Ideal.span {d.sectionValue y} := by
  apply le_antisymm
  · by_cases h : y ∈ Set.range d.c.i
    · obtain ⟨x,rfl⟩ := h
      refine iInf_le_of_le x (iInf_le_of_le rfl ?_)
      exact (d.inside _ _ (d.mem _)).le
    have hu : IsUnit (d.sectionValue y) := d.outside y y (d.mem y) h
    rw [Ideal.span_singleton_eq_top.mpr hu]
    exact le_top
  · refine le_iInf fun x => le_iInf fun h => ?_
    subst y
    exact (d.inside _ _ (d.mem _)).ge

def equations (ds : List (Prime W)) (y : W.Y) : LocalRing y :=
  (ds.map fun d => d.sectionValue y).prod

def fiberIdeal (ds : List (Prime W)) (y : W.Y) : Ideal (LocalRing y) :=
  (ds.map fun d => idealAt d.c y).prod

theorem fiberIdeal_eq (ds : List (Prime W)) (y : W.Y) :
    fiberIdeal ds y = Ideal.span {equations ds y} := by
  induction ds with
  | nil => simp [fiberIdeal,equations]
  | cons a ds ih =>
    change idealAt a.c y * fiberIdeal ds y = Ideal.span {a.sectionValue y * equations ds y}
    rw [idealAt_eq,ih,Ideal.span_singleton_mul_span_singleton]

theorem equations_generic (ds : List (Prime W)) (y : W.Y) :
    atGeneric y (equations ds y) = (productAt ds y).val := by
  induction ds with
  | nil => exact map_one _
  | cons a ds ih =>
    change atGeneric y (a.sectionValue y * equations ds y) = (a.coord y).val * (productAt ds y).val
    rw [map_mul,ih,show atGeneric y (a.sectionValue y) = _ from a.generic_eq y y (a.mem y)]

/-- 同じイデアルを生成する局所方程式を選び直しても、差は局所単元。 -/
theorem local_unit {ds : List (Prime W)} {y : W.Y} {a : LocalRing y}
    (h : fiberIdeal ds y = Ideal.span {a}) :
    ∃ v : (LocalRing y)ˣ, atGeneric y a = (atGenericUnit y v * productAt ds y).val := by
  rw [fiberIdeal_eq] at h
  obtain ⟨v,he⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  refine ⟨v,?_⟩
  rw [← he,map_mul,equations_generic,mul_comm]
  rfl

def LocalFibers (u : (LocalRing (genericPoint W.Y))ˣ) (A B : List (Prime W)) : Prop :=
  ∀ y : W.Y, ∃ a b : LocalRing y, atGeneric y a = u.val * atGeneric y b ∧
    fiberIdeal A y = Ideal.span {a} ∧ fiberIdeal B y = Ideal.span {b}

theorem LocalFibers.factors {u : (LocalRing (genericPoint W.Y))ˣ} {A B : List (Prime W)}
    (h : LocalFibers u A B) : Factors u A B := by
  intro y
  obtain ⟨a,b,e,ha,hb⟩ := h y
  obtain ⟨s,hs⟩ := local_unit ha
  obtain ⟨t,ht⟩ := local_unit hb
  rw [hs,ht] at e
  have eq : atGenericUnit y s * productAt A y = u * (atGenericUnit y t * productAt B y) :=
    Units.ext e
  refine ⟨s/t,?_⟩
  rw [map_div,div_mul_div_comm,eq, mul_div_cancel_right]

/-- 幾何的入力は分子と分母のイデアルの同時主化と滑らかな成分への分解。 -/
def Principalization (p : P ⟶ Spec (.of k)) : Prop :=
  ∀ (x : P) (u : (LocalRing x)ˣ), ∃ (Y : Source p) (e : Y.image = x),
    birational Y ∧ ∃ A B : List (Prime Y), LocalFibers (pullFunction Y (e.symm ▸ u)) A B

theorem Principalization.log (h : Principalization p) : LogResolution p := by
  intro x u
  obtain ⟨Y,e,b,A,B,hf⟩ := h x u
  exact ⟨Y,e,b,A,B,hf.factors⟩

#print axioms Principalization.log
end H4.LM.LogModel
end
