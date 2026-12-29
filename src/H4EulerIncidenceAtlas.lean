import H4EulerIncidenceRows
import H4EulerEnvelopeValue
import H4EulerGrassmannian

/-! # 一般対称形式の入射束に対する階数 99 の局所表示 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open Matrix OAI.NumberTheory.BirchSwinnertonDyer.Matrix
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope.Incidence
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000
open H4.LM
variable {X Y T : Scheme.{0}}

def values (j : Fin 120) : Γ(Gr.atlas.total, ⊤) :=
  Segre.read Gr.π (MvPolynomial.X (index j))

def packet : Packet ℚ 120 where
  X := Gr.atlas.total
  Y := Gr.scheme
  field := Gr.structureMap
  π := Gr.atlas.bundle
  v := values
  noeth := inferInstance
  reduced := inferInstance

variable (d : Gr.cover.I₀)

theorem on_chart (l : T ⟶ Space (Gr.cover.X d)) :
    (l ≫ₘ Gr.atlas.chart d).appTop.hom ∘ values = vec ((Gr.atlas.plane d).form l) := by
  funext j
  have e : (Gr.atlas.chart d).appTop (values j) =
      universalForm (Gr.atlas.plane d).split (index j).val.1 (index j).val.2 := by
    rw [values,← Segre.read_comp,Gr.π,Gr.atlas.parameters_chart,Gr.atlas.local_entry]
  rw [Function.comp_apply,Scheme.Hom.comp_appTop]
  change l.appTop ((Gr.atlas.chart d).appTop (values j)) = _
  rw [e]
  rfl

theorem obtains (b : T ⟶ Gr.cover.X d) (x : T ⟶ Gr.atlas.total)
    (e : x ≫ₘ Gr.atlas.bundle = b ≫ₘ Gr.cover.f d) :
    ∃ l : T ⟶ Space (Gr.cover.X d), l ≫ₘ proj _ = b ∧ l ≫ₘ Gr.atlas.chart d = x :=
  ⟨(Gr.atlas.locally d).lift b x e.symm,(Gr.atlas.locally d).lift_fst ..,
    (Gr.atlas.locally d).lift_snd ..⟩

theorem write_chart (b : T ⟶ Gr.cover.X d) (x : T ⟶ Gr.atlas.total)
    (e : x ≫ₘ Gr.atlas.bundle = b ≫ₘ Gr.cover.f d) :
    ∃ w, ((writeMatrix (Gr.atlas.plane d).split).map b.appTop.hom) *ᵥ w =
      x.appTop.hom ∘ values := by
  obtain ⟨l,hl,rfl⟩ := obtains d b x e
  let v := fun j : IncidenceChart.Coord => l.appTop (AffineSpace.coord (Gr.cover.X d) j)
  refine ⟨v ∘ free,?_⟩
  rw [write_mul,on_chart,LocalPlane.form,pull_form _ b l hl]
  rw [show (v ∘ free) ∘ free.symm = v by funext j; simp]

theorem realize_chart (b : T ⟶ Gr.cover.X d) (w : Fin 99 → Γ(T,⊤)) :
    ∃! x : T ⟶ Gr.atlas.total, x ≫ₘ Gr.atlas.bundle = b ≫ₘ Gr.cover.f d ∧
      x.appTop.hom ∘ values = ((writeMatrix (Gr.atlas.plane d).split).map b.appTop.hom) *ᵥ w := by
  rw [write_mul]
  let A := writeForm ((Gr.atlas.plane d).split.map b.appTop.hom) (w ∘ free.symm)
  have h : (Gr.atlas.plane d).Fits b A := writeForm_mem _ _
  obtain ⟨l,⟨hl,el⟩,u⟩ := (Gr.atlas.plane d).unique b A h
  refine ⟨l ≫ₘ Gr.atlas.chart d,⟨?_,?_⟩,?_⟩
  · rw [Category.assoc,← (Gr.atlas.locally d).w,← Category.assoc,hl]
  · rw [on_chart,el]
  rintro x ⟨hx,ex⟩
  obtain ⟨t,ht,rfl⟩ := obtains d b x hx
  rw [on_chart] at ex
  have eq := congrArg decode ex
  rw [decode_vec _ ((Gr.atlas.plane d).fits t).1,decode_vec _ h.1] at eq
  rw [u t ⟨ht,eq⟩]

def localChart : packet.Chart 99 (Gr.cover.f d) where
  A := writeMatrix (Gr.atlas.plane d).split
  L := readMatrix (Gr.atlas.plane d).split
  left := left _
  coords := write_chart d
  realizes := realize_chart d

#print axioms localChart

end H4.Stacks433.EulerGeometry.Envelope.Incidence
end
