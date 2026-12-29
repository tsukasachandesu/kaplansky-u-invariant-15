import H4SeedGrQuotient
import H4Work05FiberLevels

/-!
# 六段の周囲の束の射影コンパクト化

商束への像と零切断の等化子として、階数 6 の束を 15 次元の
自明束に埋め込む。さらに [1:v] で相対射影空間に入れ、概形論的像を取る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.LM H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 670000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)

variable {X Y : Scheme.{0}} (p : X ⟶ Y) (v : X ⟶ Taut.total) (g : Y ⟶ scheme)
  (sq : IsPullback p v g Taut.bundle)

abbrev space (Y : Scheme.{0}) := 𝔸(V; Y)
abbrev baseMap (Y : Scheme.{0}) : space Y ⟶ Y := 𝔸(V; Y) ↘ Y
def intoAffine : X ⟶ space Y := AffineSpace.homOfVector p (Taut.read v)

theorem vector_base : (intoAffine p v ≫ baseMap Y) = p := AffineSpace.homOfVector_over .. 
theorem vector_coord :
    (intoAffine p v).appTop.hom ∘ AffineSpace.coord Y = Taut.read v :=
  funext fun k => AffineSpace.homOfVector_appTop_coord _ _ k

include sq in
theorem immersion : IsImmersion (intoAffine p v) := by
  let r := baseMap Y ≫ g
  let f := Gr.Quot.projQ r (AffineSpace.coord Y)
  let b := Gr.Quot.projQ r (0 : V → Γ(space Y, ⊤))
  have test {T : Scheme.{0}} (u : T ⟶ space Y) :
      (u ≫ f) = (u ≫ b) ↔ Contains (u ≫ r) (u.appTop.hom ∘ AffineSpace.coord Y) := by
    unfold f b
    rw [Gr.Quot.projQ_pre,Gr.Quot.projQ_pre,Gr.Quot.exact_iff]
    rw [show u.appTop.hom ∘ (0 : V → Γ(space Y, ⊤)) = 0 by funext k; exact map_zero _,sub_zero]
  have eq : (intoAffine p v ≫ f) = (intoAffine p v ≫ b) := by
    apply (test _).mpr
    rw [vector_coord,show (intoAffine p v ≫ r) = (v ≫ Taut.bundle) by
      rw [show r = baseMap Y ≫ g from rfl,← Category.assoc,vector_base,sq.w]]
    exact Taut.mem v
  let d := equalizer.ι f b
  let j := equalizer.lift (intoAffine p v) eq
  have hj : (j ≫ d) = intoAffine p v := equalizer.lift_ι .. 
  obtain ⟨a,⟨ha,ea⟩,_⟩ := Taut.represents _ _ ((test d).mp (equalizer.condition f b))
  let l := sq.lift (d ≫ baseMap Y) a (by rw [Category.assoc]; exact ha.symm)
  have le : (l ≫ p) = (d ≫ baseMap Y) := sq.lift_fst ..
  have lv : (l ≫ v) = a := sq.lift_snd ..
  have hp : ((j ≫ l) ≫ p) = p := by rw [Category.assoc,le,← Category.assoc,hj,vector_base]
  have id : (j ≫ l) = 𝟙 X := by
    apply sq.hom_ext
    · rw [Category.id_comp,hp]
    · rw [Category.id_comp]
      apply Taut.arrow_ext
      · rw [Category.assoc,← sq.w,← Category.assoc,hp,sq.w]
      · rw [Category.assoc,lv,Taut.read_comp,ea,← vector_coord p v,← hj,Scheme.Hom.comp_appTop]
        rfl
  have : IsImmersion (j ≫ l) := by rw [id]; infer_instance
  have : IsImmersion j := IsImmersion.of_comp j l
  rw [← hj]
  unfold d
  infer_instance

theorem squares (z : StageOver a) :
    IsPullback (q i z) (t i z ≫ pullback.snd a.s.π Taut.bundle)
      (z.map ≫ a.s.π) Taut.bundle :=
  (IsPullback.of_hasPullback z.map (project a.s)).paste_vert
    (IsPullback.of_hasPullback a.s.π Taut.bundle)


#print axioms immersion
end H4.Work.T05.OnFiber.Compactification
end
