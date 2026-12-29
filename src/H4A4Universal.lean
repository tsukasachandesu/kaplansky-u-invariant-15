import H4A4Descent

/-! # 局所的な商直線の普遍性を全空間に移す -/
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

namespace Atlas
variable {q : P ⟶ Spec (.of k)} {i : P ⟶ X} {𝒰 : P.OpenCover.{0}}
    [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected] [Quiver.IsThin 𝒰.I₀] (A : Atlas p q i 𝒰 n)
    {L : Line A.total} (b : Direction p A.base L)
    (hb : ∀ a, Fits (A.piece a).d b (A.chart a))
include hb

theorem read_chart (a : 𝒰.I₀) (u : T ⟶ (A.piece a).space) (F : Frame p n) :
    Same (Homogeneous.read u (F.entries (A.piece a).d))
      (Homogeneous.read (u ≫ₘ A.chart a) (F.entries b)) := by
  rw [read_comp]
  exact ((hb a).rows (A.chart_base a) F).base u

theorem ext_in_chart {u v : T ⟶ A.total} (a : 𝒰.I₀) (f : T ⟶ 𝒰.X a)
    (hu : u ≫ₘ A.π = f ≫ₘ 𝒰.f a) (hv : v ≫ₘ A.π = f ≫ₘ 𝒰.f a)
    (s : Same (Homogeneous.read u ((A.piece a).F.entries b))
      (Homogeneous.read v ((A.piece a).F.entries b))) : u = v := by
  let c := (A.locally a).lift u f hu
  let d := (A.locally a).lift v f hv
  have hc : c ≫ₘ A.chart a = u := (A.locally a).lift_fst ..
  have hd : d ≫ₘ A.chart a = v := (A.locally a).lift_fst ..
  have h : c = d := by
    apply (A.piece a).ext
    · exact ((A.locally a).lift_snd u f hu).trans ((A.locally a).lift_snd v f hv).symm
    rw [← hc,← hd] at s
    exact (A.read_chart b hb a c _).trans (s.trans (A.read_chart b hb a d _).symm)
  rw [← hc,h,hd]

theorem universal : Work.T06.represents p i A.π L b := by
  intro S g H d
  let 𝒱 : S.OpenCover := 𝒰.pullback₁ g
  let w := fun a : 𝒰.I₀ => pullback.snd g (𝒰.f a)
  let j := fun a : 𝒰.I₀ => pullback.fst g (𝒰.f a)
  have cond (a : 𝒰.I₀) : j a ≫ₘ g = w a ≫ₘ 𝒰.f a := pullback.condition
  have loc (a : 𝒰.I₀) : ∃ u : pullback g (𝒰.f a) ⟶ A.total,
      u ≫ₘ A.π = j a ≫ₘ g ∧ ∀ F : Frame p n,
        Same (Homogeneous.read (j a) (F.entries d)) (Homogeneous.read u (F.entries b)) := by
    have e : j a ≫ₘ g ≫ₘ i = w a ≫ₘ 𝒰.f a ≫ₘ i := by rw [← Category.assoc,cond,Category.assoc]
    obtain ⟨l,hl⟩ := (A.piece a).F.pull_direction d (j a) e (fun z => (A.piece a).mem _)
    obtain ⟨u,⟨hu,h⟩,_⟩ := (A.piece a).universal l (w a) rfl
    refine ⟨u ≫ₘ A.chart a,by rw [Category.assoc,(A.locally a).w,← Category.assoc,hu,cond],?_⟩
    intro F
    exact (hl.rows e F).symm.trans ((h.rows (by rw [← Category.assoc,hu]) F).trans
      (A.read_chart b hb a u F))
  choose u hu hs using loc
  have agree (a c : 𝒰.I₀) :
      pullback.fst (j a) (j c) ≫ₘ u a = pullback.snd (j a) (j c) ≫ₘ u c := by
    let x := pullback.fst (j a) (j c)
    let y := pullback.snd (j a) (j c)
    apply A.ext_in_chart b hb a (x ≫ₘ w a)
    · dsimp only [x]
      rw [Category.assoc,hu,Category.assoc,cond]
    · dsimp only [x]
      rw [Category.assoc,hu,Category.assoc,← cond,pullback.condition_assoc]
    have h := (hs a (A.piece a).F).base x
    have h' := (hs c (A.piece a).F).base y
    rw [← read_comp,← read_comp,show x ≫ₘ j a = y ≫ₘ j c from pullback.condition] at h
    rw [← read_comp,← read_comp] at h'
    exact h.symm.trans h'
  let v := 𝒱.glueMorphisms u agree
  have hv (a : 𝒰.I₀) : j a ≫ₘ v = u a := 𝒱.ι_glueMorphisms _ _ a
  have wv : v ≫ₘ A.π = g := by
    apply 𝒱.hom_ext
    intro (a : 𝒰.I₀)
    change j a ≫ₘ v ≫ₘ _ = j a ≫ₘ g
    rw [← Category.assoc,hv,hu]
  have we : v ≫ₘ A.base = g ≫ₘ i := by rw [base,← Category.assoc,wv]
  have rows (F : Frame p n) : Same (F.entries d) (Homogeneous.read v (F.entries b)) := by
    apply Same.localize 𝒱
    intro (a : 𝒰.I₀)
    change Same (Homogeneous.read (j a) _) (Homogeneous.read (j a) _)
    rw [← read_comp,hv]
    exact hs a F
  refine ⟨v,⟨wv,?_⟩,?_⟩
  · intro z
    obtain ⟨a,t,ht⟩ := 𝒰.exists_eq (g z)
    let F := (A.piece a).F
    have hz : (g ≫ₘ i) z ∈ F.V := by
      change i (g z) ∈ F.V
      rw [← ht]
      exact (A.piece a).mem t
    have hy : A.base (v z) ∈ F.V := by
      change (v ≫ₘ A.base) z ∈ F.V
      rw [we]
      exact hz
    obtain ⟨c,hc⟩ := rows F z
    refine ⟨c,hc 0,?_⟩
    apply F.transfer v we d.d b.d z hz hy c
    intro l
    have e := hc l.succ
    rw [F.entry d l z hz,Homogeneous.read,F.entry b l _ hy] at e
    exact e
  · rintro f ⟨hf,he⟩
    have h : Fits d b f := he
    apply 𝒱.hom_ext
    intro (a : 𝒰.I₀)
    let F := (A.piece a).F
    change j a ≫ₘ f = j a ≫ₘ v
    apply A.ext_in_chart b hb a (w a)
    · rw [Category.assoc,hf,cond]
    · rw [Category.assoc,wv,cond]
    rw [read_comp,read_comp]
    exact ((h.rows (by rw [← Category.assoc,hf]) F).symm.trans (rows F)).base (j a)

end Atlas
#print axioms Atlas.universal

end H4.Stacks433.Cotangent
end
