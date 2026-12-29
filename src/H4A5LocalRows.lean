import H4A5LocalTest

/-! # A5　局所スキーム上の商を閉点で分類する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000


open H4.Generic Hironaka Topology IsLocalRing
namespace Conormal
variable {k : Type} [Field k] {n m : ℕ}

open H4.Stacks433.Homogeneous
variable {X T Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    (A : Projectivization p p (𝟙 X)) (F : Cotangent.Frame p n)
    {s : T} (hs : ∀ z : T, z ⤳ s)

def trivial (T : Scheme.{0}) : Line T where
  chart _ := ⊤
  mem _ := True.intro
  frame _ _ := 1
  regular _ _ _ _ _ := by
    constructor <;> exact ⟨⊤,True.intro,1,fun _ _ => by simp⟩

include hs in
theorem realize (g : T ⟶ X) (mem : g s ∈ F.V) (a : Fin (n+1) → LocalRing s)
    (gen : ∃ i, IsUnit (a i)) :
    ∃ b : T ⟶ A.space.Y, b ≫ₘ A.space.f = g ∧ ∃ c : (LocalRing s)ˣ,
      ∀ i, a i = c.val * (b.stalkMap s).hom (F.entries A.quotient i (b s)) := by
  let v : Family T n := fun i z => germ (hs z) (a i)
  have sec (i) : (trivial T).IsSection (v i) := by
    intro z
    obtain ⟨U,hu,t,ht⟩ := T.presheaf.exists_germ_eq (a i)
    refine ⟨U,(hs z).mem_open U.isOpen hu,t,fun w hw => ?_⟩
    simp only [v,trivial,inv_one,Units.val_one,mul_one,← ht]
    exact (germ_of_section (hs w) hu t).symm
  have span : Spans v := by
    obtain ⟨i,h⟩ := gen
    exact fun z => ⟨i,h.map _⟩
  obtain ⟨b,⟨e,h⟩,_⟩ := F.universal A g
    (fun z => (hs z).mem_open (g ⁻¹ᵁ F.V).isOpen mem) sec span
  obtain ⟨c,hc⟩ := h s
  refine ⟨b,e,c,fun i => ?_⟩
  have eq : v i s = a i := by simp [v,germ]
  exact eq.symm.trans (hc i)

private theorem read_at {L : Line T} {u : H4.LM.Bertini.Values T} {z : T}
    (hz : z ⤳ s) (e : L.IsSection u) :
    germ hz (u s) = (Units.map (germ hz).toMonoidHom (L.frame s s) / L.frame s z).val * u z := by
  obtain ⟨O,ho,t,ht⟩ := e s
  have w := (congrArg (germ hz) (ht s ho).symm).trans
    ((germ_of_section hz ho t).trans (ht z _))
  rw [map_mul] at w
  have a := congrArg (· * germ hz (L.frame s s).val) w
  rw [mul_assoc,← map_mul,Units.inv_mul,map_one,mul_one] at a
  rw [a,div_eq_mul_inv,Units.val_mul]
  change _ = germ hz (L.frame s s).val * _ * _
  ring

include hs in
theorem equal (u v : T ⟶ A.space.Y) (e : u ≫ₘ A.space.f = v ≫ₘ A.space.f)
    (mem : A.space.f (u s) ∈ F.V) (c : (LocalRing s)ˣ)
    (hc : ∀ i, (u.stalkMap s).hom (F.entries A.quotient i (u s)) =
      c.val * (v.stalkMap s).hom (F.entries A.quotient i (v s))) : u = v := by
  have hu : ∀ z, A.space.f (u z) ∈ F.V :=
    fun z => (hs z).mem_open ((u ≫ₘ A.space.f) ⁻¹ᵁ F.V).isOpen mem
  have hv : ∀ z, A.space.f (v z) ∈ F.V := by
    intro z
    change (v ≫ₘ A.space.f) z ∈ F.V
    rw [← e]
    exact hu z
  apply Clearing.equal_on_chart A.universal e F hu
  intro z
  let gain (b : T ⟶ A.space.Y) := Units.map (germ (hs z)).toMonoidHom
    ((A.hyperplane.pull b).frame s s) / (A.hyperplane.pull b).frame s z
  refine ⟨(gain u)⁻¹ * (Units.map (germ (hs z)).toMonoidHom c * gain v),fun i => ?_⟩
  let t (b : T ⟶ A.space.Y) := Homogeneous.read b (F.entries A.quotient) i
  have h : germ (hs z) (t u s) = germ (hs z) c.val * germ (hs z) (t v s) :=
    (congrArg (germ (hs z)) (hc i)).trans (map_mul ..)
  have eu : germ (hs z) (t u s) = (gain u).val * t u z :=
    read_at (hs z) (F.read_regular A.quotient u hu i)
  have ev : germ (hs z) (t v s) = (gain v).val * t v z :=
    read_at (hs z) (F.read_regular A.quotient v hv i)
  rw [eu,ev,← mul_assoc] at h
  rw [Units.val_mul,Units.val_mul,mul_assoc]
  exact (Units.inv_mul_cancel_left (gain u) _).symm.trans (congrArg (((gain u)⁻¹).val * ·) h)

#print axioms equal

end Conormal
end H4.Stacks433.A5
end
