import H4SeedBundle
import H4HyperbolicSquare

/-! # 最後の二次曲面のファイバー上で、次数に寄与し得る台だけを追う
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

abbrev Witness (F : Type) [Field F] := ∀ (L : Type) [Field L], (F →+* L) → Prop

/-- 台の任意の体値点で十分な等方枠が得られる。 -/
def Good (P : Witness F) (b : F →+* A) (x : Spec (.of A)) : Prop :=
  ∀ (L : Type) [Field L] (j : A →+* L), x.asIdeal ≤ RingHom.ker j → P L (j.comp b)

/-- 一般点と指定の台上の素サイクルで Chow 群を生成する。 -/
def Generates (P : Witness F) (b : F →+* A) : Prop :=
  ∀ (N : AddSubgroup (CH (Spec (.of A)) 0)),
    (∀ x : Spec (.of A), x.asIdeal = ⊥ → prime 0 x ∈ N) →
    (∀ x : Spec (.of A), Good P b x → prime 0 x ∈ N) →
    ∀ x : Spec (.of A), prime 0 x ∈ N

variable {P : Witness F} {b : F →+* A} {c : F →+* B}

theorem Good.over (t : A →+* B) (e : t.comp b = c) (y : Spec (.of B))
    (h : Good P b (Spec.map (CommRingCat.ofHom t) y)) : Good P c y := by
  intro L _ j le
  rw [← e,← RingHom.comp_assoc]
  exact h L (j.comp t) (fun a ha => le (show t a ∈ y.asIdeal from ha))

theorem Generates.iso (h : Generates P c) (e : A ≃+* B) (eq : e.toRingHom.comp b = c) :
    Generates P b := by
  let j := (Scheme.Spec.mapIso e.toCommRingCatIso.op).inv
  intro N gen good x
  rw [← openChow_prime j]
  apply h (N.comap (openChow j 0))
  · intro y hy
    change openChow j 0 (prime 0 y) ∈ N
    obtain ⟨z,rfl⟩ := j.surjective y
    rw [openChow_prime]
    apply gen
    apply le_bot_iff.mp
    intro a ha
    have hb : e.symm (e a) ∈ z.asIdeal := by simpa using ha
    have : e a ∈ (⊥ : Ideal B) := hy ▸ (show e a ∈ (j z).asIdeal from hb)
    exact (map_eq_zero_iff e e.injective).mp this
  · intro y hy
    change openChow j 0 (prime 0 y) ∈ N
    obtain ⟨z,rfl⟩ := j.surjective y
    rw [openChow_prime]
    apply good
    apply Good.over e.symm.toRingHom _ z hy
    rw [← eq]
    ext a
    exact e.symm_apply_apply _

#print axioms Good.over
#print axioms Generates.iso
end H4.Tower.Eight
end
