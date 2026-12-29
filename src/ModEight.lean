import IndexTower

/-!
Finite-coefficient part of the construction for dimension fifteen.
Companion to Kaplansky-u-invariant-direct-proof-2026-12-27.md, §§12–15.

The source of the algebraic input is the shared natural proof in this workspace.
The field tower is imported from Kap15.IndexTower. The final implication is
conditional on CycleData. No existence of those data is asserted here.
-/
namespace Kap15.ModEight
open KaplanskyUInvariant

section FormalLaw
variable {R : Type*} [CommRing R]

/-- Integral half of x⁴ + y⁴ − (x + y)⁴. -/
def half (x y : R) : R := -2 * x^3 * y - 3 * x^2 * y^2 - 2 * x * y^3

def law (v x y : R) : R := x + y + v * half x y

theorem twice_half (x y : R) : 2 * half x y = x^4 + y^4 - (x + y)^4 := by
  unfold half
  ring

theorem half_symm (x y : R) : half x y = half y x := by
  unfold half
  ring

theorem law_zero (v x : R) : law v x 0 = x := by
  simp [law, half]

theorem law_symm (v x y : R) : law v x y = law v y x := by
  rw [law, law, half_symm x y, add_comm x y]

theorem shift (v : R) (h2 : 2 * v^2 = 0) (h3 : v^3 = 0) (x y z : R) :
    v * half (x + v * y) z = v * half x z := by
  unfold half
  linear_combination
    (-3 * x^2 * y * z - 3 * x * y * z^2 - y * z^3) * h2 +
    (-6 * x * y^2 * z - 2 * v * y^3 * z - 3 * y^2 * z^2) * h3

theorem law_assoc (v : R) (h2 : 2 * v^2 = 0) (h3 : v^3 = 0) (x y z : R) :
    law v (law v x y) z = law v x (law v y z) := by
  unfold law
  rw [shift v h2 h3, half_symm x (y + z + v * half y z), shift v h2 h3]
  unfold half
  ring

theorem double_law (v : R) (h4 : 4 * v = 0) (z : R) :
    law v z z = 2 * z + v * z^4 := by
  unfold law half
  linear_combination (-2 * z^4) * h4
end FormalLaw

/-- The three coordinates are the coefficients of E₂, vE₅ and v²E₈. -/
abbrev Triple := ZMod 8 × ZMod 4 × ZMod 2

def c2 : Triple := (2, 1, 0)
def vc5 : Triple := (0, 2, 1)
def point : Triple := (0, 0, 1)

def w4 (b : ZMod 4) : ZMod 8 := 2 * (b.val : ZMod 8)
def w2 (c : ZMod 2) : ZMod 8 := 4 * (c.val : ZMod 8)

theorem add_w4 : ∀ b b' : ZMod 4, w4 (b + b') = w4 b + w4 b' := by decide
theorem add_w2 : ∀ c c' : ZMod 2, w2 (c + c') = w2 c + w2 c' := by decide

def detector : Triple →+ ZMod 8 where
  toFun w := w.1 - w4 w.2.1 + w2 w.2.2
  map_zero' := by decide
  map_add' := by
    rintro ⟨a, b, c⟩ ⟨x, y, z⟩
    change a + x - w4 (b+y) + w2 (c+z) = a - w4 b + w2 c + (x - w4 y + w2 z)
    rw [add_w4, add_w2]
    abel

@[simp] theorem c2_zero : detector c2 = 0 := by decide
@[simp] theorem vc5_zero : detector vc5 = 0 := by decide
@[simp] theorem point_four : detector point = 4 := by decide

/-- Over the generic form, the only contributing generators are C₂ and vC₅. -/
def Generic (w : Triple) : Prop := ∃ a b : ℤ, w = a • c2 + b • vc5

/-- After the flag extension the vE₅ coefficient left after subtracting C₂
is even. No control over the v²E₈ coefficient is assumed. -/
def FlagShape (w : Triple) : Prop :=
  ∃ (a : ℤ) (b : ZMod 4) (c : ZMod 2), w = a • c2 + (0, b+b, c)

theorem generic_zero {w : Triple} (hw : Generic w) : detector w = 0 := by
  obtain ⟨a, b, rfl⟩ := hw
  rw [map_add, map_zsmul, map_zsmul, c2_zero, vc5_zero, smul_zero, smul_zero, zero_add]

theorem error_four :
    ∀ (b : ZMod 4) (c : ZMod 2), detector (0, b+b, c) + detector (0, b+b, c) = 0 := by
  decide

theorem error_zero {t : Triple} (ht : FlagShape t) : detector (t + t) = 0 := by
  obtain ⟨a, b, c, rfl⟩ := ht
  rw [map_add, map_add, map_zsmul, c2_zero, smul_zero, zero_add]
  exact error_four b c

/-- Projection along the generic point and its containing 3-plane gives the
relation z = w − a C₂ + 2 t. Here z is rational over the preceding field. -/
theorem transfer_zero (w t : Triple) (a : ℤ) (ht : FlagShape t)
    (hz : detector (w - a • c2 + (t + t)) = 0) : detector w = 0 := by
  rw [map_add, error_zero ht, map_sub, map_zsmul, c2_zero] at hz
  simpa using hz

/-- The geometric inputs that still need to be constructed in Lean.
The sets are the images of cycles in the three specified coordinates.
No hypothesis on the detector is built into the data. -/
structure CycleData where
  image : ∀ {F : Type} [Field F], (K₀ →+* F) → Set Triple
  flag : ∀ {F : Type} [Field F], (K₀ →+* F) → (Fin 16 → F) → Set Triple
  seed : ∀ w ∈ image (RingHom.id K₀), Generic w
  isotropic : ∀ {F : Type} [Field F] (f : K₀ →+* F),
    Reached F f → ¬ Aniso (coeff f) → point ∈ image f
  flag_shape : ∀ {F : Type} [Field F] (f : K₀ →+* F),
    Reached F f → LargeIndex (coeff f) →
    ∀ b : Fin 16 → F, Aniso b → ∀ t ∈ flag f b, FlagShape t
  project : ∀ {F : Type} [Field F] (f : K₀ →+* F),
    Reached F f → LargeIndex (coeff f) →
    ∀ (b : Fin 16 → F), Aniso b →
    ∀ [Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0 * r)],
    ∀ w ∈ image ((algebraMap F (Quad b)).comp f),
      ∃ (a : ℤ) (t : Triple), t ∈ flag f b ∧ w - a • c2 + (t + t) ∈ image f

theorem vanishes (G : CycleData) {F : Type} [Field F] {f : K₀ →+* F}
    (h : Reached F f) : ∀ w ∈ G.image f, detector w = 0 := by
  induction h with
  | base =>
    intro w hw
    exact generic_zero (G.seed w hw)
  | @extend F inst f prior b hb hn ih =>
    intro w hw
    have hindex := index_tower prior
    obtain ⟨a, t, ht, hz⟩ := G.project f prior hindex b hb w hw
    exact transfer_zero w t a (G.flag_shape f prior hindex b hb t ht) (ih _ hz)

theorem remains_anisotropic (G : CycleData) {F : Type} [Field F] {f : K₀ →+* F}
    (h : Reached F f) : Aniso (coeff f) := by
  by_contra hn
  have bad := vanishes G h point (G.isotropic f h hn)
  rw [point_four] at bad
  exact (by decide : (4 : ZMod 8) ≠ 0) bad

/-- Conditional bridge to the actual field tower. To apply this theorem, one
must still supply the geometric construction of the four fields of evidence
in CycleData. -/
theorem of_cycle_data (G : CycleData) : IsUInvariant 15 :=
  of_reached (fun _ _ _ h => remains_anisotropic G h)

end Kap15.ModEight
