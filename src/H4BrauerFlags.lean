import H4Brauer

/-! Brauer equalities on the same two paths as the existing restriction to nine
variables. The second equality compares the scalar extensions from L and E in T. -/
namespace Kap15.H4Brauer
variable {F L E T : Type} [Field F] [Field L] [Field E] [Field T]

/-- The two comparisons are made before and after the last 10-dimensional chart.
The representatives are tensor products, with the actual field maps u, j and v. -/
def Compatible [NeZero (2 : F)] (p : F →+* L) (u : F →+* E) (v : E →+* T) (j : L →+* T)
    {a : Fin 15 → F} {c : Fin 9 → E} (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0) : Prop :=
  letI : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) u.injective
  letI : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) p.injective
  cls (extendedCSA (n := 7) u a ha) = evenClass (n := 4) c hc ∧
  cls (extendedCSA (n := 7) j (fun i => p (a i)) (fun i => (map_ne_zero p).mpr (ha i))) =
    cls (extendedCSA (n := 4) v c hc)

theorem compatible [NeZero (2 : F)] {p : F →+* L} {u : F →+* E} {v : E →+* T} {j : L →+* T}
    {a : Fin 15 → F} {c : Fin 9 → E} (ha : ∀ i, a i ≠ 0) (hc : ∀ i, c i ≠ 0)
    (s : SplitsThree (m := 8) (fun i => u (a i)) c)
    (t : SplitsThree (m := 8) (fun i => j (p (a i))) (fun i => v (c i))) :
    Compatible p u v j ha hc := by
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) u.injective
  have : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) p.injective
  have : NeZero (2 : T) := NeZero.nat_of_injective (n := 2) v.injective
  refine ⟨threeOver u ha hc s,?_⟩
  exact (threeOver j (a := fun i => p (a i)) (fun i => (map_ne_zero p).mpr (ha i))
    (fun i => (map_ne_zero v).mpr (hc i)) t).trans (baseChange (n := 4) v c hc).symm

/-- Keep the chart paths, splittings and division witness and add the equalities
for exactly the same residual form c, with no new geometric hypothesis. -/
def Restriction [NeZero (2 : F)] {a : Fin 15 → F} (ha : ∀ i, a i ≠ 0) (p : F →+* L) : Prop :=
  ∃ (E T : Type) (_ : Field E) (_ : Field T) (u : F →+* E)
    (v : E →+* T) (j : L →+* T) (c : Fin 9 → E) (hc : ∀ i, c i ≠ 0),
    ChartPath F E u [15,13,11,16,14,12] ∧ ChartPath E T v [10] ∧
    (∀ x, j (p x) = v (u x)) ∧ NoZeroDivisors (OddEven (n := 4) c) ∧
    SplitsThree (m := 8) (fun i => u (a i)) c ∧
    SplitsThree (m := 8) (fun i => j (p (a i))) (fun i => v (c i)) ∧
    Compatible p u v j ha hc

theorem restriction_iff [NeZero (2 : F)] {a : Fin 15 → F} (ha : ∀ i, a i ≠ 0) (p : F →+* L) :
    Restriction ha p ↔ RestrictionNine a p := by
  constructor
  · rintro ⟨E,T,hE,hT,u,v,j,c,hc,hu,hv,sq,hd,s,t,_⟩
    exact ⟨E,T,hE,hT,u,v,j,c,hu,hv,sq,hc,hd,s,t⟩
  · rintro ⟨E,T,hE,hT,u,v,j,c,hu,hv,sq,hc,hd,s,t⟩
    exact ⟨E,T,hE,hT,u,v,j,c,hc,hu,hv,sq,hd,s,t,compatible ha hc s t⟩

def Flags (f : K₀ →+* F) (b : Fin 16 → F) [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)] : Prop :=
  letI := charZero_stage f
  ∃ (L : Type) (_ : Field L) (g : Quad b →+* L),
    let p := g.comp (algebraMap F (Quad b))
    ChartPath (Quad b) L g [14,12,10] ∧ ChartPath F L p [16,14,12,10] ∧
    IndexBound L 3 (EvenAlg (fun i => p (coeff f i))) ∧ Restriction (coeff_ne f) p

theorem flags_iff (f : K₀ →+* F) (b : Fin 16 → F) [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)] :
    Flags f b ↔ H4Coordinates.Flags f b := by
  have := charZero_stage f
  constructor
  · rintro ⟨L,hL,g,hg,hp,hi,h⟩
    exact ⟨L,hL,g,hg,hp,hi,(restriction_iff (coeff_ne f) _).mp h⟩
  · rintro ⟨L,hL,g,hg,hp,hi,h⟩
    exact ⟨L,hL,g,hg,hp,hi,(restriction_iff (coeff_ne f) _).mpr h⟩

theorem flags {f : K₀ →+* F} (r : Reached F f) (b : Fin 16 → F) (hb : Aniso b)
    [Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t)] : Flags f b :=
  (flags_iff f b).mpr (H4Coordinates.flags r b hb)

#print axioms compatible
#print axioms restriction_iff
#print axioms flags_iff
#print axioms flags
end Kap15.H4Brauer
