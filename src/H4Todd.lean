import H4Cycles
import Mathlib.Tactic.Ring

/-!
# g = 3 の補正特性類

c i は仮想束 T_f = T_Y − f* T_P の Chern 類（またはその cap 作用）。
e₂(xᵢ³) を用い、標数 8 の環でも 2 による除法を行わない。
作用素については積の順序を固定するので、Chow 群全体の環構造は不要。
-/
noncomputable section
namespace H4.LM.Todd

section Polynomial
variable {R S : Type*} [Ring R] [Ring S]

def s3 (c : ℕ → R) : R := c 1 ^ 3 - 3 * c 1 * c 2 + 3 * c 3

def pairCubes (c : ℕ → R) : R :=
  c 2 ^ 3 - 3 * c 1 * c 2 * c 3 + 3 * c 3 ^ 2 +
    3 * c 1 ^ 2 * c 4 - 3 * c 2 * c 4 - 3 * c 1 * c 5 + 3 * c 6

def t (c : ℕ → R) : R := -s3 c
def t2 (c : ℕ → R) : R := 7 * pairCubes c - 3 * s3 c ^ 2

theorem map_t (f : R →+* S) (c : ℕ → R) :
    f (t c) = t (fun i => f (c i)) := by simp [t,s3,map_ofNat]

theorem map_t2 (f : R →+* S) (c : ℕ → R) :
    f (t2 c) = t2 (fun i => f (c i)) := by simp [t2,pairCubes,s3,map_ofNat]
end Polynomial

section Newton
variable {R : Type*} [CommRing R]

/-- 直線束を足す Whitney 公式。 -/
def appendRoot (c : ℕ → R) (x : R) (i : ℕ) : R :=
  match i with
  | 0 => 1
  | n+1 => c (n+1) + x * c n

theorem add_root (c : ℕ → R) (hc : c 0 = 1) (x : R) :
    t (appendRoot c x) = t c - x^3 ∧
    t2 (appendRoot c x) = t2 c - t c * x^3 - 3 * x^6 := by
  have a : s3 (appendRoot c x) = s3 c + x^3 := by
    simp only [s3,appendRoot,hc]
    ring
  have b : pairCubes (appendRoot c x) = pairCubes c + s3 c * x^3 := by
    simp only [pairCubes,appendRoot,hc,s3]
    ring
  unfold t t2
  rw [a,b]
  constructor <;> ring

/-- Newton の漸化式で得る第六冪和。 -/
def s6 (c : ℕ → R) : R :=
  let p2 := c 1 ^ 2 - 2 * c 2
  let p4 := c 1 * s3 c - c 2 * p2 + c 3 * c 1 - 4 * c 4
  let p5 := c 1 * p4 - c 2 * s3 c + c 3 * p2 - c 4 * c 1 + 5 * c 5
  c 1 * p5 - c 2 * p4 + c 3 * s3 c - c 4 * p2 + c 5 * c 1 - 6 * c 6

theorem twice_t2 (c : ℕ → R) : 2 * t2 c = s3 c ^ 2 - 7 * s6 c := by
  simp only [s6,t2,pairCubes,s3]
  ring

end Newton

section Actions
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- 制限と可換な作用素対は部分環をなす。 -/
def compatibleOps (r : A →+ B) : Subring (AddMonoid.End A × AddMonoid.End B) where
  carrier := {u | ∀ z, r (u.1 z) = u.2 (r z)}
  zero_mem' := by intro z; exact map_zero r
  one_mem' := by intro z; rfl
  add_mem' := by
    intro x y hx hy z
    change r (x.1 z + y.1 z) = x.2 (r z) + y.2 (r z)
    rw [map_add,hx z,hy z]
  neg_mem' := by
    intro x hx z
    change r (-x.1 z) = -x.2 (r z)
    rw [map_neg,hx z]
  mul_mem' := by
    intro x y hx hy z
    change r (x.1 (y.1 z)) = x.2 (y.2 (r z))
    rw [hx (y.1 z),hy z]

theorem commute (r : A →+ B) (a : ℕ → AddMonoid.End A) (b : ℕ → AddMonoid.End B)
    (h : ∀ i z, r (a i z) = b i (r z)) (z : A) :
    r (t a z) = t b (r z) ∧ r (t2 a z) = t2 b (r z) := by
  let D := compatibleOps r
  let c : ℕ → D := fun i => ⟨(a i,b i),h i⟩
  let f := (RingHom.fst (AddMonoid.End A) (AddMonoid.End B)).comp D.subtype
  let g := (RingHom.snd (AddMonoid.End A) (AddMonoid.End B)).comp D.subtype
  have eq : ∀ u : D, r (f u z) = g u (r z) := fun u => u.property z
  have e := eq (t c)
  have e' := eq (t2 c)
  rw [map_t,map_t] at e
  rw [map_t2,map_t2] at e'
  exact ⟨e,e'⟩
end Actions

#print axioms add_root
#print axioms twice_t2
#print axioms commute
end H4.LM.Todd
end
