import Tower
import Mathlib

/-! Fair enumeration of forms at all stages of a tower of countable fields. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.even.lean (via LTS Wiki)
namespace Kap15
open KaplanskyUInvariant QuadraticForm QuadraticMap

theorem isGreatest_directLimit (n : ℕ) (G : ℕ → Type) [∀ i, Field (G i)]
    (trans : ∀ i j, i ≤ j → G i →+* G j) [DirectedSystem G (fun i j h => trans i j h)]
    (a : Fin n → G 0) [NeZero (2 : G 0)]
    (anis : ∀ (i : ℕ) (x : Fin n → G i), (∑ r, trans 0 i (Nat.zero_le i) (a r) * x r^2) = 0 → x = 0)
    (split : ∀ (i : ℕ) (w : Fin (n+1) → G i), ∃ (m : ℕ) (him : i ≤ m) (v : Fin (n+1) → G m),
      v ≠ 0 ∧ (∑ r, trans i m him (w r) * v r^2) = 0) :
    IsGreatest (anisotropicDims (DirectLimit G trans)) n := by
  let K := DirectLimit G trans
  let of : ∀ i, G i →+* K := fun i => DirectLimit.Ring.of G trans i
  have : NeZero (2 : K) := ⟨fun hz => NeZero.ne (2 : G 0) ((of 0).injective (by simpa only [map_ofNat,map_zero] using hz : of 0 2=of 0 0))⟩
  have compat {i j : ℕ} (h : i ≤ j) (u : G i) : of j (trans i j h u) = of i u :=
    DirectLimit.Ring.of_f (G := G) (f := trans) h u
  have lift {ι : Type} [Fintype ι] (u : ι → K) : ∃ (i : ℕ) (v : ι → G i), ∀ r, of i (v r) = u r := by
    choose j v h using fun r => DirectLimit.exists_eq_mk trans (u r)
    let i := Finset.univ.sup j
    refine ⟨i, fun r => trans (j r) i (Finset.le_sup (Finset.mem_univ r)) (v r), ?_⟩
    intro r
    change DirectLimit.Ring.of G trans i _ = u r
    rw [DirectLimit.Ring.of_f]
    exact (h r).symm
  change IsGreatest (anisotropicDims K) n
  constructor
  · refine mem_anisotropicDims_iff.mpr ⟨weightedSumSquares K (fun s => of 0 (a s)), ?_⟩
    intro u hu
    obtain ⟨i, v, hv⟩ := lift u
    have hz : (∑ r, trans 0 i (Nat.zero_le i) (a r) * v r^2)=0 := by
      apply (of i).injective
      rw [map_sum, map_zero]
      simpa only [map_mul, map_pow, compat, ← hv, weightedSumSquares_apply,
        smul_eq_mul, _root_.sq] using hu
    have hzero := anis i v hz
    funext r
    simp [← hv r, hzero]
  · have upper (w : Fin (n+1) → K) : ∃ v : Fin (n+1) → K, v ≠ 0 ∧ (∑ r, w r*v r^2)=0 := by
      obtain ⟨i, wi, hwi⟩ := lift w
      obtain ⟨m, him, v, nv, iso⟩ := split i wi
      refine ⟨fun r => of m (v r), ?_, ?_⟩
      · intro zero
        apply nv
        funext r
        apply (of m).injective
        simpa using congr_fun zero r
      · have mapped := congrArg (of m) iso
        simp only [map_sum, map_zero, map_mul, map_pow] at mapped
        simpa only [compat, ← hwi] using mapped
    intro s hs
    by_contra h
    exact not_mem_anisotropicDims_of_ge upper (by omega : n+1 ≤ s) hs

/-- The official `IsUInvariant` proposition follows with the direct limit itself as witness. -/
theorem isUInvariant_of_tower (n : ℕ) (G : ℕ → Type) [∀ i, Field (G i)]
    (trans : ∀ i j, i ≤ j → G i →+* G j) [DirectedSystem G (fun i j h => trans i j h)]
    (a : Fin n → G 0) [NeZero (2 : G 0)]
    (anis : ∀ (i : ℕ) (x : Fin n → G i), (∑ r, trans 0 i (Nat.zero_le i) (a r) * x r^2)=0 → x=0)
    (split : ∀ (i : ℕ) (w : Fin (n+1) → G i), ∃ (m : ℕ) (him : i ≤ m) (v : Fin (n+1) → G m),
      v ≠ 0 ∧ (∑ r, trans i m him (w r) * v r^2)=0) : IsUInvariant n := by
  let K := DirectLimit G trans
  let e := DirectLimit.Ring.of G trans 0
  have two : NeZero (2 : K) := ⟨fun hz => NeZero.ne (2 : G 0) (e.injective (by simpa only [map_ofNat,map_zero] using hz : e 2 = e 0))⟩
  exact ⟨K, inferInstance, two, isGreatest_directLimit n G trans a anis split⟩

end Kap15

namespace Kap15.Schedule

structure Stage (K : Type) [Field K] (n : ℕ)
    (Good : ∀ (F : Type) [Field F], (K →+* F) → Prop) where
  F : Type
  [field : Field F]
  [countable : Countable F]
  base : K →+* F
  good : Good F base
  todo : ℕ → Fin (n + 1) → F

variable {K : Type} [Field K] {n : ℕ} {Good : ∀ (F : Type) [Field F], (K →+* F) → Prop}

instance (s : Stage K n Good) : Field s.F := s.field
instance (s : Stage K n Good) : Countable s.F := s.countable

noncomputable def enumerate (F : Type) [Field F] [Countable F] (n : ℕ) :
    ℕ → Fin (n+1) → F := by
  classical
  let _ := Encodable.ofCountable (Fin (n+1) → F)
  exact fun j => (Encodable.decode j).getD 0

theorem enumerate_surjective (F : Type) [Field F] [Countable F] (n : ℕ) :
    Function.Surjective (enumerate F n) := by
  classical
  let _ := Encodable.ofCountable (Fin (n+1) → F)
  intro w
  exact ⟨Encodable.encode w, by simp [enumerate]⟩

end Kap15.Schedule


namespace Kap15.Schedule
variable (F : ℕ → Type) [∀ i, Field (F i)] (g : ∀ i, F i →+* F (i+1))

def transition (i j : ℕ) (h : i ≤ j) : F i →+* F j :=
  Nat.leRecOn (C := fun k => F i →+* F k) h (fun {k} f => (g k).comp f) (RingHom.id (F i))

theorem transition_self (i : ℕ) : transition F g i i le_rfl = RingHom.id (F i) :=
  Nat.leRecOn_self _

theorem transition_succ {i j : ℕ} (h : i ≤ j) :
    transition F g i (j+1) (Nat.le_succ_of_le h) = (g j).comp (transition F g i j h) :=
  Nat.leRecOn_succ h _

theorem transition_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (transition F g j k hjk).comp (transition F g i j hij) =
      transition F g i k (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => rw [transition_self, RingHom.id_comp]
  | succ m hm ih =>
    rw [transition_succ F g hm, transition_succ F g (hij.trans hm), RingHom.comp_assoc, ih]

theorem transition_directed :
    DirectedSystem F (fun i j h => transition F g i j h) where
  map_self := fun i x => DFunLike.congr_fun (transition_self F g i) x
  map_map := fun _ _ _ hij hjk x => DFunLike.congr_fun (transition_comp F g hij hjk) x

end Kap15.Schedule


namespace Kap15.Schedule
variable {K : Type} [Field K] {n : ℕ} {Good : ∀ (F : Type) [Field F], (K →+* F) → Prop}

/-- At time t split the form designated by the queue. At the next stage,
insert its newly enumerated forms and carry each earlier request forward. -/
structure Successor (s : Stage K n Good) (t : ℕ) where
  dest : Stage K n Good
  map : s.F →+* dest.F
  link : dest.base = map.comp s.base
  split : ∃ v : Fin (n+1) → dest.F, v ≠ 0 ∧ ∑ i, map (s.todo t i) * v i ^ 2 = 0
  queue : ∀ q, dest.todo q = if (Nat.unpair q).1 = t+1 then enumerate dest.F n (Nat.unpair q).2
    else fun i => map (s.todo q i)

theorem successor_exists (advance : ∀ (F : Type) [Field F] [Countable F] (f : K →+* F),
    Good F f → ∀ w : Fin (n+1) → F,
      ∃ (L : Type) (_ : Field L) (_ : Countable L) (g : F →+* L),
        Good L (g.comp f) ∧ ∃ v : Fin (n+1) → L, v ≠ 0 ∧ ∑ i, g (w i) * v i^2 = 0)
    (s : Stage K n Good) (t : ℕ) : Nonempty (Successor s t) := by
  classical
  obtain ⟨L, fieldL, countL, g, good, point⟩ := advance s.F s.base s.good (s.todo t)
  let dest : Stage K n Good := {
    F := L, field := fieldL, countable := countL, base := g.comp s.base, good := good
    todo := fun q => if (Nat.unpair q).1 = t+1 then enumerate L n (Nat.unpair q).2
      else fun i => g (s.todo q i) }
  exact ⟨⟨dest,g,rfl,point,fun _ => rfl⟩⟩

/-- Enumerate all finite forms over all stages by pairing the stage number and
the index of the form there. Each request is split by its assigned time. -/
theorem scheduled_tower [Countable K] (initial : Good K (RingHom.id K))
    (next : ∀ (s : Stage K n Good) (t : ℕ), Nonempty (Successor s t)) :
    ∃ (G : ℕ → Type) (_ : ∀ i, Field (G i))
      (trans : ∀ i j, i ≤ j → G i →+* G j)
      (_ : DirectedSystem G (fun i j h => trans i j h)) (base : ∀ i, K →+* G i),
      (∀ i, Good (G i) (base i)) ∧
      (∀ i j (h : i ≤ j), (trans i j h).comp (base i) = base j) ∧
      ∀ (i : ℕ) (w : Fin (n+1) → G i), ∃ (m : ℕ) (h : i ≤ m) (v : Fin (n+1) → G m),
        v ≠ 0 ∧ ∑ r, trans i m h (w r) * v r ^ 2 = 0 := by
  classical
  let start : Stage K n Good := {
    F := K, base := RingHom.id K, good := initial
    todo := fun q => enumerate K n (Nat.unpair q).2 }
  let step (s : Stage K n Good) (t : ℕ) := Classical.choice (next s t)
  let S (t : ℕ) : Stage K n Good := Nat.rec start (fun i s => (step s i).dest) t
  let G (t : ℕ) := (S t).F
  let fieldG : ∀ i, Field (G i) := fun i => (S i).field
  let g (t : ℕ) : @RingHom (G t) (G (t+1)) (fieldG t).toNonAssocSemiring (fieldG (t+1)).toNonAssocSemiring := (step (S t) t).map
  let trans := @transition G fieldG g
  let base (i : ℕ) : @RingHom K (G i) inferInstance (fieldG i).toNonAssocSemiring := (S i).base
  have link (i : ℕ) : base (i+1) = (g i).comp (base i) := (step (S i) i).link
  refine ⟨G,fieldG,trans,@transition_directed G fieldG g,base,fun i => (S i).good,?_,?_⟩
  · intro i j h
    induction j, h using Nat.le_induction with
    | base => exact (congrArg (fun f : @RingHom (G i) (G i) (fieldG i).toNonAssocSemiring (fieldG i).toNonAssocSemiring => f.comp (base i)) (@transition_self G fieldG g i)).trans (RingHom.id_comp _)
    | succ k hk ih =>
      exact (show (trans i (k+1) _).comp (base i) = (g k).comp (base k) by
        rw [show trans i (k+1) _ = (g k).comp (trans i k hk) from @transition_succ G fieldG g _ _ hk, RingHom.comp_assoc, ih]).trans (link k).symm
  · intro i w
    obtain ⟨j, hj⟩ := @enumerate_surjective (G i) (fieldG i) (S i).countable n w
    let q := Nat.pair i j
    have key : Nat.unpair q = (i,j) := Nat.unpair_pair i j
    have first : (S i).todo q = w := by
      cases i with
      | zero =>
        change enumerate K n (Nat.unpair q).2 = w
        rw [key]
        exact hj
      | succ k =>
        rw [show (S (k+1)).todo q = _ from (step (S k) k).queue q]
        simpa only [key, if_true] using hj
    have propagate (k : ℕ) (hk : i ≤ k) :
        (S k).todo q = fun l => trans i k hk (w l) := by
      induction k, hk using Nat.le_induction with
      | base => simpa only [trans, transition_self, RingHom.id_apply] using first
      | succ k hk ih =>
        rw [show (S (k+1)).todo q = _ from (step (S k) k).queue q]
        simp only [key, if_neg (show i ≠ k+1 by omega)]
        funext l
        rw [ih]
        exact (DFunLike.congr_fun (@transition_succ G fieldG g _ _ hk) (w l)).symm
    have hiq : i ≤ q := Nat.left_le_pair i j
    obtain ⟨v, nonzero, point⟩ := (step (S q) q).split
    refine ⟨q+1, Nat.le_succ_of_le hiq, v, nonzero, ?_⟩
    rw [propagate q hiq] at point
    simpa only [trans, @transition_succ G fieldG g _ _ hiq, RingHom.comp_apply, g] using point

end Kap15.Schedule
