import MinimalPlane
import DivisionFrame

/-! Every nonempty prefix of the minimal path costs a factor of two in
Clifford index. In particular, the first quadric must be anisotropic,
have square determinant, and carry a full Clifford frame. -/

namespace Kap15.MinimalPlane
open Index

variable {F K E : Type} [Field F] [Field K] [Field E] [CharZero F]
    {a : Fin 15 → F} {p : F →+* K} {b : Fin 16 → K} {n m : ℕ}

theorem bad_last (h : MinimalPlane n a p b)
    [Fact (∀ r : Rat14 K, r^2 ≠ rad b + 0*r)] :
    ¬ PlaneDiv 4 (fun i => algebraMap K (Quad b) (p (a i))) := by
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) p.injective
  obtain ⟨x,hx,hq⟩ := quad_splits h.aniso
  exact h.forces (Quad b) (fun ha => hx (ha x hq))

theorem drop_before (h : MinimalPlane n a p b) (j : F →+* E) {u : E →+* K}
    (path : ChartPath E K u (List.replicate m 16))
    (hm : m < n) (eq : p = u.comp j) :
    ¬ NoZeroDivisors (EvenAlg (fun i => j (a i))) := by
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) p.injective
  let : Algebra F E := j.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have := notSquare h.aniso
  have : Fact (∀ r : ChartFrac K 13, r^2 ≠ radicand (m := 13) b + 0*r) :=
    inferInstanceAs (Fact (∀ r : Rat14 K, r^2 ≠ rad b + 0*r))
  have step : ChartPath K (Quad b) (algebraMap K (Quad b)) [16] :=
    .cons (m := 13) b (anisotropic_coeff_ne_zero b h.aniso) (.nil _)
  have t : ChartPath E (Quad b) ((algebraMap K (Quad b)).comp u) (List.replicate (m+1) 16) := by
    rw [List.replicate_add]
    exact path.trans step
  intro hd
  apply h.bad_last
  rw [eq]
  exact depth_regular (a := fun i => j (a i)) (p := (algebraMap K (Quad b)).comp u)
    (h.short (m+1) hm) (fun i => (map_ne_zero j).mpr (h.start i)) hd t

theorem first (h : MinimalPlane (n+1) a p b) :
    ∃ c : Fin 16 → F, Aniso c ∧ Frame (A := EvenAlg a) (Drop.weights c) ∧
      IsSquare (∏ i, c i) ∧ ∃ (_ : Fact (∀ r : Rat14 F, r^2 ≠ rad c + 0*r))
        (u : Quad c →+* K), ChartPath (Quad c) K u (List.replicate n 16) ∧
        p = u.comp (algebraMap F (Quad c)) := by
  have hp := h.path
  rw [List.replicate_succ] at hp
  obtain ⟨E,_,j,u,hj,hu,he⟩ := ChartPath.split (ds := [16]) (es := List.replicate n 16) hp
  have hd := h.drop_before j hu (Nat.lt_succ_self n) he
  cases hj with
  | @cons _ _ _ _ _ c hc hs _ _ rest =>
    cases rest
    have : Fact (∀ r : Rat14 F, r^2 ≠ rad c + 0*r) := hs
    have hf := Drop.frame_of_drop (b := c) h.start h.division hd
    have : NoZeroDivisors (EvenAlg a) := h.division
    have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos (R := F)
      (by rw [(cliffordEven_finrank_and_center (n := 7) a h.start).2.1]; decide)
    exact ⟨c,Hilbert.frame_anisotropic hc hf,hf,Drop.square_of_frame h.start hc hf,
      inferInstance,u,hu,he⟩

end Kap15.MinimalPlane
