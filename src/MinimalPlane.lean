import DepthIndex
import FirstDrop

/-! An obstruction at minimal depth survives every change of the
initial field that leaves the initial even Clifford algebra a division
algebra. -/

namespace Kap15
open Index
variable {F K E T : Type} [Field F] [Field K] [Field E] [Field T]
    {a : Fin 15 → F} {p : F →+* K} {n : ℕ} {b : Fin 16 → K}

theorem last_forces [CharZero F] (h : ChartPath F K p [16])
    (bad : ¬ PlaneDiv 4 (fun i => p (a i))) :
    ∃ b : Fin 16 → F, (∀ i, b i ≠ 0) ∧ ForcesPlane a b := by
  cases h with
  | cons c hc rest =>
    cases rest
    refine ⟨c,hc,?_⟩
    intro L _ _ hL h4
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    exact bad (PlaneDiv.specializes (a := a) (Place.quad_place_ne (m := 13) hc hL) h4)

structure MinimalPlane (n : ℕ) (a : Fin 15 → F) (p : F →+* K) (b : Fin 16 → K) : Prop where
  start : ∀ i, a i ≠ 0
  division : NoZeroDivisors (EvenAlg a)
  path : ChartPath F K p (List.replicate n 16)
  aniso : Aniso b
  forces : ForcesPlane (fun i => p (a i)) b
  short : ∀ k ≤ n, ¬ BadDepth k

theorem BadDepth.minimal (h : BadDepth (n+1)) (hn : ∀ k ≤ n, ¬BadDepth k) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (a : Fin 15 → F)
      (K : Type) (_ : Field K) (p : F →+* K) (b : Fin 16 → K), MinimalPlane n a p b := by
  obtain ⟨F,_,_,a,L,_,r,ha,hd,path,hbad⟩ := h
  rw [List.replicate_add] at path
  obtain ⟨K,_,p,t,hp,ht,rfl⟩ := ChartPath.split (ds := List.replicate n 16)
    (es := [16]) path
  let : Algebra F K := p.toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨b,_,hf⟩ := last_forces (a := fun i => p (a i)) ht hbad
  have hb : Aniso b := by
    by_contra he
    apply hf K he
    exact depth_regular (a := a) (p := p) (hn n le_rfl) ha hd hp
  exact ⟨F,inferInstance,inferInstance,a,K,inferInstance,p,b,ha,hd,hp,hb,hf,hn⟩

theorem FirstLoss.minimal_plane (h : FirstLoss) :
    ∃ (n : ℕ) (F : Type) (_ : Field F) (_ : CharZero F) (a : Fin 15 → F)
      (K : Type) (_ : Field K) (p : F →+* K) (b : Fin 16 → K),
      0 < n ∧ MinimalPlane n a p b := by
  classical
  have e := h.bad_depth
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find e ≠ 0 from
    Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (Nat.find_spec e).lower))
  have hb := Nat.find_spec e
  rw [hn] at hb
  obtain ⟨F,_,_,a,K,_,p,b,hb'⟩ := hb.minimal fun k hk =>
    Nat.find_min e (show k < Nat.find e by omega)
  exact ⟨n,F,inferInstance,inferInstance,a,K,inferInstance,p,b,
    by have := hb.lower;omega,hb'⟩

namespace MinimalPlane

theorem remains (h : MinimalPlane n a p b)
    [CharZero E] (j : F →+* E) (u : K →+* T) {v : E →+* T}
    (hd : NoZeroDivisors (EvenAlg (fun i => j (a i))))
    (hs : ChartPath E T v (List.replicate n 16))
    (hc : ∀ c, u (p c) = v (j c)) : Aniso (fun i => u (b i)) := by
  let : Algebra K T := u.toAlgebra
  by_contra hi
  apply h.forces T hi
  change PlaneDiv 4 (fun i => u (p (a i)))
  simp only [hc]
  exact depth_regular (h.short n le_rfl) (fun i => (map_ne_zero j).mpr (h.start i)) hd hs

theorem lift (h : MinimalPlane n a p b) [CharZero E] (j : F →+* E)
    (hd : NoZeroDivisors (EvenAlg (fun i => j (a i)))) :
    ∃ (T : Type) (_ : Field T) (u : K →+* T) (v : E →+* T),
      ChartPath E T v (List.replicate n 16) ∧
      (∀ c, u (p c) = v (j c)) ∧ Aniso (fun i => u (b i)) := by
  obtain ⟨L,_,u,v,hs,hc⟩ := h.path.base_change j
  exact ⟨L,inferInstance,u,v,hs,hc,h.remains j u hd hs hc⟩

theorem four [CharZero F] (h : MinimalPlane n a p b) :
    PlaneDiv 4 (fun i => p (a i)) :=
  depth_regular (h.short n le_rfl) h.start h.division h.path

end MinimalPlane
end Kap15
