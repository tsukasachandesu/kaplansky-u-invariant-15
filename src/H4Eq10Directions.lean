import H4Eq10Solve

/-! # 平面と比較点の全ての一次微分方向を同じ 51 変数で実現する -/
noncomputable section
open Kap15 H4.Stacks433.TowerDelta
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
variable {k R S : Type} [Field k] [CommRing R] [CommRing S]
open Transverse TrivSqZeroExt H4.LM.Bertini

def line (a : Axis → R) (c : Fin 3 → R) (l : Fin 3) :=
  a (ax l.succ) - c l * a (ax 0)

def planeRows (d : Fin 8 → k) (j : Fin 4) : LinearRows k Axis Param Short where
  run u a t := short (u ∘ d) a t j
  map u f a t l := congrFun (move_map u (f ∘ d) a t) (keep j l)
  scale _ _ _ _ _ := move_scale ..

def compareRows (d : Fin 8 → k) : LinearRows k Axis Param Compare where
  run u a t := Sum.elim (short (u ∘ d) a t 0) (line a (cAt t))
  map u f a t l := by
    rcases l with l|l
    · exact congrFun (move_map u (f ∘ d) a t) (keep 0 l)
    · simp [line,cAt]
  scale f a t r l := by
    rcases l with l|l
    · exact move_scale (f ∘ d) a t r (keep 0 l)
    · simp only [Sum.elim_inr,line,sub_mul,mul_assoc]

theorem perturb (d : Fin 8 → k) (a : Axis → k) (j : Fin 4)
    (hj : a (ax j) = 1) (t : Param → k) (v : Short → k) (c : Fin 3 → k) :
    let u := inlHom k k
    ∃ x : Param → Dual k, (∀ l, (x l).fst = t l) ∧
      (∀ l, (short (u ∘ d) (u ∘ a) x j l).snd = v l) ∧
      ∀ l, (cAt x l).snd = c l := by
  let u := inlHom k k
  let w (l : Short) : Dual k := ⟨short d a t j l, v l⟩
  let C (l : Fin 3) : Dual k := ⟨cAt t l, c l⟩
  obtain ⟨x,fixc,hc,hw⟩ := solve (u ∘ d) (u ∘ a) (u ∘ t) j
    (by rw [Function.comp_apply,hj,map_one]) w C
  refine ⟨x,?_,fun l => by rw [hw]; rfl,fun l => by rw [hc]; rfl⟩
  let f := (fstHom k k k).toRingHom
  suffices f ∘ x = t from congrFun this
  apply unique d a j hj
  · exact ⟨fun i hi => funext fun l => congrArg f (congrFun (fixc.1 i hi) l),
      fun i l h => congrArg f (fixc.2 i l h)⟩
  · exact funext fun l => congrArg f (congrFun hc l)
  funext l
  have hz := congrArg f (congrFun hw l)
  have eq := congrFun (move_map f (u ∘ d) (u ∘ a) x) (keep j l)
  exact eq.symm.trans hz

theorem full_plane (d : Fin 8 → k) (j : Fin 4) : (planeRows d j).full (ax j) := by
  intro J _ f a ha t _ c
  obtain ⟨x,hx,hv,_⟩ := perturb (f ∘ d) a j ha t c 0
  exact ⟨x,hx,hv⟩

theorem full_compare (d : Fin 8 → k) : (compareRows d).full (ax 0) := by
  intro J _ f a ha t _ c
  obtain ⟨x,hx,hv,hc⟩ := perturb (f ∘ d) a 0 ha t (c ∘ Sum.inl) (fun l => -c (.inr l))
  refine ⟨x,hx,?_⟩
  rintro (l|l)
  · exact hv l
  change (line ((inlHom J J) ∘ a) (cAt x) l).snd = _
  rw [line,Function.comp_apply,Function.comp_apply,ha,map_one,mul_one,snd_sub,hc]
  simp

#print axioms full_plane
#print axioms full_compare
end H4.Stacks433.Eq10
end
