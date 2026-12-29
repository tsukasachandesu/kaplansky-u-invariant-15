import H4Work05Moments

/-!
# 無限遠の旗を段ごとの超平面切断から持ち上げる

各閉部分の一般点上で旗を選ぶ。旗全体を基底上の部分束として延長する
必要はない。最初の無限遠の切断とその後の 5 回の切断で全ての列を作る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Frame
namespace H4.Work.T05.Infinity
open H4.Generic.Cycles.Product H4.Generic.Cycles.Low
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
variable {X B E D : Scheme.{0}} (b : B ⟶ X) [IsClosedImmersion b] (p : B ⟶ E)
  (L : CH E 0 →+ CH X 0) (H : AddMonoid.End (CH X 0))
  [IsIntegral D] (i : D ⟶ E) [IsClosedImmersion i]

abbrev intoClosure := (closedPush b 0).comp (closedPush (pullback.snd i p) 0)

/-- α は無限遠に移した最初の切断。残る各切断は一般点で隣の線形空間を与える。 -/
structure Slices where
  y : Fin 6 → fiber i p
  cells : Cells (fiber i p) (Set.range y) 6
  α : CH (total i p) 0
  cap : AddMonoid.End (CH (total i p) 0)
  first : intoClosure b p i α = H (L (prime 0 (i (genericPoint D))))
  generic : resCH i p 0 α = prime 0 (y 0)
  closed : ∀ v, intoClosure b p i (cap v) = H (intoClosure b p i v)
  step : ∀ (j : Fin 5) v, resCH i p 0 v = prime 0 (y j.castSucc) →
    resCH i p 0 (cap v) = prime 0 (y j.succ)

variable {b p L H i}

theorem Slices.power (s : Slices b p L H i) (n : ℕ) (hn : n < 6) :
    let v := (s.cap ^ n) s.α
    resCH i p 0 v = prime 0 (s.y ⟨n,hn⟩) ∧
    intoClosure b p i v = (H ^ (n+1)) (L (prime 0 (i (genericPoint D)))) := by
  induction n with
  | zero =>
    simp only [pow_zero,AddMonoid.End.one_apply,Nat.zero_add,pow_one]
    exact ⟨s.generic,s.first⟩
  | succ n ih =>
    obtain ⟨e,f⟩ := ih (by omega)
    dsimp only
    rw [pow_succ' s.cap,pow_succ' H (n+1)]
    refine ⟨s.step ⟨n,by omega⟩ _ e,?_⟩
    change intoClosure b p i (s.cap ((s.cap ^ n) s.α)) = H _
    rw [s.closed,f]

theorem flags_of_slices
    (h : ∀ {T : Scheme.{0}} [IsIntegral T] (j : T ⟶ E) [IsClosedImmersion j],
      Nonempty (Slices b p L H j)) : Flags b p L H := by
  intro T _ j _
  obtain ⟨s⟩ := h j
  refine ⟨Set.range s.y,s.cells,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨g,e⟩ := s.power n.val n.isLt
  obtain ⟨c,hc⟩ := cl_surj 0 ((s.cap ^ n.val) s.α)
  rw [← hc] at g e
  exact ⟨c,g,n.val+1,Nat.succ_pos _,n.isLt,prime 0 (j (genericPoint T)),e⟩

#print axioms flags_of_slices
end H4.Work.T05.Infinity
end
