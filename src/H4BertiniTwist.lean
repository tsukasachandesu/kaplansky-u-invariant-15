import H4BertiniFrames

/-!
# 補助束の冪で分母を一斉に消す

各局所枠を斉次式の高い冪で掛ける。各茎で分母を消すのに十分な指数を求め、
準コンパクト性で全ての点と全ての枠に共通の指数を取る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace H4.Generic.Cycles
namespace H4.LM.Bertini
open LogModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type} (l : Line X)
    (V : ι → X.Opens) (c : ι → X) (H : ι → Rat X)
    (triv : ∀ i, V i ≤ l.chart (c i))
    (cover : ∀ z : X, ∃ j, z ∈ V j)
    (ratio : ∀ i j z, z ∈ V j → ∃ f : LocalRing z, atGeneric z f = (H i / H j).val ∧
      (IsUnit f ↔ z ∈ V i))

private def frame (l : Line X) (x : X) : Rat X := l.frame x (genericPoint X)

private theorem frame_unit (x y z : X) (hx : z ∈ l.chart x) (hy : z ∈ l.chart y) :
    UnitAt z (frame l x / frame l y) := by
  refine ⟨l.frame x z / l.frame y z,?_⟩
  have e := (coords l y z hy)
  have g := (coords l x z hx)
  rw [map_div] at e g
  rw [map_div]
  have eq := congrArg₂ (· / ·) e g
  rw [div_div_div_cancel_left,div_div_div_cancel_left] at eq
  exact eq

include triv ratio in
private theorem enough (i j : ι) (z : X) (hz : z ∈ V j) :
    ∃ n : ℕ, Reg z (frame l (c i) / frame l (c j) * (H i / H j)^n) := by
  obtain ⟨f,hf,_⟩ := ratio i j z hz
  have away (w : X) (h : w ⤳ z) (hu : IsUnit (germ h f)) :
      UnitAt w (frame l (c i) / frame l (c j)) := by
    have hw := h.mem_open (V j).isOpen hz
    obtain ⟨g,hg,eq⟩ := ratio i j w hw
    have inj : Function.Injective (atGeneric w) :=
      IsFractionRing.injective (LocalRing w) X.functionField
    have e : germ h f = g := inj ((to_generic h f).trans (hf.trans hg.symm))
    exact frame_unit l _ _ w (triv i (eq.mp (e ▸ hu))) (triv j hw)
  obtain ⟨n,a,ha⟩ := clear_power f away
  exact ⟨n,a,by rw [ha,map_pow,hf]; rfl⟩

include triv ratio cover in
private theorem uniform [CompactSpace X] (i : ι) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z, ∃ j, z ∈ V j ∧
      Reg z (frame l (c i) / frame l (c j) * (H i / H j)^n) := by
  classical
  choose j hj using (fun x => cover x)
  choose n hn using fun x => enough l V c H triv ratio i (j x) x (hj x)
  choose U hu he using fun x => (hn x).near
  let W (x : X) := U x ⊓ V (j x)
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x,hj x⟩)
  refine ⟨F.sup n,fun m hm z => ?_⟩
  obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ z))
  have h : n x ≤ m := (Finset.le_sup hx).trans hm
  obtain ⟨f,hf,_⟩ := ratio i (j x) z hz.2
  have r : Reg z (H i / H (j x)) := ⟨f,hf⟩
  refine ⟨j x,hz.2,?_⟩
  have e := (he x z hz.1).mul (r.pow (m - n x))
  rwa [mul_assoc,← pow_add,Nat.add_sub_of_le h] at e

include triv ratio cover in
theorem twist [CompactSpace X] [Fintype ι] :
    ∃ A : Line X, Generated (l.tensor A) ∧ Generated A := by
  classical
  choose j hj using (fun x => cover x)
  choose N hN using uniform l V c H triv cover ratio
  let n := Finset.univ.sup N
  let G (x : X) := H (j x) ^ n
  have un (i : ι) (z : X) (hz : z ∈ V i) : UnitAt z (H i ^ n / G z) := by
    obtain ⟨f,hf,hu⟩ := ratio i (j z) z (hj z)
    have he : UnitAt z (H i / H (j z)) := ⟨(hu.mpr hz).unit,Units.ext hf⟩
    simpa only [G,div_pow] using he.pow n
  obtain ⟨A,hA⟩ := from_ratios (fun x => V (j x)) hj G (fun x => un (j x))
  refine ⟨A,generated_of_ratios ((coords l).tensor hA) (fun i => frame l (c i) * H i ^ n)
    (fun i z => ?_) (fun z => ?_),generated_of_ratios hA (fun i => H i ^ n)
    (fun i z => ?_) (fun z => ⟨j z,un _ _ (hj z)⟩)⟩
  · obtain ⟨a,ha,hra⟩ := hN i n (Finset.le_sup (Finset.mem_univ i)) z
    have h1 := frame_unit l (c a) z z (triv a ha) (l.mem z)
    have h2 := hra.mul (reg_of_unit (h1.mul (un a z ha)))
    rw [div_pow,← mul_div_mul_comm,← mul_div_mul_comm,div_mul_div_cancel] at h2
    exact h2
  · refine ⟨j z,?_⟩
    rw [mul_div_mul_comm]
    exact (frame_unit l _ _ z (triv _ (hj z)) (l.mem z)).mul (un _ z (hj z))
  · obtain ⟨f,hf,_⟩ := ratio i (j z) z (hj z)
    have r : Reg z (H i / H (j z)) := ⟨f,hf⟩
    simpa only [G,div_pow] using r.pow n

#print axioms twist
end H4.LM.Bertini
end
