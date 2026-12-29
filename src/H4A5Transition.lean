import H4A5Linear

/-! # A5　法方向の一次式と超平面直線の枠変換 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000


open H4.Generic Hironaka Topology IsLocalRing
namespace Conormal
variable {k : Type} [Field k] {n m : ℕ}

variable {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} {W : Source p}
    {l : Line W.Y} {c : Component p W} {t : (frames l).Section}
    (ht : Good c t)

include ht in
theorem residue_change {C : CommRingCat.{0}} [IsLocalRing C] {x : W.Y} {y : c.D.Y}
    (e : x = c.i y) (α : LocalRing x →+* C) [IsLocalHom α]
    (v : Vec (W:=W) x α) (j r : c.D.Y)
    (hj : x ∈ l.chart (c.i j)) (hr : x ∈ l.chart (c.i r)) :
    residue C (value v _ (t.coord (c.i j)) hj) =
      residue C (α (l.frame (c.i r) x / l.frame (c.i j) x).val) *
        residue C (value v _ (t.coord (c.i r)) hr) := by
  subst x
  have := c.closed
  let β := (c.i.stalkMap y).hom
  let φ := (residue C).comp α
  have le : RingHom.ker β ≤ RingHom.ker φ := by
    intro a ha
    rw [RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff,mem_maximalIdeal]
    change ¬ IsUnit (α a)
    rw [isUnit_map_iff]
    exact fun h => (h.map β).ne_zero (RingHom.mem_ker.mp ha)
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp (c.i.stalkMap_surjective y)
  let θ := β.liftOfRightInverse s hs ⟨φ,le⟩
  have eq (a : LocalRing (c.i y)) : θ (β a) = residue C (α a) :=
    DFunLike.congr_fun (β.liftOfRightInverse_comp s hs ⟨φ,le⟩) a
  have sq (O : W.Y.Opens) (b : Γ(W.Y,O)) (h h' : c.i y ∈ O) :
      residue C (α (W.Y.presheaf.germ O _ h b)) =
        θ (c.D.Y.presheaf.germ (c.i ⁻¹ᵁ O) _ h' (c.i.app O b)) := by
    rw [← c.i.germ_stalkMap_apply]
    exact (eq _).symm
  have a := change_at (C:=C) (K:=CommRingCat.of (ResidueField C)) (α:=α) (y:=y)
    t ht v (residue C) θ rfl sq j r hj hr
  have tr : ((l.pull c.i).frame r y / (l.pull c.i).frame j y).val =
      β (l.frame (c.i r) (c.i y) / l.frame (c.i j) (c.i y)).val :=
    congrArg Units.val (map_div (Units.map β.toMonoidHom) _ _).symm
  rw [tr,eq] at a
  exact a

variable (M : Models p)

/-- 正則な局所表示は超平面直線の局所枠で割って得る。 -/
def coord (t : (frames l).Section) (j : c.D.Y) (z : (M W).1.space.Y)
    (hz : (M W).1.space.f z ∈ l.chart (c.i j)) : LocalRing z :=
  linear (c:=c) M t j z hz * (((M W).1.hyperplane.frame z z)⁻¹).val

theorem coord_germ {x z : (M W).1.space.Y} (h : x ⤳ z) (j : c.D.Y)
    (hz : (M W).1.space.f z ∈ l.chart (c.i j))
    (hx : (M W).1.space.f x ∈ l.chart (c.i j)) :
    germ h (coord (c:=c) M t j z hz) = linear (c:=c) M t j x hx *
      (((M W).1.hyperplane.frame z x)⁻¹).val := by
  obtain ⟨O,ho,e,b,hb⟩ := (M W).1.quotient.localForm _ (t.coord (c.i j)) z hz
  exact (congrArg (germ h) (hb z ho).symm).trans ((germ_of_section h ho b).trans (hb x _))

private theorem factors {C : Type} [CommRing C] (u v a b : Cˣ) (d : C) :
    (a / b).val * d * (v⁻¹).val =
      ((u * a) / (v * b)).val * (d * (u⁻¹).val) := by
  rw [mul_div_mul_comm,Units.val_mul,div_eq_mul_inv u,Units.val_mul]
  calc
    _ = (a / b).val * d * (v⁻¹).val * (u.val * (u⁻¹).val) := by rw [Units.mul_inv,mul_one]
    _ = _ := by ring

include ht in
theorem compatible {x z : (M W).1.space.Y} (h : x ⤳ z) (j y : c.D.Y)
    (ex : (M W).1.space.f x = c.i y) (ez : (M W).1.space.f z = c.i j)
    (hz : (M W).1.space.f z ∈ l.chart (c.i j))
    (hx : (M W).1.space.f x ∈ l.chart (c.i y)) :
    germ h (coord (c:=c) M t j z hz) -
      (frames ((M W).1.hyperplane.tensor (l.pull (M W).1.space.f))).ratioGerm h *
        coord (c:=c) M t y x hx ∈ maximalIdeal (LocalRing x) := by
  let A := (M W).1
  have h' : A.space.f x ∈ l.chart (c.i j) :=
    (h.map A.space.f.continuous).mem_open (l.chart (c.i j)).isOpen hz
  have e := residue_change (C:=LocalRing x) ht ex
    ((A.space.f ≫ₘ 𝟙 W.Y).stalkMap x).hom (A.quotient.d x) j y h' hx
  let L := l.pull A.space.f
  have tr : (L.frame x x / L.frame z x).val =
      ((A.space.f ≫ₘ 𝟙 W.Y).stalkMap x).hom
        (l.frame (c.i y) (A.space.f x) / l.frame (c.i j) (A.space.f x)).val := by
    rw [Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_id]
    have g : (L.frame x x / L.frame z x).val = (A.space.f.stalkMap x).hom
        (l.frame (A.space.f x) (A.space.f x) / l.frame (A.space.f z) (A.space.f x)).val :=
      congrArg Units.val (map_div (Units.map (A.space.f.stalkMap x).hom.toMonoidHom) _ _).symm
    rw [g]
    simp only [← ex,← ez]
    rfl
  have rel : residue _ (linear (c:=c) M t j x h') =
      residue _ ((L.frame x x / L.frame z x).val * linear (c:=c) M t y x hx) := by
    rw [map_mul,tr]
    exact e
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,coord_germ M h j hz h',Work.T06.ratio,
    map_mul,rel,← map_mul]
  exact congrArg (residue _) (factors (A.hyperplane.frame x x) (A.hyperplane.frame z x)
    (L.frame x x) (L.frame z x) (linear (c:=c) M t y x hx))

#print axioms compatible

end Conormal
end H4.Stacks433.A5
end
