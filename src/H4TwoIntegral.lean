import H4TwoCuts
import H4TwoLeibniz

/-! # 商束の作用は整数係数で交換し、余次元 5 の持ち上げは七つで足りる -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T06
open H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
open Six (space line)
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
local instance : AlgebraicGeometry.IsNoetherian space.Y := source_noetherian Gr.scalar space
private abbrev pair := totalSpace space space
local instance : AlgebraicGeometry.IsNoetherian pair.Y := source_noetherian Gr.scalar pair

variable (u v : pair.Y ⟶ space.Y)
    [Smooth u] [GeometricallyIntegral u] [IsProper u] [IsProper v]

private def asSource (hu : (u ≫ space.f) = pair.f) : Source (space.f ≫ₘ Gr.scalar) where
  Y := pair.Y
  f := u
  smooth := by rw [← Category.assoc,hu]; exact pair.smooth
  compact := by rw [← Category.assoc,hu]; exact pair.compact
  qp := by rw [← Category.assoc,hu]; exact pair.qp

private theorem twice (sq : IsPullback u v space.f space.f) (hv : (v ≫ space.f) = pair.f)
    (i j : ℕ) (z : CH Gr.fiber 0) :
    Q i (Q j z) = Cuts.down pair
      ((c₁ pair 0 (line.pull v) ^ (6+i)) ((c₁ pair 0 (line.pull u) ^ (6+j))
        (flatPull u 0 (pullB space 0 z)))) := by
  have hu := sq.w.trans hv
  have : Smooth (asSource u hu).f := inferInstanceAs (Smooth u)
  have : GeometricallyIntegral (asSource u hu).f := inferInstanceAs (GeometricallyIntegral u)
  let d := Work.T03.descend _ (asSource v hv)
  let s := properPush v d 0
  have ep (n : ℕ) (x : CH pair.Y 0) :
      (c₁ space 0 line ^ n) (s x) = s ((c₁ pair 0 (line.pull v) ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      refine (congrArg (c₁ space 0 line) ih).trans ?_
      exact (projection space.qp (asSource v hv) ((A3.projections space).source (asSource v hv))
        d 0 line _).symm
  have ef (n : ℕ) (x : CH space.Y 0) :
      flatPull u 0 ((c₁ space 0 line ^ n) x) =
        (c₁ pair 0 (line.pull u) ^ n) (flatPull u 0 x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      refine (Euler.pull_first space.qp (asSource u hu) line 0 _).trans ?_
      exact congrArg (c₁ pair 0 (line.pull u)) ih
  rw [Six.quotient_cut,Six.quotient_cut]
  let b := Work.T03.descend Gr.scalar space
  change properPush space.f b 0 ((c₁ space 0 line ^ (6+i))
    (flatPull space.f 0 (properPush space.f b 0 ((c₁ space 0 line ^ (6+j)) (pullB space 0 z))))) = _
  rw [base_change sq b d]
  change properPush space.f b 0 ((c₁ space 0 line ^ (6+i))
    (s (flatPull u 0 ((c₁ space 0 line ^ (6+j)) (pullB space 0 z))))) = _
  rw [ep,ef]
  have e : properPush (v ≫ₘ space.f) (d.comp _ _ b) 0 = Cuts.down pair := by
    simp only [hv,Cuts.down]
  exact DFunLike.congr_fun ((properPush_comp v space.f d b 0).symm.trans e) _

private theorem swap [Smooth v] [GeometricallyIntegral v]
    (sq : IsPullback u v space.f space.f) (hv : (v ≫ space.f) = pair.f)
    (i j : ℕ) (z : CH Gr.fiber 0) : Q i (Q j z) = Q j (Q i z) := by
  have h : flatPull u 0 (pullB space 0 z) = flatPull v 0 (pullB space 0 z) := by
    obtain ⟨c,rfl⟩ := cl_surj 0 z
    unfold pullB
    simp only [Fiber.flatPull_cl]
    exact congrArg (cl 0) (Work.T10.pull_square u space.f v space.f sq.w c)
  rw [twice u v sq hv,twice v u sq.flip (sq.w.trans hv),h]
  exact congrArg (Cuts.down pair) (DFunLike.congr_fun
    (((first_commute pair.qp 0 (line.pull v) (line.pull u)).pow_left (6+i)).pow_right (6+j)).eq _)

theorem quotient_commute (i j : ℕ) (z : CH Gr.fiber 0) : Q i (Q j z) = Q j (Q i z) :=
  swap (pullback.fst space.f space.f) (pullback.snd space.f space.f)
    (.of_hasPullback _ _) rfl i j z
end

theorem five_commute : FiveCommute Q :=
  fun {_ x} _ i j _ _ _ => quotient_commute i j x

theorem five_integral (x : CH Gr.fiber 0) (h : Word Q 5 x) :
    ∃ l ∈ fiveLists, x = fiberWord l := by
  exact five_partitions five_commute (fun y => ∃ l ∈ fiveLists, y = fiberWord l)
    ⟨[5],by decide,rfl⟩ ⟨[1,4],by decide,rfl⟩ ⟨[2,3],by decide,rfl⟩
    ⟨[1,1,3],by decide,rfl⟩ ⟨[1,2,2],by decide,rfl⟩
    ⟨[1,1,1,2],by decide,rfl⟩ ⟨[1,1,1,1,1],by decide,rfl⟩ x h

theorem degree_five :
    degree Gr.fiber 0 5 = AddSubgroup.closure (fiberWord '' {l | l ∈ fiveLists}) := by
  refine le_antisymm ((Work.T05.OnFiber.Projective.six_generated 5).trans ?_) ?_
  · apply (AddSubgroup.closure_le _).mpr
    intro x hx
    obtain ⟨l,hl,rfl⟩ := five_integral x hx
    exact AddSubgroup.subset_closure ⟨l,hl,rfl⟩
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,hl,rfl⟩
  have valid : ∀ a ∈ fiveLists, a.sum = 5 ∧ (∀ i ∈ a, 0 < i) := by decide
  obtain ⟨wt,pos⟩ := valid l hl
  have hw := word_list l pos
  rw [wt] at hw
  exact CommonField.Eighth.Sweeps.word_degree
    (fun j _ _ => Work.T05.Weight.shift_mem Work.T05.OnFiber.uniform
      Work.T05.OnFiber.Projective.sixChern j) hw

theorem two_onto :
    (AddSubgroup.closure {Cuts.correctedWord [2], Cuts.correctedWord [1,1]}).map
      (reduction fiberTerms).red = chow Gr.fiber 2 := by
  rw [chow_two,AddMonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
  exact congrArg AddSubgroup.closure
    (congrArg₂ (fun a b : CH Gr.fiber 8 => ({a,b} : Set _)) Cuts.two.1.2 Cuts.two.2.2)

theorem seven_onto :
    (AddSubgroup.closure (Cuts.correctedWord '' {l | l ∈ fiveLists})).map (reduction fiberTerms).red =
      chow Gr.fiber 5 := by
  apply le_antisymm
  · apply AddSubgroup.map_le_iff_le_comap.mpr
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨l,hl,rfl⟩
    exact (reduction fiberTerms).red_mem 5 (Cuts.seven l hl).1
  refine chow_five.trans (AddSubgroup.map_le_iff_le_comap.mpr ?_)
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  obtain ⟨l,hl,rfl⟩ := five_integral x hx
  exact ⟨_,AddSubgroup.subset_closure ⟨l,hl,rfl⟩,(Cuts.seven l hl).2⟩

#check quotient_commute
#check degree_five
#check two_onto
#check seven_onto
#print axioms quotient_commute
#print axioms five_commute
#print axioms degree_five
#print axioms two_onto
#print axioms seven_onto
end H4.Stacks433.Two
end
