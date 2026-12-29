import H4EulerRestrict
import H4TwoFactors

/-! # 通常の Gr の作用、一般ファイバーの商束、余次元成分の比較 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.Two.Universal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField.Eighth H4.Generic.Cycles.Frame
open H4.Stacks433.B.TwoGeneration (Q)
open H4.Work.T09 H4.Work.T09.GrNumbers H4.Work.T09.Direct

section
variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P]
  (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [CompactSpace P]

/-- Stacks の次元別作用は整数係数でも H4 の余次元を i だけ上げる。 -/
theorem act_degree (a : Series p) (m : ℤ) (i : ℕ) {n : ℕ} {x : CH P m}
    (hx : x ∈ degree P m n) :
    A3.act p m a i x ∈ degree P m (n+i) := by
  obtain ⟨z,hz,rfl⟩ := hx
  apply Low.of_primes ((degree P m (n+i)).comap (A3.act p m a i)) z
  intro y hy
  change A3.act p m a i (prime m y) ∈ degree P m (n+i)
  rw [← inCH_point p,act_on]
  obtain ⟨b,e⟩ := QuotientAddGroup.mk_surjective (a (A3.dim p y) i
    (QuotientAddGroup.mk (A3.point p y)))
  rw [← e,inCH_mk]
  refine ⟨_,?_,rfl⟩
  intro t ht
  have h : A3.dim p t = A3.dim p y - i := (cycles (fieldBase k) p _ b).property t ht
  have c := (Low.codim_iff p y n).mpr (hz y hy)
  apply (Low.codim_iff p t (n+i)).mp
  rw [dim_height,dim_height] at h
  unfold Corrected.pointCodim at c ⊢
  omega

theorem shift_act [IsLocallyNoetherian P] (g : UniformCovers P) (a : Series p) :
    Weight.shift g (A3.act p 0 a) = A3.act p 0 a := by
  funext i
  apply ext_prime
  intro t
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (finite_height P t)
  have h : prime 0 t ∈ degree P 0 n := ⟨_,Low.single_hom hn.symm,rfl⟩
  rw [Weight.shift_apply _ _ _ h]
  exact projectCH_fix _ (act_degree p a _ _ h)
end

theorem shift_eq : Weight.shift grGrading U = U :=
  shift_act Gr.structureMap grGrading series

/-- 全次数で成立するので、法 2 の一因子の比較を別途入力しない。 -/
theorem restrictsTwo : RestrictsTwo U := by
  intro n i _ _ x _
  rw [shift_eq,restrict]

theorem restrict_list (l : List ℕ) (x : G) :
    Gr.restrictCH (applyList U l x) = applyList Q l (Gr.restrictCH x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change Gr.restrictCH (applyList U l (U (i+1) x)) = applyList Q l (Q (i+1) (Gr.restrictCH x))
    rw [ih,restrict]

theorem restrict_word (l : List ℕ) :
    Gr.restrictCH (listWord U l) = applyList Q l (prime 0 (genericPoint Gr.fiber)) := by
  rw [listWord,shift_eq,restrict_list,Gr.restrict_unit]

#print axioms act_degree
#print axioms shift_eq
#print axioms restrictsTwo
#print axioms restrict_word

end H4.Stacks433.Two.Universal
end
