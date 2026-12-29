import H4EulerRelation
import H4EulerChern

/-!
# 超平面束の差で測った切断の類

切断で自明な直線束 H を選び、順像と H の冪でその類を決定する。
上位の項は切断上で消え、対応する逆級数の次数は相対次元以下になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Projective
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (u : A →+ B) (h : AddMonoid.End B) (p : B →+ A)

/-- 各冪を底からの引き戻しで平行移動しても同じ順像判定が使える。 -/
theorem shift_test (r : ℕ) (h' : AddMonoid.End B) (t : AddMonoid.End A)
    (comm : Commute h h') (lift : ∀ z, p (h z) = p (h' z) + t (p z)) {x y : B}
    (test : ∀ i : ℕ, i ≤ r → p ((h'^i) x) = p ((h'^i) y)) (i : ℕ) (hi : i ≤ r) :
    p ((h^i) x) = p ((h^i) y) := by
  have step (i j : ℕ) (hj : i+j ≤ r) :
      p ((h^i) ((h'^j) x)) = p ((h^i) ((h'^j) y)) := by
    induction i generalizing j with
    | zero => exact test j (by omega)
    | succ i ih =>
      have move (z : B) : p ((h^(i+1)) ((h'^j) z)) =
          p ((h^i) ((h'^(j+1)) z)) + t (p ((h^i) ((h'^j) z))) := by
        rw [pow_succ' h,pow_succ' h']
        exact (lift _).trans (congrArg (fun w => p w + _) (DFunLike.congr_fun (comm.pow_left i).eq.symm _))
      rw [move,move,ih (j+1) (by omega),ih j (by omega)]
  exact step i 0 (by omega)

variable (a : ℕ → AddMonoid.End A) {r : ℕ}
    (norm : ∀ j : ℕ, j ≤ r → ∀ x, p ((h^j) (u x)) = if j = r then x else 0)
    (high : ∀ j : ℕ, ∀ x, p ((h^(r+j)) (u x)) = a j x)
    (recognize : ∀ x y, (∀ i : ℕ, i ≤ r → p ((h^i) x) = p ((h^i) y)) → x = y)
include norm high recognize

theorem equation_zero {d : ℕ} (hd : r < d) (x : A) :
    equation u h a d x = 0 := by
  apply recognize
  intro i hi
  rw [map_zero,map_zero]
  exact test_equation u h p a norm high d i hi (by omega) x

/-- H の切断への制限が自明なら、切断の順像は次数 r の式そのものになる。 -/
theorem section_class (x : A) (z : B) (down : p z = x) (kill : h z = 0) :
    equation u h a r x = z := by
  have unit : a 0 = 1 := DFunLike.ext _ _ fun y =>
    (high 0 y).symm.trans ((norm r le_rfl y).trans (if_pos rfl))
  apply recognize
  intro i hi
  cases i with
  | zero =>
    rw [pow_zero,AddMonoid.End.one_apply,AddMonoid.End.one_apply,down,equation,map_sum,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [Nat.sub_zero,chern_zero _ unit,AddMonoid.End.one_apply,norm _ le_rfl,if_pos rfl]
    · intro j hj hj'
      rw [norm _ (by omega),if_neg (by have := Finset.mem_range.mp hj; omega)]
  | succ i =>
    rw [test_equation u h p a norm high _ _ hi (by omega),pow_succ]
    change 0 = p ((h^i) (h z))
    rw [kill,map_zero,map_zero]

theorem section_rank (s : A →+ B) (down : ∀ x, p (s x) = x) (kill : ∀ x, h (s x) = 0)
    {n : ℕ} (hn : r < n) : chern a n = 0 := by
  have inj : Function.Injective u := by
    have left : Function.LeftInverse (fun z => p ((h^r) z)) u :=
      fun y => (norm r le_rfl y).trans (if_pos rfl)
    exact left.injective
  obtain _ | d := n
  · omega
  apply DFunLike.ext
  intro x
  have zero := equation_zero u h p a norm high recognize hn x
  rw [equation_succ] at zero
  have eq : h (equation u h a d x) = 0 := by
    rcases (show r ≤ d by omega).eq_or_lt with e|lt
    · subst d
      rw [section_class u h p a norm high recognize x (s x) (down x) (kill x),kill]
    · rw [equation_zero u h p a norm high recognize lt,map_zero]
  rw [eq,zero_add] at zero
  exact inj (zero.trans (map_zero _).symm)

#print axioms shift_test
#print axioms section_rank
end

section
variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
    [QuasiCompact p] (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

variable (m : ℤ) (q : QuasiProjective p) (L : Line X)

include c q in
theorem twist_ext (x y : CH B.Y m)
    (eq : ∀ i : ℕ, i ≤ r → sendAt m B ((c₁ B m (difference l (L.pull B.f)) ^ i) x) =
      sendAt m B ((c₁ B m (difference l (L.pull B.f)) ^ i) y)) : x = y := by
  have := source_noetherian p B
  let H := difference l (L.pull B.f)
  apply Projective.ext B l c m
  refine shift_test (c₁ B m l) (sendAt m B) r (c₁ B m H) (Work.T06.first L q m)
    (first_commute B.qp m _ _) ?_ eq
  intro z
  have h : c₁ B m H = c₁ B m l - c₁ B m (L.pull B.f) := difference_first B.qp l _ _
  have move : sendAt m B (c₁ B m (L.pull B.f) z) = Work.T06.first L q m (sendAt m B z) :=
    projection q B ((Work.T03.projection_norm p).source B) _ _ _ _
  rw [h,AddMonoidHom.sub_apply,map_sub,move]
  exact (sub_add_cancel _ _).symm

include c q in
theorem twist_norm (j : ℕ) (hj : j ≤ r) (x : CH X m) :
    sendAt m B ((c₁ B m (difference l (L.pull B.f)) ^ j) (pullB B m x)) =
      if j = r then x else 0 := by
  have norm := twist_normalized_at m B q l L c.fibers
  split
  · subst j
    exact norm.2 x
  · exact norm.1 j (by omega) x

variable (s : X ⟶ B.Y) (e : (s ≫ₘ B.f) = 𝟙 X)

omit [CharZero k] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian X]
    [Smooth B.f] [GeometricallyIntegral B.f] in
include e in
theorem section_down (x : CH X m) :
    letI := section_closed B.f s e
    sendAt m B (closedPush s m x) = x := by
  have := section_closed B.f s e
  have eq : (sendAt m B).comp (closedPush s m) = AddMonoidHom.id (CH X m) := by
    apply ext_prime
    intro z
    have sec := section_point B.f s e z
    rw [AddMonoidHom.comp_apply,show closedPush s m (prime m z) = prime m (s z) from
      closedPush_single _ _ _ _,sendAt,push_one_at m _ _ _ sec.2,sec.1]
    rfl
  exact DFunLike.congr_fun eq x

omit [QuasiCompact p] [Smooth B.f] [GeometricallyIntegral B.f] in
include e q in
theorem section_killed (x : CH X m) :
    letI := section_closed B.f s e
    c₁ B m (difference l ((l.pull s).pull B.f)) (closedPush s m x) = 0 := by
  have := source_noetherian p B
  have := section_closed B.f s e
  have sp : QuasiProjective (s ≫ₘ B.f ≫ₘ p) := by rw [← Category.assoc,e,Category.id_comp]; exact q
  let L := l.pull s
  let H := difference l (L.pull B.f)
  have eh : H.pull s = difference L L := by
    unfold H
    rw [pull_difference,← Line.pull_comp,e,pull_identity]
  change Work.T06.first H B.qp m _ = _
  rw [← first_closed H B.qp m s sp,eh,difference_first,sub_self]
  exact map_zero _

include c q e in
/-- 任意の切断と相対次元で、切断の像を超平面束の差と底の Chern 作用で表す。
その逆 Segre 級数の r+1 次以降は消える。 -/
theorem section_formula :
    letI := section_closed B.f s e
    let H := difference l ((l.pull s).pull B.f)
    let a := fun i => momAt m B H (r+i)
    (∀ x : CH X m, equation (pullB B m) (c₁ B m H) a r x = closedPush s m x) ∧
      ∀ n : ℕ, r < n → chern a n = 0 := by
  have := source_noetherian p B
  have := section_closed B.f s e
  let H := difference l ((l.pull s).pull B.f)
  let a := fun i => momAt m B H (r+i)
  have norm := twist_norm B l c m q (l.pull s)
  have recognize := twist_ext B l c m q (l.pull s)
  have down := section_down B m s e
  have kill := section_killed B l m q s e
  exact ⟨fun x => section_class (pullB B m) (c₁ B m H) (sendAt m B) a
      norm (fun _ _ => rfl) recognize x _ (down x) (kill x),
    fun _ hn => section_rank (pullB B m) (c₁ B m H) (sendAt m B) a norm
      (fun _ _ => rfl) recognize (closedPush s m) down kill hn⟩

#print axioms section_formula
end

end Projective
end H4.Stacks433.EulerGeometry
end
