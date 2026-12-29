import H4A3LocalFrames
import H4FlagPlaneCut

/-!
# 最初の座標で切った超平面

任意の試験スキームからの射で、先頭の斉次座標が零になることが
超平面を経由することと同値。零点の台だけではなく射の等式を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.LM H4.LM.Bertini
namespace H4.Stacks433.Homogeneous.Head
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {X Y Z T : Scheme.{0}}

def prepend (s : Family X n) : Family X (n+1) := Fin.cons 0 s
def rest (s : Family X (n+1)) : Family X n := fun i => s i.succ

theorem rest_prepend (s : Family X n) : rest (prepend s) = s := by
  funext i
  rw [rest,prepend,Fin.cons_succ]

theorem prepend_rest {s : Family X (n+1)} (h : s 0 = 0) : prepend (rest s) = s := by
  funext i
  cases i using Fin.cases with
  | zero => exact h.symm
  | succ j => exact Fin.cons_succ ..

theorem prep_same {s t : Family X n} (h : Same s t) : Same (prepend s) (prepend t) := by
  intro x
  obtain ⟨u,e⟩ := h x
  refine ⟨u,fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact (mul_zero _).symm
  | succ j => simp only [prepend,Fin.cons_succ,e]

theorem rest_same {s t : Family X (n+1)} (h : Same s t) : Same (rest s) (rest t) := by
  intro x
  obtain ⟨u,e⟩ := h x
  exact ⟨u,fun i => e i.succ⟩

theorem zero_same {s t : Family X (n+1)} (h : Same s t) (z : t 0 = 0) : s 0 = 0 := by
  funext x
  obtain ⟨u,e⟩ := h x
  rw [e,z,Pi.zero_apply,mul_zero]

theorem prep_read (f : X ⟶ Y) (s : Family Y n) :
    read f (prepend s) = prepend (read f s) := by
  funext i x
  cases i using Fin.cases with
  | zero => exact map_zero (f.stalkMap x).hom
  | succ j => simp only [read,prepend,Fin.cons_succ]

theorem prep_regular {s : Family X n} {L : Line X} (sec : ∀ i, L.IsSection (s i)) :
    ∀ i, L.IsSection (prepend s i) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    intro x
    exact ⟨⊤,trivial,0,fun y _ => by simp [prepend]⟩
  | succ j =>
    rw [prepend,Fin.cons_succ]
    exact sec j

theorem prep_spans {s : Family X n} (gs : Spans s) : Spans (prepend s) := by
  intro x
  obtain ⟨i,hi⟩ := gs x
  exact ⟨i.succ,by rw [prepend,Fin.cons_succ]; exact hi⟩

theorem rest_spans {s : Family X (n+1)} (gs : Spans s) (h : s 0 = 0) : Spans (rest s) := by
  intro x
  obtain ⟨i,hi⟩ := gs x
  cases i using Fin.cases with
  | zero => simp [h] at hi
  | succ j => exact ⟨j,hi⟩

section
variable (k : Type) [Field k] (d : ℕ)

def embed : projectiveSpace k d ⟶ projectiveSpace k (d+1) :=
  (classify (projectiveMap k d) (prep_regular (std_regular (𝟙 _)))
    (prep_spans (std_spans (𝟙 _)))).choose

theorem embed_spec :
    ((embed k d ≫ₘ projectiveMap k (d+1)) = projectiveMap k d) ∧
      Same (prepend (std (𝟙 (projectiveSpace k d)))) (std (embed k d)) :=
  (classify (projectiveMap k d) (prep_regular (std_regular (𝟙 _)))
    (prep_spans (std_spans (𝟙 _)))).choose_spec.1

theorem prepend_std (g : X ⟶ projectiveSpace k d) :
    Same (prepend (std g)) (std (g ≫ₘ embed k d)) := by
  have h := (embed_spec k d).2.base g
  rw [prep_read,std_read,Category.comp_id,std_read] at h
  exact h

theorem first_zero (g : X ⟶ projectiveSpace k d) : std (g ≫ₘ embed k d) 0 = 0 :=
  zero_same (prepend_std k d g).symm rfl

instance : Mono (embed k d) where
  right_cancellation {T} f g h := by
    apply hom_ext
    · rw [← (embed_spec k d).1,← Category.assoc,h,Category.assoc]
    have e := prepend_std k d f
    rw [h] at e
    have a := rest_same (e.trans (prepend_std k d g).symm)
    rw [rest_prepend,rest_prepend] at a
    exact a

instance : IsClosedImmersion (embed k d) := by
  have := properProjectiveMap k (d+1)
  have : IsProper (embed k d ≫ₘ projectiveMap k (d+1)) := by
    rw [(embed_spec k d).1]
    exact properProjectiveMap k d
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp _ (projectiveMap k (d+1)),inferInstance⟩

theorem factor {f : X ⟶ projectiveSpace k (d+1)} (h : std f 0 = 0) :
    ∃ g : X ⟶ projectiveSpace k d, (g ≫ₘ embed k d) = f := by
  have sec := fun i : Fin (d+1) => std_regular f i.succ
  obtain ⟨g,⟨hg,sg⟩,_⟩ := classify (f ≫ₘ projectiveMap k (d+1)) (s:=rest (std f))
    sec (rest_spans (std_spans f) h)
  refine ⟨g,hom_ext (by rw [Category.assoc,(embed_spec k d).1,hg]) ?_⟩
  have eq := (prep_same sg).trans (prepend_std k d g)
  rw [prepend_rest h] at eq
  exact eq.symm
end

/-- 生成する n+2 個の座標で先頭だけを零とした閉部分は n 次元射影束になる。 -/
theorem in_frame {U : Scheme.{0}} {q : Z ⟶ U} {L : Line Z} {s : Family Z (n+1)}
    (sec : ∀ i, L.IsSection (s i)) (gs : Spans s) (rep : Represents q s)
    (j : Y ⟶ Z) [Mono j] (zero : read j s 0 = 0)
    (lift : ∀ {R : Scheme.{0}} (f : R ⟶ Z), read f s 0 = 0 → ∃ g : R ⟶ Y, (g ≫ₘ j) = f) :
    InFrame (j ≫ₘ q) (L.pull j) n := by
  refine ⟨rest (read j s),fun i => section_read (sec i.succ) j,rest_spans (gs.base j) zero,?_⟩
  intro T f D v hv gen
  obtain ⟨b,⟨hb,sb⟩,unique⟩ := rep T f D (prepend v) (prep_regular hv) (prep_spans gen)
  obtain ⟨a,ha⟩ := lift b (zero_same sb.symm rfl)
  refine ⟨a,⟨by rw [← Category.assoc,ha,hb],?_⟩,?_⟩
  · have w := rest_same sb
    rw [rest_prepend,← ha,read_comp] at w
    exact w
  rintro c ⟨hc,sc⟩
  apply (cancel_mono j).mp
  rw [ha]
  apply unique
  refine ⟨by rw [Category.assoc,hc],?_⟩
  rw [read_comp]
  have e : read c (read j s) 0 = 0 := by
    funext x
    rw [read,zero,Pi.zero_apply,map_zero,Pi.zero_apply]
  have h : Same v (rest (read c (read j s))) := sc
  exact (prep_same h).trans (by rw [prepend_rest e]; exact Same.refl _)

#print axioms embed_spec
#print axioms factor
#print axioms in_frame

end H4.Stacks433.Homogeneous.Head
end
