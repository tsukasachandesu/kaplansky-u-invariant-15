import H4A3LocalFrames
import H4EighthCoordinates

/-! # 既選列で定まる相対射影空間の斉次座標 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T04.Hyperplane
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM (projectiveSpace projectiveMap)
namespace H4.Stacks433.Homogeneous
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {k : Type} [Field k] {d : ℕ} {X P T U : Scheme.{0}} {i : I}

def weighted {J : Type} [Fintype J] {L : Frames T} (c : J → Γ(T,⊤))
    (s : J → L.Section) : L.Section where
  coord x := ∑ j, T.presheaf.map (homOfLE (le_top : L.U x ≤ ⊤)).op (c j) * (s j).coord x
  change x y z hx hy := by
    simp only [map_sum,map_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply,
      (s j).change x y z hx hy,mul_left_comm]

theorem weighted_eqn {J : Type} [Fintype J] {L : Frames T} (c : J → Γ(T,⊤))
    (s : J → L.Section) (x : T) :
    (weighted c s).eqn x = ∑ j, T.presheaf.germ ⊤ x trivial (c j) * (s j).eqn x := by
  simp only [Frames.Section.eqn,weighted,map_sum,map_mul,TopCat.Presheaf.germ_res_apply]

def padAt (v : Family T d) (j : Fin i.val) (x : T) : LocalRing x :=
  if h : j.val < d then v (Fin.succ ⟨j.val,h⟩) x else 0

def linear (a : Diagonal.Stage X P) (i : I) (b : T ⟶ X) (v : Family T d) : Family T 15 :=
  Fin.cons (v 0) fun l x =>
    ∑ j : Fin i.val, T.presheaf.germ ⊤ x trivial (a.cols b l (prior i j)) * padAt (i:=i) v j x

variable (a : Diagonal.Stage X P) (b : T ⟶ X)

def sectionsOf (i : I) (f : T ⟶ projectiveSpace k d) : Fin 16 → (bundle f).Section :=
  Fin.cons (sectionAt f 0) fun l =>
    weighted (fun j : Fin i.val => a.cols b l (prior i j)) fun j =>
      if h : j.val < d then sectionAt f (Fin.succ ⟨j.val,h⟩)
      else { coord := fun _ => 0, change := by intros; simp }

theorem sections_eq (i : I) (f : T ⟶ projectiveSpace k d) :
    (fun l => (sectionsOf a b i f l).eqn) = linear a i b (std f) := by
  funext l x
  cases l using Fin.cases with
  | zero => rfl
  | succ l =>
    simp only [sectionsOf,linear,Fin.cons_succ,weighted_eqn]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold padAt
    split
    · rfl
    · simp [Frames.Section.eqn]

theorem linear_read (i : I) (r : U ⟶ T) (v : Family T d) :
    read r (linear a i b v) = linear a i (r ≫ₘ b) (read r v) := by
  funext l x
  cases l using Fin.cases with
  | zero => rfl
  | succ l =>
    simp only [linear,read,Fin.cons_succ,map_sum,map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Scheme.Hom.germ_stalkMap_apply]
    unfold padAt
    split
    · rfl
    · simp

theorem linear_same (i : I) {v w : Family T d} (h : Same v w) :
    Same (linear a i b v) (linear a i b w) := by
  intro x
  obtain ⟨u,hu⟩ := h x
  refine ⟨u,fun l => ?_⟩
  cases l using Fin.cases with
  | zero => exact hu 0
  | succ l =>
    simp only [linear,Fin.cons_succ,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold padAt
    split
    · rw [hu,mul_left_comm]
    · simp

/-- 同じ小行列の逆で、任意の座標族の各成分を復元できる。 -/
theorem left_inverse (h : FreshThrough a i.val) (hd : d ≤ i.val) (x : T) :
    ∃ r : Rows i, ∃ C : Matrix (Fin i.val) (Fin i.val) (LocalRing x),
      ∀ (v : Family T d) (j : Fin d), v j.succ x =
        ∑ l, C (Fin.castLE hd j) l * linear a i b v (r l).succ x := by
  obtain ⟨r,hr⟩ := block_cover_of_fresh h b x
  let g := (T.presheaf.germ ⊤ x trivial).hom
  let A := g.mapMatrix (block a i r b)
  have hu : IsUnit A.det := by
    unfold A
    rw [← RingHom.map_det]
    exact (T.mem_basicOpen (block a i r b).det x (show x ∈ (⊤ : T.Opens) from trivial)).mp hr
  refine ⟨r,A⁻¹,fun v j => ?_⟩
  let y : Fin i.val → LocalRing x := fun l => padAt (i:=i) v l x
  have eq : A⁻¹ *ᵥ (A *ᵥ y) = y := by
    rw [mulVec_mulVec,A.nonsing_inv_mul hu,one_mulVec]
  have e : y (Fin.castLE hd j) = v j.succ x := by
    unfold y padAt
    rw [dif_pos (show (Fin.castLE hd j).val < d from j.isLt)]
    rfl
  exact e.symm.trans (congrFun eq.symm (Fin.castLE hd j))

theorem linear_spans (h : FreshThrough a i.val) (hd : d ≤ i.val)
    {v : Family T d} (hv : Spans v) : Spans (linear a i b v) := by
  intro x
  obtain ⟨j,hj⟩ := hv x
  cases j using Fin.cases with
  | zero => exact ⟨0,hj⟩
  | succ j =>
    obtain ⟨r,C,recov⟩ := left_inverse a b h hd x
    by_contra! bad
    apply (show v j.succ x ∉ IsLocalRing.maximalIdeal (LocalRing x) from fun hn => hn hj)
    rw [recov v j]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (bad _)

theorem linear_reflect (h : FreshThrough a i.val) (hd : d ≤ i.val)
    {v w : Family T d} (e : Same (linear a i b v) (linear a i b w)) : Same v w := by
  intro x
  obtain ⟨u,hu⟩ := e x
  obtain ⟨r,C,recov⟩ := left_inverse a b h hd x
  refine ⟨u,fun j => ?_⟩
  cases j using Fin.cases with
  | zero => exact hu 0
  | succ j =>
    rw [recov v j,recov w j,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hu,mul_left_comm]

theorem linear_map (h : FreshThrough a i.val) (hd : d ≤ i.val)
    (f : T ⟶ projectiveSpace k d) :
    ∃ g : T ⟶ projectiveSpace k 15,
      g ≫ₘ projectiveMap k 15 = f ≫ₘ projectiveMap k d ∧
      Same (linear a i b (std f)) (std g) ∧
      Nonempty (Frames.FrameChange (bundle g) (bundle f)) := by
  have gen := linear_spans a b h hd (std_spans f)
  obtain ⟨g,⟨hg,eg⟩,_⟩ := classify (f ≫ₘ projectiveMap k d)
    (L:=Work.T04.asLine (bundle f)) (s:=linear a i b (std f))
    (by rw [← sections_eq]; exact fun l => section_line _) gen
  refine ⟨g,hg,eg,change_of_sections (sectionAt g) (sectionsOf a b i f) ?_ ?_⟩
  · rw [sections_eq]; exact gen
  · rw [sections_eq]; exact eg.symm

theorem linear_cancel (h : FreshThrough a i.val) (hd : d ≤ i.val)
    {f : T ⟶ projectiveSpace k d} {g : T ⟶ projectiveSpace k 15}
    (hg : g ≫ₘ projectiveMap k 15 = f ≫ₘ projectiveMap k d)
    (e : Same (linear a i b (std f)) (std g))
    {u v : U ⟶ T} (hb : u ≫ₘ b = v ≫ₘ b) (he : u ≫ₘ g = v ≫ₘ g) :
    u ≫ₘ f = v ≫ₘ f := by
  apply Homogeneous.hom_ext
  · rw [Category.assoc,Category.assoc,← hg,← Category.assoc,he,Category.assoc]
  have eu := e.base u
  have ev := e.base v
  rw [linear_read,std_read,std_read,hb,he] at eu
  rw [linear_read,std_read,std_read] at ev
  exact linear_reflect a _ h hd (eu.trans ev.symm)

#print axioms linear_map
#print axioms linear_cancel
#print axioms linear_spans
#print axioms linear_reflect
end H4.Stacks433.Homogeneous
end
