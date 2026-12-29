import H4TwoProof
import H4TwoSecondNewton

/-! # 補正 Chern 作用素の 2 個の積と 7 個の一次項による比較 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T10 H4.Work.T10.Family
open H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Stacks433.A3 H4.Stacks433.B
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Work.T05.Weight
open H4.Work.T09 H4.Work.T17 H4.CommonField H4.CommonField.Eighth
open H4.CommonField.Eighth.Sweeps H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

local notation "π₀" => IAS.genericMap Gr.π
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber :=
  H4.Generic.Cycles.Diagonal.noeth (IAS.genericMap Gr.π)

variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {U : ℕ → AddMonoid.End G}

/-- 一次作用は任意の補正類の第一補正を読み取る。 -/
theorem on_corrected {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} (u : Terms p) (d : ℤ) (L : AddMonoid.End (CH P 2))
    (on_source : ∀ W : Source p, Corrected.codim W = d →
      L (W.degree • prime 2 W.image) = residue 2 (by decide) (u W).1)
    {x : Carrier P} (hx : x ∈ (corrected u).M d) :
    L (residue 2 (by decide) x.1) = residue 2 (by decide) x.2.1 := by
  let pr : Carrier P →+ CH P 8 := (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  let F := (L.comp ((residue 2 (by decide)).comp (reduction u).red)) -
    (residue 2 (by decide)).comp pr
  apply sub_eq_zero.mp
  refine (corrected u).M_le d F.ker ?_ ?_ hx
  · intro W hw
    rw [AddMonoidHom.mem_ker]
    change L (residue 2 (by decide) (W.degree • prime 8 W.image)) -
      residue 2 (by decide) (u W).1 = 0
    rw [map_zsmul,residue_prime,on_source W hw,sub_self]
  · rintro _ ⟨y,_,rfl⟩
    rw [AddMonoidHom.mem_ker]
    change L (residue 2 (by decide) (0 : CH P 8)) -
      residue 2 (by decide) ((-2 : ℤ) • y.1) = 0
    rw [map_zero,map_zero,neg_zsmul,map_neg,residue_zero,neg_zero,sub_self]

open H4.Work.T09.Direct (applyList)

section
variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
    {u : Terms p} {c : Op P} (a : Operators u c)

/-- 逐次の積の閉性と先頭項を同時に追う。 -/
private theorem product_aux (l : List ℕ) (n : ℕ) (hn : n+l.sum+l.length ≤ 8)
    (x : Carrier P) (y : CH P 0) (hx : x ∈ (corrected u).M n)
    (hy : (reduction u).red x = reduce 8 y) :
    applyList a.op l x ∈ (corrected u).M (↑(n+l.sum+l.length) : ℤ) ∧
    (reduction u).red (applyList a.op l x) = reduce 8 (applyList c l y) := by
  induction l generalizing n x y with
  | nil => simpa [applyList] using And.intro hx hy
  | cons i l ih =>
    rw [List.sum_cons,List.length_cons] at hn ⊢
    rw [show n+(i+l.sum)+(l.length+1) = n+(i+1)+l.sum+l.length by omega]
    have h : n+(i+1) ≤ 8 := by omega
    have h' : a.op (i+1) x ∈ (corrected u).M (↑(n+(i+1)) : ℤ) :=
      multiply_mem (n:=n) (i:=i+1) h (a.on_gen (i+1) (by omega) (by omega)) hx
    exact ih _ (by omega) (a.op (i+1) x) (c (i+1) y) h'
      (multiply_reduce (q:=c (i+1)) (a:=a.linear (i+1)) (b:=a.quadratic (i+1)) hy)

end

variable (a : Operators fiberTerms Q) (qp : H4.LM.QuasiProjective π₀)

def lifted (l : List ℕ) : Carrier Gr.fiber :=
  applyList a.op (indices l) (fiberGroup.gen (baseSource qp))

theorem lifted_mem (l : List ℕ) (n : ℕ) (wt : (indices l).sum + (indices l).length = n)
    (hn : n ≤ 8) :
    lifted a qp l ∈ fiberGroup.M n ∧ (lifted a qp l).1 = reduce 8 (fiberWord l) := by
  have h := product_aux a (indices l) 0 (by omega) (fiberGroup.gen (baseSource qp))
    (prime 0 (genericPoint Gr.fiber)) (baseSource_unit qp fiberTerms).1
    (baseSource_unit qp fiberTerms).2
  rw [Nat.zero_add,wt] at h
  exact h

/-- 入力は二つの積の制限と七つの積の一次項。持ち上げの存在・先頭項の同定、
    任意の源への拡張、数値の合同式はこの内部で証明する。 -/
theorem tests_of_operators (s : Sweeps.Step U S) (e : EvenReads S.moments.tests)
    (r : Resolution π₀) (short : ShortTest fiberTerms r 2) (f : ModTwo fiberTerms r 5)
    (comm : FiveCommute Q) (rank : topWord U c8 = sumTop U rankTerms)
    (q : restrictAll (fromGeneric τ 8) (lifted a qp [2]) =
      restrictAll (fromGeneric τ 8) (classQ U))
    (sq : restrictAll (fromGeneric τ 8) (lifted a qp [1,1]) =
      restrictAll (fromGeneric τ 8) (classSquare U))
    (act : ∀ l ∈ fiveLists,
      residue 2 (by decide) (lifted a qp l).2.1 = sumTop U (cartan l)) :
    TwoTests (readTests _ e) baseTerms ∧ FiveTest (readTests _ e) baseTerms := by
  obtain ⟨ha,ea⟩ := lifted_mem a qp [2] 2 (by decide) (by decide)
  obtain ⟨hb,eb⟩ := lifted_mem a qp [1,1] 2 (by decide) (by decide)
  refine tests_of_cartan s e r short f comm rank ?_ ⟨_,ha,ea,q⟩ ⟨_,hb,eb,sq⟩
  intro l hl
  have wt : ∀ t ∈ fiveLists, (indices t).sum + (indices t).length = 5 := by decide
  obtain ⟨hx,ex⟩ := lifted_mem a qp l 5 (wt l hl) (by decide)
  have h := on_corrected fiberTerms 5 (operation 5 r f) (operation_source 5 r f)
    (x:=lifted a qp l) hx
  rw [ex,residue_reduce] at h
  exact h.trans (act l hl)

#print axioms on_corrected
#print axioms lifted_mem
#print axioms tests_of_operators

section
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

/-- 商束の根に x ↦ x + t x⁴ を施したときの基本対称式の t 係数。 -/
def rootSlope : List R → ℕ → R
  | [], _ => 0
  | _ :: _, 0 => 0
  | x :: xs, i+1 =>
    rootSlope xs (i+1) + x * rootSlope xs i + x^4 * rootClasses xs i

def evaluate (q : ℕ → R) (p : List (List ℕ)) : R :=
  (p.map fun m => (m.map q).prod).sum

private theorem delta_add (h : (2 : R) = 0) (x : R) (q : ℕ → R)
    (q0 : q 0 = 1) (i : ℕ) (hi : i < 5) :
    evaluate (addRoot x q) (deltaQ (i+1)) =
      evaluate q (deltaQ (i+1)) + x * evaluate q (deltaQ i) + x^4 * q i := by
  interval_cases i <;>
    simp only [evaluate,deltaQ,addRoot,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,List.sum_cons,List.sum_nil,q0]
  · linear_combination (2*q 1^3*x + 3*q 1^2*x^2 + 2*q 1*x^3) * h
  · linear_combination (q 4*x + q 2^2*x + 2*q 1*q 3*x + 4*q 1*q 2*x^2 + 3*q 1^2*q 2*x +
      2*q 1^3*x^2 + 2*q 1^2*x^3 + q 2*x^3 + q 3*x^2) * h
  · linear_combination (q 2*q 3*x + q 2^2*x^2 + q 1*q 4*x + q 4*x^2 + 2*q 1^2*q 3*x + 2*q 1^2*q 2*x^2 +
      3*q 1*q 3*x^2 + 2*q 1*q 2*x^3 + q 3*x^3) * h
  · linear_combination (q 6*x + q 2*q 4*x + q 2*q 3*x^2 + 2*q 1^2*q 4*x + 2*q 1^2*q 3*x^2 +
      3*q 1*q 4*x^2 + 2*q 1*q 3*x^3 + q 4*x^3 + q 1*q 5*x + q 5*x^2) * h
  · linear_combination (q 1*q 6*x + q 6*x^2 + 2*q 1^2*q 5*x + 2*q 1^2*q 4*x^2 + q 2*q 5*x +
      q 2*q 4*x^2 + 3*q 1*q 5*x^2 + 2*q 1*q 4*x^3 + q 5*x^3) * h

theorem deltaQ_roots (h : (2 : R) = 0) (xs : List R) (i : ℕ) (hi : i ≤ 5) :
    evaluate (rootClasses xs) (deltaQ i) = rootSlope xs i := by
  induction xs generalizing i with
  | nil => interval_cases i <;> norm_num [evaluate,deltaQ,rootClasses,rootSlope]
  | cons x xs ih =>
    cases i with
    | zero => simp [evaluate,deltaQ,rootSlope]
    | succ i =>
      have u : rootClasses xs 0 = 1 := by cases xs <;> simp [rootClasses,addRoot]
      rw [rootClasses,delta_add h x _ u i (by omega),ih _ hi,ih _ (by omega),rootSlope]

def productSlope (xs : List R) : List ℕ → R
  | [] => 0
  | i :: l => rootSlope xs i * (l.map (rootClasses xs)).prod +
      rootClasses xs i * productSlope xs l

theorem cartan_roots (h : (2 : R) = 0) (xs : List R) (l : List ℕ) (hl : ∀ i ∈ l, i ≤ 5) :
    evaluate (rootClasses xs) (cartan l) = productSlope xs l := by
  let q := rootClasses xs
  have sort_eq : evaluate q (cartan l) = evaluate q (deriv l) := by
    rw [cartan,evaluate,evaluate,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    exact ((List.perm_insertionSort (· ≤ ·) m).map q).prod_eq
  rw [sort_eq]
  clear sort_eq
  induction l with
  | nil => simp [deriv,evaluate,productSlope]
  | cons i l ih =>
    rw [productSlope,← deltaQ_roots h xs i (hl i (by simp)),
      ← ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
    have right (p : List (List ℕ)) :
        evaluate q (p.map fun m => m ++ l) = evaluate q p * (l.map q).prod := by
      induction p with
      | nil => simp [evaluate]
      | cons m t ht =>
        simp only [evaluate,List.map_cons,List.sum_cons,List.map_append,
          List.prod_append,add_mul] at ht ⊢
        rw [ht]
    have left (p : List (List ℕ)) :
        evaluate q (p.map (i :: ·)) = q i * evaluate q p := by
      induction p with
      | nil => simp [evaluate]
      | cons m t ht =>
        simp only [evaluate,List.map_cons,List.sum_cons,List.prod_cons,mul_add] at ht ⊢
        rw [ht]
    have split (v w : List (List ℕ)) :
        evaluate q (v ++ w) = evaluate q v + evaluate q w := by simp [evaluate]
    rw [deriv,split,right,left]

/-- 根での計算から積の比較へ。次数 8 の単項式上での実現だけを使い、単射は要求しない。 -/
theorem cartan_image (h : (2 : R) = 0) (xs : List R) (j : R →+ CH Gr.fiber 2)
    (words : ∀ m : List ℕ, m.sum = 8 → (∀ i ∈ m, 0 < i) →
      j (m.map (rootClasses xs)).prod = topWord U m)
    (l : List ℕ) (hl : l ∈ fiveLists) :
    j (productSlope xs l) = sumTop U (cartan l) := by
  have size : ∀ t ∈ fiveLists, ∀ i ∈ t, i ≤ 5 := by decide
  have wt : ∀ t ∈ fiveLists, ∀ m ∈ cartan t, m.sum = 8 ∧ (∀ i ∈ m, 0 < i) := by
    decide +kernel
  rw [← cartan_roots h xs l (size l hl),evaluate,AddMonoidHom.map_list_sum,sumTop,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  exact words m (wt _ hl _ hm).1 (wt _ hl _ hm).2

/-- 共通模型上で分裂環の座標に移す。 -/
def coordinates (j : CH (Target τ) 8 →+ R) (x : Carrier Gr.fiber) : R × R × R :=
  let v := restrictAll (fromGeneric τ 8) x
  (j v.1, j v.2.1, j v.2.2)

def readGr (j : CH (Target τ) 8 →+ R) : G →+ R :=
  j.comp ((fromGeneric τ 8).comp ((reduce 8).comp Gr.restrictCH))

/-- 通常の積の同定を一度行えば二つの補正多項式の全成分が根で読める。 -/
theorem coordinates_roots (j : CH (Target τ) 8 →+ R) (xs : List R)
    (words : ∀ l : List ℕ, l.sum + l.length ≤ 8 →
      readGr j (listWord U l) = wordValue (rootClasses xs) l)
    (h8 : (8 : R) = 0) (c : R) (e u : ℕ → R) (w : Seed.Whitney c e u)
    (hc : rootClasses xs 1 = c)
    (high : ∀ i, 3 ≤ i → i ≤ 8 → rootClasses xs i = 2 * e i) :
    coordinates j (classQ U) =
        (rootClasses xs 2, rootPairs firstPair xs, rootPairs pairCoeff xs) ∧
      coordinates j (classSquare U) = (c^2, firstPair c c, c^8) := by
  have h₀ : readGr j (grWord U 0) = rootClasses xs 2 := by
    change readGr j (listWord U [1]) = _
    rw [words _ (by decide)]
    simp [wordValue]
  have h₁ : readGr j (grWord U 1) = c^2 := by
    change readGr j (listWord U [0,0]) = _
    rw [words _ (by decide)]
    simp [wordValue,hc,pow_two]
  have h₅ : readGr j (grWord U 7) = c^5 := by
    change readGr j (listWord U [0,0,0,0,0]) = _
    rw [words _ (by decide)]
    simp [wordValue,hc]
    ring
  have h₈ : readGr j (secondSquare U) = c^8 := by
    rw [← pairCoeff_self h8 c]
    refine secondSquare_whitney (readGr j) c (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8)
      (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) h8 w.w1 w.w2 w.w3 w.w4 w.w5 w.w6 w.w7 w.w8
      w.orth ?_ ?_ ?_ ?_ ?_ ?_
    · change readGr j (listWord U [0,0,0,0,0,2]) = _
      rw [words _ (by decide)]
      simp [wordValue,hc,high 3 (by decide) (by decide)]
      ring
    · change readGr j (listWord U [0,0,0,0,3]) = _
      rw [words _ (by decide)]
      simp [wordValue,hc,high 4 (by decide) (by decide)]
      ring
    · change readGr j (listWord U [0,0,0,4]) = _
      rw [words _ (by decide)]
      simp [wordValue,hc,high 5 (by decide) (by decide)]
      ring
    · change readGr j (listWord U [0,0,5]) = _
      rw [words _ (by decide)]
      simp [wordValue,hc,high 6 (by decide) (by decide)]
      ring
    · change readGr j (listWord U [0,6]) = _
      rw [words _ (by decide)]
      simp [wordValue,hc,high 7 (by decide) (by decide)]
    · change readGr j (listWord U [7]) = _
      rw [words _ (by decide)]
      simp [wordValue,high 8 (by decide) (by decide)]
  exact ⟨Prod.ext h₀ (Prod.ext (firstQ_roots (readGr j) xs (fun l hl => words l (hl.le.trans (by decide))))
      (secondQ_roots (readGr j) xs (fun l hl => words l hl.le))),
    Prod.ext h₁ (Prod.ext (firstSquare_roots (readGr j) c h₅) h₈)⟩

theorem coordinates_inj {j : CH (Target τ) 8 →+ R} (hj : Function.Injective j)
    {x y : Carrier Gr.fiber} (h : coordinates j x = coordinates j y) :
    restrictAll (fromGeneric τ 8) x = restrictAll (fromGeneric τ 8) y := by
  obtain ⟨e₁,t⟩ := Prod.mk.inj h
  obtain ⟨e₂,e₃⟩ := Prod.mk.inj t
  exact Prod.ext (hj e₁) (Prod.ext (hj e₂) (hj e₃))

/-- 分裂後の二つの積と、一般ファイバーでの七つの一次項から初期合同式へ。
    係数 8 と 2 の実現写像はそれぞれ必要な向きにだけ仮定する。 -/
theorem tests_of_roots (s : Sweeps.Step U S) (even : EvenReads S.moments.tests)
    (r : Resolution π₀) (short : ShortTest fiberTerms r 2) (f : ModTwo fiberTerms r 5)
    (comm : FiveCommute Q) (rank : topWord U c8 = sumTop U rankTerms)
    (j : CH (Target τ) 8 →+ R) (inj : Function.Injective j) (xs : List R)
    (words : ∀ l : List ℕ, l.sum + l.length ≤ 8 →
      readGr j (listWord U l) = wordValue (rootClasses xs) l)
    (h8 : (8 : R) = 0) (c : R) (e u : ℕ → R) (w : Seed.Whitney c e u)
    (hc : rootClasses xs 1 = c)
    (high : ∀ i, 3 ≤ i → i ≤ 8 → rootClasses xs i = 2 * e i)
    (q : coordinates j (lifted a qp [2]) =
      (rootClasses xs 2, rootPairs firstPair xs, rootPairs pairCoeff xs))
    (sq : coordinates j (lifted a qp [1,1]) = (c^2, firstPair c c, c^8))
    {A : Type*} [CommRing A] (h2 : (2 : A) = 0) (ys : List A) (v : A →+ CH Gr.fiber 2)
    (top : ∀ m : List ℕ, m.sum = 8 → (∀ i ∈ m, 0 < i) →
      v (m.map (rootClasses ys)).prod = topWord U m)
    (act : ∀ l ∈ fiveLists,
      residue 2 (by decide) (lifted a qp l).2.1 = v (productSlope ys l)) :
    TwoTests (readTests _ even) baseTerms ∧ FiveTest (readTests _ even) baseTerms := by
  obtain ⟨hq,hs⟩ := coordinates_roots j xs words h8 c e u w hc high
  exact tests_of_operators a qp s even r short f comm rank
    (coordinates_inj inj (q.trans hq.symm)) (coordinates_inj inj (sq.trans hs.symm))
    (fun l hl => (act l hl).trans (cartan_image h2 ys v top l hl))

#print axioms tests_of_roots

#print axioms cartan_image
#print axioms coordinates_roots
#print axioms deltaQ_roots
#print axioms cartan_roots
end
end H4.Stacks433.Two
end
