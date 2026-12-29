import H4Work09SplitRead
import H4Work05FiberTower

/-!
# 初期値を通常の Chow 群の四係数で直接計算する

補正次数の持ち上げも補正群の積も使わない。分裂後の第一作用を L とし、
i ≥ 2 の作用を 2 Gᵢ と書く。Gᵢ は Eᵢ - t Eᵢ₊₃ に対応する。
二因子以上の項の消滅は、三成分の係数と加法性だけで従う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Kaplansky
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected
open H4.LM.Truncated H4.Initial H4.Work.T10
namespace H4.Work.T09.Seed
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {P T : Scheme.{0}} (b : Ordinary T)

def seedGroup : AddSubgroup Triple where
  carrier := {x | ∃ m n, x = encode (generated m n)}
  zero_mem' := ⟨0,0,by decide⟩
  add_mem' := by
    rintro x y ⟨m,n,rfl⟩ ⟨i,j,rfl⟩
    refine ⟨m+i,n+j,?_⟩
    rw [← encode_plus]
    congr 1
    simp only [plus,generated,Coeff.mk.injEq]
    exact ⟨by ring,by ring, trivial⟩
  neg_mem' := by
    rintro x ⟨m,n,rfl⟩
    exact ⟨-m,-n,by simp [generated,encode]; ring⟩

theorem seed_valid {x : Triple} (h : x ∈ seedGroup) :
    Valid x ∧ ∃ m n, same (decode x) (generated m n) := by
  obtain ⟨m,n,rfl⟩ := h
  exact ⟨valid_encode _,m,n,decode_encode _⟩

variable (L : AddMonoid.End (Carrier T)) (G : ℕ → AddMonoid.End (Carrier T))
  (e : Carrier T)

def action (i : ℕ) : AddMonoid.End (Carrier T) :=
  if i = 1 then L else (2 : ℕ) • G i

/-- 制限した積を、高次因子が零個、一個、二個以上の場合に分ける。 -/
def shape (n : ℕ) (x : Carrier T) : Prop :=
  x = (L^n) e ∨
  (∃ k i : ℕ, 2 ≤ i ∧ k+i = n ∧ x = (2 : ℕ) • (L^k) (G i e)) ∨
  4 ≤ n ∧ ∃ y, x = (4 : ℕ) • y

theorem next_shape {n : ℕ} {x : Carrier T} (h : shape L G e n x)
    (i : ℕ) (hi : 0 < i) (hs : n+i ≤ 8)
    (comm : ∀ j, 2 ≤ j → j ≤ 8 → Function.Commute (G j) L) :
    shape L G e (n+i) (action L G i x) := by
  by_cases h1 : i = 1
  · subst i
    rw [action,if_pos rfl]
    rcases h with rfl | ⟨k,j,hj,hk,rfl⟩ | ⟨hy,y,rfl⟩
    · exact Or.inl (by rw [pow_succ']; rfl)
    · exact Or.inr (Or.inl ⟨k+1,j,hj,by omega,by rw [map_nsmul,pow_succ']; rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega,L y,map_nsmul _ _ _⟩)
  have hi2 : 2 ≤ i := by omega
  rw [action,if_neg h1]
  rcases h with rfl | ⟨k,j,hj,hk,rfl⟩ | ⟨hy,y,rfl⟩
  · refine Or.inr (Or.inl ⟨n,i,hi2,rfl,?_⟩)
    have move (m : ℕ) : G i ((L^m) e) = (L^m) (G i e) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ']
        change G i (L ((L^m) e)) = L ((L^m) (G i e))
        rw [comm i hi2 (by omega) _,ih]
    change (2 : ℕ) • G i _ = _
    rw [move]
  · refine Or.inr (Or.inr ⟨by omega,G i ((L^k) (G j e)),?_⟩)
    change (2 : ℕ) • G i _ = _
    rw [map_nsmul,smul_smul,show (2:ℕ)*2=4 by decide]
  · exact Or.inr (Or.inr ⟨by omega,action L G i y,by rw [map_nsmul]; simp [action,h1]⟩)

variable {k : Type} [Field k] [IsIntegral P] {p : P ⟶ Spec (.of k)}
  [Smooth p] [QuasiCompact p] {qp : QuasiProjective p}
  {u : Terms p} {Q U : Op P} {a : Operators u Q}
  (s : CH P 8 →+ CH T 8)
  (one : restrictAll s ((corrected u).gen (baseSource qp)) = e)
  (act : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x : Carrier P, x ∈ (corrected u).M n →
    restrictAll s (a.op i x) = action L G i (restrictAll s x))
  (comm : ∀ j, 2 ≤ j → j ≤ 8 → Function.Commute (G j) L)

include one act comm in
theorem monomial {n x t} (m : a.Monomial qp n x t) (hn : n ≤ 8) :
    shape L G e n (restrictAll s x) ∧ (t → ∃ z, restrictAll s x = (2 : ℕ) • z) := by
  induction m with
  | unit => exact ⟨Or.inl (by rw [one]; rfl),False.elim⟩
  | @mul n x t i hi w ih =>
    obtain ⟨h,ht⟩ := ih (by omega)
    rw [act n i hi hn _ (w.mem (by omega))]
    refine ⟨next_shape L G e h i hi hn comm,?_⟩
    rintro (h2 | hp)
    · rw [action,if_neg (by omega : i ≠ 1)]
      exact ⟨_,rfl⟩
    · obtain ⟨z,hz⟩ := ht hp
      rw [hz,map_nsmul]
      exact ⟨_,rfl⟩


section
/- 低次数では通常の四つの係数だけを計算する。 -/
variable
  (square0 : ((L^2) e).1 = b cSq)
  (square1 : ((L^2) e).2.1 = (2 : ℕ) • b cFive)
  (square2 : coeff b (factor 0) ((L^2) e).2.2 = 4)
  (second0 : (G 2 e).1 = b (factor 6))
  (second1 : coeff b (factor 3) (G 2 e).2.1 = 1)
  (second2 : 2 * coeff b (factor 0) (G 2 e).2.2 = 0)
  (power0 : ((L^5) e).1 = b cFive)
  (power1 : 2 * coeff b (factor 0) ((L^5) e).2.1 = 0)
  (mixed0 : ∀ k i : ℕ, 2 ≤ i → k+i = 5 →
    coeff b (factor 3) ((L^k) (G i e)).1 = if k = 0 then 1 else 0)
  (mixed1 : ∀ k i : ℕ, 2 ≤ i → k+i = 5 →
    4 * coeff b (factor 0) ((L^k) (G i e)).2.1 = 0)

include square0 square1 square2 second0 second1 second2 in
theorem two {x : Carrier T} (low : x = (L^2) e ∨ x = (2 : ℕ) • G 2 e) :
    probe b x ∈ seedGroup := by
  rcases low with rfl | rfl
  · have h : probe b ((L^2) e) = 0 := by
      change row (coeff b (factor 6) _) (coeff b cSq _) (coeff b (factor 3) _)
        (coeff b (factor 0) _) = _
      rw [square0,square1,square2,map_nsmul,coeff_basis,coeff_basis,coeff_basis]
      decide
    rw [h]
    exact seedGroup.zero_mem
  · refine ⟨1,0,?_⟩
    rw [map_nsmul]
    change (2 : ℕ) • row (coeff b (factor 6) _) (coeff b cSq _) (coeff b (factor 3) _)
      (coeff b (factor 0) _) = _
    rw [second0,second1,coeff_basis,coeff_basis]
    exact (show ∀ z : Z8, 2*z = 0 → (2 : ℕ) • row 1 0 1 z = encode (generated 1 0)
      by decide) _ second2

include power0 power1 mixed0 mixed1 in
theorem five {x : Carrier T} (hx : shape L G e 5 x) :
    probe b (timesV T x) ∈ seedGroup := by
  rcases hx with rfl | ⟨k,i,hi,hk,rfl⟩ | ⟨_,w,rfl⟩
  · rw [probe_v,power0,coeff_basis,if_neg (show cFive ≠ factor 3 by decide)]
    have zero : ∀ z : Z8, 2*z = 0 →
        ((0,-2*(0:Z8),2*(0-z)) : Triple) = 0 := by decide
    rw [zero _ power1]
    exact seedGroup.zero_mem
  · rw [map_nsmul,map_nsmul,probe_v,mixed0 _ _ hi hk]
    have ev := mixed1 _ _ hi hk
    split
    · refine ⟨0,1,?_⟩
      exact (show ∀ z : Z8, 4*z = 0 → (2 : ℕ) • ((0,-2*1,2*(1-z)) : Triple) =
        encode (generated 0 1) by decide) _ ev
    · have zero : ∀ z : Z8, 4*z = 0 →
          (2 : ℕ) • ((0,-2*0,2*(0-z)) : Triple) = 0 := by decide
      rw [zero _ ev]
      exact seedGroup.zero_mem
  · rw [map_nsmul,map_nsmul,probe_v]
    have zero : ∀ a c : Z8, (4 : ℕ) • ((0,-2*a,2*(a-c)) : Triple) = 0 := by decide
    rw [zero]
    exact seedGroup.zero_mem


include one act comm in
private theorem span {n : ℕ} (hn : n ≤ 8) (f : Carrier T →+ Triple)
    (test : ∀ (x : Carrier T), shape L G e n x →
      (n = 8 → ∃ z, x = (2 : ℕ) • z) → f x ∈ seedGroup)
    {x : Carrier P} (hx : x ∈ a.products qp n) : f (restrictAll s x) ∈ seedGroup := by
  have h : a.products qp n ≤ seedGroup.comap (f.comp (restrictAll s).toAddMonoidHom) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro y ⟨t,m,ht⟩
    obtain ⟨hw,he⟩ := monomial L G e s one act comm m hn
    exact test _ hw (fun h => he (ht h))
  exact h hx

variable {r : Resolution p} {c : Operators u (quotientChern U)}

include one comm square0 square1 square2 second0 second1 second2 power0 power1 mixed0 mixed1 in
theorem on_fiber
    (restrict : ∀ n i : ℕ, 0 < i → n+i ≤ 8 → ∀ x : Carrier P, x ∈ (corrected u).M n →
      restrictAll s (c.op i x) = action L G i (restrictAll s x))
    (h : Operators.InitialSpan (quotientChern U))
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) : after b s x.val ∈ seedGroup := by
  obtain ⟨y,hy,z,hz,w,hw,hx⟩ := c.decompose qp h h₂ h₅ x.property
  have lo := span L G e s one restrict comm (n:=2) (by decide) (probe b) (by
    intro a ha _
    apply two b L G e square0 square1 square2 second0 second1 second2
    rcases ha with h | ⟨k,i,hi,hk,h⟩ | ⟨h,_⟩
    · exact .inl h
    · have : k = 0 := by omega
      have : i = 2 := by omega
      subst k; subst i
      exact .inr h
    · omega) hy
  have mi : probe b (timesV T (restrictAll s z)) ∈ seedGroup :=
    span L G e s one restrict comm (n:=5) (by decide)
      ((probe b).comp (timesV T).toAddMonoidHom)
      (fun _ hd _ => five b L G e power0 power1 mixed0 mixed1 hd) hz
  have up : probe b (timesV T (timesV T (restrictAll s w))) ∈ seedGroup :=
    span L G e s one restrict comm (n:=8) (by decide)
      (((probe b).comp (timesV T).toAddMonoidHom).comp (timesV T).toAddMonoidHom)
      (by
        intro j _ ht
        obtain ⟨k,rfl⟩ := ht rfl
        change probe b (timesV T (timesV T ((2 : ℕ) • k))) ∈ seedGroup
        rw [map_nsmul,map_nsmul,map_nsmul,probe_square]
        have zero : ∀ a : Z8, (2 : ℕ) • ((0,0,4*a) : Triple) = 0 := by decide
        rw [zero]
        exact seedGroup.zero_mem) hw
  have nat (a : Carrier P) :
      restrictAll s (timesV P a) = timesV T (restrictAll s a) := by
    change (s 0,s ((-2 : ℤ) • a.1),s ((-2 : ℤ) • a.2.1)) =
      (0,(-2 : ℤ) • s a.1,(-2 : ℤ) • s a.2.1)
    rw [map_zero,map_zsmul,map_zsmul]
  change probe b (restrictAll s x.val) ∈ seedGroup
  rw [hx,map_add,nat,map_add (restrictAll s),nat,map_add (timesV T),map_add,map_add]
  exact seedGroup.add_mem lo (seedGroup.add_mem mi up)

#print axioms on_fiber

#check @on_fiber

end

end H4.Work.T09.Seed
end
