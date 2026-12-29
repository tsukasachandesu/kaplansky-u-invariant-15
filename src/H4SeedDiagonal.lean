import H4SeedAffine
import QuadSteps

/-!
# 一般対角形式に対する基底の座標

M は基底の変換行列、B は先頭 6×6 ブロックが零の対称行列である。
MᵀBM = Tᵀ diag(d) T とおく。T は上三角で対角成分は 1。
左辺の成分から d と T を順に復元する。ピボットと d における
非零多項式を可逆にするので、係数体は QuadSteps の K₀ になる。
-/
noncomputable section
open AlgebraicGeometry Kap15 MvPolynomial Matrix
open scoped nonZeroDivisors
namespace H4.Generic.Cycles.Diagonal
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev I := Fin 15
abbrev Mat (A : Type) := Matrix I I A
abbrev SymIndex := {p : I × I // p.1 ≤ p.2 ∧ 6 ≤ p.2.val}
abbrev Coord := (I × I) ⊕ SymIndex
abbrev R := MvPolynomial Coord ℚ

def M : Mat R := Matrix.of fun i j => X (.inl (i,j))
def B : Mat R := Matrix.of fun i j =>
  if h : 6 ≤ (max i j).val then X (.inr ⟨(min i j,max i j),
    (min_le_left _ _).trans (le_max_left _ _),h⟩) else 0
def S : Mat R := Mᵀ * B * M

theorem B_symm (i j : I) : B i j = B j i := by
  simp only [B,Matrix.of_apply]
  simp only [max_comm j i,min_comm j i]

theorem B_zero (i j : I) (hi : i.val < 6) (hj : j.val < 6) : B i j = 0 := by
  simp [B,hi,hj]

variable {A : Type} [CommRing A]

def remEntry (f : R →+* A) (d : I → A) (t : Mat A) (i j : I) : A :=
  f (S i j) - ∑ k ∈ Finset.Iio i, d k * t k i * t k j

/-- 三角行列の各行を決める式。 -/
structure Row (f : R →+* A) (d : I → A) (t : Mat A) (i : I) : Prop where
  below : ∀ j, j < i → t i j = 0
  diag : t i i = 1
  eq : ∀ j, i ≤ j → remEntry f d t i j = d i * t i j

/-- K₀ の元の分母は代入後にすべて可逆。 -/
structure Frame (f : R →+* A) (d : I → A) (t : Mat A) : Prop where
  det : IsUnit (f M.det)
  generic : ∀ p : R₀, p ≠ 0 → IsUnit (eval₂Hom (f.comp C) d p)
  rows : ∀ i, Row f d t i

variable {f : R →+* A} {d : I → A} {t : Mat A}

theorem Frame.pivot (w : Frame f d t) (i : I) : IsUnit (d i) := by
  simpa using w.generic (X i) (X_ne_zero i)

def Frame.base (w : Frame f d t) : K₀ →+* A :=
  IsLocalization.lift (M := R₀⁰) (g := eval₂Hom (f.comp C) d)
    (fun p => w.generic p (nonZeroDivisors.ne_zero p.property))

theorem Frame.coeff (w : Frame f d t) (i : I) : w.base (coeff₀ i) = d i := by
  unfold base coeff₀
  rw [IsLocalization.lift_eq,eval₂Hom_X']

/-- すべての環値点において可逆な多項式を分母に取る。 -/
def den : Submonoid R where
  carrier := {p | ∀ (A : Type) [CommRing A] (f : R →+* A) (d : I → A) (t : Mat A),
    Frame f d t → IsUnit (f p)}
  one_mem' := by intro A _ f d t w; rw [map_one]; exact isUnit_one
  mul_mem' := by
    intro a b ha hb A _ f d t w
    rw [map_mul]
    exact (ha A f d t w).mul (hb A f d t w)

abbrev L := Localization den
abbrev ι : R →+* L := algebraMap R L

def Frame.eval (w : Frame f d t) : L →+* A :=
  IsLocalization.lift (M := den) (g := f) (fun p => p.property A f d t w)

@[simp] theorem Frame.eval_ι (w : Frame f d t) (x : R) : w.eval (ι x) = f x :=
  IsLocalization.lift_eq _ x

theorem unit_of_eval (x : L)
    (hx : ∀ (A : Type) [CommRing A] (f : R →+* A) d t (w : Frame f d t), IsUnit (w.eval x)) :
    IsUnit x := by
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj den x
  change x * ι b.val = ι a at e
  have ha : a ∈ den := by
    intro A _ f d t w
    rw [← w.eval_ι a, ← e, map_mul]
    exact (hx A f d t w).mul (by rw [w.eval_ι]; exact b.property A f d t w)
  have hu : IsUnit (ι a) := IsLocalization.map_units L (⟨a,ha⟩ : den)
  rw [← e] at hu
  exact (IsUnit.mul_iff.mp hu).1

/-- 最初の n 行が任意の基底への代入と両立する。 -/
structure Partial (n : ℕ) (D : I → L) (T : Mat L) : Prop where
  rows : ∀ i : I, i.val < n → Row ι D T i
  compat : ∀ (A : Type) [CommRing A] (f : R →+* A) d t (w : Frame f d t)
    (i : I), i.val < n → w.eval (D i) = d i ∧ ∀ j, w.eval (T i j) = t i j

private theorem rem_congr {A : Type} [CommRing A] {f : R →+* A}
    {d d' : I → A} {t t' : Mat A} {i : I} (j : I)
    (h : ∀ k, k < i → d k = d' k ∧ ∀ u, t k u = t' k u) :
    remEntry f d t i j = remEntry f d' t' i j := by
  unfold remEntry
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨e,l⟩ := h k (Finset.mem_Iio.mp hk)
  rw [e,l,l]

private theorem extend {D : I → L} {T : Mat L} (i : I) (p : Partial i.val D T) :
    ∃ D' T', Partial (i.val+1) D' T' := by
  let r := remEntry ι D T i
  have mapr (A : Type) [CommRing A] (f : R →+* A) d t (w : Frame f d t)
      (j : I) (hj : i ≤ j) : w.eval (r j) = d i * t i j := by
    rw [← (w.rows i).eq j hj]
    simp only [r,remEntry,map_sub,map_sum,map_mul,Frame.eval_ι]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨e,l⟩ := p.compat A f d t w k (show k < i from Finset.mem_Iio.mp hk)
    rw [e,l,l]
  have mapd (A : Type) [CommRing A] (f : R →+* A) d t (w : Frame f d t) :
      w.eval (r i) = d i := by rw [mapr A f d t w i le_rfl,(w.rows i).diag,mul_one]
  have hu : IsUnit (r i) := unit_of_eval _ (by
    intro A _ f d t w; rw [mapd A f d t w]; exact w.pivot i)
  let u : I → L := fun j => if i ≤ j then ↑(hu.unit⁻¹) * r j else 0
  have mul (j : I) (hj : i ≤ j) : r i * u j = r j := by
    simp only [u,if_pos hj,← mul_assoc]
    exact (show (↑hu.unit : L) * ↑(hu.unit⁻¹) * r j = r j by rw [Units.mul_inv,one_mul])
  let D' := Function.update D i (r i)
  let T' : Mat L := Matrix.of (Function.update (fun k => T k) i u)
  have atD : D' i = r i := Function.update_self _ _ _
  have atT (j) : T' i j = u j := by simp [T']
  have prior (k : I) (hk : k < i) : D' k = D k ∧ ∀ j, T' k j = T k j := by
    simp [D',T',Function.update_of_ne hk.ne]
  refine ⟨D',T',?_,?_⟩
  · intro k hk
    rcases (show k ≤ i from Nat.le_of_lt_succ hk).eq_or_lt with he | h
    · subst k
      refine ⟨fun j hj => ?_, ?_,fun j hj => ?_⟩
      · rw [atT]; exact if_neg (not_le.mpr hj)
      · rw [atT]
        exact hu.mul_left_cancel (by rw [mul _ le_rfl, mul_one])
      · rw [atD,atT,mul j hj]
        exact rem_congr j prior
    · obtain ⟨a,b,c⟩ := p.rows k h
      obtain ⟨e,l⟩ := prior k h
      refine ⟨fun j hj => (l j).trans (a j hj),(l k).trans b,fun j hj => ?_⟩
      rw [e,l,← c j hj]
      exact rem_congr j (fun m hm => prior m (hm.trans h))
  · intro A _ f d t w k hk
    rcases (show k ≤ i from Nat.le_of_lt_succ hk).eq_or_lt with he | h
    · subst k
      rw [atD]
      refine ⟨mapd A f d t w,fun j => ?_⟩
      rw [atT]
      rcases le_or_gt i j with hj | hj
      · apply (w.pivot i).mul_left_cancel
        rw [← mapd A f d t w,← map_mul,mul j hj,mapr A f d t w j hj,mapd A f d t w]
      · rw [(w.rows i).below j hj,show u j = 0 from if_neg (not_le.mpr hj),map_zero]
    · obtain ⟨e,l⟩ := prior k h
      simp only [e,l]
      exact p.compat A f d t w k h

theorem universal : ∃ D T, Frame ι D T ∧ Partial 15 D T := by
  have aux (n : ℕ) (hn : n ≤ 15) : ∃ D T, Partial n D T := by
    induction n with
    | zero => exact ⟨0,0,fun i h => by omega,by intros; omega⟩
    | succ n ih =>
      obtain ⟨D,T,p⟩ := ih (by omega)
      exact extend ⟨n,hn⟩ p
  obtain ⟨D,T,p⟩ := aux 15 le_rfl
  refine ⟨D,T,⟨unit_of_eval _ ?_,?_,fun i => p.rows i i.isLt⟩,p⟩
  · intro A _ f d t w; rw [w.eval_ι]; exact w.det
  · intro q hq
    apply unit_of_eval
    intro A _ f d t w
    rw [map_eval₂Hom]
    have h₁ : w.eval.comp (ι.comp C) = f.comp C := by ext; simp
    have h₂ : (fun i => w.eval (D i)) = d := funext fun i => (p.compat A f d t w i i.isLt).1
    rw [h₁,h₂]
    exact w.generic q hq

/-- 一般対角形式の基底を三角行列で拡張した座標空間。 -/
abbrev space := Spec (.of L)

theorem positiveZero : Low.PositiveZero space :=
  Low.positiveZero_localization den L

#print axioms universal
#print axioms positiveZero
end H4.Generic.Cycles.Diagonal
end
