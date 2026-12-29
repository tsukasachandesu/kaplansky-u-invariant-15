import H4EighthConic
import H4EighthRotate

/-! # 分裂二次式による超平面作用の整数係数での二等分 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Work.T04
namespace H4.Stacks433.Eighth.Quadric
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 690000
variable {W : Scheme.{0}} {L : Frames W} {n : ℕ}

def OnCone (u v : Fin n → L.Section) (z : L.Section) (x : W) : Prop :=
  ∀ y ≤ x, dot u v y + val z y ^ 2 = 0

def Safe (u v : Fin n → L.Section) (z : L.Section) (x : W) : Prop :=
  ∀ y ≤ x, AllZero u y → AllZero v y → val z y = 0 → dim y + n + 1 ≤ dim x

private theorem leading (u v : Fin (n+1) → L.Section) (z : L.Section) (x : W)
    (q : OnCone u v z x) (d : Safe u v z x) :
    ∃ a b : Fin (n+1) → L.Section, val (a 0) x ≠ 0 ∧ OnCone a b z x ∧
      ∀ y, AllZero a y → AllZero b y → AllZero u y ∧ AllZero v y := by
  have perm (f g : Fin (n+1) → L.Section) (eq : OnCone f g z x)
      (back : ∀ y, AllZero f y → AllZero g y → AllZero u y ∧ AllZero v y)
      (i) (hi : val (f i) x ≠ 0) :
      ∃ a b : Fin (n+1) → L.Section, val (a 0) x ≠ 0 ∧ OnCone a b z x ∧
        ∀ y, AllZero a y → AllZero b y → AllZero u y ∧ AllZero v y := by
    let e := Equiv.swap 0 i
    refine ⟨f ∘ e,g ∘ e,by simpa [e] using hi,?_,?_⟩
    · intro y hy
      have same : dot (f ∘ e) (g ∘ e) y = dot f g y :=
        Equiv.sum_comp e (fun j => val (f j) y * val (g j) y)
      rw [same]; exact eq y hy
    · intro y a b
      exact back y (fun i => by obtain ⟨j,rfl⟩ := e.surjective i; exact a j)
        (fun i => by obtain ⟨j,rfl⟩ := e.surjective i; exact b j)
  by_cases a : ∃ i, val (u i) x ≠ 0
  · exact perm u v q (fun _ a b => ⟨a,b⟩) a.choose a.choose_spec
  by_cases b : ∃ i, val (v i) x ≠ 0
  · refine perm v u ?_ (fun _ a b => ⟨b,a⟩) b.choose b.choose_spec
    intro y hy
    simpa only [dot,mul_comm] using q y hy
  push Not at a b
  have h : val z x = 0 := by simpa [dot,a] using q x le_rfl
  have := d x le_rfl a b h
  omega

variable [AlgebraicGeometry.IsNoetherian W]
    {K : Type} [Field K] [CharZero K] {p : W ⟶ Spec (.of K)} [LocallyOfFiniteType p]
    (qp : H4.LM.QuasiProjective p)

private theorem through_mem {m : ℤ} (s : L.Section) (x : W) (hx : val s x ≠ 0)
    (N : AddSubgroup (CH W m)) (h : ∀ y : W, y ⋖ x → val s y = 0 → prime m y ∈ N) :
    first L m qp (prime m x) ∈ N := by
  have u := (nz s x).mp hx
  rw [first_prime,← L.firstPrime_eq m s u]
  refine of_primes N (s.data x u).cycle ?_
  intro y hy
  obtain ⟨r,k⟩ := support_cut s u hy
  exact h _ r k

/-- もう一つの座標が零の点で作用が消えれば、その切断後も消える。 -/
private theorem through_cut {m : ℤ} (s : L.Section) (x : W)
    (R : AddMonoid.End (CH W m)) (comm : Commute R (first L m qp))
    (h : ∀ y ≤ x, val s y = 0 → R (prime m y) = 0) :
    (R * first L m qp) (prime m x) = 0 := by
  by_cases hx : val s x = 0
  · rw [comm.eq]
    change first L m qp (R (prime m x)) = 0
    rw [h _ le_rfl hx,map_zero]
  exact through_mem qp s x hx R.ker (fun y le e => h y le.1.le e)

/-- 双曲対を一つずつ切る。最後の円錐曲線で交点の係数を整数のまま
二等分し、残りの座標で切るとその半分も消えることを同時に示す。 -/
theorem quadric_double (u v : Fin (n+1) → L.Section) (z : L.Section) (x : W)
    (q : OnCone u v z x) (d : Safe u v z x)
    (R : AddMonoid.End (CH W 0)) (comm : Commute R (first L 0 qp))
    (keep : ∀ y ≤ x, AllZero u y → AllZero v y → val z y = 0 → R (prime 0 y) = 0) :
    (first L 0 qp ^ (n+1)) (prime 0 x) ∈
      doubles (R * first L 0 qp ^ (n+1) : AddMonoid.End (CH W 0)).ker := by
  induction n using Nat.strong_induction_on generalizing x z R with
  | h n ih =>
    obtain ⟨f,g,ft,q',back⟩ := leading u v z x q d
    let t := f 0
    let l := fun i : Fin n => f i.succ
    let r := fun i : Fin n => g i.succ
    obtain ⟨a,b,c,ne,deep⟩ := choose_center p t z l r x ft
    let s := adjust t (g 0) z l r a b c
    let A := translate t l a
    let B := translate t r b
    let C := move z t c
    have e (y : W) (hy : y ≤ x) : val s y * val t y + dot A B y + val C y ^ 2 = 0 := by
      refine (rotate t (g 0) z l r a b c y).trans ?_
      simpa only [dot,Fin.sum_univ_succ] using q' y hy
    have hs : val s x ≠ 0 := by
      intro z0
      have a0 := e x le_rfl
      rw [z0,zero_mul,zero_add] at a0
      exact ne (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans a0))
    have restore (y : W) (sy : val s y = 0) (ty : val t y = 0)
        (a0 : AllZero A y) (b0 : AllZero B y) (c0 : val C y = 0) :
        AllZero u y ∧ AllZero v y ∧ val z y = 0 := by
      have a' (i : Fin n) : val (f i.succ) y = 0 := by
        simpa [A,translate,l,move,ty] using a0 i
      have b' (i : Fin n) : val (g i.succ) y = 0 := by
        simpa [B,translate,r,move,ty] using b0 i
      have z' : val z y = 0 := by simpa [C,move,ty] using c0
      have g' : val (g 0) y = 0 := by
        simpa [s,adjust,move,translate,ty,l,r,a',b',z'] using sy
      obtain ⟨a,b⟩ := back y (Fin.forall_fin_succ.mpr ⟨ty,a'⟩)
        (Fin.forall_fin_succ.mpr ⟨g',b'⟩)
      exact ⟨a,b,z'⟩
    have step (y : W) (hy : y ≤ x) (sy : val s y = 0)
        (a0 : AllZero A y) (b0 : AllZero B y) (c0 : val C y = 0) :
        (R * first L 0 qp) (prime 0 y) = 0 := by
      apply through_cut qp t y R comm
      intro w hw tw
      obtain ⟨aw,bw,cw⟩ := restore w (zero_of_le s hw sy) tw
        (fun i => zero_of_le (A i) hw (a0 i)) (fun i => zero_of_le (B i) hw (b0 i))
        (zero_of_le C hw c0)
      exact keep w (hw.trans hy) aw bw cw
    cases n with
    | zero =>
      rw [pow_one,first_prime]
      have cz (y : W) (yx : y ⋖ x) (sy : val s y = 0) : val C y = 0 := by
        simpa [dot,sy] using e y yx.1.le
      apply conic_double _ s t C hs
      · simpa [dot] using e x le_rfl
      · intro y yx sy ty
        obtain ⟨u0,v0,z0⟩ := restore y sy ty (fun i => Fin.elim0 i)
          (fun i => Fin.elim0 i) (cz y yx sy)
        have := d y yx.1.le u0 v0 z0
        have := dim_step p yx
        omega
      intro y yx sy
      exact step y yx.1.le sy (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (cz y yx sy)
    | succ m =>
      let F := first L 0 qp
      let N := doubles (R * F ^ (m+2) : AddMonoid.End (CH W 0)).ker
      rw [pow_succ]
      refine through_mem qp s x hs (N.comap (F ^ (m+1))) ?_
      intro y yx sy
      change (F ^ (m+1)) (prime 0 y) ∈ doubles (R * F ^ (m+2) : AddMonoid.End (CH W 0)).ker
      rw [show m+2 = (m+1)+1 from rfl,pow_succ' F (m+1),← mul_assoc]
      refine ih m (by omega) A B C y ?_ ?_ (R * F) (comm.mul_left (Commute.refl _)) ?_
      · intro w hw
        simpa only [zero_of_le s hw sy,zero_mul,zero_add] using e w (hw.trans yx.1.le)
      · intro w hw aw bw cw
        have := dim_step p yx
        by_cases tw : val t w = 0
        · obtain ⟨u0,v0,z0⟩ := restore w (zero_of_le s hw sy) tw aw bw cw
          have := d w (hw.trans yx.1.le) u0 v0 z0
          omega
        have := deep w (hw.trans yx.1.le) tw aw bw cw
        omega
      intro w hw
      exact step w (hw.trans yx.1.le) (zero_of_le s hw sy)

#print axioms quadric_double

/-- 共通零点が無ければ、七つの切断に対する半分はさらに七回切ると消える。 -/
theorem quadric_half (u v : Fin (n+1) → L.Section) (z : L.Section)
    (eq : ∀ y, dot u v y + val z y ^ 2 = 0)
    (gen : ∀ y, AllZero u y → AllZero v y → val z y ≠ 0) (a : CH W 0) :
    ∃ b, (first L 0 qp ^ (n+1)) a = (2 : ℤ) • b ∧ (first L 0 qp ^ (n+1)) b = 0 := by
  let F := first L 0 qp ^ (n+1)
  have h (x : W) : F (prime 0 x) ∈ doubles F.ker := by
    have h := quadric_double qp u v z x (fun y _ => eq y)
      (fun y _ u0 v0 z0 => (gen y u0 v0 z0).elim) 1 (Commute.one_left _)
      (fun y _ u0 v0 z0 => (gen y u0 v0 z0).elim)
    rw [one_mul] at h
    exact h
  have h' : F a ∈ doubles F.ker := by
    obtain ⟨c,rfl⟩ := cl_surj 0 a
    exact of_primes ((doubles F.ker).comap F) c (fun x _ => h x)
  obtain ⟨b,hb,e⟩ := mem_doubles.mp h'
  exact ⟨b,e,hb⟩

private theorem power_reduce (j : ℕ) (x : W) :
    reduce 2 ((first L 0 qp ^ j) (prime 0 x)) = (first L 2 qp ^ j) (prime 2 x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ']
    change reduce 2 (first L 0 qp ((first L 0 qp ^ j) _)) = first L 2 qp ((first L 2 qp ^ j) _)
    rw [first_reduce,ih]

/-- 射影中心の逆像が十分に小さければ、双曲対の数だけ切ると法 2 で消える。 -/
theorem quadric_power (u v : Fin (n+1) → L.Section) (z : L.Section) (x : W)
    (q : OnCone u v z x) (d : Safe u v z x) :
    (first L 2 qp ^ (n+1)) (prime 2 x) = 0 := by
  obtain ⟨b,_,e⟩ := mem_doubles.mp (quadric_double qp u v z x q d 0
    (Commute.zero_left _) (fun _ _ _ _ _ => rfl))
  rw [← power_reduce,e,map_zsmul,multiple_zero]

/-- 自由な座標で一度切ってから、無限遠で双曲対の数だけ切る。 -/
theorem cone_power (u v : Fin (n+1) → L.Section) (z w : L.Section)
    (eq : ∀ y, val w y = 0 → dot u v y + val z y ^ 2 = 0)
    (gen : ∀ y, val w y = 0 → AllZero u y → AllZero v y → val z y ≠ 0) :
    first L 2 qp ^ (n+2) = 0 := by
  apply ext_prime
  intro x
  change (first L 2 qp ^ (n+2)) (prime 2 x) = 0
  have cut (y : W) (hy : val w y = 0) : (first L 2 qp ^ (n+1)) (prime 2 y) = 0 := by
    have sub (t : W) (ht : t ≤ y) : val w t = 0 := zero_of_le w ht hy
    exact quadric_power qp u v z y (fun t h => eq t (sub t h))
      (fun t h a b c => (gen t (sub t h) a b c).elim)
  rw [pow_succ]
  exact through_cut qp w x _ ((Commute.refl _).pow_left _) (fun y _ => cut y)

#print axioms quadric_half
#print axioms quadric_power
#print axioms cone_power

end H4.Stacks433.Eighth.Quadric
end
