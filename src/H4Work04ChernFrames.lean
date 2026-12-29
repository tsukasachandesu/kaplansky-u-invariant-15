import H4SurfaceSection

/-! # Chow の Frames の有理切断を LM の二つの大域切断で表す -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line)
open H4.LM.Bertini (Values)
namespace H4.Work.T04.Moving
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical
variable {X : Scheme.{0}} (L : Frames X) {x y : X}

private def trans (i j z : X) (hi : z ∈ L.U i) (hj : z ∈ L.U j) : (LocalRing z)ˣ :=
  Units.map (X.presheaf.germ (L.U i ⊓ L.U j) z ⟨hi,hj⟩).hom (L.transition i j)

private def basis (i : X) : H4.LM.Frames X :=
  fun z => if h : z ∈ L.U i then trans L z i z (L.mem z) h else 1

private theorem ratio (i j z : X) (hi : z ∈ L.U i) (hj : z ∈ L.U j) :
    basis L i z / basis L j z = trans L j i z hj hi := by
  have e : basis L j z * trans L j i z hj hi = basis L i z := by
    rw [basis,basis,dif_pos hj,dif_pos hi]
    exact Units.ext (L.cocycle z j i z (L.mem z) hj hi)
  rw [← e,mul_comm,mul_div_cancel_right]

def line : Line X where
  chart := L.U
  mem := L.mem
  frame := basis L
  regular i j z hi hj := by
    constructor
    · refine ⟨L.U j ⊓ L.U i,⟨hj,hi⟩,(L.transition j i).val,fun w hw => ?_⟩
      exact congrArg Units.val (ratio L i j w hw.2 hw.1).symm
    · refine ⟨L.U i ⊓ L.U j,⟨hi,hj⟩,(L.transition i j).val,fun w hw => ?_⟩
      simp only [Pi.div_apply,inv_div]
      exact congrArg Units.val (ratio L j i w hw.2 hw.1).symm

private theorem diag (i : X) : (line L).frame i i = 1 := by
  change basis L i i = 1
  have e := ratio L i i i (L.mem i) (L.mem i)
  rw [div_self'] at e
  exact (dif_pos (L.mem i)).trans e.symm

private theorem inverse (h : x ⤳ y) :
    (((line L).frame y x)⁻¹).val = L.ratioGerm h := by
  have e := ratio L x y x (L.mem x) (h.mem_open (L.U y).isOpen (L.mem y))
  have d : basis L x x = 1 := diag L x
  rw [d,one_div] at e
  exact congrArg Units.val e

variable {A : Line X} {s t : Values X}
private theorem formula (hs : A.IsSection s) (h : x ⤳ y) :
    germ h (s y) * germ h ((A.frame y y)⁻¹).val = s x * ((A.frame y x)⁻¹).val := by
  obtain ⟨U,hy,a,e⟩ := hs y
  rw [← map_mul]
  exact (congrArg (germ h) (e y hy).symm).trans ((germ_of_section h hy a).trans (e x _))

theorem cross (hs : ((line L).tensor A).IsSection s) (ht : A.IsSection t) (h : x ⤳ y) :
    germ h (s y) * t x = L.ratioGerm h * s x * germ h (t y) := by
  have f := formula hs h
  simp only [Line.tensor, Pi.mul_apply,diag,one_mul,mul_inv,Units.val_mul,inverse L h] at f
  apply (IsUnit.map (germ h) ((A.frame y y)⁻¹).isUnit).mul_left_inj.mp
  calc
    _ = (germ h (s y) * germ h ((A.frame y y)⁻¹).val) * t x := by ring
    _ = _ := by rw [f, mul_assoc (L.ratioGerm h * s x),formula ht h]; ring

variable [AlgebraicGeometry.IsNoetherian X]
private theorem cut_order (hs : A.IsSection s) (hx : IsUnit (s x)) (h : y ⋖ x) :
    (Surface.data hs x hx).cycle y = ordAt h (unit_germ hs h.1.le hx) := by
  have u := unit_germ hs h.1.le hx
  refine order_unique h.1.le ?_ (ordAt_spec h u)
  refine ⟨s y, 1, _, 0, u, by simp, by simp,
    (ENat.natCast_toNat (colength_finite h u)).symm, by simp [colength], ?_⟩
  rw [CutData.atPoint _ h, Nat.cast_zero, sub_zero]
  rfl

theorem difference (hs : ((line L).tensor A).IsSection s) (ht : A.IsSection t)
    (sx : IsUnit (s x)) (tx : IsUnit (t x)) (m : ℤ) :
    cl m (Surface.data hs x sx).cycle - cl m (Surface.data ht x tx).cycle = L.firstPrime m x := by
  obtain ⟨z,supp,ord⟩ := finiteDivisors_of_noetherian X x (s x) sx
  obtain ⟨w,supp',ord'⟩ := finiteDivisors_of_noetherian X x (t x) tx
  have eq : (Surface.data hs x sx).cycle - (Surface.data ht x tx).cycle = L.frameCycle x + z - w := by
    ext y
    simp only [Finsupp.sub_apply,Finsupp.add_apply]
    by_cases h : y ⋖ x
    · have u := unit_germ hs h.1.le sx
      have v := unit_germ ht h.1.le tx
      have e := ordAt_congr h (u.mul tx) (((L.ratioUnit h.1.le).mul sx).mul v)
        (cross L hs ht h.1.le)
      rw [ordAt_mul h u tx,ordAt_mul h ((L.ratioUnit h.1.le).mul sx) v,
        ordAt_mul h (L.ratioUnit h.1.le) sx] at e
      rw [cut_order hs sx h,cut_order ht tx h,L.frameAt h,
        order_unique _ (ord y h) (ordAt_spec h sx),order_unique _ (ord' y h) (ordAt_spec h tx)]
      omega
    · rw [CutData.away _ h,CutData.away _ h,L.frameAway h,not_ne_iff.mp (mt (supp y) h),
        not_ne_iff.mp (mt (supp' y) h)]
      simp
  rw [← map_sub,eq,map_sub,map_add,cl_principal m (z:=z) ⟨x,s x,sx,supp,ord⟩,
    cl_principal m (z:=w) ⟨x,t x,tx,supp',ord'⟩,add_zero,sub_zero]
  rfl

#print axioms difference
end H4.Work.T04.Moving
end
