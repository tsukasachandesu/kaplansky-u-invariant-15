import H4Work03ProperGraph

/-! # 同じ座標で関数と逆関数を比較する

二つのグラフで次数が一致することは不要。どちらの順像も同じ整数サイクルの
非負整数倍なら、符号が逆であることから両方零になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
namespace H4.Work.T03
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {k : Type} [Field k] {X Y S T W : Scheme.{0}}

theorem step_at (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s] (x y : T) (h : y ⋖ x) :
    Order.height y + 1 = Order.height x := by
  obtain ⟨D,i,hD,hi,rfl⟩ := existsIntegralClosure x
  obtain ⟨t,rfl⟩ := closed_specializations i h.1.le
  rw [closed_height,closed_height]
  exact generic_step (i ≫ s) _ ((H4.Generic.Cycles.closed_covBy_iff i).mp h)

theorem value_divisor [IsIntegral W] [AlgebraicGeometry.IsNoetherian W]
    (a : ∀ y : W, LocalRing y) :
    ∃ b : Z W, ∀ (y : W), y = genericPoint W → ∀ v : (LocalRing y)ˣ, v.val = a y → DivOf y v b := by
  by_cases h : IsUnit (a (genericPoint W))
  · obtain ⟨b,hs,ho⟩ := finiteDivisors_of_noetherian W _ _ h
    refine ⟨b,?_⟩
    rintro _ rfl v e
    exact ⟨hs,fun t ht => e.symm ▸ ho t ht⟩
  · refine ⟨0,?_⟩
    rintro _ rfl v e
    exact (h (e ▸ v.isUnit)).elim

theorem opposite {z b : Z Y} (n m : ℕ) (h : z = (n : ℤ) • b) (e : -z = (m : ℤ) • b) :
    z = 0 := by
  ext y
  have a := DFunLike.congr_fun h y
  have c := DFunLike.congr_fun e y
  rw [Finsupp.smul_apply,smul_eq_mul] at a
  rw [Finsupp.neg_apply,Finsupp.smul_apply,smul_eq_mul] at c
  rw [Finsupp.zero_apply]
  rcases le_total 0 (b y) with l|l
  · have := mul_nonneg (Int.natCast_nonneg n) l
    have := mul_nonneg (Int.natCast_nonneg m) l
    omega
  · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) l
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) l
    omega

theorem pulled_multiple [IsIntegral W] (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : T ⟶ W) [IsProper q] (w : T) (v : (LocalRing (q w))ˣ) {d : Z T} {b : Z W}
    (hd : DivOf w (pullUnit q w v) d) (hb : q w = genericPoint W → DivOf (q w) v b)
    (dim : Order.height w = Order.height (genericPoint W)) :
    ∃ n : ℕ, directImage q d = (n : ℤ) • b := by
  by_cases h : Order.height w = Order.height (q w)
  · have e : q w = genericPoint W := by
      by_contra ne
      have lt := Order.height_add_one_le (Low.strict_generic ne)
      rw [← h,dim] at lt
      exact ((ENat.lt_add_one_iff (height_fin p _)).mpr le_rfl).not_ge lt
    exact ⟨_,pulled_equal q w v hd (hb e) (norm_formula p q w) h⟩
  · refine ⟨0,?_⟩
    rw [directImage_of_height_drop q d hd.1 (step_at (q ≫ p) w)
      (lt_of_le_of_ne (height_proper_le q _) (Ne.symm h)),
      fiber_zero q _ d (pulled_coeff q _ v hd),Finsupp.single_zero,ite_self,Nat.cast_zero,zero_smul]

theorem graph_cancel [IsIntegral W] [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian T]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (f : X ⟶ Y) [IsProper f]
    (r : T ⟶ X) [IsProper r] (q : T ⟶ W) [IsProper q] (π : W ⟶ Y) [IsProper π]
    (e : r ≫ f = q ≫ π) (g : W ⟶ projectiveSpace k 1)
    (sq : IsPullback r (q ≫ g) (f ≫ p) (projectiveMap k 1))
    (x : X) (dim : Order.height x = Order.height (genericPoint W))
    (u : (LocalRing x)ˣ) (z : Z X) (hz : DivOf x u z) : directImage f z = 0 := by
  classical
  obtain ⟨v,hv⟩ := graph_point (f ≫ p) r _ sq
  obtain ⟨b,hb⟩ := value_divisor (fun y : W => readAt g y v)
  have mult (a : (LocalRing x)ˣ) (c : Z X) (hc : DivOf x a c) :
      ∃ n : ℕ, directImage f c = (n : ℤ) • directImage π b := by
    let A : ∀ t : X, LocalRing t := Function.update (fun _ => 0) x a.val
    have ha : A x = a.val := Function.update_self ..
    obtain ⟨w,hw,hdeg,hval⟩ := hv x A
    subst x
    rw [readAt_comp,readAt,ha] at hval
    let t := readAt g (q w) v
    have unit : IsUnit t := by
      rw [← isUnit_map_iff (q.stalkMap w).hom,← IsLocalRing.residue_ne_zero_iff_isUnit,
        ← hval,IsLocalRing.residue_ne_zero_iff_isUnit]
      exact a.isUnit.map _
    obtain ⟨d,hs,ho⟩ := finiteDivisors_of_noetherian T w _ (pullUnit r w a).isUnit
    have hd : DivOf w (pullUnit r w a) d := ⟨hs,ho⟩
    have hr := (ResidueHeight.height_image (f ≫ p) r w (by change r.residueDegree w ≠ 0; rw [hdeg]; decide)).symm
    have hpush := pulled_equal r w a hd hc (norm_formula (f ≫ p) r w) hr
    rw [hdeg,Nat.cast_one,one_smul] at hpush
    obtain ⟨n,hn⟩ := pulled_multiple (π ≫ p) q w unit.unit (hd.of_residue_eq hval)
      (fun he => hb _ he _ rfl) (hr.trans dim)
    refine ⟨n,?_⟩
    rw [← hpush,← AddMonoidHom.comp_apply,← directImage_comp,e,directImage_comp,
      AddMonoidHom.comp_apply,hn,map_zsmul]
  obtain ⟨n,hn⟩ := mult u z hz
  have hi : DivOf x u⁻¹ (-z) := by
    refine ⟨fun y h => hz.1 y (by simpa using h),fun y h => ?_⟩
    rw [Finsupp.neg_apply]
    exact order_inv h.1.le _ (hz.2 y h)
  obtain ⟨m,hm⟩ := mult _ _ hi
  rw [map_neg] at hm
  exact opposite n m hn hm

#print axioms graph_cancel
end H4.Work.T03
end
