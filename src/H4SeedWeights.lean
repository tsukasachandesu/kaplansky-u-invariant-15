import H4SeedHigh
import H4SeedInitial

/-!
# 初期体での係数検出

余次元 8 では Whitney 関係で一次類の冪を消去してから持ち上げる。
余次元 5 で使う分裂後の座標は C₁⁵ と C₁ᵏ E_{5-k}, C₁ᵏ E_{8-k} (1 ≤ k ≤ 3)。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15 Kaplansky
namespace H4.Split

/-- 余次元 5 の計算で参照する七つの座標。 -/
structure Five (s : Split) : Prop where
  pure : s.single (s.C₁^5) = 0
  mixed : ∀ i k : ℕ, 1 ≤ k → k ≤ 3 → k+i = 5 ∨ k+i = 8 →
    s.single (s.C₁^k * s.E i) = 0

variable {s : Split}

theorem BasisFacts.five (b : s.BasisFacts) : s.Five :=
  ⟨b.pure,fun i k h l t => b.mixed i k (by omega) (by omega) h l⟩

theorem Word.single_two {x : s.A} (w : s.Word 2 x) :
    s.single x ∈ AddSubgroup.zmultiples (2 + R.v) := by
  rcases w.classify with rfl | ⟨i,k,lo,h,rfl⟩ | ⟨i,j,hi,hj,h,_⟩
  · rw [s.square_coord]; exact AddSubgroup.zero_mem _
  · rw [show k = 0 by omega,pow_zero,one_mul,show i = 2 by omega,s.single_C₂]
    exact AddSubgroup.mem_zmultiples _
  · omega

theorem Five.single_five (b : s.Five) {x : s.A} (w : s.Word 5 x) :
    s.single (s.A.v * x) ∈ AddSubgroup.zmultiples (R.v * (2 + R.v)) := by
  rcases w.classify with rfl | ⟨i,k,lo,h,rfl⟩ | ⟨i,j,hi,hj,h,y,rfl⟩
  · rw [s.single_v,b.pure,mul_zero]; exact AddSubgroup.zero_mem _
  · by_cases hk : k = 0
    · rw [hk, pow_zero, one_mul, show i = 5 by omega,s.single_v,s.single_C₅]
      exact AddSubgroup.mem_zmultiples _
    · rw [s.single_v, s.chern i lo (by omega),
        if_pos (by omega), mul_add (s.C₁^k), mul_left_comm _ 2, mul_left_comm _ s.A.v,
        two_mul (s.C₁^k * s.E i), map_add, map_add, s.single_v,
        b.mixed i k (by omega) (by omega) (.inl h),
        b.mixed (i+3) k (by omega) (by omega) (.inr (by omega))]
      simp
  · rw [← mul_assoc, s.chern i hi (by omega), s.chern j hj (by omega),
      s.kill_two, zero_mul, map_zero]
    exact AddSubgroup.zero_mem _

theorem Five.kill (b : s.Five) {x : s.A} (w : s.Word 5 x) :
    s.lambda8 (s.A.v * x) = 0 := by
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (b.single_five w)
  rw [lambda8,AddMonoidHom.comp_apply,← hm,map_zsmul,R.killed_vC₅,smul_zero]
end H4.Split

namespace H4.LM.Corrected.ChernLift
open Generic.Cycles Generic.Cycles.Frame
variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P]
  {p : P ⟶ Spec (.of k)} {A : Type*} [AddCommGroup A] [Module (ZMod 8) A]
  {C : Corrected p A} {R : Reduction C} {s : Split} {Q : Op P}

theorem lift_higher (a : ChernLift R s Q) {n : ℕ} {z : CH P 0}
    (hz : Higher Q n z) (hn : n ≤ 8) :
    ∃ x ∈ C.M (↑n : ℤ), R.red x = reduce 8 z ∧ s.A.v ^ 2 * a.res x = 0 := by
  induction hz with
  | @hit n z i hi w =>
    obtain ⟨x,⟨hx,_⟩,hr⟩ := a.lift w (by omega)
    obtain ⟨y,hy,he,hs⟩ := a.act i n (by omega) hn x hx z hr
    refine ⟨y,hy,he,?_⟩
    rw [hs,if_neg (by omega : i ≠ 1),← mul_assoc,s.chern i hi (by omega),
      s.kill_one,zero_mul]
  | @first n z w ih =>
    obtain ⟨x,hx,hr,hv⟩ := ih (by omega)
    obtain ⟨y,hy,he,hs⟩ := a.act 1 n (by decide) hn x hx z hr
    refine ⟨y,hy,he,?_⟩
    rw [hs,if_pos rfl,mul_left_comm,hv,mul_zero]

end H4.LM.Corrected.ChernLift

namespace H4.LM.IAS
open Generic.Cycles Generic.Cycles.Frame Generic.Cycles.Diagonal Corrected Truncated
variable {P X : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of K₀)} [LocallyOfFiniteType p]
  {ρ : CH P 0 →+ CH X 0} {D : Diagonal.Planes p} {l : Diagonal.Stage X P}
  {U : Op P} {s : Split} {u : Terms p} {r : Resolution p}

/-- 階数 6 の部分束の作用素から生成と初期値を同時に得る。
    余次元 8 の核公式も、分裂後の C₁⁷ の関係式も使わない。 -/
theorem seed_from_six (a : Diagonal.Chain D (rankSix U) (quotientChern U) 15 l ρ)
    (c : ChernLift (reduction u) s (quotientChern U)) (basis : s.Five)
    (h₂ : (corrected u).Formula r 2) (h₅ : (corrected u).Formula r 5)
    (x : (corrected u).M 2) :
    ∃ b e, same (splitCoeff (s.single (c.res x))) (generated b e) := by
  obtain ⟨sp₂,sp₅,_⟩ := a.initial_degrees a.quotient_whitney
  let g₂ : Generators (reduction u) 2 c.weightMap :=
    ⟨c.classes 2,fun _ h => h.1,c.span (n:=2) (by decide) sp₂,
      fun _ h => (c.weight_res _ h.1).trans (s.weight2 h.2)⟩
  let g₅ : Generators (reduction u) 5 (c.weightMap.comp (corrected u).v.toAddMonoidHom) :=
    ⟨c.classes 5,fun _ h => h.1,c.span (n:=5) (by decide) sp₅,fun _ h =>
      (c.weight_v h.1).trans (basis.kill h.2)⟩
  have read (z : Carrier P) : c.weightMap ((corrected u).v ((corrected u).v z)) =
      lastComponent c.weightMap ((reduction u).red z) := by
    change c.weightMap (timesV P (timesV P z)) = c.weightMap (0,0,(4 : ℤ) • z.1)
    rw [square]
  refine Generators.seed_of_ordinary h₂ h₅ g₂ g₅ (lastComponent c.weightMap) ?_
    (reduce 8 '' {z | Higher (quotientChern U) 8 z}) ?_ ?_
    (fun z => splitCoeff (s.single (c.res z))) (fun z => (c.weight_res _ z.property).trans (splitCoeff_weight _).symm) x
  · intro b _
    rw [← (reduction u).on_gen]
    exact read _
  · exact a.high_eight.trans (AddSubgroup.map_le_iff_le_comap.mpr
      ((AddSubgroup.closure_le _).mpr fun z hz => AddSubgroup.subset_closure ⟨z,hz,rfl⟩))
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hm,hy,he⟩ := c.lift_higher hz (by decide)
    rw [← hy,← read]
    rw [c.weight_vv hm,he,map_zero]

#print axioms seed_from_six
end H4.LM.IAS
end
