import H4Work04Chern
import H4OpenChow
import H4GenericResolution

/-!
# 第一 Chern 作用の平坦な前埋め込みへの制限

開部分と一般ファイバーを同時に扱う。主因子の持ち上げにより、
制限後の空間の準射影性や基礎体を改めて選ぶ必要がない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Low
namespace H4.Work.T04
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
section
variable {X U : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian U]
    (j : U ⟶ X) [IsPreimmersion j] [Flat j] (L : Frames X) (m : ℤ)

theorem restrict_frame (x : U) :
    onOpen j (L.frameCycle (j x)) = (L.pull j).frameCycle x := by
  ext y
  change L.frameCycle (j x) (j y) = _
  by_cases h : y ⋖ x
  · have h' := (open_covBy j).mpr h
    rw [Frames.frameAt _ h',Frames.frameAt _ h]
    refine order_unique h.1.le ?_ (ordAt_spec h _)
    rw [Frames.pull_ratio,← open_order]
    exact ordAt_spec h' _
  · rw [L.frameAway (mt (open_covBy j).mp h),Frames.frameAway _ h]

theorem restrict_first_linear (z : H4.Generic.Cycles.Cycle X) :
    openChow j m (linear (L.firstPrime m) z) =
      linear ((L.pull j).firstPrime m) (onOpen j z) := by
  have e : (openChow j m).comp (linear (L.firstPrime m)) =
      (linear ((L.pull j).firstPrime m)).comp (onOpen j) := by
    apply Finsupp.addHom_ext
    intro x n
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,linear_single,map_zsmul]
    by_cases h : x ∈ Set.range j
    · obtain ⟨x,rfl⟩ := h
      rw [onOpen_single,linear_single]
      exact congrArg (fun w => n • cl m w) (restrict_frame j L x)
    · have zero : onOpen j (L.frameCycle x) = 0 := by
        ext y
        exact L.frameAway (fun c => h (generalization_mem j (x:=y) c.1.le))
      rw [onOpen_outside j h,map_zero]
      change n • cl m (onOpen j (L.frameCycle x)) = 0
      rw [zero,map_zero,smul_zero]
  exact DFunLike.congr_fun e z

theorem kills_restrict (h : Kills (L.firstPrime m)) : Kills ((L.pull j).firstPrime m) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := lift_open_principal j z hz
  rw [← restrict_first_linear,h w hw,map_zero]

theorem cap_restrict (h : Kills (L.firstPrime m)) (v : CH X m) :
    openChow j m (L.cap m h v) = (L.pull j).cap m (kills_restrict j L m h) (openChow j m v) := by
  obtain ⟨z,rfl⟩ := cl_surj m v
  exact restrict_first_linear j L m z

end
section
variable {S X V : Scheme.{0}} [IsIntegral X] (s : X ⟶ S) (p : V ⟶ S)
  [AlgebraicGeometry.IsNoetherian (total s p)] [AlgebraicGeometry.IsNoetherian (fiber s p)]
  {k : Type} [Field k] [Infinite k] {q : total s p ⟶ Spec (.of k)} [LocallyOfFiniteType q]
  (qp : H4.LM.QuasiProjective q) (L : Frames (total s p)) (m : ℤ)

local instance inclFlat : Flat (incl s p) := by
  have : Flat (H4.Generic.eta X) := H4.Generic.flatStalk X (genericPoint X)
  rw [H4.Generic.Cycles.factorization]
  infer_instance

theorem first_generic (v : CH (total s p) m) :
    resCH s p m (first L m qp v) =
      (L.pull (incl s p)).cap m (kills_restrict _ L m (kills qp L m)) (resCH s p m v) :=
  cap_restrict (incl s p) L m (kills qp L m) v

theorem first_generic_prime {v : CH (total s p) m} {y : fiber s p}
    (e : resCH s p m v = prime m y) :
    resCH s p m (first L m qp v) = (L.pull (incl s p)).firstPrime m y := by
  rw [first_generic,e,Frames.cap_prime]
end

#print axioms cap_restrict
#print axioms first_generic_prime
end H4.Work.T04
end
