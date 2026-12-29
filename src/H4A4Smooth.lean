import H4A4Charts
import ResolutionCharZero.Coordinates.SNCPrependHypersurface
import ResolutionCharZero.Principalization.DimEtaleBaseChange

/-! # 滑らかな整スキームでは接束の二つの射影化の次元仮定は不要

Hironaka のエタール座標から微分の基底を取り、一般点の茎で各座標の個数を
比較する。その個数を高さと同定して A4 の整数作用を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology Hironaka TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Source source_noetherian)
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {V : X.Opens} {m n : ℕ}

def of_etale (h : IsAffineOpen V) (c : EtaleChart p V n) : Frame p n where
  V := V
  affine := h
  a := c.coord
  basis := by
    let _ := sectionsAlgebra k p V
    let _ := c.algebra
    have := c.algebra_formallyEtale h
    have := c.isScalarTower
    let b := EtaleCoordinates.basisKaehler k (ULift.{0} (Fin n)) Γ(X,V)
    refine ⟨b.reindex Equiv.ulift,fun j => ?_⟩
    rw [Module.Basis.reindex_apply]
    exact basisKaehler_apply_up_eq_D_coord c rfl rfl j

theorem Frame.rank_eq (F : Frame p n) (G : Frame p m) (x : X) (hx : x ∈ F.V) (hy : x ∈ G.V) :
    n = m := by
  let _ := stalkAlgebra k p x
  obtain ⟨a,_⟩ := F.at_stalk x hx
  obtain ⟨b,_⟩ := G.at_stalk x hy
  simpa only [Fintype.card_fin] using
    (Module.finrank_eq_card_basis a).symm.trans (Module.finrank_eq_card_basis b)

variable [IsIntegral X]

theorem dim_height (X : Scheme.{0}) [IsIntegral X] :
    topologicalKrullDim X = (Order.height (genericPoint X) : WithBot ℕ∞) := by
  have e : topologicalKrullDim X = Order.krullDim X :=
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=↥X))
  rw [e,Order.krullDim_eq_iSup_height_of_nonempty]
  exact WithBot.coe_eq_coe.mpr
    (le_antisymm (iSup_le fun x : X => Order.height_mono (show x ≤ genericPoint X from genericPoint_specializes x))
      (le_iSup Order.height (genericPoint X)))

variable (p) [Smooth p]

theorem etale_rank (c : EtaleChart p V n) (h : IsAffineOpen V) (x : X) (hx : x ∈ V) :
    (Order.height (genericPoint X)).toNat = n := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have lo := etaleChart_dim_le_topologicalKrullDim p c h ⟨x,hx⟩
  have hi : topologicalKrullDim X ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
    apply topologicalKrullDim_le_of_forall_ringKrullDim_stalk_le
    intro y
    obtain ⟨W,m,hy,a,⟨d⟩⟩ := exists_etaleChart p y
    have eq := (of_etale h c).rank_eq (of_etale a d) (genericPoint X)
      ((genericPoint_specializes x).mem_open V.isOpen hx)
      ((genericPoint_specializes y).mem_open W.isOpen hy)
    rw [eq]
    exact ringKrullDim_stalk_le_of_etaleChart_noetherian p d y hy
  have e := le_antisymm hi lo
  rw [dim_height] at e
  rw [WithBot.coe_eq_coe.mp e,ENat.toNat_natCast]

theorem covered : Covered p (Order.height (genericPoint X)).toNat := by
  intro x
  obtain ⟨U,m,hx,h,⟨c⟩⟩ := exists_etaleChart p x
  rw [etale_rank p c h x hx]
  exact ⟨of_etale h c,hx⟩

variable [CharZero k]

theorem smooth_dimensions (M : Models p) : A4.Dimensions M :=
  dimensions M (covered p) fun W => covered (W.f ≫ₘ p)

/-- A4 の作用の一致。独立した相対次元や局所座標を要求しない。 -/
theorem cap_reduce (M : Models p) (W : Source p) (i : ℕ) (z : CH W.Y 0) :
    letI := source_noetherian p W
    reduce 8 (A3.act (W.f ≫ₘ p) 0 (A4.virtualTangent M W) i z) =
      cap M A3.projections W i (reduce 8 z) :=
  A4.cap_reduce M (smooth_dimensions p M) W i z

#print axioms covered
#print axioms smooth_dimensions
#print axioms cap_reduce
end H4.Stacks433.Cotangent
end
