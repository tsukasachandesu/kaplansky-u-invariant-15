import H4FlagChart

/-! 標準開集合から V 全体への交点サイクルの比較。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Product.Moving
open H4.LM.BaseChange
namespace H4.Orthogonal.BigCell
variable {m n : ℕ} {k : Type} [Field k] {V : Scheme.{0}}
set_option maxHeartbeats 900000

/-- 各剰余体上での V の点と二つの Schubert 条件の表示。
    j はグラフ座標の開埋め込み。 -/
structure Realization (j : affine m k ⟶ V) (n : ℕ) where
  q : ∀ v : V, Form (V.residueField v) n
  frame : ∀ v, Frame (q v) m
  plane : ∀ v, OGr (q v) (m+1)
  graph_open : ∀ v, v ∈ Set.range j ↔ ∃ a b, plane v = (frame v).plane a b
  incidence : ∀ v, v ∈ closure ({j (incidencePt m k)} : Set V) ↔
    (frame v).line.val.submodule ≤ (plane v).U
  schubert : ∀ v, v ∈ closure ({j (schubertPt m k)} : Set V) ↔
    m ≤ Module.finrank (V.residueField v)
      ((plane v).U ⊓ (frame v).base.U : Submodule (V.residueField v) _)

namespace Realization
variable {j : affine m k ⟶ V} (d : Realization j n)

include d in
theorem in_chart {v : V} (h : v ∈ closure ({j (incidencePt m k)} : Set V) ∩
    closure {j (schubertPt m k)}) : v ∈ Set.range j := by
  apply (d.graph_open v).mpr
  exact ⟨0,0,((d.frame v).unique_point (d.plane v)).mp
    ⟨(d.incidence v).mp h.1,(d.schubert v).mp h.2⟩⟩

variable [IsOpenImmersion j]

include d in
theorem global_support :
    closure ({j (incidencePt m k)} : Set V) ∩ closure {j (schubertPt m k)} =
      {j (originPt m k)} := by
  have he (x y : affine m k) :
      j x ∈ closure ({j y} : Set V) ↔ x ∈ closure ({y} : Set (affine m k)) := by
    rw [← specializes_iff_mem_closure,← specializes_iff_mem_closure]
    exact j.isEmbedding.isInducing.specializes_iff
  have local_eq := (meet_support m k).trans (origin_closed m k).closure_eq
  ext v
  constructor
  · intro hv
    obtain ⟨x,rfl⟩ := d.in_chart hv
    have hx : x ∈ closure ({incidencePt m k} : Set (affine m k)) ∩ closure {schubertPt m k} :=
      ⟨(he _ _).mp hv.1,(he _ _).mp hv.2⟩
    rw [local_eq,Set.mem_singleton_iff] at hx
    rw [hx]; exact Set.mem_singleton _
  · rintro rfl
    have hx : originPt m k ∈ closure ({incidencePt m k} : Set (affine m k)) ∩
        closure {schubertPt m k} := by rw [local_eq]; exact Set.mem_singleton _
    exact ⟨(he _ _).mpr hx.1,(he _ _).mpr hx.2⟩

include d in
theorem closed : IsClosed ({j (originPt m k)} : Set V) :=
  d.global_support ▸ IsClosed.inter isClosed_closure isClosed_closure

omit [IsOpenImmersion j] in
include d in
/-- 旗の条件を点ごとに検査することで一般点の像を同定する。 -/
theorem image_generic {Q F : Scheme.{0}} (p : F ⟶ Q) (r : F ⟶ V) (x : Q)
    [IrreducibleSpace (p.fiber x)] [IsClosedImmersion (p.fiberι x ≫ r)]
    (flags : ∀ v, (∃ u : F, p u = x ∧ r u = v) ↔
      (d.frame v).line.val.submodule ≤ (d.plane v).U) :
    (p.fiberι x ≫ r) (genericPoint (p.fiber x)) = j (incidencePt m k) := by
  have im := (genericPoint_spec (p.fiber x)).image (p.fiberι x ≫ r).continuous
  rw [Set.image_univ,(p.fiberι x ≫ r).isClosedEmbedding.isClosed_range.closure_eq] at im
  apply im.eq
  rw [isGenericPoint_def]
  ext v
  rw [d.incidence, ← flags]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨y,rfl⟩ := (p.range_fiberι x).ge (show u ∈ p ⁻¹' {x} from hu)
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨p.fiberι x y,(p.range_fiberι x).le ⟨y,rfl⟩,rfl⟩

variable [AlgebraicGeometry.IsNoetherian V]

include d in
/-- 全成分が同じ開集合に入るため、交点数はそこで計算できる。
    この式は有理同値を取る前のサイクルの等式。 -/
theorem global_cycle (N : ℕ) :
    euler (pointIdeal m k) (oppositeIdeal m k) N •
      productCycle (𝟙 V) (𝟙 V)
        (Finsupp.single (j (incidencePt m k)) 1) (Finsupp.single (j (schubertPt m k)) 1) =
        Finsupp.single (j (originPt m k)) 1 := by
  rw [(intersection m k).2.2 N,one_smul,product_single,one_mul,one_smul]
  apply Flag.components_of_generic
  exact (d.closed.closure_eq.trans d.global_support.symm)

include d in
/-- 旗の入射サイクルで計算した大域的な交点類。 -/
theorem global_class {Q F : Scheme.{0}} [AlgebraicGeometry.IsNoetherian F]
    (p : F ⟶ Q) (r : F ⟶ V) (x : Q) (hx : IsClosed ({x} : Set Q))
    [IrreducibleSpace (p.fiber x)] [IsClosedImmersion (p.fiberι x ≫ r)]
    (flags : ∀ v, (∃ u : F, p u = x ∧ r u = v) ↔
      (d.frame v).line.val.submodule ≤ (d.plane v).U)
    (N : ℕ) (c : ℤ) :
    cl c (euler (pointIdeal m k) (oppositeIdeal m k) N •
      productCycle (𝟙 V) (𝟙 V) (Flag.corr p r (Finsupp.single x 1))
        (Finsupp.single (j (schubertPt m k)) 1)) = prime c (j (originPt m k)) := by
  rw [Flag.point_cycle p r x hx,d.image_generic p r x flags,d.global_cycle]
  rfl

end Realization
end H4.Orthogonal.BigCell
#print axioms H4.Orthogonal.BigCell.Realization.global_class
end
