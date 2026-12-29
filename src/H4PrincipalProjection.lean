import H4ProjectionNorm
import H4ToddReduction

/-!
# 主因子の条件を射影空間の射影に限定する

LevineMorelGraded の閉埋め込み・射影射の分解を H4 の剰余体での
NormFormula と一般ファイバーの CurveDegree に接続する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM
open Generic.Cycles Generic.Cycles.Product LogModel Truncated
variable {k : Type} [Field k] {P T : Scheme.{0}} {p : P ⟶ Spec (.of k)}

theorem unit_lift {x : T} {u : kappa x} {z : Z T} (hz : DivisorAt x u z) :
    ∃ a : (LocalRing x)ˣ, IsLocalRing.residue _ a.val = u ∧ DivOf x a z := by
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective u
  have h := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hz.1
  exact ⟨h.unit,rfl,divOf_iff_at.mpr hz⟩

theorem PrincipalNorm.norm {f : T ⟶ P} (H : PrincipalNorm f) : NormFormula f := by
  intro x u z hz he
  obtain ⟨a,rfl,ha⟩ := unit_lift hz
  have h := H x a z ha
  rw [if_pos he] at h
  obtain ⟨b,hb,hz'⟩ := h
  change IsLocalRing.residue _ b.val = residueNorm f x (IsLocalRing.residue _ a.val) at hb
  rw [← hb]
  exact divOf_iff_at.mp hz'

theorem PrincipalNorm.drop {f : T ⟶ P} (H : PrincipalNorm f) {x : T}
    {u : kappa x} {z : Z T} (hz : DivisorAt x u z) (h : Order.height x ≠ Order.height (f x)) :
    directImage f z = 0 := by
  obtain ⟨a,_,ha⟩ := unit_lift hz
  simpa only [if_neg h] using H x a z ha

theorem PrincipalNorm.curve {a : Source p} (H : PrincipalNorm a.f) : CurveDegree a := by
  intro x u z hz e
  have fin : Order.height x ≠ ⊤ := ne_of_lt
    ((Order.height_mono (show x ≤ genericPoint a.Y from (genericPoint_spec a.Y).specializes trivial)).trans_lt
      (lt_top_iff_ne_top.mpr a.finiteDim))
  have ne : Order.height (a.f x) ≠ ⊤ := by
    intro ht
    exact fin (by rw [← e,ht,top_add])
  have lt : Order.height (a.f x) < Order.height x := by
    rw [← e]
    exact (ENat.lt_add_one_iff ne).mpr le_rfl
  have h := H.drop hz lt.ne'
  rw [directImage_of_height_drop a.f z hz.2.1 (height_step a x) lt,if_pos e] at h
  exact Finsupp.single_eq_zero.mp h

theorem norm_closed (i : T ⟶ P) [IsClosedImmersion i] : NormFormula i :=
  (PrincipalNorm.of_closed i).norm

theorem curve_closed (a : Source p) [IsClosedImmersion a.f] : CurveDegree a :=
  (PrincipalNorm.of_closed a.f).curve

theorem ProjectionNorm.graph (H : ProjectionNorm p) (log : LogResolution p) :
    (images p).GraphInput := graph_of_norm log fun a => (H.source a).norm

def ProjectionNorm.chern [LocallyOfFiniteType p] (H : ProjectionNorm p)
    (cap : ∀ a : Source p, ℕ → AddMonoid.End (CH a.Y 8)) : ChernData p :=
  fromCycles (fun a => (H.source a).norm) (fun a => (H.source a).curve) cap

#print axioms norm_closed
#print axioms curve_closed
#print axioms ProjectionNorm.graph
#print axioms ProjectionNorm.chern
end H4.LM
end
