import H4Work10CoordinatesSpan

/-!
# 保存で使う座標を決定する

普段は分裂側の全次数 2 の核を必要としない。次数 5 の源に対する
中間係数の偶性と、未分裂側の (8) から次段での整除性を導く。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky
open H4.Generic.Cycles H4.LM H4.LM.Corrected H4.LM.Truncated
open Kap15.LowFlag H4.Initial.Incidence.AmbientBasis
namespace H4.Work.T10
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {k : Type} [Field k] {Y V : Scheme.{0}} [IsIntegral Y]
  {q : Y ⟶ Spec (.of k)} [LocallyOfFiniteType q] {t : Terms q}

def coord (t : Terms q) (read : Carrier Y →+ Triple) (x : (corrected t).M 2) : Coeff :=
  decode (read x.val)

def tail (t : Terms q) (read : Carrier Y →+ Triple) (x : (corrected t).M 5) : Coeff :=
  decode (read (timesV Y x.val))

private def admissible : AddSubgroup Triple where
  carrier := {x | Valid x}
  zero_mem' := by change Valid 0; exact ⟨rfl,rfl⟩
  add_mem' := fun h k => Valid.add h k
  neg_mem' := by
    intro x hx
    rcases x with ⟨a,b,c⟩
    exact ⟨(show ∀ v : Z8, v.val % 2 = 0 → (-v).val % 2 = 0 by decide) b hx.1,
      (show ∀ v : Z8, v.val % 4 = 0 → (-v).val % 4 = 0 by decide) c hx.2⟩

variable (read : Carrier Y →+ Triple)
    (zero : ∀ x, (read (timesV Y x)).1 = 0)
    (sqv : ∀ x, Valid (read (timesV Y (timesV Y x))))
    (even : ∀ a : Source q, codim a = 5 → Valid (read (timesV Y ((corrected t).gen a))))

include sqv even in
omit [LocallyOfFiniteType q] in
theorem valid_v (x : (corrected t).M 5) : Valid (read (timesV Y x.val)) := by
  let N := admissible.comap (read.comp (timesV Y).toAddMonoidHom)
  refine (corrected t).M_le 5 N ?_ ?_ x.property
  · intro a ha
    change Valid (read (timesV Y ((corrected t).gen a)))
    exact even a ha
  · rintro _ ⟨y,_,rfl⟩
    change Valid (read (timesV Y (timesV Y y)))
    exact sqv _

include zero sqv even in
omit [LocallyOfFiniteType q] in
theorem vread (x : (corrected t).M 5) :
    read (timesV Y x.val) = encode (shift (tail t read x)) := by
  have z : (read (timesV Y x.val)).1 = 0 := zero _
  rw [tail,shift_decode _ z]
  exact ((valid_iff _).mp (valid_v read sqv even x)).symm

variable {E L : Type} (red₀ : E → Two V) (res : Two V →+ Two Y)
  (idY : L ≃ (corrected t).M 2) (extend : E → L)
  (comm : ∀ x, twoMap (reduction t) (idY (extend x)) = res (red₀ x))
  (lift : Function.Surjective red₀) (onto : Function.Surjective res)
  {r : Resolution q} (h₂ : (corrected t).Formula r 2)

include sqv even comm lift onto h₂ in
theorem valid_step
    (hbase : ∀ a, Valid (read (idY (extend a)).val)) (x : L) :
    Valid (read (idY x).val) := by
  obtain ⟨c,hc⟩ := onto (twoMap (reduction t) (idY x))
  obtain ⟨a,rfl⟩ := lift c
  obtain ⟨γ,e⟩ := h₂.difference (reduction t) (idY x).property (idY (extend a)).property
    (congrArg Subtype.val (hc.symm.trans (comm a).symm))
  rw [e,map_add]
  exact (hbase a).add (valid_v read sqv even γ)

/-- 保存の両方の制限写像に共通の構成。read の三成分は同じ基底で比較する。 -/
def step (base : E → Coeff)
    (nat : ∀ x, read (idY (extend x)).val = encode (base x))
    (parity : ∀ a : Source q, codim a = 5 → Valid (read (timesV Y ((corrected t).gen a))))
    (v₀ : ∀ x, (read (timesV Y x)).1 = 0)
    (v₂ : ∀ x, Valid (read (timesV Y (timesV Y x))))
    (sq : ∀ x, twoMap (reduction t) (idY (extend x)) = res (red₀ x))
    (sur : Function.Surjective red₀) (onto' : Function.Surjective res)
    (ker : (corrected t).Formula r 2) :
    Kap15.LowFlag.Reduction (corrected t) base red₀ (coord t read ∘ idY) res where
  identify := idY
  extend := extend
  constant := reduction t
  commute := sq
  formula := ⟨r,ker⟩
  stable x := by
    change same (decode (read (idY (extend x)).val)) _
    rw [nat]
    exact decode_encode _
  read := read
  coords x := ((valid_iff _).mp (valid_step read v₂ parity red₀ res idY extend sq sur onto'
    ker (fun a => by rw [nat]; exact valid_encode _) x)).symm
  tail := tail t read
  vread := vread read v₀ v₂ parity

#print axioms valid_step
#print axioms step
end H4.Work.T10
end
