import H4SeedAmbientRead
import H4LowStep

/-!
# 補正群の周囲の三成分から共通の係数を読む

係数の整数代表の選択は加法的である必要がない。加法性を使うのは
周囲の三成分で、代表元に戻るときだけ encode_eq を使う。
-/
noncomputable section
open Kaplansky H4.LM.Corrected H4.LM.IAS H4.Initial
namespace H4.Work.T10
open H4.Initial.Incidence.AmbientBasis
set_option maxHeartbeats 700000

def decode (x : Triple) : Coeff :=
  ⟨x.1.val, -((x.2.1.val / 2 : ℕ) : ℤ), (x.2.2.val / 4 : ℕ)⟩

def Valid (x : Triple) : Prop := x.2.1.val % 2 = 0 ∧ x.2.2.val % 4 = 0

theorem valid_iff (x : Triple) : Valid x ↔ encode (decode x) = x := by
  have even : ∀ b : Z8, b.val % 2 = 0 ↔
      ((-2 * -((b.val / 2 : ℕ) : ℤ) : ℤ) : Z8) = b := by decide
  have four : ∀ c : Z8, c.val % 4 = 0 ↔
      ((4 * ((c.val / 4 : ℕ) : ℤ) : ℤ) : Z8) = c := by decide
  rcases x with ⟨a,b,c⟩
  simp only [Valid,decode,encode,Prod.mk.injEq,Int.cast_natCast,ZMod.natCast_zmod_val,true_and]
  exact and_congr (even b) (four c)

theorem valid_encode (a : Coeff) : Valid (encode a) := by
  have even : ∀ x : Z8, ((-2 : Z8) * x).val % 2 = 0 := by decide
  have four : ∀ x : Z8, ((4 : Z8) * x).val % 4 = 0 := by decide
  simp only [Valid,encode,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  exact ⟨even _,four _⟩

theorem valid_range (x : Triple) : Valid x ↔ x ∈ Set.range encode :=
  ⟨fun h => ⟨decode x,(valid_iff x).mp h⟩,by rintro ⟨a,rfl⟩; exact valid_encode a⟩

theorem decode_encode (a : Coeff) : same (decode (encode a)) a :=
  encode_eq.mp ((valid_iff _).mp (valid_encode a))

theorem Valid.add {x y : Triple} (hx : Valid x) (hy : Valid y) : Valid (x+y) := by
  obtain ⟨a,rfl⟩ := (valid_range _).mp hx
  obtain ⟨b,rfl⟩ := (valid_range _).mp hy
  rw [← encode_plus]
  exact valid_encode _

theorem valid_times (x : Triple) : Valid (times x) ↔ x.2.1.val % 2 = 0 := by
  have e : ∀ a : Z8, ((-2 : Z8)*a).val % 2 = 0 := by decide
  have c : ∀ b : Z8, ((-2 : Z8)*b).val % 4 = 0 ↔ b.val % 2 = 0 := by decide
  exact (and_iff_right (e x.1)).trans (c x.2.1)

theorem valid_square (x : Triple) : Valid (times (times x)) :=
  (valid_times _).mpr ((show ∀ a : Z8, ((-2 : Z8)*a).val % 2 = 0 by decide) x.1)

theorem tail_parity_raw (x : Triple) :
    bit (down x.1) ≠ 0 ↔ (decode (times x)).b % 2 ≠ 0 := by
  exact (show ∀ a : Z8, bit (down a) ≠ 0 ↔
    (-((((-2 : Z8) * a).val / 2 : ℕ) : ℤ)) % 2 ≠ 0 by decide) x.1

theorem shift_decode (x : Triple) (h : x.1 = 0) :
    shift (decode x) = decode x := by
  simp [shift,decode,h]

variable {u : H4.Initial.Incidence} (b : u.AmbientBasis)

theorem compare {x : Triple} (y : b.frame.M) (h : b.coords y.val = x) :
    same (decode x) (splitCoeff (b.frame.single y)) := by
  rw [← h,b.on_module]
  exact decode_encode _

theorem endpoint (x : u.A) (hx : b.red x = b.chow (factor 0)) :
    same (decode (b.coords (u.A.v * (u.A.v * x)))) ⟨0,0,1⟩ := by
  rw [b.endpoint _ hx]
  exact decode_encode _

#print axioms valid_range
#print axioms compare
#print axioms endpoint
end H4.Work.T10
end
