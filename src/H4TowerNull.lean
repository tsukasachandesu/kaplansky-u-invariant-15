import Mathlib

/-! # 余次元二のサイクルの消滅に使う三つの性質

N J は各高さ二の点で J の局所余長が有限で、
それらを係数とするサイクルが主因子の和になることを想定する。
関係は R / (Q : a) から R / Q への a 倍と、R / (Q + (a)) への射影で得る。
-/
namespace H4.Tower

structure NullLaws {R : Type} [CommRing R] (N : Ideal R → Prop) : Prop where
  top : N ⊤
  pair : ∀ a b : R, IsRelPrime a b → N (Ideal.span {a,b})
  add : ∀ (Q : Ideal R) (a : R), N (Q.colon {a}) → N (Q ⊔ Ideal.span {a}) → N Q
  quotient : ∀ (Q : Ideal R) (a : R), N Q → N (Q.colon {a}) → N (Q ⊔ Ideal.span {a})
  colon : ∀ (Q : Ideal R) (a : R), N Q → N (Q ⊔ Ideal.span {a}) → N (Q.colon {a})

end H4.Tower
