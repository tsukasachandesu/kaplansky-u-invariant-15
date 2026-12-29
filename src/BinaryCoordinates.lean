import BinaryBasis
import Weighted
import QuadSteps

/-! Splitting a null direction into a binary orthogonal frame. -/

namespace Kap15.Binary
open Subform Module
variable {F E : Type} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {t : E} {a : Fin n → F} {x : Fin n → E} {u v : Fin n → F}

theorem pair_coords (hx : x = fun i => algebraMap F E (u i) + algebraMap F E (v i) * t)
    (z : Fin n → E) :
    B (fun i => algebraMap F E (a i)) z x =
      B (fun i => algebraMap F E (a i)) z (fun i => algebraMap F E (u i)) +
      B (fun i => algebraMap F E (a i)) z (fun i => algebraMap F E (v i)) * t := by
  rw [hx]
  simp only [B,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pair_base (hx : x = fun i => algebraMap F E (u i) + algebraMap F E (v i) * t)
    (w : Fin n → F) :
    B (fun i => algebraMap F E (a i)) (fun i => algebraMap F E (w i)) x =
      algebraMap F E (B a w u) + algebraMap F E (B a w v) * t := by
  rw [pair_coords hx,Bmap,Bmap]

theorem project_pair (ht : ∀ c, t ≠ algebraMap F E c)
    (hx : x = fun i => algebraMap F E (u i) + algebraMap F E (v i) * t)
    {w : Fin n → F} (h : B (fun i => algebraMap F E (a i)) (fun i => algebraMap F E (w i)) x = 0) :
    B a w u = 0 ∧ B a w v = 0 := by
  rw [pair_base hx] at h
  exact coords_unique ht _ _ h

theorem norm_coords {d : F} (hs : t^2 = algebraMap F E d)
    (hx : x = fun i => algebraMap F E (u i) + algebraMap F E (v i) * t) :
    Q (fun i => algebraMap F E (a i)) x =
      algebraMap F E (Q a u + d*Q a v) + algebraMap F E (2 * B a v u) * t := by
  let f := algebraMap F E
  have eq : x = fun i => 1 * f (u i) - (-t) * f (v i) := by
    rw [hx]
    funext i
    unfold f
    ring
  rw [eq,Qline,neg_sq,hs,← Qmap,← Qmap,← Bmap,Bsym a u v]
  rw [map_add,map_mul,map_mul,map_ofNat]
  ring

theorem direction [FiniteDimensional F E] [NeZero (2 : F)]
    (h : finrank F E = 2) (ha : Aniso a)
    {d : F} (hs : t^2 = algebraMap F E d) (ht : ∀ c, t ≠ algebraMap F E c)
    (hn : x ≠ 0) (hq : Q (fun i => algebraMap F E (a i)) x = 0) :
    ∃ v u : Fin n → F, Q a v ≠ 0 ∧ Q a u = -d*Q a v ∧ B a v u = 0 ∧
      x = fun i => algebraMap F E (u i) + algebraMap F E (v i) * t := by
  choose u v hu using fun i => coords h ht (x i)
  have hx := funext hu
  rw [norm_coords hs hx] at hq
  obtain ⟨he,hb⟩ := coords_unique ht _ _ hq
  refine ⟨v,u,?_,by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left he,
    (mul_eq_zero.mp hb).resolve_left (NeZero.ne _),hx⟩
  intro hqv
  have hv := ha v hqv
  have hu' := ha u (show Q a u = 0 by simpa only [hqv,mul_zero,add_zero] using he)
  apply hn
  rw [hx,hu',hv]
  funext i
  simp

end Kap15.Binary
