import H4ExcLine

/-!
# 中心の座標近傍と例外因子の斉次座標

中心がエタール座標のうち n+1 個で切り出されるアフィン近傍をとる。ブローアップ上で
その座標の引き戻しは例外因子のイデアルに入り、直線束の切断 `τ r` を与える。
標準近傍 `B t` の上では `τ r` は共通の単元倍を除いて `B t` の座標そのものになる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hironaka Desingularization.Blowup
open H4.LM H4.LM.Bertini H4.LM.LogModel H4.Generic.Cycles
namespace H4.Stacks433.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (.of k)) (K : X.IdealSheafData)
  (n : ℕ)

/-- 中心の座標近傍。アフィン開集合上のエタール座標で、中心が n+1 個の座標で切り出される。 -/
structure CentreChart where
  U : X.Opens
  aff : IsAffineOpen U
  m : ℕ
  c : EtaleChart p U m
  S : Finset (Fin m)
  hZ : restrictIdeal K U = c.coordIdeal S
  card : S.card = n + 1

namespace CentreChart
variable {p K n} (C : CentreChart p K n)

/-- 中心を切り出す座標の番号付け。 -/
def idx : Fin (n + 1) ≃ C.S := (Finset.equivFinOfCardEq C.card).symm

/-- 第 r 斉次座標に対応するエタール座標。 -/
def co (r : Fin (n + 1)) : Fin C.m := (C.idx r).1

theorem co_mem (r : Fin (n + 1)) : C.co r ∈ C.S := (C.idx r).2

theorem co_inj {r t : Fin (n + 1)} (h : C.co r = C.co t) : r = t :=
  C.idx.injective (Subtype.ext h)

theorem exists_co {s : Fin C.m} (hs : s ∈ C.S) : ∃ r, C.co r = s :=
  ⟨C.idx.symm ⟨s, hs⟩, by simp [co]⟩

variable {X₁ : Scheme.{0}} {π : X₁ ⟶ X} (hπ : IsBlowupAlongIdealSheaf π K)

/-- 第 r 標準近傍。 -/
def B (r : Fin (n + 1)) : BlowupChart π C.c C.S (C.co r) :=
  stdBlowupChart π C.c C.S hπ C.hZ (C.co r) (C.co_mem r)

theorem B_pullback (r : Fin (n + 1)) :
    IsPullback (C.B hπ r).chart.map (π.resLE C.U (C.B hπ r).domain (C.B hπ r).domain_le)
      (substMap k C.m C.S (C.co r)) C.c.map :=
  isPullback_stdBlowupChart π C.c C.S hπ C.hZ (C.co r) (C.co_mem r)

theorem B_affine (r : Fin (n + 1)) : IsAffineOpen (C.B hπ r).domain :=
  isAffineOpen_stdBlowupChart_domain C.aff hπ C.hZ (C.co_mem r)

/-- 標準近傍のアフィン開集合。 -/
def D (r : Fin (n + 1)) : X₁.affineOpens := ⟨(C.B hπ r).domain, C.B_affine hπ r⟩

theorem D_ideal (r : Fin (n + 1)) :
    (K.comap π).ideal (C.D hπ r) = Ideal.span {(C.B hπ r).chart.coord (C.co r)} :=
  exceptionalIdeal_ideal_stdBlowupChart_domain C.aff hπ C.hZ (C.co_mem r)

theorem exists_mem_B {x : X₁} (hx : x ∈ π ⁻¹ᵁ C.U) : ∃ r, x ∈ (C.B hπ r).domain := by
  obtain ⟨s, hs, h⟩ := exists_mem_stdBlowupChart π C.c C.S hπ C.hZ x hx
  obtain ⟨r, rfl⟩ := C.exists_co hs
  exact ⟨r, h⟩

/-- 中心の第 r 座標の引き戻し。 -/
def φ (r : Fin (n + 1)) : Γ(X₁, π ⁻¹ᵁ C.U) := (π.app C.U).hom (C.c.coord (C.co r))

theorem φ_res (r t : Fin (n + 1)) :
    X₁.presheaf.map (homOfLE (C.B hπ t).domain_le).op (C.φ r) =
      (π.appLE C.U (C.B hπ t).domain (C.B hπ t).domain_le).hom (C.c.coord (C.co r)) := rfl

/-- 標準近傍 `B t` の上での第 r 斉次座標。 -/
def ratio (t r : Fin (n + 1)) : Γ(X₁, (C.B hπ t).domain) :=
  if r = t then 1 else (C.B hπ t).chart.coord (C.co r)

theorem φ_res_eq (r t : Fin (n + 1)) :
    X₁.presheaf.map (homOfLE (C.B hπ t).domain_le).op (C.φ r) =
      C.ratio hπ t r * (C.B hπ t).chart.coord (C.co t) := by
  rw [φ_res, ratio]
  by_cases h : r = t
  · subst h
    rw [if_pos rfl, one_mul, BlowupChart.appLE_coord_self]
  · rw [if_neg h, BlowupChart.appLE_coord_of_mem _ _ (C.co_mem r) (fun e => h (C.co_inj e))]

include hπ in
theorem φ_in (r : Fin (n + 1)) : InIdeal (I := K.comap π) (π ⁻¹ᵁ C.U) (C.φ r) := by
  intro z hz
  obtain ⟨t, ht⟩ := C.exists_mem_B hπ hz
  refine ⟨C.D hπ t, ht, (C.B hπ t).domain_le, ?_⟩
  rw [C.D_ideal hπ t]
  change X₁.presheaf.map (homOfLE (C.B hπ t).domain_le).op (C.φ r) ∈ _
  rw [C.φ_res_eq hπ r t]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

variable [IsIntegral X₁] (G : Gens (K.comap π))

/-- 第 r 斉次座標の切断。 -/
def τ (r : Fin (n + 1)) : Values X₁ := value G (C.φ_in hπ r)

theorem τ_section (r : Fin (n + 1)) : IsSectionOn (idealLine G) (π ⁻¹ᵁ C.U) (C.τ hπ G r) :=
  value_section G (C.φ_in hπ r)

/-- 標準近傍の上で、斉次座標は共通の単元倍を除いてその近傍の座標になる。 -/
theorem τ_on_B {t : Fin (n + 1)} {x : X₁} (hx : x ∈ (C.B hπ t).domain) :
    ∃ w : (X₁.presheaf.stalk x)ˣ, ∀ r,
      C.τ hπ G r x = w.val * X₁.presheaf.germ _ x hx (C.ratio hπ t r) := by
  have hxU : x ∈ π ⁻¹ᵁ C.U := (C.B hπ t).domain_le hx
  obtain ⟨u, hu⟩ := ratio_unit (K.comap π) (C.D hπ t) (G.V x) hx (G.mem x) (C.D_ideal hπ t)
    (G.span x)
  have hu' : X₁.presheaf.germ (C.B hπ t).domain x hx ((C.B hπ t).chart.coord (C.co t)) =
      u.val * X₁.presheaf.germ (G.V x).1 x (G.mem x) (G.e x) := hu
  refine ⟨u * (idealLine G).frame x x, fun r => ?_⟩
  have e := quot_spec G (C.φ_in hπ r) hxU
  rw [← X₁.presheaf.germ_res_apply (homOfLE (C.B hπ t).domain_le) x hx (C.φ r)] at e
  change X₁.presheaf.germ _ x hx (X₁.presheaf.map (homOfLE (C.B hπ t).domain_le).op (C.φ r)) = _
    at e
  rw [C.φ_res_eq hπ r t, map_mul, hu', ← mul_assoc] at e
  have q := (mul_right_cancel₀ (germ_gen_ne G x) e).symm
  change quot G (C.φ_in hπ r) x * ((idealLine G).frame x x).val = _
  rw [q, Units.val_mul]
  ring

theorem τ_unit_B {t : Fin (n + 1)} {x : X₁} (hx : x ∈ (C.B hπ t).domain) :
    IsUnit (C.τ hπ G t x) := by
  obtain ⟨w, hw⟩ := C.τ_on_B hπ G hx
  rw [hw t, ratio, if_pos rfl, map_one, mul_one]
  exact w.isUnit

#print axioms τ_on_B
#print axioms τ_unit_B
end CentreChart
end H4.Stacks433.Exceptional
end
