import H4D5Comparison

/-! # 被覆上の座標比較から超平面直線の枠変換へ -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line GermAt)
open H4.LM.Bertini (Values)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000

variable {X Y : Scheme.{0}}

private theorem specialize {s : Values Y} {H : Line Y} {x y : Y} (h : x ⤳ y)
    (a : GermAt y (fun z => s z * ((H.frame y z)⁻¹).val)) :
    germ h (s y * ((H.frame y y)⁻¹).val) = s x * ((H.frame y x)⁻¹).val := by
  obtain ⟨U,hy,t,ht⟩ := a
  exact (congrArg (germ h) (ht y hy).symm).trans ((germ_of_section h hy t).trans (ht x _))

/-- 各点で一つの生成切断があれば、茎ごとの単元は枠変換の法則を満たす。 -/
theorem change_local (H M : Line Y) (c : ∀ y : Y, (LocalRing y)ˣ)
    (gen : ∀ y : Y, ∃ s t : Values Y, IsUnit (t y) ∧
      GermAt y (fun z => s z * ((H.frame y z)⁻¹).val) ∧
      GermAt y (fun z => t z * ((M.frame y z)⁻¹).val) ∧
      ∀ x : Y, x ⤳ y → s x = (c x).val * t x) :
    Nonempty (Frames.FrameChange (frames H) (frames M)) := by
  let a := fun y z : Y => c z * (M.frame y z / H.frame y z)
  refine ⟨⟨fun z => a z z,?_⟩⟩
  intro x y h
  obtain ⟨s,t,hy,hs,ht,eq⟩ := gen y
  have mul (z : Y) (hz : z ⤳ y) :
      s z * ((H.frame y z)⁻¹).val = (a y z).val * (t z * ((M.frame y z)⁻¹).val) := by
    rw [eq z hz]
    simp only [a,div_eq_mul_inv,Units.val_mul]
    calc
      _ = (c z).val * (t z * ((H.frame y z)⁻¹).val) *
          ((M.frame y z).val * ((M.frame y z)⁻¹).val) := by rw [Units.mul_inv,mul_one,mul_assoc]
      _ = _ := by ring
  have e := specialize (s:=s) (H:=H) h hs
  have ht' := specialize (s:=t) (H:=M) h ht
  have unit := (hy.mul ((M.frame y y)⁻¹).isUnit).map (germ h)
  rw [ht'] at unit
  rw [mul y (show y ≤ y from le_rfl),map_mul,ht',mul x h] at e
  have he := unit.mul_right_cancel e
  rw [ratio,ratio,he,← Units.val_mul,← Units.val_mul]
  apply congrArg Units.val
  dsimp only [a]
  simp only [div_eq_mul_inv]
  calc
    _ = (c x * (M.frame x x * (H.frame y x)⁻¹)) * (H.frame x x * (H.frame x x)⁻¹) := by
      ac_rfl
    _ = (c x * (M.frame x x * (H.frame y x)⁻¹)) * (M.frame y x * (M.frame y x)⁻¹) := by
      rw [mul_inv_cancel,mul_inv_cancel]
    _ = _ := by ac_rfl

variable {K L : Type} [Field K] [Field L] {P Q : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of K)} {q : Y ⟶ Spec (.of L)} {d : Y ⟶ X}
    {s : P ⟶ Spec (.of K)} {t : Q ⟶ Spec (.of L)} {i : P ⟶ X} {e : Q ⟶ Y}
    {j : Q ⟶ P}

theorem Frame.entry_germ (F : Frame p n) {g : Y ⟶ X} {H : Line Y} (b : Direction p g H)
    (y : Y) (hy : g y ∈ F.V) (a : Fin (n+1)) :
    GermAt y (fun z => F.entries b a z * ((H.frame y z)⁻¹).val) := by
  cases a using Fin.cases with
  | zero => exact b.regular y
  | succ a =>
    obtain ⟨V,hv,h,w,hw⟩ := b.localForm _ (F.a a) y hy
    refine ⟨V,hv,w,fun z hz => ?_⟩
    dsimp only
    rw [F.entry b a z (h hz)]
    exact hw z hz

variable {A : Projectivization p s i} {B : Projectivization q t e} (C : Comparison A B d j)

theorem Comparison.change :
    Nonempty (Frames.FrameChange (frames B.hyperplane) (frames (A.hyperplane.pull C.r))) := by
  apply change_local _ _ C.scale
  intro y
  obtain ⟨m,F,hy⟩ := C.cover (e (B.space.f y))
  have hx := C.mem F C.r B.space.f C.proj_eq y hy
  obtain ⟨a,ha⟩ : ∃ a, IsUnit (F.F.entries A.quotient a (C.r y)) := by
    rcases F.F.unit_at A.quotient (C.r y) hx with h|⟨a,h⟩
    · exact ⟨0,h⟩
    · exact ⟨a.succ,by rwa [F.F.entry A.quotient a _ hx]⟩
  refine ⟨F.G.entries B.quotient a,Homogeneous.read C.r (F.F.entries A.quotient) a,
    ha.map (C.r.stalkMap y).hom,F.G.entry_germ B.quotient y hy a,?_,?_⟩
  · have u := GermAt.pull C.r (x:=y) (F.F.entry_germ A.quotient (C.r y) hx a)
    simp only [map_mul] at u
    exact u
  · intro x h
    exact C.coord F x (h.mem_open ((B.space.f ≫ₘ e) ⁻¹ᵁ F.G.V).isOpen hy) a

#print axioms Comparison.change

end H4.Stacks433.Cotangent
end
