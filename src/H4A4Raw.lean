import H4A4Atlas

/-! # 商直線の茎ごとの貼り合わせ -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

open scoped Classical
open H4.LM.Bertini (Values)

/-- 直線の枠を選ぶ前の、定数成分と微分への評価。 -/
structure Raw (p : X ⟶ Spec (.of k)) (g : Y ⟶ X) where
  scalar : Values Y
  d : ∀ y, vector p g y

abbrev Test (X : Scheme.{0}) := Option (Σ O : X.Opens, Γ(X,O))

def domain : Test X → X.Opens
  | none => ⊤
  | some f => f.1

namespace Raw
variable {g : Y ⟶ X} {r : Z ⟶ X} {H : Line Y}

def ofDirection (a : Direction p g H) : Raw p g := ⟨a.scalar,a.d⟩

def value (a : Raw p g) : Test X → Values Y
  | none => a.scalar
  | some f => fun y => if h : g y ∈ f.1 then evaluate p g a.d f.1 f.2 y h else 0

theorem eval (a : Raw p g) {O : X.Opens} (f : Γ(X,O)) (y : Y) (hy : g y ∈ O) :
    a.value (some ⟨O,f⟩) y = evaluate p g a.d O f y hy := dif_pos hy

def Match (a : Raw p g) (b : Raw p r) (u : Y ⟶ Z) (y : Y) : Prop :=
  ∃ c : (LocalRing y)ˣ, ∀ i, a.value i y = c.val * u.stalkMap y (b.value i (u y))

theorem from_fits {h : Line Z} {a : Direction p g H} {b : Direction p r h}
    {u : Y ⟶ Z} (w : u ≫ₘ r = g) (e : Fits a b u) (y : Y) :
    Match (ofDirection a) (ofDirection b) u y := by
  subst g
  obtain ⟨c,hc,he⟩ := e y
  refine ⟨c,?_⟩
  rintro (_|⟨O,f⟩)
  · exact hc
  by_cases hy : r (u y) ∈ O
  · rw [eval _ f y hy,eval _ f (u y) hy]
    exact he O f hy hy
  have h₀ : (u ≫ₘ r) y ∉ O := hy
  simp only [value,dif_neg h₀,dif_neg hy,map_zero,mul_zero]

theorem Match.comp {a : Raw p g} {b : Raw p r} {u : Y ⟶ Z}
    {s : T ⟶ X} {c : Raw p s} {v : Z ⟶ T} {y : Y}
    (e : a.Match b u y) (h : b.Match c v (u y)) : a.Match c (u ≫ₘ v) y := by
  obtain ⟨l,hl⟩ := e
  obtain ⟨m,hm⟩ := h
  refine ⟨l * Units.map (u.stalkMap y).hom.toMonoidHom m,fun i => ?_⟩
  rw [hl,hm,map_mul,Units.val_mul,mul_assoc,Scheme.Hom.stalkMap_comp]
  rfl

theorem Match.cancel {a : Raw p g} {b : Raw p r} {u : Y ⟶ Z} [IsOpenImmersion u]
    {s : T ⟶ X} {c : Raw p s} {v : Z ⟶ T} {y : Y}
    (e : a.Match b u y) (h : a.Match c (u ≫ₘ v) y) : b.Match c v (u y) := by
  obtain ⟨l,hl⟩ := e
  obtain ⟨m,hm⟩ := h
  let t := u.stalkMap y
  have inv_eq (x : LocalRing (u y)) : (inv t).hom (t.hom x) = x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id t)) x
  refine ⟨Units.map (inv t).hom.toMonoidHom (l⁻¹*m),fun i => ?_⟩
  have eq := (hl i).symm.trans (hm i)
  rw [Scheme.Hom.stalkMap_comp] at eq
  have w : t.hom (b.value i (u y)) = (l⁻¹*m).val *
      t.hom (v.stalkMap (u y) (c.value i (v (u y)))) := by
    rw [Units.val_mul,mul_assoc]
    exact (Units.inv_mul_cancel_left l _).symm.trans (congrArg ((l⁻¹).val * ·) eq)
  have ew := congrArg (inv t).hom w
  rw [inv_eq,map_mul,inv_eq] at ew
  exact ew

/-- 一つの開埋め込み上の代表を、像の点の茎に持ち上げる。 -/
theorem lift_at (a : Direction p g H) (F : Frame p n) (y : Y) (hy : g y ∈ F.V)
    (u : Y ⟶ Z) [IsOpenImmersion u] (w : u ≫ₘ r = g) :
    ∃ b : Raw p r, (ofDirection a).Match b u y := by
  subst g
  let t := u.stalkMap y
  have inv_eq (x : LocalRing y) : t.hom ((inv t).hom x) = x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id t)) x
  let v := fun j => (inv t).hom (evaluate p (u ≫ₘ r) a.d F.V (F.a j) y hy)
  obtain ⟨d,hd⟩ := F.choose_vector (g:=r) (u y) hy v
  let b : Raw p r := ⟨Function.update (fun z : Z => (0 : LocalRing z)) (u y)
    ((inv t).hom (a.scalar y)),Function.update (fun z : Z => (0 : vector p r z)) (u y) d⟩
  have hb (j : Fin n) : evaluate p r b.d F.V (F.a j) (u y) hy = v j := by
    unfold evaluate
    dsimp only [b]
    rw [Function.update_self]
    exact hd j
  have h := F.transfer u rfl a.d b.d y hy hy 1 (fun j => by
    rw [hb,Units.val_one,one_mul]; exact (inv_eq _).symm)
  refine ⟨b,1,?_⟩
  rintro (_|⟨O,f⟩)
  · change a.scalar y = (1 : (LocalRing y)ˣ).val * t.hom (b.scalar (u y))
    simp only [b,Function.update_self,inv_eq,Units.val_one,one_mul]
  by_cases hz : r (u y) ∈ O
  · rw [eval _ f y hz,eval _ f (u y) hz]
    exact h O f hz hz
  have h₀ : (u ≫ₘ r) y ∉ O := hz
  simp only [value,dif_neg h₀,dif_neg hz,map_zero,mul_zero]

end Raw

namespace Atlas
variable {q : P ⟶ Spec (.of k)} {i : P ⟶ X} {𝒰 : P.OpenCover.{0}}
    [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected] [Quiver.IsThin 𝒰.I₀] (A : Atlas p q i 𝒰 n)

abbrev base := A.π ≫ₘ i
abbrev rep (a : 𝒰.I₀) := Raw.ofDirection (A.piece a).d

instance chart_open (a : 𝒰.I₀) : IsOpenImmersion (A.chart a) :=
  MorphismProperty.of_isPullback (P:=@IsOpenImmersion) (A.locally a).flip inferInstance

theorem chart_base (a : 𝒰.I₀) : A.chart a ≫ₘ A.base = (A.piece a).base := by
  rw [base,← Category.assoc,(A.locally a).w,Category.assoc]

theorem compatible {a b : 𝒰.I₀} (v : a ⟶ b) (x : (A.piece a).space) :
    (A.rep a).Match (A.rep b) ((A.piece a).change (A.piece b) (comm v)) x := by
  have w : (A.piece a).change (A.piece b) (comm v) ≫ₘ (A.piece b).base =
      (A.piece a).base := by rw [← A.chart_base b,← Category.assoc,A.along,A.chart_base]
  exact Raw.from_fits w ((A.piece a).F.fits _ _ _ w (fun z => (A.piece a).mem _)
    ((A.piece a).change_rows (A.piece b) (comm v) _)) x

theorem extend {a b : 𝒰.I₀} {x : (A.piece a).space} {y : (A.piece b).space}
    (he : A.chart a x = A.chart b y) {d : Raw p A.base}
    (h : (A.rep a).Match d (A.chart a) x) : (A.rep b).Match d (A.chart b) y := by
  obtain ⟨c,v,w,z,hv,hw⟩ := A.glue.cover.exists_of_f_eq_f (i:=a) (j:=b) x y he
  change 𝒰.I₀ at c
  change c ⟶ a at v
  change c ⟶ b at w
  change (A.piece c).space at z
  change (A.piece c).change (A.piece a) (comm v) z = x at hv
  change (A.piece c).change (A.piece b) (comm w) z = y at hw
  subst x y
  have h' := (A.compatible v z).comp h
  rw [A.along,← A.along w] at h'
  have : IsOpenImmersion ((A.piece c).change (A.piece b) (comm w)) :=
    inferInstanceAs (IsOpenImmersion (A.glue.functor.map w))
  exact (A.compatible w z).cancel h'

def Matches (d : Raw p A.base) : Prop :=
  ∀ a (x : (A.piece a).space), (A.rep a).Match d (A.chart a) x

theorem raw_exists : ∃ d : Raw p A.base, A.Matches d := by
  have atPoint (z : A.total) : ∃ d : Raw p A.base, ∀ a (x : (A.piece a).space),
      A.chart a x = z → (A.rep a).Match d (A.chart a) x := by
    obtain ⟨a,x,rfl⟩ := A.glue.cover.exists_eq z
    change 𝒰.I₀ at a
    change (A.piece a).space at x
    have := A.chart_open a
    obtain ⟨d,h⟩ := Raw.lift_at (A.piece a).d (A.piece a).F x ((A.piece a).mem _)
      (A.chart a) (A.chart_base a)
    exact ⟨d,fun b y e => A.extend e.symm h⟩
  choose d hd using atPoint
  refine ⟨⟨fun z => (d z).scalar z,fun z => (d z).d z⟩,fun a x => ?_⟩
  obtain ⟨c,hc⟩ := hd (A.chart a x) a x rfl
  refine ⟨c,?_⟩
  rintro (_|⟨O,f⟩)
  · exact hc none
  · exact hc (some ⟨O,f⟩)
end Atlas

#print axioms Atlas.raw_exists

end H4.Stacks433.Cotangent
end
