import H4EulerGraph
import H4A5Map
import H4A5Values

/-! # 接方向の水平成分への射影とその例外部分 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

/- ## 微分商の局所方程式

線形形式の値を各点の枠で割り、第一 Chern 作用を定める遷移関数と比較する。
-/
section
open Cotangent H4.LM.Bertini
section
variable {T Z : Scheme.{0}} {x y : T}

def read (f : T ⟶ Z) (a : Values Z) : Values T :=
  fun t => (f.stalkMap t).hom (a (f t))

theorem read_comp {P : Scheme.{0}} (f : T ⟶ Z) (g : Z ⟶ P) (a : Values P) (t : T) :
    read (f ≫ₘ g) a t = (f.stalkMap t).hom (read g a (f t)) := by
  unfold read
  rw [Scheme.Hom.stalkMap_comp]
  rfl

theorem read_unit (f : T ⟶ Z) (a : Values Z) (t : T) :
    IsUnit (read f a t) ↔ IsUnit (a (f t)) :=
  ⟨fun h => IsUnit.of_map (f.stalkMap t).hom _ h,fun h => h.map (f.stalkMap t).hom⟩

def localEq (l : Line T) (a : Values T) (x : T) :=
  a x * ((l.frame x x)⁻¹).val

theorem localEq_unit (l : Line T) (a : Values T) (x : T) :
    IsUnit (localEq l a x) ↔ IsUnit (a x) :=
  ⟨fun h => isUnit_of_mul_isUnit_left h,fun h => h.mul (Units.isUnit _)⟩

def CoherentAt (l : Line T) (a : Values T) (y : T) : Prop :=
  GermAt y (fun z => a z * ((l.frame y z)⁻¹).val)

theorem localEq_germ (l : Line T) (a : Values T)
    (h : x ⤳ y) (ha : CoherentAt l a y) :
    germ h (localEq l a y) = (frames l).ratioGerm h * localEq l a x := by
  obtain ⟨U,hy,b,hb⟩ := ha
  have e := (congrArg (germ h) (hb y hy).symm).trans
    ((germ_of_section h hy b).trans (hb _ _))
  rw [ratio,localEq,localEq,div_eq_mul_inv,Units.val_mul,e]
  rw [mul_assoc,← mul_assoc ((l.frame y x)⁻¹).val,mul_comm _ (a x),mul_assoc (a x),
    mul_left_comm _ (a x),mul_left_comm _ ((l.frame y x)⁻¹).val,Units.mul_inv,mul_one]
  
theorem coherent_read (f : T ⟶ Z) (l : Line Z) (a : Values Z) (y : T)
    (e : CoherentAt l a (f y)) : CoherentAt (l.pull f) (read f a) y := by
  obtain ⟨V,hv,t,ht⟩ := e
  refine ⟨f ⁻¹ᵁ V,hv,f.app V t,fun z hz => ?_⟩
  rw [← f.germ_stalkMap_apply V z hz,ht,map_mul]
  rfl

theorem local_matches (l m : Line T) (h : x ⤳ y)
    (a b : Values T) (ha : CoherentAt l a y) (hb : CoherentAt m b y)
    (s : kappa x) (e : atField x (localEq l a x) = s * atField x (localEq m b x)) :
    Matches (frames l) (frames m) s h (localEq l a y) (localEq m b y) := by
  unfold Matches atGen
  rw [RingHom.comp_apply,RingHom.comp_apply,localEq_germ l a h ha,localEq_germ m b h hb,
    map_mul,map_mul,e]
  ring

variable {k : Type} [Field k] {p : Z ⟶ Spec (.of k)} {g : T ⟶ Z} {l : Line T}

theorem test_regular (d : Direction p g l) (i : Test Z) (y : T) (hy : g y ∈ domain i) :
    CoherentAt l ((Raw.ofDirection d).value i) y := by
  rcases i with _|⟨U,f⟩
  · exact d.regular y
  obtain ⟨V,hv,t,b,hb⟩ := d.localForm U f y hy
  refine ⟨V,hv,b,fun z hz => ?_⟩
  dsimp only
  rw [Raw.eval _ f z (t hz)]
  exact hb z hz

theorem test_unit (d : Direction p g l) (y : T) :
    ∃ i : Test Z, g y ∈ domain i ∧ IsUnit ((Raw.ofDirection d).value i y) := by
  rcases d.onto y with h|⟨U,f,hy,h⟩
  · exact ⟨none,trivial,h⟩
  exact ⟨some ⟨U,f⟩,hy,by rw [Raw.eval _ f y hy]; exact h⟩
end

section
variable {T Z : Scheme.{0}} {x y : T} {ι : Type}

theorem normalize_at (l m : Line T) (a b : ι → Values T)
    (u : Z ⟶ T) [SurjectiveOnStalks u] (z : Z) (c : (LocalRing z)ˣ)
    (e : ∀ i, read u (a i) z = c.val * read u (b i) z) :
    ∃ s : kappa (u z), s ≠ 0 ∧ ∀ i, atField (u z) (localEq l (a i) (u z)) =
      s * atField (u z) (localEq m (b i) (u z)) := by
  obtain ⟨d,hd⟩ := u.stalkMap_surjective z c.val
  have id : IsUnit d := IsUnit.of_map (u.stalkMap z).hom d (hd.symm ▸ c.isUnit)
  let t := d * (m.frame (u z) (u z)).val * ((l.frame (u z) (u z))⁻¹).val
  have it : IsUnit t := (id.mul (Units.isUnit _)).mul (Units.isUnit _)
  refine ⟨atField (u z) t,(it.map _).ne_zero,fun i => ?_⟩
  have ev : atField (u z) (a i (u z)) = atField (u z) (d * b i (u z)) :=
    Work.T03.reflected u z _ _ (by rw [map_mul,hd]; exact e i)
  rw [localEq,map_mul,ev,← map_mul,← map_mul,localEq]
  apply congrArg (atField (u z))
  dsimp only [t]
  calc
    _ = d * (m.frame (u z) (u z)).val * ((l.frame (u z) (u z))⁻¹).val *
        (b i (u z) * ((m.frame (u z) (u z))⁻¹).val) := by
      conv => lhs; rw [← mul_one (d * b i (u z) * _),← (m.frame (u z) (u z)).mul_inv]
      ring

theorem regular_pair {l m : Line T} {a b : ι → Values T}
    (h : x ⤳ y) (s : kappa x)
    (e : ∀ i, atField x (localEq l (a i) x) = s * atField x (localEq m (b i) x))
    (ok : ι → Prop) (ha : ∀ i, ok i → CoherentAt l (a i) y)
    (hb : ∀ i, ok i → CoherentAt m (b i) y)
    (ua : ∃ i, ok i ∧ IsUnit (a i y)) (ub : ∃ i, ok i ∧ IsUnit (b i y)) :
    RegularRatio (frames l) (frames m) s h := by
  obtain ⟨i,hi,ui⟩ := ua
  obtain ⟨j,hj,uj⟩ := ub
  exact regular_of_matches ((localEq_unit _ _ _).2 ui) ((localEq_unit _ _ _).2 uj)
    (local_matches _ _ h _ _ (ha i hi) (hb i hi) s (e i))
    (local_matches _ _ h _ _ (ha j hj) (hb j hj) s (e j))

theorem unit_up {l : Line T} {a : Values T} (h : x ⤳ y)
    (ha : CoherentAt l a y) (u : IsUnit (a y)) : IsUnit (a x) := by
  have t := ((localEq_unit l a y).2 u).map (germ h)
  rw [localEq_germ l a h ha] at t
  exact (localEq_unit _ _ _).1 (isUnit_of_mul_isUnit_right t)

theorem zero_down {l : Line T} {a : Values T} (h : x ⤳ y)
    (ha : CoherentAt l a y) (u : ¬IsUnit (a x)) : ¬IsUnit (a y) :=
  mt (unit_up h ha) u

end

end

/- ## 接方向の水平成分への射影

射影化した接束の各ファイバーの生成点では定数成分が可逆である。
この点で微分を底の関数に制限し、底の接束の射影化への写像を作る。
-/
section
open Cotangent Cotangent.ClosedLift
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)}

theorem scalar_generic [IsIntegral X] [Smooth p]
    {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ X}
    (D : Projectivization p q₀ ι) (x : T₀) :
    IsUnit (D.quotient.scalar (Flag.liftPoint D.space.f x)) := by
  let s : Spec (T₀.residueField x) := default
  let j := T₀.fromSpecResidueField x
  obtain ⟨G,hg⟩ := covered p (ι (j s))
  let L := A5.Conormal.trivial (Spec (T₀.residueField x))
  have sec : L.IsSection (fun _ => 1) := fun _ =>
    ⟨⊤,True.intro,1,fun _ _ => by simp [L,A5.Conormal.trivial]⟩
  obtain ⟨u,⟨e,m⟩,_⟩ := G.universal D j
    (fun t => by rw [Subsingleton.elim t s]; exact hg) (fun _ => sec)
    (fun _ => ⟨0,isUnit_one⟩)
  obtain ⟨c,hc⟩ := m s
  have hu : IsUnit (D.quotient.scalar (u s)) := by
    have h : (1 : LocalRing s) = c.val * (u.stalkMap s).hom (D.quotient.scalar (u s)) := hc 0
    apply IsUnit.of_map (u.stalkMap s).hom
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  have le : Flag.liftPoint D.space.f x ⤳ u s := by
    apply (Flag.le_lift D.space.f (u s) x).2
    rw [← Scheme.Hom.comp_apply,e,Scheme.fromSpecResidueField_apply]
  exact unit_up le (D.quotient.regular (u s)) hu

variable (f : Y ⟶ X) {g : Z ⟶ Y} {L : Line Z}

theorem restrict_scalar (a : Direction (f ≫ₘ p) g L) (unit : ∀ z, IsUnit (a.scalar z)) :
    ∃ b : Direction p (g ≫ₘ f) L, ∀ i : Test X,
      (Raw.ofDirection b).value i = (Raw.ofDirection a).value (liftTest f i) := by
  have w : f ≫ₘ p = (f ≫ₘ p) ≫ₘ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    change f ≫ₘ p = (f ≫ₘ p) ≫ₘ Spec.map (𝟙 (CommRingCat.of k))
    rw [Spec.map_id,Category.comp_id]
  choose b hb using fun z => restrict_vector w g z (a.d z)
  have ev (U : X.Opens) (t : Γ(X,U)) (z : Z) (hz : (g ≫ₘ f) z ∈ U) :
      evaluate p (g ≫ₘ f) b U t z hz =
        evaluate (f ≫ₘ p) g a.d (f ⁻¹ᵁ U) (f.app U t) z hz := hb z U t hz
  refine ⟨⟨a.scalar,a.regular,b,?_,fun z => Or.inl (unit z)⟩,?_⟩
  · intro U t z hz
    obtain ⟨V,hv,m,v,h⟩ := a.localForm _ (f.app U t) z hz
    exact ⟨V,hv,m,v,fun x h' => by rw [ev]; exact h x h'⟩
  · rintro (_|⟨U,t⟩)
    · rfl
    funext z
    by_cases h : f (g z) ∈ U
    · rw [liftTest,Raw.eval (g:=g ≫ₘ f) _ t z h,Raw.eval (Raw.ofDirection a) (f.app U t) z h]
      exact ev U t z h
    · have h₁ : (g ≫ₘ f) z ∉ U := h
      have h₂ : g z ∉ f ⁻¹ᵁ U := h
      simp only [liftTest,Raw.value,dif_neg h₁,dif_neg h₂]

variable {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ Y}
    (D : Projectivization (f ≫ₘ p) q₀ ι)
    (A : Projectivization p q₀ (ι ≫ₘ f))

def horizontal (i : Test X) := (Raw.ofDirection D.quotient).value (liftTest f i)

def Vertical (b : D.space.Y) : Prop :=
  ∀ i : Test X, ¬IsUnit (horizontal f D i b)

theorem horizontal_domain (i : Test X) (y : Y) :
    y ∈ domain (liftTest f i) ↔ f y ∈ domain i := by
  rcases i with _|⟨U,t⟩ <;> rfl

theorem vertical_down {b w : D.space.Y} (le : w ≤ b) (h : Vertical f D b) :
    Vertical f D w := by
  intro i u
  apply h i
  by_cases hw : ι (D.space.f w) ∈ domain (liftTest f i)
  · exact unit_up le (test_regular D.quotient _ _ hw) u
  rcases i with _|⟨U,t⟩
  · exact (hw trivial).elim
  have hw' : (D.space.f ≫ₘ ι) w ∉ f ⁻¹ᵁ U := hw
  simp only [horizontal,liftTest,Raw.value,dif_neg hw',isUnit_zero_iff] at u
  exact (zero_ne_one u).elim

theorem horizontal_map [IsIntegral Y] [Smooth (f ≫ₘ p)] (x : T₀) :
    let z := Flag.liftPoint D.space.f x
    let u := D.space.Y.fromSpecResidueField z
    ∃ v : Spec (D.space.Y.residueField z) ⟶ A.space.Y, v ≫ₘ A.space.f = u ≫ₘ D.space.f ∧
      ∀ t, ∃ c : (LocalRing t)ˣ, ∀ i : Test X,
        read u (horizontal f D i) t = c.val * read v ((Raw.ofDirection A.quotient).value i) t := by
  let z := Flag.liftPoint D.space.f x
  let u := D.space.Y.fromSpecResidueField z
  let g := u ≫ₘ D.space.f
  have w : (u ≫ₘ D.space.f ≫ₘ ι) = g ≫ₘ ι := (Category.assoc ..).symm
  obtain ⟨F,hF⟩ := covered (f ≫ₘ p) (ι x)
  have m (t) : (g ≫ₘ ι) t ∈ F.V := by
    unfold g u z
    rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply,Flag.projection]
    exact hF
  obtain ⟨a,ha⟩ := F.pull_direction D.quotient u w m
  have unit (t) : IsUnit (a.scalar t) := by
    obtain ⟨c,hc,_⟩ := ha t
    rw [hc]
    apply c.isUnit.mul
    apply IsUnit.map (u.stalkMap t).hom
    unfold u z
    rw [Scheme.fromSpecResidueField_apply]
    exact scalar_generic D x
  have restricted := restrict_scalar f a unit
  rw [Category.assoc] at restricted
  obtain ⟨b,hb⟩ := restricted
  obtain ⟨v,⟨ev,hv⟩,_⟩ := A.universal _ g _ b
  refine ⟨v,ev,fun t => ?_⟩
  obtain ⟨d,hd⟩ := Raw.from_fits w ha t
  have e : (v ≫ₘ A.space.f ≫ₘ ι ≫ₘ f) = g ≫ₘ ι ≫ₘ f := by rw [← Category.assoc,ev]
  obtain ⟨c,hc⟩ := Raw.from_fits e hv t
  refine ⟨d⁻¹*c,fun i => ?_⟩
  have r := hc i
  rw [hb,hd] at r
  rw [Units.val_mul,mul_assoc]
  exact (d.inv_mul_cancel_left _).symm.trans (congrArg ((d⁻¹).val * ·) r)

end

/- ## 垂直接方向と第一のグラフ

垂直接方向に入る余次元 1 の点を、ファイバーの次元を用いて同定する。
-/
section
open Cotangent Cotangent.ClosedLift
variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {T₀ : Scheme.{0}} {q₀ : T₀ ⟶ Spec (.of k)} {ι : T₀ ⟶ Y}
    {D : Projectivization (f ≫ₘ p) q₀ ι}
    {A : Projectivization p q₀ (ι ≫ₘ f)} {m n : ℕ}

structure Center (D : Projectivization (f ≫ₘ p) q₀ ι) (n : ℕ) where
  point : T₀ → D.space.Y
  lies : ∀ y, D.space.f (point y) = y
  height : ∀ y, Order.height (point y) = Order.height y + n
  upper : ∀ z : D.space.Y, Vertical f D z → z ≤ point (D.space.f z)

theorem cover_image {P T : Scheme.{0}} (q : T ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (t : P ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (b : T → P) (m : ℕ) (ht : ∀ z : T, Order.height (b z) = Order.height z + m)
    {x z : T} {g y : P} (e : Order.height g = Order.height x + m + 1)
    (hy : y ⋖ g) (le : z ≤ x) (h : y ≤ b z) : y = b x := by
  have eq : Order.height y = Order.height x + m :=
    (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).1
      ((Work.T03.step_at t g y hy).le.trans e.le) |>.antisymm
        ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).1
          (e.ge.trans (Work.T03.step_at t g y hy).ge))
  have hz : z = x := same_height q le (by
    have a := Order.height_mono h
    rw [ht,eq] at a
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top m)).1 a)
  subst z
  exact same_height t h (by rw [ht,eq])

variable [CharZero k] [LocallyOfFiniteType q₀]

theorem horizontal_exception (c : Center D n)
    (chart : Fiber.Charts q₀ A.space.f (frames A.hyperplane) m)
    {x : T₀} {g y : ↥(pullback D.space.f A.space.f)}
    (e : prod₁ D.space A.space g = Flag.liftPoint D.space.f x)
    (ht : Order.height g = Order.height x + (m + (n+1) : ℕ))
    (hy : y ⋖ g) (hv : Vertical f D (prod₁ D.space A.space y)) :
    y = Flag.liftPoint (prod₁ D.space A.space) (c.point x) := by
  let b (z : T₀) := Flag.liftPoint (prod₁ D.space A.space) (c.point z)
  have sq := (IsPullback.of_hasPullback D.space.f A.space.f).flip
  have hb (z : T₀) : Order.height (b z) = Order.height z + ((n+m : ℕ) : ℕ∞) := by
    rw [Nat.cast_add,← add_assoc,← c.height z]
    exact Fiber.lift_height (chart.base_change (D.space.f ≫ₘ q₀) sq) _
  have le : prod₁ D.space A.space y ≤ Flag.liftPoint D.space.f x := by
    rw [← e]
    exact hy.1.le.map (prod₁ D.space A.space).continuous
  apply cover_image q₀ (prod₂ D.space A.space ≫ₘ A.space.f ≫ₘ q₀)
    b (n+m) hb _ hy ((Flag.le_lift _ _ _).mp le)
  · exact (Flag.le_lift _ _ _).mpr (c.upper _ hv)
  · rw [ht,show m+(n+1) = n+m+1 by omega,Nat.cast_succ,add_assoc]

omit [CharZero k] [LocallyOfFiniteType q₀] in
theorem vertical_of_no_test (y : D.space.Y)
    (h : ¬∃ i : Test X, f (ι (D.space.f y)) ∈ domain i ∧ IsUnit (horizontal f D i y)) :
    Vertical f D y := by
  intro i u
  apply h
  refine ⟨i,?_,u⟩
  rcases i with _|⟨U,t⟩
  · trivial
  by_contra hn
  have he : (D.space.f ≫ₘ ι) y ∉ f ⁻¹ᵁ U := hn
  simp only [horizontal,liftTest,Raw.value,dif_neg he,isUnit_zero_iff] at u
  exact zero_ne_one u

omit [CharZero k] [LocallyOfFiniteType q₀] in
private theorem horizontal_ratios
    {Z : Scheme.{0}} (u : Z ⟶ D.space.Y) (v : Z ⟶ A.space.Y)
    (w : (u ≫ₘ D.space.f) = (v ≫ₘ A.space.f))
    (t : Z) (a : (LocalRing t)ˣ)
    (e : ∀ i : Test X, read u (horizontal f D i) t =
      a.val * read v ((Raw.ofDirection A.quotient).value i) t)
    [SurjectiveOnStalks u] :
    let j := pullback.lift u v w
    let g := j t
    let r := prod₁ D.space A.space
    let q := prod₂ D.space A.space
    ∃ s : kappa g, s ≠ 0 ∧ ∀ y : ↥(pullback D.space.f A.space.f), ∀ h : g ⤳ y,
      ¬Vertical f D (r y) →
        RegularRatio (frames (D.hyperplane.pull r)) (frames (A.hyperplane.pull q)) s h := by
  let j := pullback.lift u v w
  let r := prod₁ D.space A.space
  let q := prod₂ D.space A.space
  have rj : (j ≫ₘ r) = u := pullback.lift_fst ..
  have qj : (j ≫ₘ q) = v := pullback.lift_snd ..
  have : SurjectiveOnStalks (j ≫ₘ r) := by rw [rj]; infer_instance
  have : SurjectiveOnStalks j := SurjectiveOnStalks.of_comp _ r
  let L := D.hyperplane.pull r
  let M := A.hyperplane.pull q
  let l := fun i : Test X => read r (horizontal f D i)
  let m := fun i : Test X => read q ((Raw.ofDirection A.quotient).value i)
  have eq (i : Test X) : read j (l i) t = a.val * read j (m i) t := by
    change (j.stalkMap t).hom (read r _ _) = a.val * (j.stalkMap t).hom (read q _ _)
    rw [← read_comp,← read_comp,rj,qj]
    exact e i
  obtain ⟨s,hs,es⟩ := normalize_at L M l m j t a eq
  refine ⟨s,hs,fun y h nv => ?_⟩
  have rel : f (ι (D.space.f (r y))) = (A.space.f ≫ₘ ι ≫ₘ f) (q y) := by
    change f (ι (D.space.f (r y))) = f (ι (A.space.f (q y)))
    rw [← Scheme.Hom.comp_apply r D.space.f y,
      show (r ≫ₘ D.space.f) = q ≫ₘ A.space.f from pullback.condition]
    rfl
  refine regular_pair h s es (fun i => f (ι (D.space.f (r y))) ∈ domain i) ?_ ?_ ?_ ?_
  · intro i hi
    exact coherent_read r _ _ _ (test_regular D.quotient _ _ ((horizontal_domain f i _).2 hi))
  · intro i hi
    rw [rel] at hi
    exact coherent_read q _ _ _ (test_regular A.quotient _ _ hi)
  · obtain ⟨i,hi,hu⟩ := not_not.mp (mt (vertical_of_no_test (D:=D) (r y)) nv)
    exact ⟨i,hi,(read_unit _ _ _).2 hu⟩
  · obtain ⟨i,hi,hu⟩ := test_unit A.quotient (q y)
    exact ⟨i,by rw [rel]; exact hi,(read_unit _ _ _).2 hu⟩

theorem horizontal_graph [IsIntegral Y] [Smooth (f ≫ₘ p)] (c : Center D n)
    (ad : Fiber.Charts q₀ D.space.f (frames D.hyperplane) (m+(n+1)))
    (aa : Fiber.Charts q₀ A.space.f (frames A.hyperplane) m) (x : T₀) :
    Graph D.space A.space D.hyperplane A.hyperplane x
      (Flag.liftPoint (prod₁ D.space A.space) (c.point x)) := by
  let z := Flag.liftPoint D.space.f x
  let u := D.space.Y.fromSpecResidueField z
  let t : Spec (D.space.Y.residueField z) := default
  obtain ⟨v,ev,hh⟩ := horizontal_map (p:=p) f D A x
  obtain ⟨a,ea⟩ := hh t
  let j := pullback.lift u v ev.symm
  let r := prod₁ D.space A.space
  let q := prod₂ D.space A.space
  have rj : (j ≫ₘ r) = u := pullback.lift_fst ..
  have : SurjectiveOnStalks (j ≫ₘ r) := by rw [rj]; infer_instance
  have e : r (j t) = z := by rw [← Scheme.Hom.comp_apply,rj,Scheme.fromSpecResidueField_apply]
  have deg := degree_one r j t
  have ht : Order.height (j t) = Order.height x + (m+(n+1) : ℕ) := by
    rw [← ResidueHeight.height_image (D.space.f ≫ₘ q₀) r (j t) (by rw [deg]; decide),e]
    exact Fiber.lift_height ad.fibers x
  obtain ⟨s,hs,ratio⟩ := horizontal_ratios (D:=D) (A:=A) u v ev.symm t a ea
  refine ⟨j t,e,deg,?_,s,hs,fun y hy ne => ratio y hy.1.le
    (fun hv => ne (horizontal_exception c aa e ht hy hv))⟩
  have hq : A.space.f (q (j t)) = x := by
    rw [← Scheme.Hom.comp_apply,show (q ≫ₘ A.space.f) = r ≫ₘ D.space.f from
      pullback.condition.symm,Scheme.Hom.comp_apply,e]
    exact Flag.projection _ _
  have le := (Flag.le_lift A.space.f (q (j t)) x).mpr hq.le
  apply lt_of_le_of_lt (Order.height_mono le)
  rw [Fiber.lift_height aa.fibers,ht,ENat.add_lt_add_iff_left (finite_height q₀ x).ne]
  exact_mod_cast Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)

end

end H4.Stacks433.EulerGeometry
