import H4SeedAffine

/-!
# 基底を順に選ぶときの Chow 群の局所化

X 上でベクトルを一つ選ぶ空間 E から既に選んだベクトルの張る
部分束 B を除く。閉埋め込みの余次元が i なら、核への寄与は
商束の最高 Chern 作用素 cᵢ である。開集合への全射性、核の計算、
複数段を合成したときの次数付き生成は以下で証明する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.Generic.Cycles.Frame
open Product Low
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {P X Y E B : Scheme.{0}} {m : ℤ} {d : ℕ}

theorem open_onto (j : Y ⟶ E) [IsOpenImmersion j] {x : CH Y m}
    (hx : x ∈ degree Y m d) :
    ∃ y ∈ degree E m d, openChow j m y = x := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨cl m (closedCycle j z), ⟨_,?_,rfl⟩, ?_⟩
  · intro u hu
    by_cases h : u ∈ Set.range j
    · obtain ⟨t,rfl⟩ := h
      rw [coheight_eq_of_isOpenImmersion]
      exact hz t (by rwa [show closedCycle j z (j t) = z t from
        Finsupp.mapDomain_apply j.isEmbedding.injective z t] at hu)
    · exact (hu (closedCycle_outside j z u h)).elim
  · rw [openChow_cl]
    apply congrArg (cl m)
    ext t
    exact Finsupp.mapDomain_apply j.isEmbedding.injective z t

/-- 次数を変えずに閉補集合上に代表を移す。 -/
theorem supported [AlgebraicGeometry.IsNoetherian E] (g : Graded E)
    (j : Y ⟶ E) [IsOpenImmersion j] {x : CH E m}
    (hx : x ∈ degree E m d) (h : openChow j m x = 0) :
    ∃ z : Cycle E, Homogeneous d z ∧ cl m z = x ∧
      ∀ t, z t ≠ 0 → t ∉ Set.range j := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨w,hw,he⟩ := lift_open_relation j m (onOpen j a) h
  refine ⟨part d (a-w),part_homogeneous _ _,?_,?_⟩
  · change projectCH (uniform_of_dimension_formula g) m d (cl m (a-w)) = _
    rw [map_sub,hw,sub_zero]
    exact projectCH_fix _ ⟨a,ha,rfl⟩
  · rintro _ hn ⟨t,rfl⟩
    have ht : w (j t) = a (j t) := DFunLike.congr_fun he t
    exact hn (by simp [part_apply,ht])

/-- アフィン束について使うホモトピー不変性。全射性は各次数で使う。 -/
structure Pull (X E : Scheme.{0}) where
  hom : CH X 0 →+ CH E 0
  inj : Function.Injective hom
  graded : ∀ {d x}, x ∈ degree X 0 d → hom x ∈ degree E 0 d
  onto : ∀ {d y}, y ∈ degree E 0 d → ∃ x ∈ degree X 0 d, hom x = y

abbrev Op (P : Scheme.{0}) := ℕ → CH P 0 →+ CH P 0

/-- E の開集合 Y は次のベクトルまで選んだ空間。B は従属な選択の空間。
    euler は、商束の零切断による最高 Chern 作用素の式。 -/
structure Cut (ρ : CH P 0 →+ CH X 0) (Y : Scheme.{0}) (i : ℕ)
    (c : CH P 0 →+ CH P 0) where
  E : Scheme.{0}
  B : Scheme.{0}
  [noeth : AlgebraicGeometry.IsNoetherian E]
  graded : Graded E
  j : Y ⟶ E
  [opn : IsOpenImmersion j]
  b : B ⟶ E
  [cls : IsClosedImmersion b]
  cover : ∀ t : E, t ∉ Set.range j → t ∈ Set.range b
  codim : ∀ t : B, Order.coheight (b t) = Order.coheight t + (i : ℕ∞)
  ambient : Pull X E
  sub : CH X 0 →+ CH B 0
  onto : ∀ {d y}, y ∈ degree B 0 d → ∃ x ∈ degree X 0 d, sub x = y
  homogeneous : ∀ n v, v ∈ degree P 0 n → ∀ {d : ℕ}, n+i = d → c v ∈ degree P 0 d
  euler : ∀ x, closedPush b 0 (sub (ρ x)) = ambient.hom (ρ (c x))

attribute [instance] Cut.noeth Cut.opn Cut.cls

variable {ρ : CH P 0 →+ CH X 0} {i : ℕ} {c : CH P 0 →+ CH P 0}

def Cut.next (s : Cut ρ Y i c) : CH P 0 →+ CH Y 0 :=
  (openChow s.j 0).comp (s.ambient.hom.comp ρ)

/-- 最初に自由なアフィン座標を加えてよい。U, Q のいずれに対しても
    正の階数の商束の零切断を除く操作を許す。 -/
inductive Tower (U Q : Op P) : ∀ {X : Scheme.{0}}, (CH P 0 →+ CH X 0) → Prop
  | start {X : Scheme.{0}} (a : Pull P X) : Tower U Q a.hom
  | step {X Y : Scheme.{0}} {ρ : CH P 0 →+ CH X 0} {i : ℕ} {c : CH P 0 →+ CH P 0} (prev : Tower U Q ρ)
      (hi : 0 < i) (hc : c = U i ∨ c = Q i) (s : Cut ρ Y i c) : Tower U Q s.next

variable {U Q : Op P}

theorem Tower.graded (t : Tower U Q ρ) {x} (hx : x ∈ degree P 0 d) :
    ρ x ∈ degree X 0 d := by
  induction t with
  | start a => exact a.graded hx
  | step prev hi hc s ih =>
    obtain ⟨z,hz,e⟩ := s.ambient.graded ih
    refine ⟨onOpen s.j z,?_,?_⟩
    · intro y hy
      rw [← flat_preimmersion_height s.j y]
      exact hz _ hy
    · exact congrArg (openChow s.j 0) e

theorem Tower.onto (t : Tower U Q ρ) {y} (hy : y ∈ degree X 0 d) :
    ∃ x ∈ degree P 0 d, ρ x = y := by
  induction t with
  | start a => exact a.onto hy
  | step prev hi hc s ih =>
    obtain ⟨z,hz,rfl⟩ := open_onto s.j hy
    obtain ⟨b,hb,rfl⟩ := s.ambient.onto hz
    obtain ⟨a,ha,rfl⟩ := ih hb
    exact ⟨a,ha,rfl⟩

/-- 一段で消えた類を、元の体上の次数 d-i の類に戻す。
    i>d のときは台に点が存在しない。 -/
theorem Cut.kernel (s : Cut ρ Y i c) (t : Tower U Q ρ)
    (N : AddSubgroup (CH P 0))
    (good : ∀ n, n+i = d → ∀ x ∈ degree P 0 n, c x ∈ N)
    {x} (hx : x ∈ degree P 0 d) (he : s.next x = 0) :
    ∃ a ∈ N, a ∈ degree P 0 d ∧ ρ a = ρ x := by
  obtain ⟨z,hz,eq,supp⟩ := supported s.graded s.j (s.ambient.graded (t.graded hx)) he
  let f := s.ambient.hom.comp ρ
  suffices h : cl 0 z ∈ (N ⊓ degree P 0 d).map f by
    obtain ⟨a,ha,ea⟩ := h
    exact ⟨a,ha.1,ha.2,s.ambient.inj (ea.trans eq)⟩
  apply of_primes
  intro y hy
  obtain ⟨b,rfl⟩ := s.cover y (supp y hy)
  have hb := (s.codim b).symm.trans (hz _ hy)
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (show Order.coheight b ≠ ⊤ by
    intro e; rw [e,top_add] at hb; exact ENat.natCast_ne_top d hb.symm)
  rw [← hn,← Nat.cast_add] at hb
  have nd : n+i = d := by exact_mod_cast hb
  obtain ⟨u,hu,eu⟩ := s.onto (show prime 0 b ∈ degree s.B 0 n from
    ⟨_,single_hom hn.symm,rfl⟩)
  obtain ⟨v,hv,rfl⟩ := t.onto hu
  have ef : f (c v) = prime 0 (s.b b) := by
    change s.ambient.hom (ρ (c v)) = _
    rw [← s.euler,eu]
    exact closedPush_single _ _ _ _
  exact ⟨c v, ⟨good n nd v hv, s.homogeneous n v hv nd⟩,ef⟩

theorem Tower.kernel (t : Tower U Q ρ) (N : AddSubgroup (CH P 0))
    (good : ∀ i, 0 < i → ∀ n, n+i = d → ∀ x ∈ degree P 0 n, U i x ∈ N ∧ Q i x ∈ N)
    {x} (hx : x ∈ degree P 0 d) (he : ρ x = 0) : x ∈ N := by
  induction t generalizing x with
  | start a =>
    have h := a.inj (he.trans (map_zero a.hom).symm)
    rw [h]; exact N.zero_mem
  | @step X Y ρ i c prev hi hc s ih =>
    obtain ⟨a,ha,had,ea⟩ := s.kernel prev N (d:=d) (by
      intro n nd v hv
      rcases hc with rfl | rfl
      · exact (good i hi n nd v hv).1
      · exact (good i hi n nd v hv).2) hx he
    have h := ih ((degree P 0 d).sub_mem hx had) (by rw [map_sub,ea,sub_self])
    simpa only [sub_add_cancel] using N.add_mem h ha

#print axioms Tower.kernel
end H4.Generic.Cycles.Frame
end
