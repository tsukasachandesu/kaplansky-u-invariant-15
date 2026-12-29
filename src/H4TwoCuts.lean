import H4TwoCommute
import H4A3Euler
import H4A5Whitney

/-! # 一般ファイバー上で商束の積を補正群に持ち上げる

因子ごとに第 0 段の射影閉包を一つ取り、全ての超平面を同じ
ファイバー積で切る。接束の補正はその積の基本類に一度だけ施す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T06
open H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two.Cuts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 960000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
local notation "p" => IAS.genericMap Gr.π
local notation "X" => Gr.fiber
local notation "B₀" => Six.space
local notation "D₀" => A3.chernData D5.genericModels
local instance : AlgebraicGeometry.IsNoetherian X := Diagonal.noeth p
local instance : AlgebraicGeometry.IsNoetherian Six.space.Y := source_noetherian p B₀

structure Stage where
  src : Source p
  lines : List (Line src.Y)

section
variable (W : Source p)
local notation "T" => totalSpace B₀ W
local notation "r" => pullback.fst W.f Six.space.f
local notation "g" => pullback.snd W.f Six.space.f

def addLines (ls : List (Line W.Y)) (i : ℕ) : List (Line (T).Y) :=
  List.replicate (6+i) (Six.line.pull g) ++ ls.map (fun a => a.pull r)

private def front : Source (W.f ≫ₘ p) where
  Y := (T).Y
  f := r
  smooth := by
    rw [← Category.assoc,pullback.condition,Category.assoc]
    exact (Work.T06.square B₀ W).smooth
  qp := by
    rw [← Category.assoc,pullback.condition,Category.assoc]
    exact square_qp B₀ W

def intersect (ls : List (Line W.Y)) := (ls.map (c₁ W 0)).prod
abbrev down := properPush W.f (Work.T03.descend p W) 0

private theorem pull_cuts (ls : List (Line W.Y)) (z : CH W.Y 0) :
    pullW B₀ W 0 (intersect W ls z) =
      intersect T (ls.map (fun a => a.pull r)) (pullW B₀ W 0 z) := by
  have := source_noetherian p W
  have := source_noetherian p T
  have : Smooth (front W).f := inferInstanceAs (Smooth r)
  have : GeometricallyIntegral (front W).f := inferInstanceAs (GeometricallyIntegral r)
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change pullW B₀ W 0 (c₁ W 0 a (intersect W ls z)) =
      c₁ T 0 (a.pull r) (intersect T (ls.map (fun b => b.pull r)) (pullW B₀ W 0 z))
    rw [← ih]
    exact Euler.pull_first W.qp (front W) a 0 _

private theorem push_power (n : ℕ) (z : CH (T).Y 0) :
    let u := properPush g (Work.T03.descend _ (Work.T06.square B₀ W)) 0
    (c₁ B₀ 0 Six.line ^ n) (u z) =
      u ((c₁ T 0 (Six.line.pull g) ^ n) z) := by
  have := source_noetherian p T
  have := source_noetherian _ (Work.T06.square B₀ W)
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    refine (congrArg (c₁ B₀ 0 Six.line) ih).trans ?_
    exact (projection Six.space.qp (Work.T06.square B₀ W) ((A3.projections B₀).source (Work.T06.square B₀ W))
      (Work.T03.descend _ (Work.T06.square B₀ W)) 0 Six.line _).symm

/-- 旧因子を第一射影に沿って引き戻し、新しい因子を第二射影から加える。 -/
theorem append_cut (ls : List (Line W.Y)) (i : ℕ) (z : CH W.Y 0) :
    Q i (down W (intersect W ls z)) =
      down T (intersect T (addLines W ls i) (pullW B₀ W 0 z)) := by
  have := source_noetherian p W
  have : AlgebraicGeometry.IsNoetherian (pullback W.f Six.space.f) := source_noetherian p T
  let u := properPush g (Work.T03.descend _ (Work.T06.square B₀ W)) 0
  have e : pullB B₀ 0 (down W (intersect W ls z)) =
      u (pullW B₀ W 0 (intersect W ls z)) :=
    base_change (IsPullback.of_hasPullback W.f Six.space.f) _ _ 0 _
  rw [Six.quotient_cut,e,pull_cuts]
  have a := push_power W (6+i) (intersect T (ls.map (fun a => a.pull r)) (pullW B₀ W 0 z))
  dsimp only at a
  unfold u
  rw [a]
  have eq : intersect T (addLines W ls i) =
      (c₁ T 0 (Six.line.pull g) ^ (6+i)) * intersect T (ls.map (fun a => a.pull r)) := by
    rw [addLines,intersect,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate]
    rfl
  rw [eq]
  exact DFunLike.congr_fun (properPush_comp g Six.space.f (Work.T03.descend _ (Work.T06.square B₀ W))
    (Work.T03.descend p B₀) 0).symm _

private theorem head (ls : List (Line W.Y)) :
    (act W ls (fundamental D₀ W)).1 =
      reduce 8 (intersect W ls (prime 0 (genericPoint W.Y))) := by
  have := source_noetherian p W
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change c₁ W 8 a (act W ls (fundamental D₀ W)).1 =
      reduce 8 (c₁ W 0 a (intersect W ls (prime 0 (genericPoint W.Y))))
    rw [ih]
    exact (Work.T04.first_reduce W.qp (frames a) 8 _).symm
end

def step (c : Stage) (i : ℕ) : Stage :=
  ⟨totalSpace B₀ c.src,addLines c.src c.lines i⟩

def unit : Stage := ⟨baseSource IAS.model_qp,[]⟩
def tower (l : List ℕ) := l.foldl step unit
def weight (c : Stage) : ℤ := Corrected.codim c.src + c.lines.length
def integral (c : Stage) : CH X 0 :=
  down c.src (intersect c.src c.lines (prime 0 (genericPoint c.src.Y)))
def value (c : Stage) : Carrier X :=
  send D₀ c.src (act c.src c.lines (fundamental D₀ c.src))

theorem step_weight (c : Stage) (i : ℕ) : weight (step c i) = weight c + i := by
  have hd := A7.total_dim_of_height B₀ 6 (A4.lift_height B₀ Six.dimension) c.src
  simp only [step,weight,Corrected.codim,addLines,List.length_append,List.length_replicate,
    List.length_map,hd]
  omega

theorem step_integral (c : Stage) (i : ℕ) : integral (step c i) = Q i (integral c) := by
  unfold integral
  rw [append_cut,pullW_top]
  rfl

theorem tower_spec (l : List ℕ) (h : ∀ i ∈ l, 0 < i) :
    weight (tower l) = l.sum ∧ integral (tower l) = fiberWord l := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨?_,?_⟩
    · have h : Corrected.codim (baseSource IAS.model_qp) = 0 := sub_self _
      change Corrected.codim (baseSource IAS.model_qp) + (↑(0 : ℕ) : ℤ) = ↑(0 : ℕ)
      rw [h,zero_add]
    change properPush (𝟙 X) divisorCriterion_id 0 (prime 0 (genericPoint X)) = _
    rw [properPush_id]
    rfl
  | append_singleton l i ih =>
    obtain ⟨hw,hz⟩ := ih fun j hj => h j (by simp [hj])
    have e : tower (l ++ [i]) = step (tower l) i := by rw [tower,List.foldl_append]; rfl
    have w : fiberWord (l ++ [i]) = Q i (fiberWord l) :=
      append_factor Q l i (h i (by simp)) _
    rw [e,step_weight,hw,step_integral,hz,w,List.sum_append,List.sum_singleton,Nat.cast_add]
    exact ⟨rfl,rfl⟩

theorem value_spec (c : Stage) :
    value c ∈ fiberGroup.M (weight c) ∧ (value c).1 = reduce 8 (integral c) := by
  refine ⟨A5.smooth_closed c.src c.lines,?_⟩
  change properPush c.src.f (Work.T03.descend p c.src) 8
    (act c.src c.lines (fundamental D₀ c.src)).1 = _
  rw [head,properPush_reduce]
  rfl

def correctedWord (l : List ℕ) : Carrier X := value (tower l)

theorem correctedWord_spec (l : List ℕ) (h : ∀ i ∈ l, 0 < i) :
    correctedWord l ∈ fiberGroup.M l.sum ∧ (correctedWord l).1 = reduce 8 (fiberWord l) := by
  obtain ⟨hw,hz⟩ := tower_spec l h
  have v := value_spec (tower l)
  rw [hw,hz] at v
  exact v

theorem two :
    (correctedWord [2] ∈ fiberGroup.M 2 ∧ (correctedWord [2]).1 = q2) ∧
    (correctedWord [1,1] ∈ fiberGroup.M 2 ∧ (correctedWord [1,1]).1 = q11) :=
  ⟨correctedWord_spec [2] (by simp),correctedWord_spec [1,1] (by simp)⟩

theorem seven : ∀ l ∈ fiveLists, correctedWord l ∈ fiberGroup.M 5 ∧
    (correctedWord l).1 = reduce 8 (fiberWord l) := by
  have valid : ∀ l ∈ fiveLists, l.sum = 5 ∧ (∀ i ∈ l, 0 < i) := by decide
  intro l hl
  obtain ⟨wt,pos⟩ := valid l hl
  have h := correctedWord_spec l pos
  rw [wt] at h
  exact h

/-- 切断で得た類だけで、各次数の通常の Chow 群を被覆する。 -/
def products (n : ℕ) : AddSubgroup (Carrier X) :=
  AddSubgroup.closure {z | ∃ l : List ℕ, l.sum = n ∧ (∀ i ∈ l, 0 < i) ∧ z = correctedWord l}

theorem products_mem (n : ℕ) : products n ≤ (fiberGroup.M n).toAddSubgroup := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,rfl,h,rfl⟩
  exact (correctedWord_spec l h).1

private theorem as_list {n : ℕ} {x : CH X 0} (h : Word Q n x) :
    ∃ l : List ℕ, l.sum = n ∧ (∀ i ∈ l, 0 < i) ∧ fiberWord l = x := by
  induction h with
  | unit => exact ⟨[],rfl,by simp,rfl⟩
  | @mul d x i hi _ ih =>
    obtain ⟨l,hl,hp,rfl⟩ := ih
    refine ⟨l ++ [i],by rw [List.sum_append,List.sum_singleton,hl],?_,append_factor Q l i hi _⟩
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact hp j h
    · rwa [List.mem_singleton.mp h]

theorem onto (n : ℕ) :
    (products n).map (reduction fiberTerms).red = chow X n := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact (reduction fiberTerms).red_mem _ (products_mem n ha)
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Gr.chow_onto n ha
  have w : Gr.restrictCH x ∈ words Q n :=
    Work.T05.OnFiber.Projective.six_generated n (CommonField.Eighth.Sweeps.restrict_degree hx)
  suffices words Q n ≤ ((products n).map (reduction fiberTerms).red).comap (reduce 8) from
    this w
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  obtain ⟨l,hl,hp,rfl⟩ := as_list (show Word Q n z from hz)
  exact ⟨correctedWord l,AddSubgroup.subset_closure ⟨l,hl,hp,rfl⟩,(correctedWord_spec l hp).2⟩

#check onto
#check two
#check seven
#print axioms append_cut
#print axioms tower_spec
#print axioms correctedWord_spec
#print axioms two
#print axioms seven
#print axioms products_mem
#print axioms onto
end H4.Stacks433.Two.Cuts
end
