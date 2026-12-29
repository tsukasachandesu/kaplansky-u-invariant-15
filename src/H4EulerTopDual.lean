import H4EulerTopPairs

/-!
# 整数の双対基底

次数 2・5・8 の三つの行列の逆を整数係数で与える。
400 個の等式は各係数を最高次数の積の表まで展開して検査する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.TopNumbers
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

attribute [local instance] noethStage stageIntegral rootsChar
open PointCut H4.Stacks433.Two.Ground.Split
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.Work.T09 H4.Work.T09.Direct
open H4.Work.T05.Weight H4.Generic.Cycles.Diagonal H4.LM.Truncated
variable {F : Type} [Field F] (f : K₀ →+* F)

def weights : Fin 20 → List (ℤ × Fin 20) :=
  ![[(-2,0),(3,1)],
    [(1,0),(-1,1)],
    [(97,2),(-84,3),(2,4),(-31,5),(84,6),(-28,7)],
    [(-761,2),(615,3),(-16,4),(245,5),(-655,6),(223,7)],
    [(-382,2),(310,3),(-8,4),(124,5),(-338,6),(119,7)],
    [(855,2),(-686,3),(18,4),(-275,5),(733,6),(-250,7)],
    [(-378,2),(300,3),(-8,4),(121,5),(-318,6),(107,7)],
    [(47,2),(-37,3),(1,4),(-15,5),(39,6),(-13,7)],
    [(-32,8),(25,9),(-722,10),(1776,11),(1769,12),(-1944,13),
     (-24,14),(344,15),(-258,16),(21,17),(-771,18),(320,19)],
    [(46,8),(-23,9),(661,10),(-1614,11),(-1653,12),(1772,13),
     (23,14),(-330,15),(248,16),(-19,17),(733,18),(-302,19)],
    [(-70,8),(50,9),(-1440,10),(3530,11),(3567,12),(-3804,13),
     (-50,14),(710,15),(-516,16),(55,17),(-1680,18),(742,19)],
    [(121,8),(-48,9),(1378,10),(-3356,11),(-3435,12),(3639,13),
     (48,14),(-686,15),(510,16),(-44,17),(1553,18),(-648,19)],
    [(13,8),(-17,9),(487,10),(-1189,11),(-1181,12),(1245,13),
     (17,14),(-237,15),(166,16),(-24,17),(590,18),(-267,19)],
    [(-88,8),(-4,9),(122,10),(-334,11),(-257,12),(323,13),
     (4,14),(-52,15),(28,16),(-15,17),(197,18),(-126,19)],
    [(-103,8),(40,9),(-1144,10),(2774,11),(2843,12),(-2991,13),
     (-40,14),(568,15),(-416,16),(40,17),(-1307,18),(551,19)],
    [(17,9),(-487,10),(1191,11),(1176,12),(-1250,13),(-17,14),
     (237,15),(-167,16),(24,17),(-587,18),(265,19)],
    [(156,8),(-42,9),(1192,10),(-2858,11),(-2973,12),(3080,13),
     (42,14),(-594,15),(432,16),(-41,17),(1357,18),(-560,19)],
    [(-22,8),(1,9),(-27,10),(58,11),(79,12),(-72,13),
     (-1,14),(15,15),(-12,16),(-1,17),(-23,18),(4,19)],
    [(-26,8),(8,9),(-226,10),(540,11),(558,12),(-576,13),
     (-8,14),(112,15),(-80,16),(9,17),(-262,18),(110,19)],
    [(5,8),(-1,9),(28,10),(-66,11),(-70,12),(71,13),
     (1,14),(-14,15),(10,16),(-1,17),(32,18),(-13,19)]]

def pairingRow (i j : Fin 20) : ℤ :=
  ((weights i).map (fun t => t.1 * rawValue t.2 j)).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem inverse : ∀ i j, pairingRow i j = if i = j then 1 else 0 := by decide +kernel

def dual (h : divisible f) (i : Fin 20) : CH (model f) 0 →+ ℤ :=
  ((weights i).map (fun t => t.1 • rawTest f h t.2)).sum

theorem dual_pair (h : divisible f) (laws : Laws (integral f)) (i j : Fin 20) :
    dual f h i (generator f h j) = if i = j then 1 else 0 := by
  rw [← inverse,dual,pairingRow]
  generalize weights i = l
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,AddMonoidHom.add_apply,
      AddMonoidHom.smul_apply,raw_pair f h laws,ih,zsmul_eq_mul,Int.cast_id]

def testsOf (h : divisible f) (laws : Laws (integral f)) : Tests (model f) where
  D := dual f h
  word := generator f h
  lower i j _ := dual_pair f h laws i j

/-- 代数閉体上で 20 個の整数試験を実現する。 -/
def closedTests [IsAlgClosed F] : Tests (model f) :=
  testsOf f (closed_even f) (closed_laws f)

/-- Section 2 の指定した有限分裂体でも同じ 20 個の試験を実現する。 -/
def splitTests : Tests (splitModel f) :=
  testsOf _ (split_even f) (split_laws f)

theorem closed_pair [IsAlgClosed F] (i j : Fin 20) :
    (closedTests f).D i ((closedTests f).word j) = if i = j then 1 else 0 :=
  dual_pair f (closed_even f) (closed_laws f) i j

theorem split_pair (i j : Fin 20) :
    (splitTests f).D i ((splitTests f).word j) = if i = j then 1 else 0 :=
  dual_pair _ (split_even f) (split_laws f) i j

#print axioms inverse
#print axioms closed_pair
#print axioms split_pair

end H4.Stacks433.Two.Ground.TopNumbers
end
