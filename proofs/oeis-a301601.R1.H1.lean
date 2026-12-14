import OMAReductions.R_oeis_a301601_R1
import Mathlib

-- Step oeis-a301601.R1.H1: hypothesis H1 of reduction oeis-a301601.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxStep

def alphabet : List ℕ :=
  [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20,
    22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34].map (fun i => i ^ 6)

def multAlphabet : List ℕ := [1, 64, 729, 4096]

def choices : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | a :: as => (a, a :: as) :: choices as

def sums : ℕ → List ℕ → List ℕ
  | 0, _ => [0]
  | n+1, xs => (choices xs).flatMap (fun (a, ys) => (sums n ys).map (a+·))

theorem sums_cons (n a : ℕ) (as : List ℕ) :
    sums (n+1) (a :: as) = (sums n (a::as)).map (a+·) ++ sums (n+1) as := by
  rfl

theorem sum_mem_sums (n : ℕ) (xs l : List ℕ) (hlen : l.length = n)
    (hsub : ∀ a ∈ l, a ∈ xs) : l.sum ∈ sums n xs := by
  induction n generalizing xs l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp hlen
    subst l
    simp [sums]
  | succ n ih =>
    induction xs with
    | nil =>
      cases l with
      | nil => simp at hlen
      | cons a as => simpa using hsub a (by simp)
    | cons a as ihxs =>
      rw [sums_cons]
      by_cases ha : a ∈ l
      · have he := List.length_erase_of_mem ha
        rw [hlen, Nat.add_sub_cancel] at he
        have hm := ih (a::as) (l.erase a) he (fun b hb => hsub b (List.mem_of_mem_erase hb))
        apply List.mem_append_left
        apply List.mem_map.mpr
        refine ⟨_, hm, ?_⟩
        simpa using (List.perm_cons_erase ha).sum_eq.symm
      · apply List.mem_append_right
        exact ihxs (fun b hb => (List.mem_cons.mp (hsub b hb)).resolve_left (by
          rintro rfl
          exact ha hb))

def modulus : ℕ := 117649

def target : ℕ := 1838265625

def multSums : List ℕ := sums 4 multAlphabet

inductive Table where
  | leaf
  | node (key : ℕ) (vals : List ℕ) (left right : Table)

def lookup : Table → ℕ → List ℕ
  | .leaf, _ => []
  | .node k vs left right, i => if i < k then lookup left i else if k < i then lookup right i else vs

def verify (p : ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0, _, acc => p acc
  | n+1, xs, acc => (choices xs).all (fun (a, ys) => verify p n ys (acc+a))

theorem verify_sound {p : ℕ → Bool} {n : ℕ} {xs : List ℕ} {acc : ℕ}
    (h : verify p n xs acc = true) {s : ℕ} (hs : s ∈ sums n xs) : p (acc+s) = true := by
  induction n generalizing xs acc s with
  | zero =>
    simp [sums] at hs
    simpa [verify, hs] using h
  | succ n ih =>
    simp only [sums, List.mem_flatMap] at hs
    obtain ⟨⟨a, ys⟩, ha, hb⟩ := hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    have hh : verify p n ys (acc+a) = true := List.all_eq_true.mp h _ ha
    simpa [Nat.add_assoc] using ih hh ht

theorem verify_cons_true {p : ℕ → Bool} {n a acc : ℕ} {as : List ℕ}
    (h1 : verify p n (a::as) (acc+a) = true)
    (h2 : verify p (n+1) as acc = true) :
    verify p (n+1) (a::as) acc = true := by
  change (verify p n (a::as) (acc+a) && verify p (n+1) as acc) = true
  simp [h1, h2]

def tablePart0 : Table :=
(Table.node 192 [192]
 (Table.node 115 [587068625]
 (Table.node 66 [66, 16823873]
 (Table.node 31 [2000064]
 (Table.node 3 [3, 601421691]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 108 [1468847873]
 Table.leaf
 Table.leaf))
 (Table.node 157 [1547790401]
 (Table.node 129 [129, 16823936]
 Table.leaf
 Table.leaf)
 (Table.node 185 [1213196673]
 Table.leaf
 Table.leaf)))
 (Table.node 276 [468478594]
 (Table.node 220 [515420489, 1547790464]
 (Table.node 206 [745777217]
 Table.leaf
 Table.leaf)
 (Table.node 269 [745777280]
 Table.leaf
 Table.leaf))
 (Table.node 444 [261416522, 309182016]
 (Table.node 402 [64001458, 1264844801]
 Table.leaf
 Table.leaf)
 (Table.node 465 [1264844864]
 Table.leaf
 Table.leaf))))
def tablePart1 : Table :=
(Table.node 612 [3294784]
 (Table.node 528 [422948683]
 (Table.node 500 [407183689]
 (Table.node 493 [1735911488]
 (Table.node 486 [1592850297]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 507 [1726852529]
 Table.leaf
 Table.leaf))
 (Table.node 542 [358947641]
 (Table.node 535 [64354538]
 Table.leaf
 Table.leaf)
 (Table.node 584 [692835545]
 Table.leaf
 Table.leaf)))
 (Table.node 731 [731]
 (Table.node 689 [367065569, 1078606721]
 (Table.node 626 [1078606658]
 Table.leaf
 Table.leaf)
 (Table.node 696 [2000729]
 Table.leaf
 Table.leaf))
 (Table.node 794 [794, 16824601]
 (Table.node 752 [308947026, 732248128]
 Table.leaf
 Table.leaf)
 (Table.node 822 [260358059]
 Table.leaf
 Table.leaf))))
def tablePart2 : Table :=
(Table.node 479 [1094842073]
 tablePart0
 tablePart1)
def tablePart3 : Table :=
(Table.node 1088 [132826809]
 (Table.node 934 [745777945]
 (Table.node 885 [1547791129]
 (Table.node 857 [857]
 (Table.node 850 [111061506]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 899 [596598978]
 Table.leaf
 Table.leaf))
 (Table.node 997 [1608851072]
 (Table.node 948 [65531441]
 Table.leaf
 Table.leaf)
 (Table.node 1004 [711189209]
 Table.leaf
 Table.leaf)))
 (Table.node 1137 [2337804416]
 (Table.node 1123 [13177811, 2366981354]
 (Table.node 1109 [436243601]
 Table.leaf
 Table.leaf)
 (Table.node 1130 [1264845529]
 Table.leaf
 Table.leaf))
 (Table.node 1165 [1404847874]
 (Table.node 1144 [85884914]
 Table.leaf
 Table.leaf)
 (Table.node 1193 [1789207185]
 Table.leaf
 Table.leaf))))
def tablePart4 : Table :=
(Table.node 1452 [149298033]
 (Table.node 1354 [1078607386]
 (Table.node 1340 [451420553]
 (Table.node 1277 [451420490]
 (Table.node 1235 [209651753]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 1347 [2180743211]
 Table.leaf
 Table.leaf))
 (Table.node 1396 [40355003]
 (Table.node 1368 [24590009]
 Table.leaf
 Table.leaf)
 (Table.node 1417 [137533098]
 Table.leaf
 Table.leaf)))
 (Table.node 1543 [4001609]
 (Table.node 1515 [34590321]
 (Table.node 1459 [1459]
 Table.leaf
 Table.leaf)
 (Table.node 1522 [1522]
 Table.leaf
 Table.leaf))
 (Table.node 1641 [628835546]
 (Table.node 1557 [342124849]
 Table.leaf
 Table.leaf)
 (Table.node 1655 [763543665]
 Table.leaf
 Table.leaf))))
def tablePart5 : Table :=
(Table.node 1228 [1404847937]
 tablePart3
 tablePart4)
def tablePart6 : Table :=
(Table.node 843 [357536154]
 tablePart2
 tablePart5)
def tablePart7 : Table :=
(Table.node 1970 [47061570]
 (Table.node 1893 [520951665, 1404848602]
 (Table.node 1767 [1569204129]
 (Table.node 1718 [255535346]
 (Table.node 1704 [628835609]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 1872 [1074019593]
 Table.leaf
 Table.leaf))
 (Table.node 1949 [2927462016]
 (Table.node 1907 [47061507]
 Table.leaf
 Table.leaf)
 (Table.node 1956 [2870284609]
 Table.leaf
 Table.leaf)))
 (Table.node 2040 [81062201]
 (Table.node 1998 [79415073]
 (Table.node 1984 [128004096]
 Table.leaf
 Table.leaf)
 (Table.node 2005 [1531442, 451421218]
 Table.leaf
 Table.leaf))
 (Table.node 2054 [1544851073]
 (Table.node 2047 [648836282]
 Table.leaf
 Table.leaf)
 (Table.node 2068 [1531505]
 Table.leaf
 Table.leaf))))
def tablePart8 : Table :=
(Table.node 2264 [19767296]
 (Table.node 2187 [2187]
 (Table.node 2145 [68826810]
 (Table.node 2117 [1544851136]
 (Table.node 2103 [25767234]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 2173 [2741223873]
 Table.leaf
 Table.leaf))
 (Table.node 2208 [68826873]
 (Table.node 2194 [612600537, 2273804417]
 Table.leaf
 Table.leaf)
 (Table.node 2257 [2273804480]
 Table.leaf
 Table.leaf)))
 (Table.node 2369 [628836274]
 (Table.node 2299 [389420489]
 (Table.node 2292 [35532290]
 Table.leaf
 Table.leaf)
 (Table.node 2334 [387420491]
 Table.leaf
 Table.leaf))
 (Table.node 2439 [356008313]
 (Table.node 2397 [387420554, 404244361]
 Table.leaf
 Table.leaf)
 (Table.node 2460 [387420617]
 Table.leaf
 Table.leaf))))
def tablePart9 : Table :=
(Table.node 2096 [754249835, 887781450]
 tablePart7
 tablePart8)
def tablePart10 : Table :=
(Table.node 2733 [1532170, 1652265289]
 (Table.node 2579 [1084961657]
 (Table.node 2523 [1592381738]
 (Table.node 2509 [355456]
 (Table.node 2488 [1935210889]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 2537 [1133197705]
 Table.leaf
 Table.leaf))
 (Table.node 2649 [729308800]
 (Table.node 2635 [47062235]
 Table.leaf
 Table.leaf)
 (Table.node 2719 [2260863552]
 Table.leaf
 Table.leaf)))
 (Table.node 2901 [708249881, 1292730113]
 (Table.node 2789 [1458262144]
 (Table.node 2782 [1544851801]
 Table.leaf
 Table.leaf)
 (Table.node 2873 [68827538]
 Table.leaf
 Table.leaf))
 (Table.node 2922 [2273805145]
 (Table.node 2915 [266242602]
 Table.leaf
 Table.leaf)
 (Table.node 2943 [2074625409]
 Table.leaf
 Table.leaf))))
def tablePart11 : Table :=
(Table.node 3139 [44945057]
 (Table.node 3041 [64004097, 1437203225]
 (Table.node 3006 [1485556929]
 (Table.node 2985 [65062882]
 (Table.node 2957 [1466027146]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 3013 [456951729]
 Table.leaf
 Table.leaf))
 (Table.node 3104 [64004160, 642131346, 1140727808]
 (Table.node 3062 [387421219]
 Table.leaf
 Table.leaf)
 (Table.node 3125 [387421282]
 Table.leaf
 Table.leaf)))
 (Table.node 3202 [4826811]
 (Table.node 3167 [6826809, 1888387266]
 (Table.node 3146 [435775042]
 Table.leaf
 Table.leaf)
 (Table.node 3174 [310949481]
 Table.leaf
 Table.leaf))
 (Table.node 3265 [4826874, 21650681]
 (Table.node 3223 [1737678953]
 Table.leaf
 Table.leaf)
 (Table.node 3328 [4826937, 954489665]
 Table.leaf
 Table.leaf))))
def tablePart12 : Table :=
(Table.node 2950 [456951666]
 tablePart10
 tablePart11)
def tablePart13 : Table :=
(Table.node 2481 [164828730]
 tablePart9
 tablePart12)
def tablePart14 : Table :=
(Table.node 1683 [216240545]
 tablePart6
 tablePart13)
def tablePart15 : Table :=
(Table.node 3594 [243537024, 1068138865]
 (Table.node 3489 [148829474]
 (Table.node 3440 [1062281]
 (Table.node 3405 [750604025]
 (Table.node 3356 [1552617209]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 3454 [339185521]
 Table.leaf
 Table.leaf))
 (Table.node 3545 [1897681915]
 (Table.node 3496 [1792268362]
 Table.leaf
 Table.leaf)
 (Table.node 3580 [3533050, 730015625]
 Table.leaf
 Table.leaf)))
 (Table.node 3678 [456952394]
 (Table.node 3608 [838840978]
 (Table.node 3601 [1269671609]
 Table.leaf
 Table.leaf)
 (Table.node 3629 [598366443]
 Table.leaf
 Table.leaf))
 (Table.node 3748 [125770529]
 (Table.node 3720 [215771986]
 Table.leaf
 Table.leaf)
 (Table.node 3769 [64004825]
 Table.leaf
 Table.leaf))))
def tablePart16 : Table :=
(Table.node 4077 [553072026]
 (Table.node 3993 [4827602]
 (Table.node 3930 [4827539, 1308260810]
 (Table.node 3825 [1083433466]
 (Table.node 3811 [261419889]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 3972 [1016256034]
 Table.leaf
 Table.leaf))
 (Table.node 4042 [1062883]
 (Table.node 4000 [22827906]
 Table.leaf
 Table.leaf)
 (Table.node 4063 [2004096]
 Table.leaf
 Table.leaf)))
 (Table.node 4161 [4161, 16827968, 1076727809]
 (Table.node 4105 [1062946]
 (Table.node 4098 [4098]
 Table.leaf
 Table.leaf)
 (Table.node 4140 [751781250]
 Table.leaf
 Table.leaf))
 (Table.node 4175 [355186506]
 (Table.node 4168 [601661154]
 Table.leaf
 Table.leaf)
 (Table.node 4182 [2140627737]
 Table.leaf
 Table.leaf))))
def tablePart17 : Table :=
(Table.node 3790 [387421947]
 tablePart15
 tablePart16)
def tablePart18 : Table :=
(Table.node 4448 [257302811, 890489729]
 (Table.node 4336 [388951930]
 (Table.node 4252 [1547794496]
 (Table.node 4238 [434481995, 906725081]
 (Table.node 4231 [612131978]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 4301 [745781312]
 Table.leaf
 Table.leaf))
 (Table.node 4385 [890489666, 1932271561]
 (Table.node 4364 [1409674682]
 Table.leaf
 Table.leaf)
 (Table.node 4399 [1600383746]
 Table.leaf
 Table.leaf)))
 (Table.node 4490 [1121787705]
 (Table.node 4469 [1692855930]
 (Table.node 4462 [75652769, 1600383809]
 Table.leaf
 Table.leaf)
 (Table.node 4476 [456247298]
 Table.leaf
 Table.leaf))
 (Table.node 4511 [1255789937]
 (Table.node 4497 [1264848896]
 Table.leaf
 Table.leaf)
 (Table.node 4525 [2661224905]
 Table.leaf
 Table.leaf))))
def tablePart19 : Table :=
(Table.node 4749 [135183450]
 (Table.node 4721 [1078610753]
 (Table.node 4665 [774840979]
 (Table.node 4658 [4828267]
 (Table.node 4651 [333068970]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 4714 [129771561, 935549562]
 Table.leaf
 Table.leaf))
 (Table.node 4735 [1069551794]
 (Table.node 4728 [774841042]
 Table.leaf
 Table.leaf)
 (Table.node 4742 [381658098]
 Table.leaf
 Table.leaf)))
 (Table.node 4840 [633662354]
 (Table.node 4777 [147654272]
 (Table.node 4770 [1063611, 82829666]
 Table.leaf
 Table.leaf)
 (Table.node 4826 [4826]
 Table.leaf
 Table.leaf))
 (Table.node 4889 [4889, 1076728537]
 (Table.node 4868 [248126609]
 Table.leaf
 Table.leaf)
 (Table.node 4903 [1482617601]
 Table.leaf
 Table.leaf))))
def tablePart20 : Table :=
(Table.node 4546 [658838946]
 tablePart18
 tablePart19)
def tablePart21 : Table :=
(Table.node 4224 [4224, 1076727872]
 tablePart17
 tablePart20)
def tablePart22 : Table :=
(Table.node 5197 [1318144593]
 (Table.node 5106 [51888315]
 (Table.node 5022 [37299755]
 (Table.node 5001 [1137788480]
 (Table.node 4994 [21534761]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 5043 [2211570945]
 Table.leaf
 Table.leaf))
 (Table.node 5127 [1572972257, 1600384474]
 (Table.node 5113 [890490394]
 Table.leaf
 Table.leaf)
 (Table.node 5141 [1866741824]
 Table.leaf
 Table.leaf)))
 (Table.node 5253 [1549677881]
 (Table.node 5225 [951550337]
 (Table.node 5204 [6358250]
 Table.leaf
 Table.leaf)
 (Table.node 5232 [291186507]
 Table.leaf
 Table.leaf))
 (Table.node 5281 [844372154]
 (Table.node 5260 [1404851969]
 Table.leaf
 Table.leaf)
 (Table.node 5295 [291186570]
 Table.leaf
 Table.leaf))))
def tablePart23 : Table :=
(Table.node 5519 [11652770]
 (Table.node 5393 [774841707, 2278631225]
 (Table.node 5365 [1680503681]
 (Table.node 5351 [573308928]
 (Table.node 5344 [73653618]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 5372 [451424585]
 Table.leaf
 Table.leaf))
 (Table.node 5442 [28123553]
 (Table.node 5421 [1131906450]
 Table.leaf
 Table.leaf)
 (Table.node 5477 [593722]
 Table.leaf
 Table.leaf)))
 (Table.node 5596 [392247362]
 (Table.node 5554 [5554]
 (Table.node 5533 [392247299]
 Table.leaf
 Table.leaf)
 (Table.node 5582 [11652833, 1771564224]
 Table.leaf
 Table.leaf))
 (Table.node 5617 [729547066]
 (Table.node 5603 [594838947]
 Table.leaf
 Table.leaf)
 (Table.node 5666 [594839010]
 Table.leaf
 Table.leaf))))
def tablePart24 : Table :=
(Table.node 5316 [154007857, 161655042]
 tablePart22
 tablePart23)
def tablePart25 : Table :=
(Table.node 5995 [911903394]
 (Table.node 5869 [71183514]
 (Table.node 5806 [71183451, 408953730]
 (Table.node 5785 [125301970]
 (Table.node 5771 [65771562, 1098141537]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 5834 [65771625]
 Table.leaf
 Table.leaf))
 (Table.node 5953 [249539482, 2456399424]
 (Table.node 5918 [2836288010]
 Table.leaf
 Table.leaf)
 (Table.node 5960 [45418474, 291187235, 2399222017]
 Table.leaf
 Table.leaf)))
 (Table.node 6072 [241892416]
 (Table.node 6009 [242127651]
 (Table.node 6002 [47065602]
 Table.leaf
 Table.leaf)
 (Table.node 6058 [1073788481]
 Table.leaf
 Table.leaf))
 (Table.node 6121 [1073788544]
 (Table.node 6100 [1535537]
 Table.leaf
 Table.leaf)
 (Table.node 6135 [903785753]
 Table.leaf
 Table.leaf))))
def tablePart26 : Table :=
(Table.node 6275 [1632739097]
 (Table.node 6219 [2140159178]
 (Table.node 6198 [1802741825]
 (Table.node 6184 [2212983874]
 (Table.node 6177 [2270161281]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 6212 [368482880]
 Table.leaf
 Table.leaf))
 (Table.node 6247 [11653498]
 (Table.node 6240 [68830905]
 Table.leaf
 Table.leaf)
 (Table.node 6261 [392248027, 1802741888]
 Table.leaf
 Table.leaf)))
 (Table.node 6345 [887550401]
 (Table.node 6289 [2273808512]
 (Table.node 6282 [887550338]
 Table.leaf
 Table.leaf)
 (Table.node 6331 [594839675]
 Table.leaf
 Table.leaf))
 (Table.node 6380 [188950674]
 (Table.node 6373 [388483371]
 Table.leaf
 Table.leaf)
 (Table.node 6401 [9653619, 2083923138]
 Table.leaf
 Table.leaf))))
def tablePart27 : Table :=
(Table.node 6149 [461778474, 1544855168]
 tablePart25
 tablePart26)
def tablePart28 : Table :=
(Table.node 5736 [628839641]
 tablePart24
 tablePart27)
def tablePart29 : Table :=
(Table.node 4938 [1292261554]
 tablePart21
 tablePart28)
def tablePart30 : Table :=
(Table.node 3342 [1664383745]
 tablePart14
 tablePart29)
def tablePart31 : Table :=
(Table.node 6716 [1277910154]
 (Table.node 6499 [65772290]
 (Table.node 6485 [1616503745]
 (Table.node 6464 [9653682]
 (Table.node 6429 [387424586]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 6492 [387424649, 1464148297]
 Table.leaf
 Table.leaf))
 (Table.node 6534 [71184179]
 (Table.node 6527 [1121319146]
 Table.leaf
 Table.leaf)
 (Table.node 6541 [263187354]
 Table.leaf
 Table.leaf)))
 (Table.node 6786 [1073789209]
 (Table.node 6751 [935081003]
 (Table.node 6730 [1987804234]
 Table.leaf
 Table.leaf)
 (Table.node 6765 [245187281, 1297439937]
 Table.leaf
 Table.leaf))
 (Table.node 6800 [1189908786]
 (Table.node 6793 [3771561]
 Table.leaf
 Table.leaf)
 (Table.node 6828 [1771563, 439072896]
 Table.leaf
 Table.leaf))))
def tablePart32 : Table :=
(Table.node 7101 [17301504]
 (Table.node 6996 [1162261467]
 (Table.node 6954 [1771689]
 (Table.node 6926 [1802742553]
 (Table.node 6905 [247658050, 974140625]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 6982 [321306401, 1549561961]
 Table.leaf
 Table.leaf))
 (Table.node 7031 [747548777]
 (Table.node 7010 [887551066]
 Table.leaf
 Table.leaf)
 (Table.node 7045 [456955761]
 Table.leaf
 Table.leaf)))
 (Table.node 7150 [1616504410]
 (Table.node 7129 [9654347]
 (Table.node 7115 [3100999457]
 Table.leaf
 Table.leaf)
 (Table.node 7136 [64008192]
 Table.leaf
 Table.leaf))
 (Table.node 7213 [151068529]
 (Table.node 7157 [387425314]
 Table.leaf
 Table.leaf)
 (Table.node 7227 [1266616361]
 Table.leaf
 Table.leaf))))
def tablePart33 : Table :=
(Table.node 6891 [1771626, 18595433]
 tablePart31
 tablePart32)
def tablePart34 : Table :=
(Table.node 7451 [1080378218]
 (Table.node 7339 [25184225]
 (Table.node 7297 [4830906]
 (Table.node 7269 [304482881]
 (Table.node 7255 [1552385810]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 7332 [304482944]
 Table.leaf
 Table.leaf))
 (Table.node 7360 [4830969, 1081554617]
 (Table.node 7353 [880021873]
 Table.leaf
 Table.leaf)
 (Table.node 7402 [797197026]
 Table.leaf
 Table.leaf)))
 (Table.node 7563 [678606995]
 (Table.node 7479 [27654994, 754137569]
 (Table.node 7458 [1385559731]
 Table.leaf
 Table.leaf)
 (Table.node 7556 [1772291]
 Table.leaf
 Table.leaf))
 (Table.node 7598 [1605210554]
 (Table.node 7584 [895316474]
 Table.leaf
 Table.leaf)
 (Table.node 7619 [1772354]
 Table.leaf
 Table.leaf))))
def tablePart35 : Table :=
(Table.node 8011 [343190144]
 (Table.node 7934 [982259435]
 (Table.node 7864 [779667787]
 (Table.node 7850 [399073258]
 (Table.node 7829 [1332382754]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 7871 [902963946]
 Table.leaf
 Table.leaf))
 (Table.node 7990 [1406619434]
 (Table.node 7976 [577193970]
 Table.leaf
 Table.leaf)
 (Table.node 7997 [304483609]
 Table.leaf
 Table.leaf)))
 (Table.node 8102 [453192050]
 (Table.node 8053 [297071778]
 (Table.node 8025 [4831634]
 Table.leaf
 Table.leaf)
 (Table.node 8060 [1769919616]
 Table.leaf
 Table.leaf))
 (Table.node 8186 [1669565145]
 (Table.node 8137 [1066978, 458603939]
 Table.leaf
 Table.leaf)
 (Table.node 8193 [8193]
 Table.leaf
 Table.leaf))))
def tablePart36 : Table :=
(Table.node 7794 [1936980930]
 tablePart34
 tablePart35)
def tablePart37 : Table :=
(Table.node 7241 [5889691]
 tablePart33
 tablePart36)
def tablePart38 : Table :=
(Table.node 8480 [890493761]
 (Table.node 8431 [296013315]
 (Table.node 8389 [1461208969]
 (Table.node 8368 [1716977874]
 (Table.node 8284 [1773019]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 8410 [1483327002]
 Table.leaf
 Table.leaf))
 (Table.node 8466 [630607106]
 (Table.node 8445 [682960890]
 Table.leaf
 Table.leaf)
 (Table.node 8473 [1221793338]
 Table.leaf
 Table.leaf)))
 (Table.node 8613 [1274970826]
 (Table.node 8529 [2190162313]
 (Table.node 8494 [1600387841]
 Table.leaf
 Table.leaf)
 (Table.node 8550 [357190914]
 Table.leaf
 Table.leaf))
 (Table.node 8697 [1035555195]
 (Table.node 8662 [1294500609]
 Table.leaf
 Table.leaf)
 (Table.node 8718 [16479578]
 Table.leaf
 Table.leaf))))
def tablePart39 : Table :=
(Table.node 8928 [838963947]
 (Table.node 8816 [1967100096]
 (Table.node 8760 [774845074]
 (Table.node 8753 [2003924170]
 (Table.node 8739 [113657673]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 8802 [244718722, 599665755, 2023453953]
 Table.leaf
 Table.leaf))
 (Table.node 8879 [1546622633]
 (Table.node 8830 [3303002]
 Table.leaf
 Table.leaf)
 (Table.node 8921 [8921]
 Table.leaf
 Table.leaf)))
 (Table.node 9005 [76010259, 192365120]
 (Table.node 8970 [70598370]
 (Table.node 8942 [973672066]
 Table.leaf
 Table.leaf)
 (Table.node 8991 [838964010]
 Table.leaf
 Table.leaf))
 (Table.node 9089 [1545328704]
 (Table.node 9019 [320837842, 2275575977]
 Table.leaf
 Table.leaf)
 (Table.node 9110 [148129201, 385191936]
 Table.leaf
 Table.leaf))))
def tablePart40 : Table :=
(Table.node 8732 [48833067, 397074107]
 tablePart38
 tablePart39)
def tablePart41 : Table :=
(Table.node 9376 [24715666]
 (Table.node 9257 [1078615289]
 (Table.node 9243 [3080413010]
 (Table.node 9222 [389192114]
 (Table.node 9159 [389192051]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 9250 [877082545]
 Table.leaf
 Table.leaf))
 (Table.node 9327 [291190602]
 (Table.node 9285 [289543474]
 Table.leaf
 Table.leaf)
 (Table.node 9355 [915671522]
 Table.leaf
 Table.leaf)))
 (Table.node 9481 [892377146]
 (Table.node 9397 [1807568633]
 (Table.node 9390 [1606035889]
 Table.leaf
 Table.leaf)
 (Table.node 9446 [564018752]
 Table.leaf
 Table.leaf))
 (Table.node 9516 [753669010]
 (Table.node 9502 [618960891, 1440503858]
 Table.leaf
 Table.leaf)
 (Table.node 9551 [162012224]
 Table.leaf
 Table.leaf))))
def tablePart42 : Table :=
(Table.node 9698 [594843042]
 (Table.node 9621 [1621330490]
 (Table.node 9607 [115070329]
 (Table.node 9600 [14480427, 691903369]
 (Table.node 9586 [1300501632]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 9614 [11656865]
 Table.leaf
 Table.leaf))
 (Table.node 9649 [797316922]
 (Table.node 9628 [392251394]
 Table.leaf
 Table.leaf)
 (Table.node 9656 [838964675]
 Table.leaf
 Table.leaf)))
 (Table.node 9810 [1114263489]
 (Table.node 9712 [61422490]
 (Table.node 9705 [789905091]
 Table.leaf
 Table.leaf)
 (Table.node 9775 [458723226]
 Table.leaf
 Table.leaf))
 (Table.node 9831 [53775424]
 (Table.node 9817 [2860409954]
 Table.leaf
 Table.leaf)
 (Table.node 9859 [69540418]
 Table.leaf
 Table.leaf))))
def tablePart43 : Table :=
(Table.node 9565 [618960954]
 tablePart41
 tablePart42)
def tablePart44 : Table :=
(Table.node 9131 [1101909665]
 tablePart40
 tablePart43)
def tablePart45 : Table :=
(Table.node 8256 [8256, 1076731904]
 tablePart37
 tablePart44)
def tablePart46 : Table :=
(Table.node 10146 [2178987275]
 (Table.node 10027 [6598371]
 (Table.node 9922 [11421875, 2365225418]
 (Table.node 9901 [71187546]
 (Table.node 9887 [389192779]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 9971 [180365888]
 Table.leaf
 Table.leaf))
 (Table.node 10062 [634608768]
 (Table.node 10034 [207895817]
 Table.leaf
 Table.leaf)
 (Table.node 10090 [6598434, 296603219]
 Table.leaf
 Table.leaf)))
 (Table.node 10293 [1802745920]
 (Table.node 10223 [1669096586]
 (Table.node 10153 [1073792576]
 Table.leaf
 Table.leaf)
 (Table.node 10230 [618961619]
 Table.leaf
 Table.leaf))
 (Table.node 10447 [1482858443]
 (Table.node 10377 [887554433]
 Table.leaf
 Table.leaf)
 (Table.node 10468 [309309689]
 Table.leaf
 Table.leaf))))
def tablePart47 : Table :=
(Table.node 10748 [80600313]
 (Table.node 10566 [500018816]
 (Table.node 10524 [387428681]
 (Table.node 10517 [1616507777]
 (Table.node 10503 [500018753]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 10559 [1291561281]
 Table.leaf
 Table.leaf))
 (Table.node 10671 [98012288]
 (Table.node 10608 [98012225]
 Table.leaf
 Table.leaf)
 (Table.node 10699 [2020514625]
 Table.leaf
 Table.leaf)))
 (Table.node 10923 [1775658]
 (Table.node 10839 [2749467969]
 (Table.node 10755 [6599099]
 Table.leaf
 Table.leaf)
 (Table.node 10867 [2834443]
 Table.leaf
 Table.leaf))
 (Table.node 10986 [1775721, 1078499369]
 (Table.node 10951 [2583935938]
 Table.leaf
 Table.leaf)
 (Table.node 11007 [382252608]
 Table.leaf
 Table.leaf))))
def tablePart48 : Table :=
(Table.node 10496 [9657714]
 tablePart46
 tablePart47)
def tablePart49 : Table :=
(Table.node 11224 [1602155306]
 (Table.node 11147 [1111205952]
 (Table.node 11091 [116365952]
 (Table.node 11063 [223426514]
 (Table.node 11042 [191896561]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 11119 [2629936865]
 Table.leaf
 Table.leaf))
 (Table.node 11161 [81777216]
 (Table.node 11154 [1933337171]
 Table.leaf
 Table.leaf)
 (Table.node 11210 [892261226]
 Table.leaf
 Table.leaf)))
 (Table.node 11343 [2443698722]
 (Table.node 11259 [1226384435]
 (Table.node 11231 [500019481]
 Table.leaf
 Table.leaf)
 (Table.node 11336 [98012953]
 Table.leaf
 Table.leaf))
 (Table.node 11364 [304486976]
 (Table.node 11357 [161425785]
 Table.leaf
 Table.leaf)
 (Table.node 11378 [295428017]
 Table.leaf
 Table.leaf))))
def tablePart50 : Table :=
(Table.node 11756 [116366617]
 (Table.node 11651 [1776386]
 (Table.node 11609 [58483162]
 (Table.node 11539 [1440035299]
 (Table.node 11490 [776612539]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 11630 [36012224]
 Table.leaf
 Table.leaf))
 (Table.node 11728 [34012289, 50836096]
 (Table.node 11665 [34012226]
 Table.leaf
 Table.leaf)
 (Table.node 11749 [787436506]
 Table.leaf
 Table.leaf)))
 (Table.node 11833 [1006381379]
 (Table.node 11798 [1465918338]
 (Table.node 11791 [34012352]
 Table.leaf
 Table.leaf)
 (Table.node 11819 [1581802624]
 Table.leaf
 Table.leaf))
 (Table.node 11973 [309193545]
 (Table.node 11868 [177426560, 779789440]
 Table.leaf
 Table.leaf)
 (Table.node 12008 [906379904]
 Table.leaf
 Table.leaf))))
def tablePart51 : Table :=
(Table.node 11392 [4835001]
 tablePart49
 tablePart50)
def tablePart52 : Table :=
(Table.node 11028 [116365889]
 tablePart48
 tablePart51)
def tablePart53 : Table :=
(Table.node 12281 [17777280]
 (Table.node 12120 [159426515]
 (Table.node 12064 [357782673, 1298857024]
 (Table.node 12057 [292958067]
 (Table.node 12050 [2162635968]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 12071 [111308025]
 Table.leaf
 Table.leaf))
 (Table.node 12183 [159426578]
 (Table.node 12127 [843790755]
 Table.leaf
 Table.leaf)
 (Table.node 12218 [17777217]
 Table.leaf
 Table.leaf)))
 (Table.node 12372 [1245915282]
 (Table.node 12344 [13424330]
 (Table.node 12288 [12288, 1112618881]
 Table.leaf
 Table.leaf)
 (Table.node 12358 [394018859]
 Table.leaf
 Table.leaf))
 (Table.node 12428 [596610507]
 (Table.node 12393 [34012954]
 Table.leaf
 Table.leaf)
 (Table.node 12456 [34013017]
 Table.leaf
 Table.leaf))))
def tablePart54 : Table :=
(Table.node 12834 [887439241]
 (Table.node 12736 [1608627513]
 (Table.node 12638 [137779617]
 (Table.node 12631 [72955011]
 (Table.node 12596 [67543122, 1059677139]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 12701 [623787699]
 Table.leaf
 Table.leaf))
 (Table.node 12820 [1496037504]
 (Table.node 12764 [4248128]
 Table.leaf
 Table.leaf)
 (Table.node 12827 [1438860097]
 Table.leaf
 Table.leaf)))
 (Table.node 12925 [113426561]
 (Table.node 12869 [197074944]
 (Table.node 12848 [159427243]
 Table.leaf
 Table.leaf)
 (Table.node 12883 [1075560041]
 Table.leaf
 Table.leaf))
 (Table.node 12946 [17777945]
 (Table.node 12939 [485432713]
 Table.leaf
 Table.leaf)
 (Table.node 12988 [113426624, 2583467379]
 Table.leaf
 Table.leaf))))
def tablePart55 : Table :=
(Table.node 12512 [1366858594]
 tablePart53
 tablePart54)
def tablePart56 : Table :=
(Table.node 13198 [81308657]
 (Table.node 13121 [34013682]
 (Table.node 13093 [1074266112]
 (Table.node 13065 [842379905]
 (Table.node 13044 [1309799361]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 13107 [889321898]
 Table.leaf
 Table.leaf))
 (Table.node 13149 [1609804416]
 (Table.node 13128 [47308026, 842379968]
 Table.leaf
 Table.leaf)
 (Table.node 13191 [47308089]
 Table.leaf
 Table.leaf)))
 (Table.node 13254 [389196146]
 (Table.node 13226 [11425179]
 (Table.node 13205 [375901760]
 Table.leaf
 Table.leaf)
 (Table.node 13247 [255546875, 1618275242, 2609350418]
 Table.leaf
 Table.leaf))
 (Table.node 13317 [888027969]
 (Table.node 13303 [662847769]
 Table.leaf
 Table.leaf)
 (Table.node 13359 [452020817, 503786377]
 Table.leaf
 Table.leaf))))
def tablePart57 : Table :=
(Table.node 13653 [3543123, 113427289]
 (Table.node 13562 [285194738]
 (Table.node 13471 [2423112275]
 (Table.node 13408 [609199930]
 (Table.node 13401 [1337682531]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 13513 [128015625]
 Table.leaf
 Table.leaf))
 (Table.node 13597 [618964986]
 (Table.node 13569 [81073730, 1302858595]
 Table.leaf
 Table.leaf)
 (Table.node 13632 [1302858658]
 Table.leaf
 Table.leaf)))
 (Table.node 13793 [19778825, 842380633]
 (Table.node 13702 [165075249, 504845561]
 (Table.node 13667 [35543665]
 Table.leaf
 Table.leaf)
 (Table.node 13716 [3543186, 1578863296]
 Table.leaf
 Table.leaf))
 (Table.node 13821 [35543819, 2389347362]
 (Table.node 13807 [102839033]
 Table.leaf
 Table.leaf)
 (Table.node 13856 [47308754, 2307816640]
 Table.leaf
 Table.leaf))))
def tablePart58 : Table :=
(Table.node 13394 [160957226]
 tablePart56
 tablePart57)
def tablePart59 : Table :=
(Table.node 13023 [838968042, 1804513385]
 tablePart55
 tablePart58)
def tablePart60 : Table :=
(Table.node 12022 [1279680195, 1735923017]
 tablePart52
 tablePart59)
def tablePart61 : Table :=
(Table.node 9866 [65775657]
 tablePart45
 tablePart60)
def tablePart62 : Table :=
(Table.node 6422 [1616503682]
 tablePart30
 tablePart61)
def tablePart63 : Table :=
(Table.node 14262 [311901761]
 (Table.node 14122 [6602466]
 (Table.node 14059 [421432777]
 (Table.node 14045 [2203109219]
 (Table.node 13996 [421432714]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 14094 [306254441]
 Table.leaf
 Table.leaf))
 (Table.node 14227 [121192697]
 (Table.node 14206 [1545804417]
 Table.leaf
 Table.leaf)
 (Table.node 14255 [17308658]
 Table.leaf
 Table.leaf)))
 (Table.node 14325 [311901824]
 (Table.node 14297 [1302859323]
 (Table.node 14269 [1545804480]
 Table.leaf
 Table.leaf)
 (Table.node 14318 [17308721]
 Table.leaf
 Table.leaf))
 (Table.node 14444 [628377753]
 (Table.node 14381 [3543851]
 Table.leaf
 Table.leaf)
 (Table.node 14451 [546847003]
 Table.leaf
 Table.leaf))))
def tablePart64 : Table :=
(Table.node 14766 [194135616]
 (Table.node 14633 [64015689]
 (Table.node 14598 [500022848]
 (Table.node 14591 [356961657]
 (Table.node 14570 [64015626]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 14612 [490963889]
 Table.leaf
 Table.leaf))
 (Table.node 14703 [98016320]
 (Table.node 14661 [1308800]
 Table.leaf
 Table.leaf)
 (Table.node 14724 [421433442, 3136654713]
 Table.leaf
 Table.leaf)))
 (Table.node 14906 [923088960]
 (Table.node 14850 [2481114611]
 (Table.node 14801 [3779569, 730262144]
 Table.leaf
 Table.leaf)
 (Table.node 14864 [38839034]
 Table.leaf
 Table.leaf))
 (Table.node 14934 [1545805145]
 (Table.node 14927 [38839097]
 Table.leaf
 Table.leaf)
 (Table.node 14983 [17309386]
 Table.leaf
 Table.leaf))))
def tablePart65 : Table :=
(Table.node 14549 [405197705]
 tablePart63
 tablePart64)
def tablePart66 : Table :=
(Table.node 15298 [64016354, 553318545]
 (Table.node 15151 [1308507329]
 (Table.node 15102 [372962432]
 (Table.node 15053 [709203225]
 (Table.node 15018 [1779753]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 15123 [116369984, 2158874273]
 Table.leaf
 Table.leaf))
 (Table.node 15242 [1101915776]
 (Table.node 15186 [1609335857]
 Table.leaf
 Table.leaf)
 (Table.node 15256 [500847049]
 Table.leaf
 Table.leaf)))
 (Table.node 15347 [1972636130, 1980048017]
 (Table.node 15319 [164253323]
 (Table.node 15305 [606260602]
 Table.leaf
 Table.leaf)
 (Table.node 15340 [261431418]
 Table.leaf
 Table.leaf))
 (Table.node 15417 [22604025]
 (Table.node 15396 [1229800393]
 Table.leaf
 Table.leaf)
 (Table.node 15445 [1335213946]
 Table.leaf
 Table.leaf))))
def tablePart67 : Table :=
(Table.node 15767 [659085465]
 (Table.node 15690 [15690, 16839497, 1693102449]
 (Table.node 15606 [340138865]
 (Table.node 15592 [2015625, 38839762]
 (Table.node 15571 [1786397987]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 15627 [15627]
 Table.leaf
 Table.leaf))
 (Table.node 15753 [15753, 840735507]
 (Table.node 15704 [35075106]
 Table.leaf
 Table.leaf)
 (Table.node 15760 [34016321]
 Table.leaf
 Table.leaf)))
 (Table.node 15872 [333315489]
 (Table.node 15823 [34016384, 1110740032]
 (Table.node 15781 [1547806025]
 Table.leaf
 Table.leaf)
 (Table.node 15830 [745792841]
 Table.leaf
 Table.leaf))
 (Table.node 15921 [1760044961]
 (Table.node 15900 [1690279083]
 Table.leaf
 Table.leaf)
 (Table.node 15984 [390963611]
 Table.leaf
 Table.leaf))))
def tablePart68 : Table :=
(Table.node 15459 [434728514]
 tablePart66
 tablePart67)
def tablePart69 : Table :=
(Table.node 14990 [311902489]
 tablePart65
 tablePart68)
def tablePart70 : Table :=
(Table.node 16222 [308962496]
 (Table.node 16124 [118253369]
 (Table.node 16054 [1691573376]
 (Table.node 16047 [924501889]
 (Table.node 16026 [1264860425]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 16061 [1634395969]
 Table.leaf
 Table.leaf))
 (Table.node 16159 [308962433]
 (Table.node 16152 [23781250]
 Table.leaf
 Table.leaf)
 (Table.node 16215 [159430610]
 Table.leaf
 Table.leaf)))
 (Table.node 16278 [1505335233]
 (Table.node 16250 [1078622282]
 (Table.node 16243 [1545335858]
 Table.leaf
 Table.leaf)
 (Table.node 16264 [847206713]
 Table.leaf
 Table.leaf))
 (Table.node 16306 [1545335921]
 (Table.node 16299 [1037915777]
 Table.leaf
 Table.leaf)
 (Table.node 16313 [17781312]
 Table.leaf
 Table.leaf))))
def tablePart71 : Table :=
(Table.node 16586 [404729146]
 (Table.node 16453 [340139712]
 (Table.node 16418 [16418]
 (Table.node 16362 [1037915840]
 (Table.node 16355 [16355]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 16432 [2156404953]
 Table.leaf
 Table.leaf))
 (Table.node 16537 [1933224905]
 (Table.node 16488 [34017049]
 Table.leaf
 Table.leaf)
 (Table.node 16572 [499671875]
 Table.leaf
 Table.leaf)))
 (Table.node 16698 [840241]
 (Table.node 16628 [8957952, 356493098]
 (Table.node 16593 [699322249]
 Table.leaf
 Table.leaf)
 (Table.node 16663 [191196288]
 Table.leaf
 Table.leaf))
 (Table.node 16768 [1307685403]
 (Table.node 16740 [1137564921]
 Table.leaf
 Table.leaf)
 (Table.node 16789 [1404863498]
 Table.leaf
 Table.leaf))))
def tablePart72 : Table :=
(Table.node 16327 [52134834, 620732451, 808853202]
 tablePart70
 tablePart71)
def tablePart73 : Table :=
(Table.node 16971 [1545336586]
 (Table.node 16894 [325198730]
 (Table.node 16852 [8369931]
 (Table.node 16838 [372140625, 729793585]
 (Table.node 16824 [595085466]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 16887 [308963161, 595085529]
 Table.leaf
 Table.leaf))
 (Table.node 16943 [1649102976]
 (Table.node 16901 [451436114]
 Table.leaf
 Table.leaf)
 (Table.node 16964 [951326778]
 Table.leaf
 Table.leaf)))
 (Table.node 17083 [17083]
 (Table.node 17027 [1037916505]
 (Table.node 17020 [113430656]
 Table.leaf
 Table.leaf)
 (Table.node 17055 [1483570945]
 Table.leaf
 Table.leaf))
 (Table.node 17118 [263903825]
 (Table.node 17090 [708734666]
 Table.leaf
 Table.leaf)
 (Table.node 17139 [2836534529]
 Table.leaf
 Table.leaf))))
def tablePart74 : Table :=
(Table.node 17328 [501790313]
 (Table.node 17223 [47312121]
 (Table.node 17181 [45664993]
 (Table.node 17160 [842384000]
 (Table.node 17153 [1138741824]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 17195 [426259522]
 Table.leaf
 Table.leaf))
 (Table.node 17265 [628851170]
 (Table.node 17258 [832972178]
 Table.leaf
 Table.leaf)
 (Table.node 17321 [97077746]
 Table.leaf
 Table.leaf)))
 (Table.node 17433 [99783785]
 (Table.node 17405 [1550631225]
 (Table.node 17377 [952503681]
 Table.leaf
 Table.leaf)
 (Table.node 17412 [152137569]
 Table.leaf
 Table.leaf))
 (Table.node 17461 [316728569]
 (Table.node 17454 [22135466]
 Table.leaf
 Table.leaf)
 (Table.node 17468 [105195674]
 Table.leaf
 Table.leaf))))
def tablePart75 : Table :=
(Table.node 17146 [279668819]
 tablePart73
 tablePart74)
def tablePart76 : Table :=
(Table.node 16803 [920149632]
 tablePart72
 tablePart75)
def tablePart77 : Table :=
(Table.node 15998 [141547745]
 tablePart69
 tablePart76)
def tablePart78 : Table :=
(Table.node 17769 [68842434]
 (Table.node 17678 [1544866697]
 (Table.node 17643 [339670306]
 (Table.node 17629 [1547066]
 (Table.node 17552 [595086194]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 17664 [1302862690]
 Table.leaf
 Table.leaf))
 (Table.node 17720 [59665763, 1107800704]
 (Table.node 17692 [43900769]
 Table.leaf
 Table.leaf)
 (Table.node 17748 [3547218]
 Table.leaf
 Table.leaf)))
 (Table.node 17895 [308140626]
 (Table.node 17853 [118137449]
 (Table.node 17818 [2273820041]
 Table.leaf
 Table.leaf)
 (Table.node 17860 [1836754048]
 Table.leaf
 Table.leaf))
 (Table.node 17958 [308140689, 387436115]
 (Table.node 17944 [921562561]
 Table.leaf
 Table.leaf)
 (Table.node 17986 [1669574945]
 Table.leaf
 Table.leaf))))
def tablePart79 : Table :=
(Table.node 18350 [17312753]
 (Table.node 18210 [1074741825]
 (Table.node 18091 [421436809]
 (Table.node 18084 [1650515905]
 (Table.node 18063 [43665842]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 18189 [23312691]
 Table.leaf
 Table.leaf))
 (Table.node 18287 [904739097]
 (Table.node 18273 [1074741888]
 Table.leaf
 Table.leaf)
 (Table.node 18301 [1545808512]
 Table.leaf
 Table.leaf)))
 (Table.node 18469 [88137570]
 (Table.node 18420 [3684432153]
 (Table.node 18357 [311905856]
 Table.leaf
 Table.leaf)
 (Table.node 18434 [888503682]
 Table.leaf
 Table.leaf))
 (Table.node 18497 [888503745]
 (Table.node 18490 [35783786, 696382921]
 Table.leaf
 Table.leaf)
 (Table.node 18525 [6018624]
 Table.leaf
 Table.leaf))))
def tablePart80 : Table :=
(Table.node 18021 [387436178]
 tablePart78
 tablePart79)
def tablePart81 : Table :=
(Table.node 18728 [2665592121]
 (Table.node 18630 [1425336265]
 (Table.node 18616 [266493601]
 (Table.node 18574 [456967290, 1932756346]
 (Table.node 18553 [35783849]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 18623 [308141354]
 Table.leaf
 Table.leaf))
 (Table.node 18672 [259081770]
 (Table.node 18665 [64019721, 505556418, 734971968]
 Table.leaf
 Table.leaf)
 (Table.node 18686 [387436843]
 Table.leaf
 Table.leaf)))
 (Table.node 18931 [338495104]
 (Table.node 18889 [4842498]
 (Table.node 18826 [4842435]
 Table.leaf
 Table.leaf)
 (Table.node 18917 [246140625]
 Table.leaf
 Table.leaf))
 (Table.node 18945 [161198075]
 (Table.node 18938 [1074742553]
 Table.leaf
 Table.leaf)
 (Table.node 18952 [244140627, 2479353978]
 Table.leaf
 Table.leaf))))
def tablePart82 : Table :=
(Table.node 19197 [88138298]
 (Table.node 19106 [1791931025]
 (Table.node 19078 [244140753]
 (Table.node 19043 [19548777]
 (Table.node 19015 [244140690, 260964497]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 19092 [1483102386]
 Table.leaf
 Table.leaf))
 (Table.node 19162 [888504410]
 (Table.node 19155 [982505954, 989917841]
 Table.leaf
 Table.leaf)
 (Table.node 19190 [1138273265]
 Table.leaf
 Table.leaf)))
 (Table.node 19351 [1508985425]
 (Table.node 19232 [337083617]
 (Table.node 19218 [35784514, 94138418]
 Table.leaf
 Table.leaf)
 (Table.node 19239 [285553362]
 Table.leaf
 Table.leaf))
 (Table.node 19365 [152021873]
 (Table.node 19358 [313789241, 823091762]
 Table.leaf
 Table.leaf)
 (Table.node 19414 [952035122]
 Table.leaf
 Table.leaf))))
def tablePart83 : Table :=
(Table.node 18959 [38843129]
 tablePart81
 tablePart82)
def tablePart84 : Table :=
(Table.node 18532 [88137633]
 tablePart80
 tablePart83)
def tablePart85 : Table :=
(Table.node 19673 [202493602]
 (Table.node 19575 [1322747282]
 (Table.node 19526 [24137571]
 (Table.node 19498 [1042742585]
 (Table.node 19491 [26137569]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 19554 [4843163]
 Table.leaf
 Table.leaf))
 (Table.node 19652 [24137697]
 (Table.node 19589 [24137634, 40961441]
 Table.leaf
 Table.leaf)
 (Table.node 19666 [1078507]
 Table.leaf
 Table.leaf)))
 (Table.node 19722 [19722]
 (Table.node 19687 [535675584]
 (Table.node 19680 [244141355, 1571927969]
 Table.leaf
 Table.leaf)
 (Table.node 19694 [1222039857]
 Table.leaf
 Table.leaf))
 (Table.node 19736 [202493665]
 (Table.node 19729 [195081771, 769914785]
 Table.leaf
 Table.leaf)
 (Table.node 19743 [244141418]
 Table.leaf
 Table.leaf))))
def tablePart86 : Table :=
(Table.node 20009 [890505290]
 (Table.node 19918 [1035801714]
 (Table.node 19855 [34020416]
 (Table.node 19792 [195081834]
 (Table.node 19785 [19785, 1076743433]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 19890 [844151465]
 Table.leaf
 Table.leaf))
 (Table.node 19953 [49079586]
 (Table.node 19925 [1288982369]
 Table.leaf
 Table.leaf)
 (Table.node 19960 [113904192]
 Table.leaf
 Table.leaf)))
 (Table.node 20149 [1102744226]
 (Table.node 20114 [1648988498]
 (Table.node 20023 [599912274, 1600399370]
 Table.leaf
 Table.leaf)
 (Table.node 20121 [1402513850]
 Table.leaf
 Table.leaf))
 (Table.node 20247 [1074273266]
 (Table.node 20226 [695561114]
 Table.leaf
 Table.leaf)
 (Table.node 20254 [24138299, 308966528]
 Table.leaf
 Table.leaf))))
def tablePart87 : Table :=
(Table.node 19750 [115198121]
 tablePart85
 tablePart86)
def tablePart88 : Table :=
(Table.node 20422 [3079296]
 (Table.node 20338 [1545339953]
 (Table.node 20317 [24138362]
 (Table.node 20310 [1074273329]
 (Table.node 20303 [312848994]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 20324 [904270538]
 Table.leaf
 Table.leaf))
 (Table.node 20401 [202494330]
 (Table.node 20394 [1037919872, 1304630155]
 Table.leaf
 Table.leaf)
 (Table.node 20408 [244142083]
 Table.leaf
 Table.leaf)))
 (Table.node 20471 [888035123]
 (Table.node 20450 [20450]
 (Table.node 20436 [1685342361]
 Table.leaf
 Table.leaf)
 (Table.node 20457 [195082499]
 Table.leaf
 Table.leaf))
 (Table.node 20534 [888035186]
 (Table.node 20478 [5314683]
 Table.leaf
 Table.leaf)
 (Table.node 20541 [1462162313]
 Table.leaf
 Table.leaf))))
def tablePart89 : Table :=
(Table.node 20856 [291202131]
 (Table.node 20765 [1275924170]
 (Table.node 20688 [1428985442]
 (Table.node 20660 [1499104218]
 (Table.node 20590 [872976170]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 20702 [1460985984]
 Table.leaf
 Table.leaf))
 (Table.node 20814 [1295453953]
 (Table.node 20800 [475558058]
 Table.leaf
 Table.leaf)
 (Table.node 20821 [423204274]
 Table.leaf
 Table.leaf)))
 (Table.node 20982 [24139027]
 (Table.node 20954 [245672066, 1380749618]
 (Table.node 20919 [595089561]
 Table.leaf
 Table.leaf)
 (Table.node 20975 [1074273994]
 Table.leaf
 Table.leaf))
 (Table.node 21017 [644855186]
 (Table.node 21003 [1788991697]
 Table.leaf
 Table.leaf)
 (Table.node 21031 [1547575977]
 Table.leaf
 Table.leaf))))
def tablePart90 : Table :=
(Table.node 20562 [732032640]
 tablePart88
 tablePart89)
def tablePart91 : Table :=
(Table.node 20289 [774856603]
 tablePart87
 tablePart90)
def tablePart92 : Table :=
(Table.node 19442 [1550162666]
 tablePart84
 tablePart91)
def tablePart93 : Table :=
(Table.node 17531 [47077131]
 tablePart77
 tablePart92)
def tablePart94 : Table :=
(Table.node 21227 [594854571]
 (Table.node 21164 [652973114]
 (Table.node 21143 [11668394, 2365471937, 2517945041]
 (Table.node 21094 [312967434]
 (Table.node 21087 [313673321]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 21157 [392262923]
 Table.leaf
 Table.leaf))
 (Table.node 21199 [888035851]
 (Table.node 21178 [1338513851]
 Table.leaf
 Table.leaf)
 (Table.node 21220 [1865110817]
 Table.leaf
 Table.leaf)))
 (Table.node 21283 [631561115]
 (Table.node 21255 [208142336]
 (Table.node 21241 [1338513914]
 Table.leaf
 Table.leaf)
 (Table.node 21262 [149082545]
 Table.leaf
 Table.leaf))
 (Table.node 21367 [2179233794]
 (Table.node 21346 [631561178]
 Table.leaf
 Table.leaf)
 (Table.node 21395 [65787186]
 Table.leaf
 Table.leaf))))
def tablePart95 : Table :=
(Table.node 21717 [2297941985]
 (Table.node 21633 [893330490]
 (Table.node 21528 [25669010]
 (Table.node 21430 [71199075]
 (Table.node 21409 [1079568633]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 21577 [1568988641]
 Table.leaf
 Table.leaf))
 (Table.node 21682 [1073804105]
 (Table.node 21668 [92964378]
 Table.leaf
 Table.leaf)
 (Table.node 21689 [40610594]
 Table.leaf
 Table.leaf)))
 (Table.node 21899 [701092290]
 (Table.node 21822 [1802757449]
 (Table.node 21752 [1456281074]
 Table.leaf
 Table.leaf)
 (Table.node 21857 [411558059]
 Table.leaf
 Table.leaf))
 (Table.node 21920 [411558122]
 (Table.node 21906 [887565962, 1338514579]
 Table.leaf
 Table.leaf)
 (Table.node 21990 [308144721, 1198512353]
 Table.leaf
 Table.leaf))))
def tablePart96 : Table :=
(Table.node 21402 [151553314, 878035889]
 tablePart94
 tablePart95)
def tablePart97 : Table :=
(Table.node 22270 [132024448]
 (Table.node 22060 [582502259]
 (Table.node 22046 [1616519306]
 (Table.node 22025 [9669243]
 (Table.node 22011 [631561843]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 22053 [387440210]
 Table.leaf
 Table.leaf))
 (Table.node 22165 [534030976]
 (Table.node 22151 [248967435]
 Table.leaf
 Table.leaf)
 (Table.node 22214 [248967498, 1012274210]
 Table.leaf
 Table.leaf)))
 (Table.node 22368 [806859210]
 (Table.node 22305 [1074745920]
 (Table.node 22291 [1840876194]
 Table.leaf
 Table.leaf)
 (Table.node 22319 [139968]
 Table.leaf
 Table.leaf))
 (Table.node 22424 [3213369561]
 (Table.node 22375 [78376609]
 Table.leaf
 Table.leaf)
 (Table.node 22452 [1787187]
 Table.leaf
 Table.leaf))))
def tablePart98 : Table :=
(Table.node 22690 [150378112]
 (Table.node 22578 [1461693754]
 (Table.node 22529 [888507777]
 (Table.node 22515 [1787250]
 (Table.node 22473 [481089234]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 22564 [88141665]
 Table.leaf
 Table.leaf))
 (Table.node 22599 [1458046656]
 (Table.node 22585 [35787881, 411558787]
 Table.leaf
 Table.leaf)
 (Table.node 22648 [3027131418]
 Table.leaf
 Table.leaf)))
 (Table.node 22739 [2187000000]
 (Table.node 22725 [28964379]
 (Table.node 22711 [1292514625]
 Table.leaf
 Table.leaf)
 (Table.node 22732 [2194529529]
 Table.leaf
 Table.leaf))
 (Table.node 22802 [1275455611]
 (Table.node 22788 [28964442]
 Table.leaf
 Table.leaf)
 (Table.node 22851 [1294985394, 2021467969]
 Table.leaf
 Table.leaf))))
def tablePart99 : Table :=
(Table.node 22459 [729093312]
 tablePart97
 tablePart98)
def tablePart100 : Table :=
(Table.node 22004 [589914090]
 tablePart96
 tablePart99)
def tablePart101 : Table :=
(Table.node 23047 [244144722]
 (Table.node 22928 [199908579]
 (Table.node 22914 [641915858]
 (Table.node 22893 [304498505]
 (Table.node 22879 [248968163]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 22921 [4846530, 731211456]
 Table.leaf
 Table.leaf))
 (Table.node 22984 [310733993]
 (Table.node 22956 [2008291386]
 Table.leaf
 Table.leaf)
 (Table.node 22991 [245203507]
 Table.leaf
 Table.leaf)))
 (Table.node 23124 [1039687337]
 (Table.node 23068 [1547107418]
 (Table.node 23054 [1370869202]
 Table.leaf
 Table.leaf)
 (Table.node 23110 [244144785, 1320868433]
 Table.leaf
 Table.leaf))
 (Table.node 23180 [1787915, 1822053243]
 (Table.node 23159 [383205952]
 Table.leaf
 Table.leaf)
 (Table.node 23194 [309440064]
 Table.leaf
 Table.leaf))))
def tablePart102 : Table :=
(Table.node 23432 [14376610]
 (Table.node 23348 [1844524370]
 (Table.node 23327 [68024449]
 (Table.node 23299 [148613986]
 (Table.node 23243 [1736169536]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 23334 [1134630290]
 Table.leaf
 Table.leaf))
 (Table.node 23411 [97554432]
 (Table.node 23390 [68024512]
 Table.leaf
 Table.leaf)
 (Table.node 23425 [742859211]
 Table.leaf
 Table.leaf)))
 (Table.node 23488 [742859274]
 (Table.node 23446 [1079100074]
 (Table.node 23439 [877567330]
 Table.leaf
 Table.leaf)
 (Table.node 23453 [28965107]
 Table.leaf
 Table.leaf))
 (Table.node 23509 [1725934339]
 (Table.node 23495 [14376673]
 Table.leaf
 Table.leaf)
 (Table.node 23565 [25200451]
 Table.leaf
 Table.leaf))))
def tablePart103 : Table :=
(Table.node 23201 [2599713154]
 tablePart101
 tablePart102)
def tablePart104 : Table :=
(Table.node 23775 [244145450]
 (Table.node 23684 [24141729, 1100865377]
 (Table.node 23649 [596857026]
 (Table.node 23621 [24141666]
 (Table.node 23614 [1018981603]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 23670 [892861931]
 Table.leaf
 Table.leaf))
 (Table.node 23761 [59436506]
 (Table.node 23740 [2984308274]
 Table.leaf
 Table.leaf)
 (Table.node 23768 [202497697]
 Table.leaf
 Table.leaf)))
 (Table.node 23880 [51789440]
 (Table.node 23817 [23817, 1950291290]
 (Table.node 23782 [193438738]
 Table.leaf
 Table.leaf)
 (Table.node 23824 [195085866]
 Table.leaf
 Table.leaf))
 (Table.node 23922 [1624521314]
 (Table.node 23908 [914627234]
 Table.leaf
 Table.leaf)
 (Table.node 24020 [178379904]
 Table.leaf
 Table.leaf))))
def tablePart105 : Table :=
(Table.node 24412 [804390625]
 (Table.node 24272 [75437281]
 (Table.node 24181 [535327131]
 (Table.node 24160 [14377338]
 (Table.node 24153 [742859939]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 24188 [798978547]
 Table.leaf
 Table.leaf))
 (Table.node 24349 [24142394]
 (Table.node 24342 [1074277361]
 Table.leaf
 Table.leaf)
 (Table.node 24377 [1343340659]
 Table.leaf
 Table.leaf)))
 (Table.node 24552 [838979571]
 (Table.node 24482 [636387923]
 (Table.node 24468 [33554433, 255793394]
 Table.leaf
 Table.leaf)
 (Table.node 24531 [33554496]
 Table.leaf
 Table.leaf))
 (Table.node 24587 [147438784]
 (Table.node 24566 [888039218]
 Table.leaf
 Table.leaf)
 (Table.node 24713 [1192632626]
 Table.leaf
 Table.leaf))))
def tablePart106 : Table :=
(Table.node 24055 [68025177]
 tablePart104
 tablePart105)
def tablePart107 : Table :=
(Table.node 23607 [177203001]
 tablePart103
 tablePart106)
def tablePart108 : Table :=
(Table.node 22872 [207320410]
 tablePart100
 tablePart107)
def tablePart109 : Table :=
(Table.node 24937 [1886291354]
 (Table.node 24783 [389207675]
 (Table.node 24748 [1292046066]
 (Table.node 24734 [128262144]
 (Table.node 24727 [876392128]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 24755 [315324075]
 Table.leaf
 Table.leaf))
 (Table.node 24874 [1886291291]
 (Table.node 24790 [81320249]
 Table.leaf
 Table.leaf)
 (Table.node 24888 [2020999410]
 Table.leaf
 Table.leaf)))
 (Table.node 25042 [35790338]
 (Table.node 25014 [20025344]
 (Table.node 25007 [1317929105]
 Table.leaf
 Table.leaf)
 (Table.node 25035 [1076513385]
 Table.leaf
 Table.leaf))
 (Table.node 25077 [114379905]
 (Table.node 25056 [416384867]
 Table.leaf
 Table.leaf)
 (Table.node 25126 [618976515]
 Table.leaf
 Table.leaf))))
def tablePart110 : Table :=
(Table.node 25315 [37555346]
 (Table.node 25231 [1131690962, 1336870818]
 (Table.node 25196 [33555161, 382737393]
 (Table.node 25189 [4127740354]
 (Table.node 25147 [2046882449]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 25224 [1394048225]
 Table.leaf
 Table.leaf))
 (Table.node 25273 [1338517946]
 (Table.node 25259 [890275242]
 Table.leaf
 Table.leaf)
 (Table.node 25294 [89909130]
 Table.leaf
 Table.leaf)))
 (Table.node 25378 [631565210]
 (Table.node 25350 [253794243]
 (Table.node 25329 [11437282, 95321019]
 Table.leaf
 Table.leaf)
 (Table.node 25371 [1860644306]
 Table.leaf
 Table.leaf))
 (Table.node 25399 [1625581632]
 (Table.node 25392 [11437345]
 Table.leaf
 Table.leaf)
 (Table.node 25448 [1207810082]
 Table.leaf
 Table.leaf))))
def tablePart111 : Table :=
(Table.node 25140 [114379968]
 tablePart109
 tablePart110)
def tablePart112 : Table :=
(Table.node 25763 [401797098]
 (Table.node 25651 [6613995]
 (Table.node 25595 [1705230201]
 (Table.node 25581 [1097926049]
 (Table.node 25532 [740390689]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 25602 [1886292019]
 Table.leaf
 Table.leaf))
 (Table.node 25721 [1826879393]
 (Table.node 25658 [455444937]
 Table.leaf
 Table.leaf)
 (Table.node 25756 [1130279699]
 Table.leaf
 Table.leaf)))
 (Table.node 25805 [114380633, 911687906]
 (Table.node 25791 [64262145]
 (Table.node 25777 [245912187]
 Table.leaf
 Table.leaf)
 (Table.node 25798 [58967947]
 Table.leaf
 Table.leaf))
 (Table.node 25854 [64262208]
 (Table.node 25840 [245912250]
 Table.leaf
 Table.leaf)
 (Table.node 25868 [1579816640]
 Table.leaf
 Table.leaf))))
def tablePart113 : Table :=
(Table.node 26225 [302148857]
 (Table.node 26127 [500034377]
 (Table.node 25952 [411562154]
 (Table.node 25945 [1640641250]
 (Table.node 25924 [33791187, 345913984]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 26057 [11438010, 177911345]
 Table.leaf
 Table.leaf))
 (Table.node 26197 [740391354]
 (Table.node 26155 [926747328]
 Table.leaf
 Table.leaf)
 (Table.node 26218 [548623505]
 Table.leaf
 Table.leaf)))
 (Table.node 26351 [25909131]
 (Table.node 26246 [248971530]
 (Table.node 26232 [98027849]
 Table.leaf
 Table.leaf)
 (Table.node 26295 [1369813602]
 Table.leaf
 Table.leaf))
 (Table.node 26428 [2742306969]
 (Table.node 26414 [25909194]
 Table.leaf
 Table.leaf)
 (Table.node 26456 [1561581633]
 Table.leaf
 Table.leaf))))
def tablePart114 : Table :=
(Table.node 25917 [51320881]
 tablePart112
 tablePart113)
def tablePart115 : Table :=
(Table.node 25469 [740390626]
 tablePart111
 tablePart114)
def tablePart116 : Table :=
(Table.node 26631 [19203418]
 (Table.node 26554 [196853331]
 (Table.node 26526 [72851257]
 (Table.node 26519 [64262873, 1183575459, 1561581696]
 (Table.node 26505 [245912915]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 26547 [1791282]
 Table.leaf
 Table.leaf))
 (Table.node 26610 [1189693298]
 (Table.node 26561 [261677937]
 Table.leaf
 Table.leaf)
 (Table.node 26624 [747686019]
 Table.leaf
 Table.leaf)))
 (Table.node 26799 [420974921]
 (Table.node 26750 [1918646642]
 (Table.node 26652 [116381513, 2556068826]
 Table.leaf
 Table.leaf)
 (Table.node 26792 [328620449]
 Table.leaf
 Table.leaf))
 (Table.node 26820 [28968474]
 (Table.node 26813 [2262144]
 Table.leaf
 Table.leaf)
 (Table.node 26841 [372738873]
 Table.leaf
 Table.leaf))))
def tablePart117 : Table :=
(Table.node 27114 [113911346]
 (Table.node 27002 [1548052544]
 (Table.node 26918 [195088960]
 (Table.node 26911 [262209, 17086016]
 (Table.node 26876 [2369830683]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 26974 [262272]
 Table.leaf
 Table.leaf))
 (Table.node 27072 [1076044826]
 (Table.node 27051 [746039360]
 Table.leaf
 Table.leaf)
 (Table.node 27079 [25909859]
 Table.leaf
 Table.leaf)))
 (Table.node 27205 [2273711779]
 (Table.node 27177 [113911409]
 (Table.node 27142 [244148817]
 Table.leaf
 Table.leaf)
 (Table.node 27184 [1561582361]
 Table.leaf
 Table.leaf))
 (Table.node 27254 [373915776]
 (Table.node 27247 [1265106944]
 Table.leaf
 Table.leaf)
 (Table.node 27282 [238148858]
 Table.leaf
 Table.leaf))))
def tablePart118 : Table :=
(Table.node 26848 [262146]
 tablePart116
 tablePart117)
def tablePart119 : Table :=
(Table.node 27471 [1078868801]
 (Table.node 27387 [3153608832]
 (Table.node 27345 [238148921]
 (Table.node 27303 [724980441]
 (Table.node 27296 [889806683]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 27352 [34027913]
 Table.leaf
 Table.leaf))
 (Table.node 27422 [68028544]
 (Table.node 27408 [501800393]
 Table.leaf
 Table.leaf)
 (Table.node 27457 [607213946]
 Table.leaf
 Table.leaf)))
 (Table.node 27639 [262937]
 (Table.node 27527 [14380705]
 (Table.node 27520 [742863306]
 Table.leaf
 Table.leaf)
 (Table.node 27576 [262874]
 Table.leaf
 Table.leaf))
 (Table.node 27667 [38381241]
 (Table.node 27660 [398857770]
 Table.leaf
 Table.leaf)
 (Table.node 27716 [24145761]
 Table.leaf
 Table.leaf))))
def tablePart120 : Table :=
(Table.node 27968 [2327007539]
 (Table.node 27856 [355916081]
 (Table.node 27821 [342974656]
 (Table.node 27800 [1127811114]
 Table.leaf
 Table.leaf)
 (Table.node 27842 [17792841, 113912074]
 Table.leaf
 Table.leaf))
 (Table.node 27905 [1579348081]
 (Table.node 27877 [1083104571]
 Table.leaf
 Table.leaf)
 (Table.node 27961 [1071928000]
 Table.leaf
 Table.leaf)))
 (Table.node 28073 [1891118099]
 (Table.node 28010 [238149586, 1405110017]
 (Table.node 28003 [1340285411]
 Table.leaf
 Table.leaf)
 (Table.node 28017 [34028578]
 Table.leaf
 Table.leaf))
 (Table.node 28122 [451682633]
 (Table.node 28108 [633332675]
 Table.leaf
 Table.leaf)
 (Table.node 28276 [119206713]
 Table.leaf
 Table.leaf))))
def tablePart121 : Table :=
(Table.node 27744 [159442139, 2513245682]
 tablePart119
 tablePart120)
def tablePart122 : Table :=
(Table.node 27289 [34027850]
 tablePart118
 tablePart121)
def tablePart123 : Table :=
(Table.node 26498 [204265162]
 tablePart115
 tablePart122)
def tablePart124 : Table :=
(Table.node 24720 [309912186]
 tablePart108
 tablePart123)
def tablePart125 : Table :=
(Table.node 21080 [19080218]
 tablePart93
 tablePart124)
def tablePart126 : Table :=
(Table.node 13933 [232017761]
 tablePart62
 tablePart125)
def tablePart127 : Table :=
(Table.node 28549 [113442185]
 (Table.node 28451 [863101515]
 (Table.node 28402 [39558466]
 (Table.node 28374 [309915840]
 (Table.node 28311 [309915777]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 28444 [3089608833]
 Table.leaf
 Table.leaf))
 (Table.node 28507 [3089608896]
 (Table.node 28486 [629097689]
 Table.leaf
 Table.leaf)
 (Table.node 28528 [16264090]
 Table.leaf
 Table.leaf)))
 (Table.node 28689 [842395529]
 (Table.node 28668 [745217434]
 (Table.node 28563 [33558528]
 Table.leaf
 Table.leaf)
 (Table.node 28682 [413329619]
 Table.leaf
 Table.leaf))
 (Table.node 28787 [1949002121]
 (Table.node 28752 [47323650]
 Table.leaf
 Table.leaf)
 (Table.node 28815 [192149632]
 Table.leaf
 Table.leaf))))
def tablePart128 : Table :=
(Table.node 29039 [309916505, 2274066560]
 (Table.node 28969 [1886295386]
 (Table.node 28899 [1545113216]
 (Table.node 28857 [238150433]
 (Table.node 28850 [1793585]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 28955 [194620401, 921102976]
 Table.leaf
 Table.leaf))
 (Table.node 28990 [69088953]
 (Table.node 28976 [250738995]
 Table.leaf
 Table.leaf)
 (Table.node 29025 [643098459]
 Table.leaf
 Table.leaf)))
 (Table.node 29242 [387682697]
 (Table.node 29179 [387682634]
 (Table.node 29172 [114384000, 3089609561]
 Table.leaf
 Table.leaf)
 (Table.node 29193 [1302874219, 3656677762]
 Table.leaf
 Table.leaf))
 (Table.node 29291 [373447217, 2253007641]
 (Table.node 29277 [3558747]
 Table.leaf
 Table.leaf)
 (Table.node 29305 [1499348161]
 Table.leaf
 Table.leaf))))
def tablePart129 : Table :=
(Table.node 28829 [1900766073]
 tablePart127
 tablePart128)
def tablePart130 : Table :=
(Table.node 29599 [1234167609]
 (Table.node 29494 [606745387]
 (Table.node 29445 [501331834]
 (Table.node 29424 [11441377]
 (Table.node 29417 [3470439619]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 29452 [744159377]
 Table.leaf
 Table.leaf))
 (Table.node 29557 [342152849]
 (Table.node 29550 [30735939]
 Table.leaf
 Table.leaf)
 (Table.node 29564 [740394721]
 Table.leaf
 Table.leaf)))
 (Table.node 29655 [1566408441]
 (Table.node 29620 [421448338]
 (Table.node 29613 [625569346]
 Table.leaf
 Table.leaf)
 (Table.node 29627 [968280897]
 Table.leaf
 Table.leaf))
 (Table.node 29823 [1047929466]
 (Table.node 29795 [457213809]
 Table.leaf
 Table.leaf)
 (Table.node 29830 [1545820041]
 Table.leaf
 Table.leaf))))
def tablePart131 : Table :=
(Table.node 30047 [5088954]
 (Table.node 29921 [849926297]
 (Table.node 29886 [64266240, 311917385]
 (Table.node 29879 [17324282]
 (Table.node 29872 [245916282, 1108754048]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 29907 [387683362]
 Table.leaf
 Table.leaf))
 (Table.node 29984 [114031865]
 (Table.node 29977 [360506513]
 Table.leaf
 Table.leaf)
 (Table.node 30026 [524156321]
 Table.leaf
 Table.leaf)))
 (Table.node 30152 [69796009]
 (Table.node 30110 [5089017]
 (Table.node 30096 [922515905]
 Table.leaf
 Table.leaf)
 (Table.node 30131 [122149793]
 Table.leaf
 Table.leaf))
 (Table.node 30250 [744630771]
 (Table.node 30194 [64031250]
 Table.leaf
 Table.leaf)
 (Table.node 30257 [16148170]
 Table.leaf
 Table.leaf))))
def tablePart132 : Table :=
(Table.node 29844 [1883943281]
 tablePart130
 tablePart131)
def tablePart133 : Table :=
(Table.node 29403 [1154519040]
 tablePart129
 tablePart132)
def tablePart134 : Table :=
(Table.node 30537 [920516313]
 (Table.node 30460 [1090519041]
 (Table.node 30411 [309447281]
 (Table.node 30390 [1567585666]
 (Table.node 30348 [309447218]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 30446 [25913226]
 Table.leaf
 Table.leaf))
 (Table.node 30488 [38854658]
 (Table.node 30481 [242975666]
 Table.leaf
 Table.leaf)
 (Table.node 30523 [1090519104]
 Table.leaf
 Table.leaf)))
 (Table.node 30677 [6971968, 278152913]
 (Table.node 30614 [278152850]
 (Table.node 30551 [140503457, 1561585728]
 Table.leaf
 Table.leaf)
 (Table.node 30642 [697336265]
 Table.leaf
 Table.leaf))
 (Table.node 30747 [904280961]
 (Table.node 30684 [904280898]
 Table.leaf
 Table.leaf)
 (Table.node 30775 [5089682, 3477029321]
 Table.leaf
 Table.leaf))))
def tablePart135 : Table :=
(Table.node 31104 [50031929]
 (Table.node 31006 [266304, 1076989952]
 (Table.node 30978 [785926298]
 (Table.node 30943 [266241]
 (Table.node 30887 [1325026]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 30992 [920634417]
 Table.leaf
 Table.leaf))
 (Table.node 31069 [403567139]
 (Table.node 31041 [50031866, 785926361]
 Table.leaf
 Table.leaf)
 (Table.node 31076 [309447946]
 Table.leaf
 Table.leaf)))
 (Table.node 31230 [890751809]
 (Table.node 31188 [58149794, 1090519769]
 (Table.node 31167 [261917841]
 Table.leaf
 Table.leaf)
 (Table.node 31209 [113915441]
 Table.leaf
 Table.leaf))
 (Table.node 31251 [31251, 58149857]
 (Table.node 31244 [1600645889]
 Table.leaf
 Table.leaf)
 (Table.node 31293 [35325993, 3027375361]
 Table.leaf
 Table.leaf))))
def tablePart136 : Table :=
(Table.node 30852 [191681073]
 tablePart134
 tablePart135)
def tablePart137 : Table :=
(Table.node 31615 [167799089, 2496308097]
 (Table.node 31384 [34031945]
 (Table.node 31370 [95091762]
 (Table.node 31342 [278153578]
 (Table.node 31335 [236505825, 276035889]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 31377 [238152953]
 Table.leaf
 Table.leaf))
 (Table.node 31412 [904281626]
 (Table.node 31391 [229093994, 2682546240]
 Table.leaf
 Table.leaf)
 (Table.node 31510 [314742585, 775103122]
 Table.leaf
 Table.leaf)))
 (Table.node 31706 [785927026]
 (Table.node 31671 [266969]
 (Table.node 31643 [183564083, 3094435641]
 Table.leaf
 Table.leaf)
 (Table.node 31699 [1888062851]
 Table.leaf
 Table.leaf))
 (Table.node 31769 [50032594]
 (Table.node 31741 [41914785]
 Table.leaf
 Table.leaf)
 (Table.node 31783 [308978057]
 Table.leaf
 Table.leaf))))
def tablePart138 : Table :=
(Table.node 32021 [840045881]
 (Table.node 31916 [58150522]
 (Table.node 31902 [116151465]
 (Table.node 31881 [111092537]
 (Table.node 31874 [357567185]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 31909 [1108285489]
 Table.leaf
 Table.leaf))
 (Table.node 31979 [31979]
 (Table.node 31923 [1037931401]
 Table.leaf
 Table.leaf)
 (Table.node 32014 [1086520529]
 Table.leaf
 Table.leaf)))
 (Table.node 32154 [13208842]
 (Table.node 32091 [433686305]
 (Table.node 32077 [291448650]
 Table.leaf
 Table.leaf)
 (Table.node 32133 [922047346]
 Table.leaf
 Table.leaf))
 (Table.node 32364 [11914913]
 (Table.node 32294 [742162186]
 Table.leaf
 Table.leaf)
 (Table.node 32378 [392509442]
 Table.leaf
 Table.leaf))))
def tablePart139 : Table :=
(Table.node 31867 [1545351482]
 tablePart137
 tablePart138)
def tablePart140 : Table :=
(Table.node 31314 [31314]
 tablePart136
 tablePart139)
def tablePart141 : Table :=
(Table.node 30313 [118738154]
 tablePart133
 tablePart140)
def tablePart142 : Table :=
(Table.node 32588 [866517473]
 (Table.node 32518 [1546999219]
 (Table.node 32455 [212035953]
 (Table.node 32448 [137564129, 595101090, 2618546241]
 (Table.node 32406 [309919872]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 32511 [2618546304]
 Table.leaf
 Table.leaf))
 (Table.node 32539 [3089612928]
 (Table.node 32525 [2448543513]
 Table.leaf
 Table.leaf)
 (Table.node 32574 [4032640]
 Table.leaf
 Table.leaf)))
 (Table.node 32672 [2432308098]
 (Table.node 32616 [66033705]
 (Table.node 32602 [247683747]
 Table.leaf
 Table.leaf)
 (Table.node 32651 [71445594]
 Table.leaf
 Table.leaf))
 (Table.node 32714 [6503409, 732985984]
 (Table.node 32679 [696867706]
 Table.leaf
 Table.leaf)
 (Table.node 32735 [2432308161]
 Table.leaf
 Table.leaf))))
def tablePart143 : Table :=
(Table.node 33043 [1803003968]
 (Table.node 32938 [47092538]
 (Table.node 32840 [1372526074]
 (Table.node 32833 [1429703481]
 (Table.node 32791 [1477939529]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 32903 [1074050624]
 Table.leaf
 Table.leaf))
 (Table.node 33001 [47092601]
 (Table.node 32945 [665573338]
 Table.leaf
 Table.leaf)
 (Table.node 33015 [1291701386]
 Table.leaf
 Table.leaf)))
 (Table.node 33092 [1326996163]
 (Table.node 33064 [1311231169]
 (Table.node 33057 [1243465338]
 Table.leaf
 Table.leaf)
 (Table.node 33078 [776045882]
 Table.leaf
 Table.leaf))
 (Table.node 33127 [887812481]
 (Table.node 33120 [212036618]
 Table.leaf
 Table.leaf)
 (Table.node 33141 [776045945]
 Table.leaf
 Table.leaf))))
def tablePart144 : Table :=
(Table.node 32784 [1419467969]
 tablePart142
 tablePart143)
def tablePart145 : Table :=
(Table.node 33295 [1781945049]
 (Table.node 33246 [9915762]
 (Table.node 33204 [261449282]
 (Table.node 33176 [27680691, 2618546969]
 (Table.node 33162 [409451682]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 33211 [556042385]
 Table.leaf
 Table.leaf))
 (Table.node 33274 [387686729]
 (Table.node 33267 [1616765825]
 Table.leaf
 Table.leaf)
 (Table.node 33281 [1563353193]
 Table.leaf
 Table.leaf)))
 (Table.node 33407 [94623203]
 (Table.node 33372 [437452354]
 (Table.node 33309 [1173346786]
 Table.leaf
 Table.leaf)
 (Table.node 33400 [2432308826]
 Table.leaf
 Table.leaf))
 (Table.node 33449 [148035891]
 (Table.node 33414 [150035889]
 Table.leaf
 Table.leaf)
 (Table.node 33512 [148035954, 164859761]
 Table.leaf
 Table.leaf))))
def tablePart146 : Table :=
(Table.node 33680 [661809305]
 (Table.node 33652 [893813105]
 (Table.node 33582 [387451739]
 (Table.node 33575 [148036017]
 (Table.node 33547 [314274026]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 33603 [1695826289]
 Table.leaf
 Table.leaf))
 (Table.node 33666 [47093266]
 (Table.node 33659 [1095345849]
 Table.leaf
 Table.leaf)
 (Table.node 33673 [2033706]
 Table.leaf
 Table.leaf)))
 (Table.node 33785 [336039329]
 (Table.node 33736 [2033769]
 (Table.node 33729 [1569941985]
 Table.leaf
 Table.leaf)
 (Table.node 33778 [41446226]
 Table.leaf
 Table.leaf))
 (Table.node 33813 [282979658]
 (Table.node 33806 [776046610]
 Table.leaf
 Table.leaf)
 (Table.node 33834 [1074757449]
 Table.leaf
 Table.leaf))))
def tablePart147 : Table :=
(Table.node 33519 [308156250, 445570282, 1595706906]
 tablePart145
 tablePart146)
def tablePart148 : Table :=
(Table.node 33155 [1789945041]
 tablePart144
 tablePart147)
def tablePart149 : Table :=
(Table.node 34114 [35799410, 304745024]
 (Table.node 34058 [888519306]
 (Table.node 33904 [1355468033]
 (Table.node 33883 [909107706]
 (Table.node 33848 [1412880689]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 33939 [115682906]
 Table.leaf
 Table.leaf))
 (Table.node 34093 [88153194]
 (Table.node 34072 [1226642546]
 Table.leaf
 Table.leaf)
 (Table.node 34107 [239920418]
 Table.leaf
 Table.leaf)))
 (Table.node 34387 [62976602]
 (Table.node 34177 [148036619, 790753106]
 (Table.node 34142 [5093049]
 Table.leaf
 Table.leaf)
 (Table.node 34240 [54858674, 148036682]
 Table.leaf
 Table.leaf))
 (Table.node 34401 [2034434]
 (Table.node 34394 [1096523074]
 Table.leaf
 Table.leaf)
 (Table.node 34443 [309451313]
 Table.leaf
 Table.leaf))))
def tablePart150 : Table :=
(Table.node 34723 [599456378]
 (Table.node 34611 [3564081, 730046656, 1552883762]
 (Table.node 34569 [1355468698]
 (Table.node 34555 [1090523136]
 (Table.node 34471 [1093312]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 34576 [244156251]
 Table.leaf
 Table.leaf))
 (Table.node 34639 [244156314]
 (Table.node 34618 [910284931]
 Table.leaf
 Table.leaf)
 (Table.node 34709 [278156945]
 Table.leaf
 Table.leaf)))
 (Table.node 34800 [597809369]
 (Table.node 34751 [732517425, 1459000000]
 (Table.node 34737 [597809306]
 Table.leaf
 Table.leaf)
 (Table.node 34779 [904284993, 3005966729]
 Table.leaf
 Table.leaf))
 (Table.node 34898 [1291467971]
 (Table.node 34863 [1293467969]
 Table.leaf
 Table.leaf)
 (Table.node 34905 [148037347]
 Table.leaf
 Table.leaf))))
def tablePart151 : Table :=
(Table.node 34450 [4858059]
 tablePart149
 tablePart150)
def tablePart152 : Table :=
(Table.node 35094 [48388833]
 (Table.node 35052 [2839258369]
 (Table.node 35024 [1291468097]
 (Table.node 35003 [2819728586]
 (Table.node 34989 [102036672]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 35038 [270336]
 Table.leaf
 Table.leaf))
 (Table.node 35073 [785930393]
 (Table.node 35066 [642869202]
 Table.leaf
 Table.leaf)
 (Table.node 35087 [776871434]
 Table.leaf
 Table.leaf)))
 (Table.node 35150 [24153195]
 (Table.node 35108 [553103057]
 (Table.node 35101 [2037245185]
 Table.leaf
 Table.leaf)
 (Table.node 35136 [50035961, 311687337]
 Table.leaf
 Table.leaf))
 (Table.node 35213 [24153258]
 (Table.node 35192 [1789476482]
 Table.leaf
 Table.leaf)
 (Table.node 35248 [1282056401]
 Table.leaf
 Table.leaf))))
def tablePart153 : Table :=
(Table.node 35451 [149567330]
 (Table.node 35346 [35346]
 (Table.node 35304 [244156979]
 (Table.node 35297 [202509226, 2556312769]
 (Table.node 35283 [58153889]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 35325 [629222177]
 Table.leaf
 Table.leaf))
 (Table.node 35395 [2211483648]
 (Table.node 35353 [195097395]
 Table.leaf
 Table.leaf)
 (Table.node 35409 [398983168, 1163466370]
 Table.leaf
 Table.leaf)))
 (Table.node 35577 [658869977]
 (Table.node 35500 [1692886961]
 (Table.node 35465 [597810034]
 Table.leaf
 Table.leaf)
 (Table.node 35521 [2370074626]
 Table.leaf
 Table.leaf))
 (Table.node 35619 [2025245505]
 (Table.node 35591 [216862698]
 Table.leaf
 Table.leaf)
 (Table.node 35626 [1291468699]
 Table.leaf
 Table.leaf))))
def tablePart154 : Table :=
(Table.node 35269 [434513026, 3091380393]
 tablePart152
 tablePart153)
def tablePart155 : Table :=
(Table.node 34961 [1291468034, 1308291841]
 tablePart151
 tablePart154)
def tablePart156 : Table :=
(Table.node 33841 [1355467970]
 tablePart148
 tablePart155)
def tablePart157 : Table :=
(Table.node 32392 [212035890]
 tablePart141
 tablePart156)
def tablePart158 : Table :=
(Table.node 35843 [535456442, 1839007362]
 (Table.node 35766 [1569473426]
 (Table.node 35689 [1291468762]
 (Table.node 35682 [333100001]
 (Table.node 35647 [2623373049]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 35717 [1387823321]
 Table.leaf
 Table.leaf))
 (Table.node 35780 [535456379]
 (Table.node 35773 [839226090]
 Table.leaf
 Table.leaf)
 (Table.node 35822 [1062053345]
 Table.leaf
 Table.leaf)))
 (Table.node 36011 [75213722]
 (Table.node 35878 [24153923]
 (Table.node 35871 [1074288890, 2437134906]
 Table.leaf
 Table.leaf)
 (Table.node 36004 [389454194]
 Table.leaf
 Table.leaf))
 (Table.node 36095 [888050747]
 (Table.node 36060 [2696315842]
 Table.leaf
 Table.leaf)
 (Table.node 36130 [67566656]
 Table.leaf
 Table.leaf))))
def tablePart159 : Table :=
(Table.node 36466 [273805689]
 (Table.node 36354 [1291469427]
 (Table.node 36277 [780872690]
 (Table.node 36270 [194157120]
 (Table.node 36172 [1742888458]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 36347 [619223034]
 Table.leaf
 Table.leaf))
 (Table.node 36424 [76390625]
 (Table.node 36396 [604987554]
 Table.leaf
 Table.leaf)
 (Table.node 36452 [2147483649]
 Table.leaf
 Table.leaf)))
 (Table.node 36529 [1977480921]
 (Table.node 36508 [624753, 535457107]
 (Table.node 36487 [212039985]
 Table.leaf
 Table.leaf)
 (Table.node 36515 [2147483712]
 Table.leaf
 Table.leaf))
 (Table.node 36543 [2618550336]
 (Table.node 36536 [1920303514]
 Table.leaf
 Table.leaf)
 (Table.node 36634 [594869978]
 Table.leaf
 Table.leaf))))
def tablePart160 : Table :=
(Table.node 36137 [51919346]
 tablePart158
 tablePart159)
def tablePart161 : Table :=
(Table.node 36802 [1338529475]
 (Table.node 36753 [1791242778]
 (Table.node 36711 [152862762]
 (Table.node 36697 [594870041]
 (Table.node 36676 [1961245506]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 36739 [148392128, 1961245569]
 Table.leaf
 Table.leaf))
 (Table.node 36774 [1323823322]
 (Table.node 36767 [2432312193]
 Table.leaf
 Table.leaf)
 (Table.node 36788 [1458531441]
 Table.leaf
 Table.leaf)))
 (Table.node 36900 [1292999410, 1775007363]
 (Table.node 36844 [552281250]
 (Table.node 36837 [1323823385]
 Table.leaf
 Table.leaf)
 (Table.node 36872 [6860514]
 Table.leaf
 Table.leaf))
 (Table.node 36949 [2836319041]
 (Table.node 36907 [631576739]
 Table.leaf
 Table.leaf)
 (Table.node 36963 [1775007426]
 Table.leaf
 Table.leaf))))
def tablePart162 : Table :=
(Table.node 37180 [2147484377]
 (Table.node 37103 [642400643]
 (Table.node 37068 [985229794]
 (Table.node 37040 [1360294778]
 (Table.node 37033 [47096633]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 37089 [3565272385]
 Table.leaf
 Table.leaf))
 (Table.node 37159 [1318882449]
 (Table.node 37131 [774402849]
 Table.leaf
 Table.leaf)
 (Table.node 37173 [311218778, 776049977]
 Table.leaf
 Table.leaf)))
 (Table.node 37327 [130157121]
 (Table.node 37285 [1092290601]
 (Table.node 37229 [1678888459]
 Table.leaf
 Table.leaf)
 (Table.node 37292 [1678888522]
 Table.leaf
 Table.leaf))
 (Table.node 37362 [594870706]
 (Table.node 37348 [500280896]
 Table.leaf
 Table.leaf)
 (Table.node 37376 [152863427]
 Table.leaf
 Table.leaf))))
def tablePart163 : Table :=
(Table.node 36991 [45449505]
 tablePart161
 tablePart162)
def tablePart164 : Table :=
(Table.node 36648 [152862699, 729578097]
 tablePart160
 tablePart163)
def tablePart165 : Table :=
(Table.node 37502 [1323824050]
 (Table.node 37439 [279924410]
 (Table.node 37404 [1961246234]
 (Table.node 37397 [1927010368]
 (Table.node 37390 [130157184]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 37418 [332278194]
 Table.leaf
 Table.leaf))
 (Table.node 37481 [12390626, 411573683]
 (Table.node 37453 [98274368]
 Table.leaf
 Table.leaf)
 (Table.node 37488 [149098771]
 Table.leaf
 Table.leaf)))
 (Table.node 37628 [1775008091]
 (Table.node 37544 [12390689, 148039986]
 (Table.node 37509 [906052458]
 Table.leaf
 Table.leaf)
 (Table.node 37607 [148040049, 1224763697]
 Table.leaf
 Table.leaf))
 (Table.node 37768 [2037801]
 (Table.node 37733 [1098879393]
 Table.leaf
 Table.leaf)
 (Table.node 37775 [248983059]
 Table.leaf
 Table.leaf))))
def tablePart166 : Table :=
(Table.node 37992 [112275138]
 (Table.node 37901 [488281251]
 (Table.node 37866 [51803426]
 (Table.node 37845 [1748419634]
 (Table.node 37831 [1038525554]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 37873 [116628032]
 Table.leaf
 Table.leaf))
 (Table.node 37957 [912641250, 1678889187]
 (Table.node 37936 [602636114, 1355472065]
 Table.leaf
 Table.leaf)
 (Table.node 37964 [488281314]
 Table.leaf
 Table.leaf)))
 (Table.node 38076 [1802811]
 (Table.node 38013 [59921354]
 (Table.node 37999 [1603240922]
 Table.leaf
 Table.leaf)
 (Table.node 38055 [130157849]
 Table.leaf
 Table.leaf))
 (Table.node 38111 [922876867]
 (Table.node 38097 [1296294779]
 Table.leaf
 Table.leaf)
 (Table.node 38118 [1595593856]
 Table.leaf
 Table.leaf))))
def tablePart167 : Table :=
(Table.node 37803 [787697858]
 tablePart165
 tablePart166)
def tablePart168 : Table :=
(Table.node 38573 [34274432]
 (Table.node 38461 [75922066]
 (Table.node 38272 [148040714]
 (Table.node 38258 [1722184320]
 (Table.node 38209 [12391354]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 38349 [28980003]
 Table.leaf
 Table.leaf))
 (Table.node 38510 [34274369]
 (Table.node 38475 [268278195]
 Table.leaf
 Table.leaf)
 (Table.node 38538 [268278258]
 Table.leaf
 Table.leaf)))
 (Table.node 38678 [439222395]
 (Table.node 38629 [488281979]
 (Table.node 38622 [446634226]
 Table.leaf
 Table.leaf)
 (Table.node 38671 [244160346]
 Table.leaf
 Table.leaf))
 (Table.node 38776 [147923569]
 (Table.node 38762 [1190646642]
 Table.leaf
 Table.leaf)
 (Table.node 38783 [2534904137]
 Table.leaf
 Table.leaf))))
def tablePart169 : Table :=
(Table.node 39007 [2348665994]
 (Table.node 38951 [68040073]
 (Table.node 38937 [1292530851]
 (Table.node 38888 [319102976]
 (Table.node 38832 [597813401]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 38944 [272161081]
 Table.leaf
 Table.leaf))
 (Table.node 38979 [540283187]
 (Table.node 38965 [159688658, 982290466]
 Table.leaf
 Table.leaf)
 (Table.node 38993 [1291472066]
 Table.leaf
 Table.leaf)))
 (Table.node 39105 [1711243810]
 (Table.node 39056 [14392234, 1291472129, 2368195777]
 (Table.node 39049 [48275139, 742874835]
 Table.leaf
 Table.leaf)
 (Table.node 39063 [18039360]
 Table.leaf
 Table.leaf))
 (Table.node 39168 [210866176]
 (Table.node 39112 [48275202]
 Table.leaf
 Table.leaf)
 (Table.node 39196 [226631170, 1318413890]
 Table.leaf
 Table.leaf))))
def tablePart170 : Table :=
(Table.node 38825 [1296295507]
 tablePart168
 tablePart169)
def tablePart171 : Table :=
(Table.node 38160 [1296294842]
 tablePart167
 tablePart170)
def tablePart172 : Table :=
(Table.node 37383 [1132644306]
 tablePart164
 tablePart171)
def tablePart173 : Table :=
(Table.node 39315 [1658184321]
 (Table.node 39252 [219219339]
 (Table.node 39238 [34275097]
 (Table.node 39231 [2162427851]
 (Table.node 39217 [213807450]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 39245 [24157290]
 Table.leaf
 Table.leaf))
 (Table.node 39280 [2181957634]
 (Table.node 39273 [2620317801]
 Table.leaf
 Table.leaf)
 (Table.node 39294 [2891851714]
 Table.leaf
 Table.leaf)))
 (Table.node 39504 [389692992, 1221824369]
 (Table.node 39420 [1132175747]
 (Table.node 39378 [1658184384]
 Table.leaf
 Table.leaf)
 (Table.node 39497 [2434079658]
 Table.leaf
 Table.leaf))
 (Table.node 39560 [2066308947]
 (Table.node 39518 [11922067]
 Table.leaf
 Table.leaf)
 (Table.node 39581 [11922130]
 Table.leaf
 Table.leaf))))
def tablePart174 : Table :=
(Table.node 39777 [48275867]
 (Table.node 39721 [1291472794]
 (Table.node 39700 [469341561]
 (Table.node 39658 [517577609]
 (Table.node 39651 [2152310457]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 39707 [622991162]
 Table.leaf
 Table.leaf))
 (Table.node 39763 [48864098]
 (Table.node 39728 [1035586226]
 Table.leaf
 Table.leaf)
 (Table.node 39770 [113688704, 1098410834]
 Table.leaf
 Table.leaf)))
 (Table.node 39868 [1764539570]
 (Table.node 39833 [599696786]
 (Table.node 39812 [399811114]
 Table.leaf
 Table.leaf)
 (Table.node 39847 [157689507]
 Table.leaf
 Table.leaf))
 (Table.node 39903 [777817442]
 (Table.node 39875 [535460474, 1966072314]
 Table.leaf
 Table.leaf)
 (Table.node 39910 [842642048]
 Table.leaf
 Table.leaf))))
def tablePart175 : Table :=
(Table.node 39644 [1950777713]
 tablePart173
 tablePart174)
def tablePart176 : Table :=
(Table.node 40162 [821583129]
 (Table.node 40092 [33570057]
 (Table.node 40008 [255103040]
 (Table.node 39994 [912172691]
 (Table.node 39973 [47570169, 343928000, 1328650130]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 40043 [1658185049]
 Table.leaf
 Table.leaf))
 (Table.node 40106 [3123621056]
 (Table.node 40099 [1779834171]
 Table.leaf
 Table.leaf)
 (Table.node 40127 [1582654475]
 Table.leaf
 Table.leaf)))
 (Table.node 40337 [149807514]
 (Table.node 40246 [11922795]
 (Table.node 40232 [875701739]
 Table.leaf
 Table.leaf)
 (Table.node 40274 [149807451]
 Table.leaf
 Table.leaf))
 (Table.node 40428 [1683715267]
 (Table.node 40414 [1303120738]
 Table.leaf
 Table.leaf)
 (Table.node 40498 [3805266, 1886306915]
 Table.leaf
 Table.leaf))))
def tablePart177 : Table :=
(Table.node 40729 [594874073]
 (Table.node 40673 [255103705]
 (Table.node 40624 [325693056]
 (Table.node 40561 [325692993]
 (Table.node 40547 [2147487744]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 40666 [1357239530]
 Table.leaf
 Table.leaf))
 (Table.node 40701 [114395529, 1362651419]
 (Table.node 40680 [17217434]
 Table.leaf
 Table.leaf)
 (Table.node 40715 [452518769]
 Table.leaf
 Table.leaf)))
 (Table.node 40806 [655698683]
 (Table.node 40771 [1961249601]
 (Table.node 40743 [152866794]
 Table.leaf
 Table.leaf)
 (Table.node 40799 [1190178083]
 Table.leaf
 Table.leaf))
 (Table.node 40869 [1323827417]
 (Table.node 40841 [421694857]
 Table.leaf
 Table.leaf)
 (Table.node 40953 [11452906, 2365256449]
 Table.leaf
 Table.leaf))))
def tablePart178 : Table :=
(Table.node 40526 [134983929]
 tablePart176
 tablePart177)
def tablePart179 : Table :=
(Table.node 39945 [255102977]
 tablePart175
 tablePart178)
def tablePart180 : Table :=
(Table.node 41156 [1738893376]
 (Table.node 41093 [740406250, 3094209793]
 (Table.node 41051 [1546066560]
 (Table.node 41002 [149808179, 191102978]
 (Table.node 40995 [1775011458]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 41065 [191103041, 207926848]
 Table.leaf
 Table.leaf))
 (Table.node 41107 [312163904]
 (Table.node 41100 [17570801, 493108059]
 Table.leaf
 Table.leaf)
 (Table.node 41128 [191103104]
 Table.leaf
 Table.leaf)))
 (Table.node 41289 [325693721]
 (Table.node 41205 [936880192]
 (Table.node 41177 [2179018306]
 Table.leaf
 Table.leaf)
 (Table.node 41261 [136161154]
 Table.leaf
 Table.leaf))
 (Table.node 41317 [2907971650]
 (Table.node 41296 [1301121587]
 Table.leaf
 Table.leaf)
 (Table.node 41324 [1678892554]
 Table.leaf
 Table.leaf))))
def tablePart181 : Table :=
(Table.node 41646 [2045604809]
 (Table.node 41562 [599580866]
 (Table.node 41422 [130161216]
 (Table.node 41415 [64277769]
 (Table.node 41401 [245927811, 1455947776]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 41492 [1917720192]
 Table.leaf
 Table.leaf))
 (Table.node 41625 [1269709633]
 (Table.node 41576 [12394721]
 Table.leaf
 Table.leaf)
 (Table.node 41639 [148044081]
 Table.leaf
 Table.leaf)))
 (Table.node 41723 [1293239531]
 (Table.node 41695 [2151018362]
 (Table.node 41674 [273105003]
 Table.leaf
 Table.leaf)
 (Table.node 41709 [39101177]
 Table.leaf
 Table.leaf))
 (Table.node 41786 [1293239594]
 (Table.node 41730 [191103706]
 Table.leaf
 Table.leaf)
 (Table.node 41793 [191103769]
 Table.leaf
 Table.leaf))))
def tablePart182 : Table :=
(Table.node 41380 [435695627]
 tablePart180
 tablePart181)
def tablePart183 : Table :=
(Table.node 42227 [945940187]
 (Table.node 42080 [1561597257]
 (Table.node 42003 [1132178330]
 (Table.node 41996 [488285346]
 (Table.node 41975 [25924755]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 42010 [343459441]
 Table.leaf
 Table.leaf))
 (Table.node 42164 [1595950849]
 (Table.node 42122 [1124531264]
 Table.leaf
 Table.leaf)
 (Table.node 42192 [1296298874]
 Table.leaf
 Table.leaf)))
 (Table.node 42346 [938293121]
 (Table.node 42262 [1251121728]
 (Table.node 42248 [53101947]
 Table.leaf
 Table.leaf)
 (Table.node 42276 [312165073, 642523465]
 Table.leaf
 Table.leaf))
 (Table.node 42381 [258517234]
 (Table.node 42374 [986999835]
 Table.leaf
 Table.leaf)
 (Table.node 42451 [1293240259]
 Table.leaf
 Table.leaf))))
def tablePart184 : Table :=
(Table.node 42612 [1853720256]
 (Table.node 42535 [277833]
 (Table.node 42486 [1064883585]
 (Table.node 42472 [277770]
 Table.leaf
 Table.leaf)
 (Table.node 42514 [1663011129]
 Table.leaf
 Table.leaf))
 (Table.node 42570 [268282290]
 (Table.node 42549 [1853720193]
 Table.leaf
 Table.leaf)
 (Table.node 42605 [34278464, 537227939]
 Table.leaf
 Table.leaf)))
 (Table.node 42717 [16748875]
 (Table.node 42647 [130985984]
 (Table.node 42640 [819938521]
 Table.leaf
 Table.leaf)
 (Table.node 42703 [84044089]
 Table.leaf
 Table.leaf))
 (Table.node 42850 [92162017]
 (Table.node 42738 [113926970]
 Table.leaf
 Table.leaf)
 (Table.node 42892 [713113481]
 Table.leaf
 Table.leaf))))
def tablePart185 : Table :=
(Table.node 42458 [191104434]
 tablePart183
 tablePart184)
def tablePart186 : Table :=
(Table.node 41849 [399342555]
 tablePart182
 tablePart185)
def tablePart187 : Table :=
(Table.node 40967 [193102976]
 tablePart179
 tablePart186)
def tablePart188 : Table :=
(Table.node 39203 [268278923]
 tablePart172
 tablePart187)
def tablePart189 : Table :=
(Table.node 35640 [2421840305]
 tablePart157
 tablePart188)
def tablePart190 : Table :=
(Table.node 43144 [48279234, 259929785, 1038177920]
 (Table.node 42955 [38514178]
 (Table.node 42934 [664877433]
 (Table.node 42927 [22749184]
 (Table.node 42913 [34043474]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 42948 [766996779]
 Table.leaf
 Table.leaf))
 (Table.node 43053 [1735954048]
 (Table.node 43004 [192634417, 309224576]
 Table.leaf
 Table.leaf)
 (Table.node 43088 [1291476161, 1545598001]
 Table.leaf
 Table.leaf)))
 (Table.node 43319 [1187121729]
 (Table.node 43200 [278498]
 (Table.node 43193 [2464907392]
 Table.leaf
 Table.leaf)
 (Table.node 43277 [1853720921, 2149255209]
 Table.leaf
 Table.leaf))
 (Table.node 43382 [1187121792]
 (Table.node 43333 [578523466]
 Table.leaf
 Table.leaf)
 (Table.node 43396 [578523529, 1017119001]
 Table.leaf
 Table.leaf))))
def tablePart191 : Table :=
(Table.node 43620 [110868978]
 (Table.node 43543 [1000883586]
 (Table.node 43473 [154634259]
 (Table.node 43459 [596641538]
 (Table.node 43417 [277695057]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 43501 [1963017066]
 Table.leaf
 Table.leaf))
 (Table.node 43606 [1000883649]
 (Table.node 43599 [1325594882]
 Table.leaf
 Table.leaf)
 (Table.node 43613 [11926162]
 Table.leaf
 Table.leaf)))
 (Table.node 43760 [330519801]
 (Table.node 43704 [66985985]
 (Table.node 43669 [595347609]
 Table.leaf
 Table.leaf)
 (Table.node 43725 [1776778923]
 Table.leaf
 Table.leaf))
 (Table.node 43823 [2130431915]
 (Table.node 43767 [66986048]
 Table.leaf
 Table.leaf)
 (Table.node 43935 [309931401]
 Table.leaf
 Table.leaf))))
def tablePart192 : Table :=
(Table.node 43410 [1658188416]
 tablePart190
 tablePart191)
def tablePart193 : Table :=
(Table.node 44110 [2652558464]
 (Table.node 44047 [1187122457]
 (Table.node 44033 [112045881]
 (Table.node 44026 [358520529]
 (Table.node 43991 [57692001]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 44040 [255107072]
 Table.leaf
 Table.leaf))
 (Table.node 44061 [578524194]
 (Table.node 44054 [246048113, 1680660019]
 Table.leaf
 Table.leaf)
 (Table.node 44068 [3089624457]
 Table.leaf
 Table.leaf)))
 (Table.node 44271 [1000884314]
 (Table.node 44201 [195929786]
 (Table.node 44152 [131928681]
 Table.leaf
 Table.leaf)
 (Table.node 44264 [195929849]
 Table.leaf
 Table.leaf))
 (Table.node 44306 [14162186]
 (Table.node 44278 [255577906]
 Table.leaf
 Table.leaf)
 (Table.node 44334 [2466320321]
 Table.leaf
 Table.leaf))))
def tablePart194 : Table :=
(Table.node 44684 [857000000]
 (Table.node 44495 [331697026]
 (Table.node 44432 [66986713]
 (Table.node 44418 [984531250]
 (Table.node 44397 [1910428859]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 44474 [264401777]
 Table.leaf
 Table.leaf))
 (Table.node 44600 [81104761, 138517473]
 (Table.node 44544 [128046656]
 Table.leaf
 Table.leaf)
 (Table.node 44656 [325697088]
 Table.leaf
 Table.leaf)))
 (Table.node 44803 [387698258]
 (Table.node 44740 [308402769, 810058105]
 (Table.node 44726 [4985984, 490052811]
 Table.leaf
 Table.leaf)
 (Table.node 44761 [2985986]
 Table.leaf
 Table.leaf))
 (Table.node 44852 [35574850]
 (Table.node 44824 [2986049, 19809856]
 Table.leaf
 Table.leaf)
 (Table.node 44880 [2241140681]
 Table.leaf
 Table.leaf))))
def tablePart195 : Table :=
(Table.node 44369 [149811546]
 tablePart193
 tablePart194)
def tablePart196 : Table :=
(Table.node 43949 [648054641]
 tablePart192
 tablePart195)
def tablePart197 : Table :=
(Table.node 45097 [191107073]
 (Table.node 44992 [764528194]
 (Table.node 44929 [195930514]
 (Table.node 44922 [1298066339]
 (Table.node 44915 [1550776384]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 44964 [748763200]
 Table.leaf
 Table.leaf))
 (Table.node 45055 [1075003968]
 (Table.node 45041 [192165858]
 Table.leaf
 Table.leaf)
 (Table.node 45090 [48045882]
 Table.leaf
 Table.leaf)))
 (Table.node 45174 [182048177]
 (Table.node 45153 [48045945]
 (Table.node 45111 [182048114]
 Table.leaf
 Table.leaf)
 (Table.node 45160 [191107136, 1267830784]
 Table.leaf
 Table.leaf))
 (Table.node 45300 [270049755]
 (Table.node 45279 [888765825]
 Table.leaf
 Table.leaf)
 (Table.node 45314 [88399713]
 Table.leaf
 Table.leaf))))
def tablePart198 : Table :=
(Table.node 45601 [64046657]
 (Table.node 45496 [1446657600]
 (Table.node 45405 [1805722257]
 (Table.node 45398 [1791486721]
 (Table.node 45384 [1081592641]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 45489 [2986714]
 Table.leaf
 Table.leaf))
 (Table.node 45552 [2986777]
 (Table.node 45503 [1389480193]
 Table.leaf
 Table.leaf)
 (Table.node 45566 [307462403]
 Table.leaf
 Table.leaf)))
 (Table.node 45671 [5104578]
 (Table.node 45650 [1574542217]
 (Table.node 45608 [1638896178]
 Table.leaf
 Table.leaf)
 (Table.node 45664 [64046720, 165813105, 965943954]
 Table.leaf
 Table.leaf))
 (Table.node 45720 [1260419457]
 (Table.node 45699 [1679955770]
 Table.leaf
 Table.leaf)
 (Table.node 45741 [793000001]
 Table.leaf
 Table.leaf))))
def tablePart199 : Table :=
(Table.node 45335 [36045929]
 tablePart197
 tablePart198)
def tablePart200 : Table :=
(Table.node 45972 [309462842]
 (Table.node 45839 [182048842]
 (Table.node 45818 [48046610, 1293243626]
 (Table.node 45804 [793000064]
 (Table.node 45797 [244402770]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 45825 [191107801]
 Table.leaf
 Table.leaf))
 (Table.node 45874 [50046699, 1388304074]
 (Table.node 45860 [244402833]
 Table.leaf
 Table.leaf)
 (Table.node 45923 [1407833857, 1493717627]
 Table.leaf
 Table.leaf)))
 (Table.node 46070 [111577322]
 (Table.node 46035 [454406473]
 (Table.node 45979 [1585719201]
 Table.leaf
 Table.leaf)
 (Table.node 46063 [358051970]
 Table.leaf
 Table.leaf))
 (Table.node 46140 [1659955881]
 (Table.node 46084 [1090534665]
 Table.leaf
 Table.leaf)
 (Table.node 46217 [2987442]
 Table.leaf
 Table.leaf))))
def tablePart201 : Table :=
(Table.node 46511 [990415793]
 (Table.node 46371 [24399714, 261462449]
 (Table.node 46329 [64047385]
 (Table.node 46308 [904296522]
 (Table.node 46238 [278168474]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 46343 [13693627]
 Table.leaf
 Table.leaf))
 (Table.node 46434 [24399777]
 (Table.node 46399 [631821529]
 Table.leaf
 Table.leaf)
 (Table.node 46469 [793000729]
 Table.leaf
 Table.leaf)))
 (Table.node 46553 [1382657601]
 (Table.node 46525 [244403498]
 (Table.node 46518 [202755745, 1191948537]
 Table.leaf
 Table.leaf)
 (Table.node 46532 [583350274]
 Table.leaf
 Table.leaf))
 (Table.node 46567 [281865]
 (Table.node 46560 [1325480194]
 Table.leaf
 Table.leaf)
 (Table.node 46574 [195343914]
 Table.leaf
 Table.leaf))))
def tablePart202 : Table :=
(Table.node 46231 [482289482]
 tablePart200
 tablePart201)
def tablePart203 : Table :=
(Table.node 45748 [1858547001]
 tablePart199
 tablePart202)
def tablePart204 : Table :=
(Table.node 44887 [2986112]
 tablePart196
 tablePart203)
def tablePart205 : Table :=
(Table.node 46742 [1005710394]
 (Table.node 46644 [1853724288]
 (Table.node 46630 [1212654873]
 (Table.node 46623 [2046656, 1325480257]
 (Table.node 46616 [1382657664]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 46637 [138048914]
 Table.leaf
 Table.leaf))
 (Table.node 46665 [50047490]
 (Table.node 46658 [46658]
 Table.leaf
 Table.leaf)
 (Table.node 46721 [46721, 16870528]
 Table.leaf
 Table.leaf)))
 (Table.node 46784 [46784]
 (Table.node 46770 [256874537]
 (Table.node 46763 [4517425, 731000000]
 Table.leaf
 Table.leaf)
 (Table.node 46777 [1196419458]
 Table.leaf
 Table.leaf))
 (Table.node 46805 [262286426]
 (Table.node 46798 [729000002]
 Table.leaf
 Table.leaf)
 (Table.node 46812 [58165418, 1547837056]
 Table.leaf
 Table.leaf))))
def tablePart206 : Table :=
(Table.node 47092 [390406474, 1074535409]
 (Table.node 46952 [2276790400]
 (Table.node 46903 [71812793]
 (Table.node 46875 [46875]
 (Table.node 46861 [729000065, 745823872]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 46924 [729000128]
 Table.leaf
 Table.leaf))
 (Table.node 47015 [1450894483]
 (Table.node 47001 [1474777216]
 Table.leaf
 Table.leaf)
 (Table.node 47057 [1264891456]
 Table.leaf
 Table.leaf)))
 (Table.node 47155 [390406537]
 (Table.node 47113 [1309245185]
 (Table.node 47099 [24400442, 151579011]
 Table.leaf
 Table.leaf)
 (Table.node 47127 [47577323]
 Table.leaf
 Table.leaf))
 (Table.node 47197 [1993844800]
 (Table.node 47190 [47577386]
 Table.leaf
 Table.leaf)
 (Table.node 47260 [554056401]
 Table.leaf
 Table.leaf))))
def tablePart207 : Table :=
(Table.node 46840 [1196419521]
 tablePart205
 tablePart206)
def tablePart208 : Table :=
(Table.node 47442 [569468602]
 (Table.node 47400 [200756594]
 (Table.node 47386 [47386, 327464553]
 (Table.node 47316 [658646418, 888297266]
 (Table.node 47288 [1325480922]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 47393 [3333749457]
 Table.leaf
 Table.leaf))
 (Table.node 47421 [435466370, 1807606657]
 (Table.node 47414 [1187125824]
 Table.leaf
 Table.leaf)
 (Table.node 47428 [578527561]
 Table.leaf
 Table.leaf)))
 (Table.node 47589 [729000793]
 (Table.node 47505 [1196420186]
 (Table.node 47449 [47449]
 Table.leaf
 Table.leaf)
 (Table.node 47526 [729000730]
 Table.leaf
 Table.leaf))
 (Table.node 47652 [1693840305]
 (Table.node 47638 [1000887681]
 Table.leaf
 Table.leaf)
 (Table.node 47701 [165344546]
 Table.leaf
 Table.leaf))))
def tablePart209 : Table :=
(Table.node 47960 [7812794, 2133847873]
 (Table.node 47834 [334053345]
 (Table.node 47820 [390407202, 1404894529]
 (Table.node 47799 [66990080]
 (Table.node 47729 [659823321]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 47827 [192874538]
 Table.leaf
 Table.leaf))
 (Table.node 47890 [192874601]
 (Table.node 47855 [47578051]
 Table.leaf
 Table.leaf)
 (Table.node 47932 [451467145]
 Table.leaf
 Table.leaf)))
 (Table.node 48072 [1180420489, 2618561865]
 (Table.node 48016 [212051514]
 (Table.node 47967 [3113746401]
 Table.leaf
 Table.leaf)
 (Table.node 48023 [7812857, 1338775994]
 Table.leaf
 Table.leaf))
 (Table.node 48128 [631823258]
 (Table.node 48114 [48114, 2181495872]
 Table.leaf
 Table.leaf)
 (Table.node 48254 [729001458]
 Table.leaf
 Table.leaf))))
def tablePart210 : Table :=
(Table.node 47708 [459937649]
 tablePart208
 tablePart209)
def tablePart211 : Table :=
(Table.node 47281 [1078653313, 1382658329]
 tablePart207
 tablePart210)
def tablePart212 : Table :=
(Table.node 48562 [47108162, 1809019586]
 (Table.node 48436 [1357835545]
 (Table.node 48310 [186874922]
 (Table.node 48296 [195933881, 628882201, 2432323722]
 (Table.node 48289 [52872690]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 48338 [1995257729]
 Table.leaf
 Table.leaf))
 (Table.node 48548 [1295011091]
 (Table.node 48464 [2594326563]
 Table.leaf
 Table.leaf)
 (Table.node 48555 [192875266]
 Table.leaf
 Table.leaf)))
 (Table.node 48702 [411820202, 776061506]
 (Table.node 48674 [92167841]
 (Table.node 48660 [1578097]
 Table.leaf
 Table.leaf)
 (Table.node 48688 [7813522]
 Table.leaf
 Table.leaf))
 (Table.node 48786 [595823322]
 (Table.node 48709 [1544897728]
 Table.leaf
 Table.leaf)
 (Table.node 48800 [4048866, 68873465, 730531441]
 Table.leaf
 Table.leaf))))
def tablePart213 : Table :=
(Table.node 49052 [387467209]
 (Table.node 48919 [2990144, 1079713792]
 (Table.node 48884 [1770078089]
 (Table.node 48870 [171816410]
 (Table.node 48856 [2990081]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 48891 [1712900682]
 Table.leaf
 Table.leaf))
 (Table.node 48989 [164169344, 387467146, 3002804416]
 (Table.node 48940 [797826809]
 Table.leaf
 Table.leaf)
 (Table.node 48996 [249229578]
 Table.leaf
 Table.leaf)))
 (Table.node 49129 [290759808, 1116420490]
 (Table.node 49101 [2837272385]
 (Table.node 49073 [148051515]
 Table.leaf
 Table.leaf)
 (Table.node 49108 [1583839946]
 Table.leaf
 Table.leaf))
 (Table.node 49143 [46402849, 893475649]
 (Table.node 49136 [148051578]
 Table.leaf
 Table.leaf)
 (Table.node 49150 [1308776626]
 Table.leaf
 Table.leaf))))
def tablePart214 : Table :=
(Table.node 48849 [595823385, 2273851072]
 tablePart212
 tablePart213)
def tablePart215 : Table :=
(Table.node 49458 [434997811]
 (Table.node 49304 [2186673618]
 (Table.node 49206 [182052209]
 (Table.node 49192 [191111168, 1116420553]
 (Table.node 49185 [48049977]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 49297 [2049330, 553587842]
 Table.leaf
 Table.leaf))
 (Table.node 49409 [1334659665]
 (Table.node 49374 [1855491753]
 Table.leaf
 Table.leaf)
 (Table.node 49423 [777826962]
 Table.leaf
 Table.leaf)))
 (Table.node 49570 [29226522]
 (Table.node 49514 [595824050]
 (Table.node 49465 [1355483594]
 Table.leaf
 Table.leaf)
 (Table.node 49563 [522293474]
 Table.leaf
 Table.leaf))
 (Table.node 49605 [456998321]
 (Table.node 49584 [2990809]
 Table.leaf
 Table.leaf)
 (Table.node 49612 [1167833586]
 Table.leaf
 Table.leaf))))
def tablePart216 : Table :=
(Table.node 49794 [28167905]
 (Table.node 49745 [1185951665]
 (Table.node 49717 [387467874]
 (Table.node 49696 [64050752]
 (Table.node 49689 [1693371746]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 49731 [28167842]
 Table.leaf
 Table.leaf))
 (Table.node 49759 [1330307002]
 (Table.node 49752 [1387484409]
 Table.leaf
 Table.leaf)
 (Table.node 49766 [659354762]
 Table.leaf
 Table.leaf)))
 (Table.node 49871 [333584786]
 (Table.node 49836 [793004096, 981595443]
 (Table.node 49801 [148052243]
 Table.leaf
 Table.leaf)
 (Table.node 49857 [4873466, 1116421218]
 Table.leaf
 Table.leaf))
 (Table.node 49920 [4873529]
 (Table.node 49892 [244406865]
 Table.leaf
 Table.leaf)
 (Table.node 49927 [1030066922]
 Table.leaf
 Table.leaf))))
def tablePart217 : Table :=
(Table.node 49633 [1148421522]
 tablePart215
 tablePart216)
def tablePart218 : Table :=
(Table.node 49157 [1603369729]
 tablePart214
 tablePart217)
def tablePart219 : Table :=
(Table.node 48268 [495585856]
 tablePart211
 tablePart218)
def tablePart220 : Table :=
(Table.node 46602 [785941922]
 tablePart204
 tablePart219)
def tablePart221 : Table :=
(Table.node 50186 [226759809]
 (Table.node 50137 [302290418]
 (Table.node 49997 [733826810]
 (Table.node 49990 [294172490]
 (Table.node 49983 [1114656609]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 50060 [733826873]
 Table.leaf
 Table.leaf))
 (Table.node 50158 [580295026]
 (Table.node 50144 [1188893289]
 Table.leaf
 Table.leaf)
 (Table.node 50172 [68286592]
 Table.leaf
 Table.leaf)))
 (Table.node 50270 [743121354]
 (Table.node 50207 [928418466]
 (Table.node 50200 [244171875]
 Table.leaf
 Table.leaf)
 (Table.node 50249 [226759872]
 Table.leaf
 Table.leaf))
 (Table.node 50291 [395233282]
 (Table.node 50277 [14638753]
 Table.leaf
 Table.leaf)
 (Table.node 50326 [52404131]
 Table.leaf
 Table.leaf))))
def tablePart222 : Table :=
(Table.node 50648 [1382661696]
 (Table.node 50522 [1291483595]
 (Table.node 50466 [24403809]
 (Table.node 50459 [28168570]
 (Table.node 50368 [1002655146]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 50501 [810063866]
 Table.leaf
 Table.leaf))
 (Table.node 50564 [74169434]
 (Table.node 50529 [68757545]
 Table.leaf
 Table.leaf)
 (Table.node 50585 [4874194, 1291483658]
 Table.leaf
 Table.leaf)))
 (Table.node 50711 [82287362]
 (Table.node 50662 [1620195041]
 (Table.node 50655 [1325484289]
 Table.leaf
 Table.leaf)
 (Table.node 50697 [1109538]
 Table.leaf
 Table.leaf))
 (Table.node 50753 [50753]
 (Table.node 50725 [733827538]
 Table.leaf
 Table.leaf)
 (Table.node 50774 [24168819]
 Table.leaf
 Table.leaf))))
def tablePart223 : Table :=
(Table.node 50361 [597824930]
 tablePart221
 tablePart222)
def tablePart224 : Table :=
(Table.node 51012 [1206423858]
 (Table.node 50893 [729004097]
 (Table.node 50872 [1196423553]
 (Table.node 50837 [730062882]
 (Table.node 50823 [595354763]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 50886 [595354826]
 Table.leaf
 Table.leaf))
 (Table.node 50956 [729004160, 1805727808]
 (Table.node 50914 [226760537]
 Table.leaf
 Table.leaf)
 (Table.node 50977 [1692196544]
 Table.leaf
 Table.leaf)))
 (Table.node 51117 [983243810]
 (Table.node 51040 [890536321]
 (Table.node 51026 [197701346]
 Table.leaf
 Table.leaf)
 (Table.node 51054 [1600430401]
 Table.leaf
 Table.leaf))
 (Table.node 51159 [12639602]
 (Table.node 51138 [2836803826]
 Table.leaf
 Table.leaf)
 (Table.node 51180 [45934290, 1619489665]
 Table.leaf
 Table.leaf))))
def tablePart225 : Table :=
(Table.node 51460 [1503840978]
 (Table.node 51320 [774887634]
 (Table.node 51250 [1291484323]
 (Table.node 51222 [47581418]
 (Table.node 51194 [2329383745]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 51313 [33816576]
 Table.leaf
 Table.leaf))
 (Table.node 51397 [2862686865]
 (Table.node 51341 [456176514]
 Table.leaf
 Table.leaf)
 (Table.node 51404 [535472003]
 Table.leaf
 Table.leaf)))
 (Table.node 51586 [4757546]
 (Table.node 51502 [691121728]
 (Table.node 51481 [51481]
 Table.leaf
 Table.leaf)
 (Table.node 51551 [595355491]
 Table.leaf
 Table.leaf))
 (Table.node 51621 [729004825, 2676448722]
 (Table.node 51607 [289115200]
 Table.leaf
 Table.leaf)
 (Table.node 51649 [4757609]
 Table.leaf
 Table.leaf))))
def tablePart226 : Table :=
(Table.node 51187 [390410569]
 tablePart224
 tablePart225)
def tablePart227 : Table :=
(Table.node 50816 [50816, 1076774464]
 tablePart223
 tablePart226)
def tablePart228 : Table :=
(Table.node 51985 [600650130]
 (Table.node 51915 [49817442, 236173458]
 (Table.node 51880 [1036539570]
 (Table.node 51782 [1556195105]
 (Table.node 51719 [1556195042, 1886553434]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 51887 [291233162]
 Table.leaf
 Table.leaf))
 (Table.node 51936 [183819674]
 (Table.node 51922 [114642048, 192878633]
 Table.leaf
 Table.leaf)
 (Table.node 51971 [2642683809]
 Table.leaf
 Table.leaf)))
 (Table.node 52076 [2147499273]
 (Table.node 52055 [7816889]
 (Table.node 52027 [307468864, 1020186506]
 Table.leaf
 Table.leaf)
 (Table.node 52062 [415588330]
 Table.leaf
 Table.leaf))
 (Table.node 52174 [11699425]
 (Table.node 52104 [367352282]
 Table.leaf
 Table.leaf)
 (Table.node 52188 [392293954]
 Table.leaf
 Table.leaf))))
def tablePart229 : Table :=
(Table.node 52426 [65818217]
 (Table.node 52314 [4758274, 740652769]
 (Table.node 52272 [152878323]
 (Table.node 52258 [594885602]
 (Table.node 52223 [359705216]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 52300 [1961261130]
 Table.leaf
 Table.leaf))
 (Table.node 52363 [486295680]
 (Table.node 52328 [1121247298]
 Table.leaf
 Table.leaf)
 (Table.node 52398 [392176515, 1323838946]
 Table.leaf
 Table.leaf)))
 (Table.node 52524 [1775022987]
 (Table.node 52461 [71230106, 392176578]
 (Table.node 52447 [1556195770]
 Table.leaf
 Table.leaf)
 (Table.node 52517 [614180297]
 Table.leaf
 Table.leaf))
 (Table.node 52601 [800183450]
 (Table.node 52566 [719593850, 794771561]
 Table.leaf
 Table.leaf)
 (Table.node 52622 [246174330]
 Table.leaf
 Table.leaf))))
def tablePart230 : Table :=
(Table.node 52195 [2456445666]
 tablePart228
 tablePart229)
def tablePart231 : Table :=
(Table.node 52951 [2994176, 130172745]
 (Table.node 52853 [1678904083, 1802788480]
 (Table.node 52727 [225115264]
 (Table.node 52713 [1073835136]
 (Table.node 52664 [225115201]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 52790 [1599608594]
 Table.leaf
 Table.leaf))
 (Table.node 52930 [32994650]
 (Table.node 52881 [595827417]
 Table.leaf
 Table.leaf)
 (Table.node 52937 [887596993]
 Table.leaf
 Table.leaf)))
 (Table.node 53035 [172173522]
 (Table.node 52993 [2531741824]
 (Table.node 52972 [172173459]
 Table.leaf
 Table.leaf)
 (Table.node 53000 [2734451058]
 Table.leaf
 Table.leaf))
 (Table.node 53077 [1616550337]
 (Table.node 53056 [9700274]
 Table.leaf
 Table.leaf)
 (Table.node 53084 [387471241]
 Table.leaf
 Table.leaf))))
def tablePart232 : Table :=
(Table.node 53301 [1561843776]
 (Table.node 53175 [343117659]
 (Table.node 53154 [982775251]
 (Table.node 53126 [392177243]
 (Table.node 53119 [350529490]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 53168 [148055610]
 Table.leaf
 Table.leaf))
 (Table.node 53217 [208880192, 2345503681]
 (Table.node 53196 [26171274, 738653618]
 Table.leaf
 Table.leaf)
 (Table.node 53224 [1116424585]
 Table.leaf
 Table.leaf)))
 (Table.node 53378 [1384429161]
 (Table.node 53329 [2179971650]
 (Table.node 53308 [1715611026]
 Table.leaf
 Table.leaf)
 (Table.node 53364 [1379605538]
 Table.leaf
 Table.leaf))
 (Table.node 53392 [225115929]
 (Table.node 53385 [231586617, 1327251754]
 Table.leaf
 Table.leaf)
 (Table.node 53420 [422295681]
 Table.leaf
 Table.leaf))))
def tablePart233 : Table :=
(Table.node 53105 [12406250, 2366209793]
 tablePart231
 tablePart232)
def tablePart234 : Table :=
(Table.node 52636 [64524288]
 tablePart230
 tablePart233)
def tablePart235 : Table :=
(Table.node 51656 [1222777713]
 tablePart227
 tablePart234)
def tablePart236 : Table :=
(Table.node 53700 [172174187]
 (Table.node 53623 [730771562]
 (Table.node 53546 [1818281]
 (Table.node 53532 [1529372883]
 (Table.node 53525 [488296875]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 53602 [1198191018]
 Table.leaf
 Table.leaf))
 (Table.node 53686 [730771625, 841949930]
 (Table.node 53665 [34171875]
 Table.leaf
 Table.leaf)
 (Table.node 53693 [524289, 1222309154]
 Table.leaf
 Table.leaf)))
 (Table.node 53847 [1535608595]
 (Table.node 53756 [524352]
 (Table.node 53721 [1296310403]
 Table.leaf
 Table.leaf)
 (Table.node 53826 [28171937]
 Table.leaf
 Table.leaf))
 (Table.node 53917 [392178034, 1036071011]
 (Table.node 53910 [1535608658]
 Table.leaf
 Table.leaf)
 (Table.node 53924 [304529536]
 Table.leaf
 Table.leaf))))
def tablePart237 : Table :=
(Table.node 54148 [422296409]
 (Table.node 54092 [733830905]
 (Table.node 54050 [1943615530]
 (Table.node 54022 [600181571]
 (Table.node 53959 [114173489]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 54064 [1033482880]
 Table.leaf
 Table.leaf))
 (Table.node 54127 [238411001]
 (Table.node 54099 [268293819]
 Table.leaf
 Table.leaf)
 (Table.node 54134 [34289993]
 Table.leaf
 Table.leaf)))
 (Table.node 54351 [730772290]
 (Table.node 54260 [621946874]
 (Table.node 54211 [1818946, 1887732416]
 Table.leaf
 Table.leaf)
 (Table.node 54281 [226763904]
 Table.leaf
 Table.leaf))
 (Table.node 54484 [1315605602]
 (Table.node 54421 [525017, 1315605539]
 Table.leaf
 Table.leaf)
 (Table.node 54568 [1493961570]
 Table.leaf
 Table.leaf))))
def tablePart238 : Table :=
(Table.node 53952 [4877561, 49348883]
 tablePart236
 tablePart237)
def tablePart239 : Table :=
(Table.node 54890 [962894306]
 (Table.node 54673 [48290763]
 (Table.node 54652 [194646098]
 (Table.node 54624 [1486549739]
 (Table.node 54617 [1291487690]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 54666 [1149132449]
 Table.leaf
 Table.leaf))
 (Table.node 54785 [9584354]
 (Table.node 54729 [779597003]
 Table.leaf
 Table.leaf)
 (Table.node 54848 [54848]
 Table.leaf
 Table.leaf)))
 (Table.node 54988 [729008192]
 (Table.node 54939 [1658199945]
 (Table.node 54918 [595358858, 1561021850]
 Table.leaf
 Table.leaf)
 (Table.node 54981 [1221133952]
 Table.leaf
 Table.leaf))
 (Table.node 55142 [11937691, 2365741234]
 (Table.node 54995 [612535689]
 Table.leaf
 Table.leaf)
 (Table.node 55149 [1315606267]
 Table.leaf
 Table.leaf))))
def tablePart240 : Table :=
(Table.node 55583 [839010602]
 (Table.node 55303 [559593947]
 (Table.node 55261 [503004736]
 (Table.node 55254 [208411633]
 (Table.node 55205 [1034895809, 1736907392]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 55289 [3089870976]
 Table.leaf
 Table.leaf))
 (Table.node 55401 [2391624273]
 (Table.node 55366 [100998208, 2179503091]
 Table.leaf
 Table.leaf)
 (Table.node 55569 [255118601]
 Table.leaf
 Table.leaf)))
 (Table.node 55681 [4761641]
 (Table.node 55611 [597594882]
 (Table.node 55597 [397003323, 681831552]
 Table.leaf
 Table.leaf)
 (Table.node 55625 [2205386130]
 Table.leaf
 Table.leaf))
 (Table.node 55751 [809716169]
 (Table.node 55723 [1085132450, 1567963946]
 Table.leaf
 Table.leaf)
 (Table.node 55786 [119351872, 1085132513]
 Table.leaf
 Table.leaf))))
def tablePart241 : Table :=
(Table.node 55156 [310177920]
 tablePart239
 tablePart240)
def tablePart242 : Table :=
(Table.node 54575 [1535609323]
 tablePart238
 tablePart241)
def tablePart243 : Table :=
(Table.node 56024 [387944777]
 (Table.node 55947 [898894307]
 (Table.node 55863 [229942009]
 (Table.node 55849 [2019147987]
 (Table.node 55814 [389238706, 1556199137]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 55898 [149823075]
 Table.leaf
 Table.leaf))
 (Table.node 55975 [2171621217]
 (Table.node 55954 [1118192050]
 Table.leaf
 Table.leaf)
 (Table.node 56010 [898894370]
 Table.leaf
 Table.leaf)))
 (Table.node 56178 [1923029083]
 (Table.node 56157 [619007546]
 (Table.node 56073 [2629981819]
 Table.leaf
 Table.leaf)
 (Table.node 56171 [177000267]
 Table.leaf
 Table.leaf))
 (Table.node 56199 [1985383074]
 (Table.node 56185 [325708617]
 Table.leaf
 Table.leaf)
 (Table.node 56276 [374297745]
 Table.leaf
 Table.leaf))))
def tablePart244 : Table :=
(Table.node 56619 [427122489]
 (Table.node 56479 [207471666]
 (Table.node 56430 [256531250]
 (Table.node 56423 [36998209, 1799144931]
 (Table.node 56297 [1347960890]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 56451 [1085133178]
 Table.leaf
 Table.leaf))
 (Table.node 56493 [392180610]
 (Table.node 56486 [36998272]
 Table.leaf
 Table.leaf)
 (Table.node 56556 [29939402]
 Table.leaf
 Table.leaf)))
 (Table.node 56682 [6645026]
 (Table.node 56654 [617831553]
 (Table.node 56626 [191118602]
 Table.leaf
 Table.leaf)
 (Table.node 56675 [898895035]
 Table.leaf
 Table.leaf))
 (Table.node 56696 [129000000]
 (Table.node 56689 [191118665]
 Table.leaf
 Table.leaf)
 (Table.node 56717 [617831616]
 Table.leaf
 Table.leaf))))
def tablePart245 : Table :=
(Table.node 56283 [127823097]
 tablePart243
 tablePart244)
def tablePart246 : Table :=
(Table.node 57004 [36528194, 2263388466]
 (Table.node 56871 [890895099]
 (Table.node 56822 [735598370]
 (Table.node 56773 [216060337]
 (Table.node 56759 [225119296]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 56850 [154294689, 732421875]
 Table.leaf
 Table.leaf))
 (Table.node 56892 [5351097]
 (Table.node 56878 [162412498]
 Table.leaf
 Table.leaf)
 (Table.node 56976 [20763200]
 Table.leaf
 Table.leaf)))
 (Table.node 57151 [36998937]
 (Table.node 57046 [1540435403]
 (Table.node 57011 [228531369]
 Table.leaf
 Table.leaf)
 (Table.node 57067 [172177554]
 Table.leaf
 Table.leaf))
 (Table.node 57193 [309709361]
 (Table.node 57158 [500065408]
 Table.leaf
 Table.leaf)
 (Table.node 57228 [2077150323]
 Table.leaf
 Table.leaf))))
def tablePart247 : Table :=
(Table.node 57403 [63823161, 827012224]
 (Table.node 57340 [63823098]
 (Table.node 57298 [1229018752]
 (Table.node 57263 [98058880]
 Table.leaf
 Table.leaf)
 (Table.node 57305 [1090781184]
 Table.leaf
 Table.leaf))
 (Table.node 57354 [191119330]
 (Table.node 57347 [1293255155]
 Table.leaf
 Table.leaf)
 (Table.node 57382 [617832281]
 Table.leaf
 Table.leaf)))
 (Table.node 57529 [904543041]
 (Table.node 57459 [278414993]
 (Table.node 57424 [512418819]
 Table.leaf
 Table.leaf)
 (Table.node 57515 [422299776]
 Table.leaf
 Table.leaf))
 (Table.node 57620 [1320432347]
 (Table.node 57578 [1822313]
 Table.leaf
 Table.leaf)
 (Table.node 57648 [597126323]
 Table.leaf
 Table.leaf))))
def tablePart248 : Table :=
(Table.node 57242 [1736438833]
 tablePart246
 tablePart247)
def tablePart249 : Table :=
(Table.node 56752 [82058105, 1703026027]
 tablePart245
 tablePart248)
def tablePart250 : Table :=
(Table.node 55800 [915129722]
 tablePart242
 tablePart249)
def tablePart251 : Table :=
(Table.node 53483 [1818218, 422295744]
 tablePart235
 tablePart250)
def tablePart252 : Table :=
(Table.node 49976 [1201246266]
 tablePart220
 tablePart251)
def tablePart253 : Table :=
(Table.node 42906 [238164482]
 tablePart189
 tablePart252)
def tablePart254 : Table :=
(Table.node 28304 [263602]
 tablePart126
 tablePart253)
def tablePart255 : Table :=
(Table.node 57998 [292415763]
 (Table.node 57823 [786188441, 845365888]
 (Table.node 57788 [528384]
 (Table.node 57753 [65000001]
 (Table.node 57718 [730775657]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 57816 [65000064]
 Table.leaf
 Table.leaf))
 (Table.node 57914 [181590321]
 (Table.node 57886 [50294009]
 Table.leaf
 Table.leaf)
 (Table.node 57942 [1535612690]
 Table.leaf
 Table.leaf)))
 (Table.node 58096 [293394]
 (Table.node 58054 [1472552938]
 (Table.node 58033 [58411937]
 Table.leaf
 Table.leaf)
 (Table.node 58068 [63823826]
 Table.leaf
 Table.leaf))
 (Table.node 58215 [1416669824]
 (Table.node 58173 [1853735817]
 Table.leaf
 Table.leaf)
 (Table.node 58222 [1359492417]
 Table.leaf
 Table.leaf))))
def tablePart256 : Table :=
(Table.node 58467 [256062691]
 (Table.node 58383 [34058944]
 (Table.node 58320 [34058881, 2034327179]
 (Table.node 58278 [1286314795]
 (Table.node 58271 [1655850297]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 58327 [1305844578]
 Table.leaf
 Table.leaf))
 (Table.node 58439 [1230431681]
 (Table.node 58411 [6529106]
 Table.leaf
 Table.leaf)
 (Table.node 58460 [763012225]
 Table.leaf
 Table.leaf)))
 (Table.node 58544 [1557966602]
 (Table.node 58516 [1315609634]
 (Table.node 58481 [65000729]
 Table.leaf
 Table.leaf)
 (Table.node 58523 [262415793, 763012288]
 Table.leaf
 Table.leaf))
 (Table.node 58733 [128531441]
 (Table.node 58572 [72412707]
 Table.leaf
 Table.leaf)
 (Table.node 58754 [424418697]
 Table.leaf
 Table.leaf))))
def tablePart257 : Table :=
(Table.node 58264 [1902324945]
 tablePart255
 tablePart256)
def tablePart258 : Table :=
(Table.node 58943 [1187137353]
 (Table.node 58894 [499243601]
 (Table.node 58838 [1682321889]
 (Table.node 58810 [1000002]
 (Table.node 58789 [81589546]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 58873 [1000065, 17823872]
 Table.leaf
 Table.leaf))
 (Table.node 58922 [1089959258]
 (Table.node 58915 [888426514]
 Table.leaf
 Table.leaf)
 (Table.node 58936 [1000128]
 Table.leaf
 Table.leaf)))
 (Table.node 59013 [20294641, 746777216]
 (Table.node 58964 [1548790400]
 (Table.node 58957 [578539090]
 Table.leaf
 Table.leaf)
 (Table.node 58985 [1005252041]
 Table.leaf
 Table.leaf))
 (Table.node 59041 [36059635]
 (Table.node 59020 [314887744]
 Table.leaf
 Table.leaf)
 (Table.node 59048 [34059609]
 Table.leaf
 Table.leaf))))
def tablePart259 : Table :=
(Table.node 59391 [1591850361]
 (Table.node 59237 [212298033]
 (Table.node 59209 [1265844800]
 (Table.node 59188 [763012953]
 (Table.node 59167 [1000899210]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 59223 [393948075]
 Table.leaf
 Table.leaf))
 (Table.node 59328 [67001609, 1591850298]
 (Table.node 59293 [2618808384]
 Table.leaf
 Table.leaf)
 (Table.node 59363 [1325022401]
 Table.leaf
 Table.leaf)))
 (Table.node 59510 [569833617]
 (Table.node 59468 [279240545]
 (Table.node 59433 [1079606657]
 Table.leaf
 Table.leaf)
 (Table.node 59489 [226886761]
 Table.leaf
 Table.leaf))
 (Table.node 59538 [1000730]
 (Table.node 59517 [2432570241]
 Table.leaf
 Table.leaf)
 (Table.node 59580 [113473216]
 Table.leaf
 Table.leaf))))
def tablePart260 : Table :=
(Table.node 59146 [903721115]
 tablePart258
 tablePart259)
def tablePart261 : Table :=
(Table.node 58775 [3000000, 159473170]
 tablePart257
 tablePart260)
def tablePart262 : Table :=
(Table.node 59818 [1085136545]
 (Table.node 59769 [3177759259]
 (Table.node 59713 [403007538]
 (Table.node 59671 [451243586]
 (Table.node 59622 [41825017]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 59720 [842426560]
 Table.leaf
 Table.leaf))
 (Table.node 59790 [64531442]
 (Table.node 59783 [47354681]
 Table.leaf
 Table.leaf)
 (Table.node 59797 [173945019]
 Table.leaf
 Table.leaf)))
 (Table.node 59902 [1709617521]
 (Table.node 59853 [64531505, 622658361]
 (Table.node 59825 [195945410]
 Table.leaf
 Table.leaf)
 (Table.node 59860 [1571379904]
 Table.leaf
 Table.leaf))
 (Table.node 59951 [435243602]
 (Table.node 59923 [776308025]
 Table.leaf
 Table.leaf)
 (Table.node 59972 [1405847873]
 Table.leaf
 Table.leaf))))
def tablePart263 : Table :=
(Table.node 60294 [148298034]
 (Table.node 60175 [755249106]
 (Table.node 60056 [1591851026]
 (Table.node 60042 [898898402]
 (Table.node 60014 [435243665]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 60084 [349830561, 452420489]
 Table.leaf
 Table.leaf))
 (Table.node 60245 [424067241]
 (Table.node 60224 [1302905250]
 Table.leaf
 Table.leaf)
 (Table.node 60266 [1001458]
 Table.leaf
 Table.leaf)))
 (Table.node 60385 [3001610]
 (Table.node 60357 [148298097]
 (Table.node 60308 [3589778]
 Table.leaf
 Table.leaf)
 (Table.node 60364 [2031858594]
 Table.leaf
 Table.leaf))
 (Table.node 60518 [2295849, 37002304, 64532170]
 (Table.node 60448 [3001673, 629835545, 732543122]
 Table.leaf
 Table.leaf)
 (Table.node 60525 [215240546]
 Table.leaf
 Table.leaf))))
def tablePart264 : Table :=
(Table.node 59979 [675600537]
 tablePart262
 tablePart263)
def tablePart265 : Table :=
(Table.node 60728 [386184746]
 (Table.node 60679 [435244330]
 (Table.node 60651 [421479369]
 (Table.node 60588 [215240609]
 (Table.node 60560 [261947234]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 60672 [393596577, 1537380155]
 Table.leaf
 Table.leaf))
 (Table.node 60714 [48061506]
 (Table.node 60686 [1355730113]
 Table.leaf
 Table.leaf)
 (Table.node 60721 [191122697]
 Table.leaf
 Table.leaf)))
 (Table.node 60812 [2531441]
 (Table.node 60749 [617835648]
 (Table.node 60735 [182063738]
 Table.leaf
 Table.leaf)
 (Table.node 60791 [1150432713]
 Table.leaf
 Table.leaf))
 (Table.node 60861 [1545851072]
 (Table.node 60847 [531443]
 Table.leaf
 Table.leaf)
 (Table.node 60910 [531506, 17355313]
 Table.leaf
 Table.leaf))))
def tablePart266 : Table :=
(Table.node 61113 [3002338]
 (Table.node 61036 [611600538]
 (Table.node 61001 [1548321841, 2274804416]
 (Table.node 60973 [531569]
 (Table.node 60952 [69826809]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 61022 [148298762]
 Table.leaf
 Table.leaf))
 (Table.node 61057 [1040901760]
 (Table.node 61050 [746308657]
 Table.leaf
 Table.leaf)
 (Table.node 61099 [611600601]
 Table.leaf
 Table.leaf)))
 (Table.node 61246 [1265376241, 1317377099]
 (Table.node 61204 [388420553]
 (Table.node 61141 [388420490]
 Table.leaf
 Table.leaf)
 (Table.node 61225 [64062281]
 Table.leaf
 Table.leaf))
 (Table.node 61274 [69827131]
 (Table.node 61253 [215241274]
 Table.leaf
 Table.leaf)
 (Table.node 61351 [2853049601]
 Table.leaf
 Table.leaf))))
def tablePart267 : Table :=
(Table.node 60917 [311948416]
 tablePart265
 tablePart266)
def tablePart268 : Table :=
(Table.node 60539 [68649906]
 tablePart264
 tablePart267)
def tablePart269 : Table :=
(Table.node 59601 [1000793]
 tablePart261
 tablePart268)
def tablePart270 : Table :=
(Table.node 61582 [598071449]
 (Table.node 61498 [2097860817]
 (Table.node 61435 [63827193]
 (Table.node 61421 [244418394]
 (Table.node 61393 [62180065]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 61470 [1079138098]
 Table.leaf
 Table.leaf))
 (Table.node 61533 [188770529]
 (Table.node 61519 [38885689]
 Table.leaf
 Table.leaf)
 (Table.node 61575 [532171]
 Table.leaf
 Table.leaf)))
 (Table.node 61757 [457951665]
 (Table.node 61659 [767839033, 1979270786]
 (Table.node 61638 [532234]
 Table.leaf
 Table.leaf)
 (Table.node 61743 [1291730114]
 Table.leaf
 Table.leaf))
 (Table.node 61806 [1291730177]
 (Table.node 61764 [611601266]
 Table.leaf
 Table.leaf)
 (Table.node 61848 [65004096, 260772032]
 Table.leaf
 Table.leaf))))
def tablePart271 : Table :=
(Table.node 62268 [1431262353]
 (Table.node 62072 [5826873, 1877857761]
 (Table.node 61995 [24415338]
 (Table.node 61967 [2203627737]
 (Table.node 61890 [3237644721]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 62009 [5826810, 1405379314]
 Table.leaf
 Table.leaf))
 (Table.node 62177 [1382673225, 1529616826]
 (Table.node 62121 [451951930]
 Table.leaf
 Table.leaf)
 (Table.node 62184 [1325495818]
 Table.leaf
 Table.leaf)))
 (Table.node 62345 [62345]
 (Table.node 62282 [62282, 822664090]
 (Table.node 62275 [1184787705]
 Table.leaf
 Table.leaf)
 (Table.node 62303 [532899]
 Table.leaf
 Table.leaf))
 (Table.node 62415 [34062976]
 (Table.node 62401 [1196435082]
 Table.leaf
 Table.leaf)
 (Table.node 62422 [729015626]
 Table.leaf
 Table.leaf))))
def tablePart272 : Table :=
(Table.node 61869 [388421218]
 tablePart270
 tablePart271)
def tablePart273 : Table :=
(Table.node 62653 [124770593, 311126609]
 (Table.node 62548 [1086904010]
 (Table.node 62499 [998549562]
 (Table.node 62492 [1245024210]
 (Table.node 62485 [629366986, 729015689]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 62527 [1596677106]
 Table.leaf
 Table.leaf))
 (Table.node 62590 [124770530]
 (Table.node 62555 [763016320]
 Table.leaf
 Table.leaf)
 (Table.node 62625 [535718522]
 Table.leaf
 Table.leaf)))
 (Table.node 62772 [900665867]
 (Table.node 62737 [5827538]
 (Table.node 62716 [390422098]
 Table.leaf
 Table.leaf)
 (Table.node 62751 [47592947]
 Table.leaf
 Table.leaf))
 (Table.node 62842 [1211259297]
 (Table.node 62814 [309009088]
 Table.leaf
 Table.leaf)
 (Table.node 62849 [2062882]
 Table.leaf
 Table.leaf))))
def tablePart274 : Table :=
(Table.node 63066 [1025021154]
 (Table.node 62989 [69358250]
 (Table.node 62954 [1037962432]
 (Table.node 62905 [1004097]
 (Table.node 62898 [1545382513]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 62968 [1004160, 1077727808]
 Table.leaf
 Table.leaf))
 (Table.node 63024 [2139627738]
 (Table.node 63010 [63010]
 Table.leaf
 Table.leaf)
 (Table.node 63038 [2274335857]
 Table.leaf
 Table.leaf)))
 (Table.node 63178 [387951931]
 (Table.node 63094 [1766915776]
 (Table.node 63087 [2139627801]
 Table.leaf
 Table.leaf)
 (Table.node 63150 [440070410, 729016354]
 Table.leaf
 Table.leaf))
 (Table.node 63206 [1601383745]
 (Table.node 63192 [891489665]
 Table.leaf
 Table.leaf)
 (Table.node 63227 [91123553]
 Table.leaf
 Table.leaf))))
def tablePart275 : Table :=
(Table.node 62856 [602661034]
 tablePart273
 tablePart274)
def tablePart276 : Table :=
(Table.node 62471 [1291730842]
 tablePart272
 tablePart275)
def tablePart277 : Table :=
(Table.node 63409 [950784978]
 (Table.node 63339 [4381076801]
 (Table.node 63318 [124771258]
 (Table.node 63297 [2147745792]
 (Table.node 63248 [38769769]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 63332 [1120787706]
 Table.leaf
 Table.leaf))
 (Table.node 63381 [1590207265]
 (Table.node 63367 [999021026]
 Table.leaf
 Table.leaf)
 (Table.node 63395 [1120787769]
 Table.leaf
 Table.leaf)))
 (Table.node 63479 [595132121, 619603113]
 (Table.node 63451 [192890162]
 (Table.node 63423 [1591854393]
 Table.leaf
 Table.leaf)
 (Table.node 63472 [775840978]
 Table.leaf
 Table.leaf))
 (Table.node 63521 [1961507649]
 (Table.node 63493 [153124842]
 Table.leaf
 Table.leaf)
 (Table.node 63556 [934549563]
 Table.leaf
 Table.leaf))))
def tablePart278 : Table :=
(Table.node 63871 [1303026546]
 (Table.node 63745 [1775269506]
 (Table.node 63710 [247126610]
 (Table.node 63633 [1004825]
 (Table.node 63619 [934549626, 1324085465]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 63724 [220067354]
 Table.leaf
 Table.leaf))
 (Table.node 63773 [247126673]
 (Table.node 63752 [2139628466]
 Table.leaf
 Table.leaf)
 (Table.node 63794 [457483106]
 Table.leaf
 Table.leaf)))
 (Table.node 64046 [5358251, 435247697]
 (Table.node 63906 [387952659, 1238554929]
 (Table.node 63885 [64535537]
 Table.leaf
 Table.leaf)
 (Table.node 64039 [292186506]
 Table.leaf
 Table.leaf))
 (Table.node 64074 [1679150602]
 (Table.node 64060 [426188738, 1120788434]
 Table.leaf
 Table.leaf)
 (Table.node 64109 [5358314]
 Table.leaf
 Table.leaf))))
def tablePart279 : Table :=
(Table.node 63584 [7828418]
 tablePart277
 tablePart278)
def tablePart280 : Table :=
(Table.node 64410 [595838946]
 (Table.node 64326 [12652769, 259127424]
 (Table.node 64235 [616427346]
 (Table.node 64172 [130419264]
 (Table.node 64165 [65594658]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 64284 [27123554, 934550291]
 Table.leaf
 Table.leaf))
 (Table.node 64347 [27123617]
 (Table.node 64340 [393247298]
 Table.leaf
 Table.leaf)
 (Table.node 64389 [148302129]
 Table.leaf
 Table.leaf)))
 (Table.node 64480 [3005705]
 (Table.node 64431 [205479585]
 (Table.node 64424 [933962186]
 Table.leaf
 Table.leaf)
 (Table.node 64438 [247127338]
 Table.leaf
 Table.leaf))
 (Table.node 64550 [308187281]
 (Table.node 64487 [198067754]
 Table.leaf
 Table.leaf)
 (Table.node 64578 [66771561]
 Table.leaf
 Table.leaf))))
def tablePart281 : Table :=
(Table.node 64865 [1074788480]
 (Table.node 64746 [488543394]
 (Table.node 64690 [1037140625]
 (Table.node 64634 [206185682]
 (Table.node 64620 [215244641]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 64697 [148067139]
 Table.leaf
 Table.leaf))
 (Table.node 64767 [384306401]
 (Table.node 64753 [1116436114]
 Table.leaf
 Table.leaf)
 (Table.node 64774 [5358979]
 Table.leaf
 Table.leaf)))
 (Table.node 64970 [617604571]
 (Table.node 64921 [512191018]
 (Table.node 64886 [1594323]
 Table.leaf
 Table.leaf)
 (Table.node 64942 [535538, 1296556922]
 Table.leaf
 Table.leaf))
 (Table.node 65012 [27124282]
 (Table.node 65005 [535601, 1077259249, 1803741824]
 Table.leaf
 Table.leaf)
 (Table.node 65082 [456307904]
 Table.leaf
 Table.leaf))))
def tablePart282 : Table :=
(Table.node 64613 [72183450, 387482770]
 tablePart280
 tablePart281)
def tablePart283 : Table :=
(Table.node 64130 [1052316786]
 tablePart279
 tablePart282)
def tablePart284 : Table :=
(Table.node 63241 [387951994]
 tablePart276
 tablePart283)
def tablePart285 : Table :=
(Table.node 61365 [793015625]
 tablePart269
 tablePart284)
def tablePart286 : Table :=
(Table.node 65285 [764783785]
 (Table.node 65229 [891021106, 1617503681]
 (Table.node 65145 [35830441]
 (Table.node 65131 [611604633]
 (Table.node 65124 [88184225]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 65208 [10653618]
 Table.leaf
 Table.leaf))
 (Table.node 65243 [1600915186]
 (Table.node 65236 [388424585]
 Table.leaf
 Table.leaf)
 (Table.node 65264 [817137569]
 Table.leaf
 Table.leaf)))
 (Table.node 65481 [4889090]
 (Table.node 65355 [28183466, 34536512, 2381987009, 2527048226]
 (Table.node 65320 [268540338]
 Table.leaf
 Table.leaf)
 (Table.node 65467 [224657408]
 Table.leaf
 Table.leaf))
 (Table.node 65509 [775372419, 1569620818]
 (Table.node 65502 [1626798225]
 Table.leaf
 Table.leaf)
 (Table.node 65579 [2195748866]
 Table.leaf
 Table.leaf))))
def tablePart287 : Table :=
(Table.node 65810 [226775433, 973140689]
 (Table.node 65698 [2771625]
 (Table.node 65663 [1508208194]
 (Table.node 65635 [2771562]
 (Table.node 65621 [733842434]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 65670 [536266, 244187345]
 Table.leaf
 Table.leaf))
 (Table.node 65747 [973140626]
 (Table.node 65726 [1440560082]
 Table.leaf
 Table.leaf)
 (Table.node 65789 [129597338]
 Table.leaf
 Table.leaf)))
 (Table.node 65887 [320306465, 1321970051]
 (Table.node 65838 [360071778, 1291734209]
 (Table.node 65824 [320306402]
 Table.leaf
 Table.leaf)
 (Table.node 65873 [2077394266]
 Table.leaf
 Table.leaf))
 (Table.node 65936 [1341499834]
 (Table.node 65894 [48537282, 2766582129]
 Table.leaf
 Table.leaf)
 (Table.node 65971 [1732565145]
 Table.leaf
 Table.leaf))))
def tablePart288 : Table :=
(Table.node 65607 [244187282]
 tablePart286
 tablePart287)
def tablePart289 : Table :=
(Table.node 66195 [1546327002]
 (Table.node 66146 [1291499219]
 (Table.node 66104 [5830905]
 (Table.node 66083 [1349617762]
 (Table.node 66076 [291717947, 305482880, 1406795169]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 66118 [2580343986]
 Table.leaf
 Table.leaf))
 (Table.node 66160 [1658446464]
 (Table.node 66153 [1593621858]
 Table.leaf
 Table.leaf)
 (Table.node 66181 [24184226]
 Table.leaf
 Table.leaf)))
 (Table.node 66321 [753137570]
 (Table.node 66244 [24184289]
 (Table.node 66223 [2144454546]
 Table.leaf
 Table.leaf)
 (Table.node 66300 [1220557026]
 Table.leaf
 Table.leaf))
 (Table.node 66335 [244188010]
 (Table.node 66328 [202540257]
 Table.leaf
 Table.leaf)
 (Table.node 66363 [2772290, 12184210]
 Table.leaf
 Table.leaf))))
def tablePart290 : Table :=
(Table.node 66615 [66303002, 414544042]
 (Table.node 66517 [729019721]
 (Table.node 66468 [931493601]
 (Table.node 66447 [595370387]
 (Table.node 66384 [195128426, 753137633]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 66475 [973141354]
 Table.leaf
 Table.leaf))
 (Table.node 66531 [1125614514]
 (Table.node 66524 [924081770]
 Table.leaf
 Table.leaf)
 (Table.node 66552 [320307130]
 Table.leaf
 Table.leaf)))
 (Table.node 66776 [437015162]
 (Table.node 66685 [124774625]
 (Table.node 66650 [71714891]
 Table.leaf
 Table.leaf)
 (Table.node 66755 [939376371]
 Table.leaf
 Table.leaf))
 (Table.node 66895 [296071779]
 (Table.node 66790 [255365120]
 Table.leaf
 Table.leaf)
 (Table.node 66902 [1074319921]
 Table.leaf
 Table.leaf))))
def tablePart291 : Table :=
(Table.node 66377 [66377, 392778739]
 tablePart289
 tablePart290)
def tablePart292 : Table :=
(Table.node 66041 [634547098]
 tablePart288
 tablePart291)
def tablePart293 : Table :=
(Table.node 67126 [888081778]
 (Table.node 67049 [753138298]
 (Table.node 67028 [1668565146]
 (Table.node 67000 [1008192]
 (Table.node 66958 [296071842]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 67042 [1803273265]
 Table.leaf
 Table.leaf))
 (Table.node 67105 [1498562418]
 (Table.node 67091 [1668565209]
 Table.leaf
 Table.leaf)
 (Table.node 67119 [150069594, 2139631833]
 Table.leaf
 Table.leaf)))
 (Table.node 67266 [1617035122]
 (Table.node 67245 [10185059]
 (Table.node 67210 [4773170]
 Table.leaf
 Table.leaf)
 (Table.node 67252 [1482327003]
 Table.leaf
 Table.leaf))
 (Table.node 67287 [1503503858]
 (Table.node 67273 [387956026]
 Table.leaf
 Table.leaf)
 (Table.node 67315 [1482327066]
 Table.leaf
 Table.leaf))))
def tablePart294 : Table :=
(Table.node 67623 [296072507]
 (Table.node 67455 [1752684608]
 (Table.node 67406 [325955136]
 (Table.node 67385 [1119144673]
 (Table.node 67350 [217012106]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 67427 [1120791801]
 Table.leaf
 Table.leaf))
 (Table.node 67567 [3723776066]
 (Table.node 67483 [31950362]
 Table.leaf
 Table.leaf)
 (Table.node 67609 [932906530]
 Table.leaf
 Table.leaf)))
 (Table.node 67756 [1668565874]
 (Table.node 67672 [2303003]
 (Table.node 67651 [934553658]
 Table.leaf
 Table.leaf)
 (Table.node 67735 [2303066, 839963946]
 Table.leaf
 Table.leaf))
 (Table.node 67833 [1338560506]
 (Table.node 67805 [247130705]
 Table.leaf
 Table.leaf)
 (Table.node 67847 [191365121]
 Table.leaf
 Table.leaf))))
def tablePart295 : Table :=
(Table.node 67343 [1556210666, 3910014209]
 tablePart293
 tablePart294)
def tablePart296 : Table :=
(Table.node 68113 [305014321]
 (Table.node 67980 [1482327731]
 (Table.node 67966 [390192050]
 (Table.node 67938 [631607770]
 (Table.node 67910 [191365184]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 67973 [2067513850]
 Table.leaf
 Table.leaf))
 (Table.node 68078 [1360561114]
 (Table.node 68022 [392192139]
 Table.leaf
 Table.leaf)
 (Table.node 68085 [71010432]
 Table.leaf
 Table.leaf)))
 (Table.node 68190 [17362593]
 (Table.node 68155 [707726890]
 (Table.node 68141 [5362346]
 Table.leaf
 Table.leaf)
 (Table.node 68183 [745845194]
 Table.leaf
 Table.leaf))
 (Table.node 68288 [225130825]
 (Table.node 68281 [429251833]
 Table.leaf
 Table.leaf)
 (Table.node 68309 [619960890]
 Table.leaf
 Table.leaf))))
def tablePart297 : Table :=
(Table.node 68652 [1140558058]
 (Table.node 68512 [411604714]
 (Table.node 68400 [2303731]
 (Table.node 68379 [27127649]
 (Table.node 68344 [1439503859]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 68407 [1439503922]
 Table.leaf
 Table.leaf))
 (Table.node 68575 [191365849]
 (Table.node 68568 [1293501674]
 Table.leaf
 Table.leaf)
 (Table.node 68596 [172189083]
 Table.leaf
 Table.leaf)))
 (Table.node 68834 [7598370]
 (Table.node 68736 [2646935938]
 (Table.node 68680 [272308466]
 Table.leaf
 Table.leaf)
 (Table.node 68806 [249014090]
 Table.leaf
 Table.leaf))
 (Table.node 68946 [144777216, 977967434]
 (Table.node 68883 [105482387]
 Table.leaf
 Table.leaf)
 (Table.node 69002 [97835321]
 Table.leaf
 Table.leaf))))
def tablePart298 : Table :=
(Table.node 68316 [651843776]
 tablePart296
 tablePart297)
def tablePart299 : Table :=
(Table.node 67861 [613372098]
 tablePart295
 tablePart298)
def tablePart300 : Table :=
(Table.node 66909 [24184954, 251953418]
 tablePart292
 tablePart299)
def tablePart301 : Table :=
(Table.node 69254 [52305410]
 (Table.node 69135 [470900433]
 (Table.node 69072 [1439504587]
 (Table.node 69044 [422311305]
 (Table.node 69037 [539633]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 69107 [1833842]
 Table.leaf
 Table.leaf))
 (Table.node 69226 [36540416, 683492267]
 (Table.node 69142 [224425785]
 Table.leaf
 Table.leaf)
 (Table.node 69247 [730787186]
 Table.leaf
 Table.leaf)))
 (Table.node 69380 [29011034]
 (Table.node 69317 [539913]
 (Table.node 69310 [501018752]
 Table.leaf
 Table.leaf)
 (Table.node 69359 [2055985634]
 Table.leaf
 Table.leaf))
 (Table.node 69415 [99012224, 126542090]
 (Table.node 69394 [1853982336]
 Table.leaf
 Table.leaf)
 (Table.node 69443 [3280711808]
 Table.leaf
 Table.leaf))))
def tablePart302 : Table :=
(Table.node 69835 [117365888]
 (Table.node 69709 [250897377]
 (Table.node 69632 [1889277274]
 (Table.node 69583 [1869747491]
 (Table.node 69520 [757964378]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 69702 [244191377]
 Table.leaf
 Table.leaf))
 (Table.node 69772 [839495387]
 (Table.node 69730 [2775657]
 Table.leaf
 Table.leaf)
 (Table.node 69793 [2582935939]
 Table.leaf
 Table.leaf)))
 (Table.node 69898 [2295519537]
 (Table.node 69849 [2141399298]
 (Table.node 69842 [973144721]
 Table.leaf
 Table.leaf)
 (Table.node 69856 [2582936002]
 Table.leaf
 Table.leaf))
 (Table.node 69982 [68071104]
 (Table.node 69919 [320310497]
 Table.leaf
 Table.leaf)
 (Table.node 70003 [80777217, 389723491]
 Table.leaf
 Table.leaf))))
def tablePart303 : Table :=
(Table.node 69471 [1535624219]
 tablePart301
 tablePart302)
def tablePart304 : Table :=
(Table.node 70199 [160425786]
 (Table.node 70122 [797024448, 2109281394]
 (Table.node 70087 [14423265]
 (Table.node 70080 [742905866]
 (Table.node 70066 [80777280]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 70094 [300898587]
 Table.leaf
 Table.leaf))
 (Table.node 70164 [1187383872]
 (Table.node 70157 [1122559266]
 Table.leaf
 Table.leaf)
 (Table.node 70178 [578785609]
 Table.leaf
 Table.leaf)))
 (Table.node 70276 [24188321]
 (Table.node 70227 [743376609, 1673391954]
 (Table.node 70220 [1471859210]
 Table.leaf
 Table.leaf)
 (Table.node 70262 [160425849]
 Table.leaf
 Table.leaf))
 (Table.node 70381 [936321123]
 (Table.node 70346 [619492331, 1923043251]
 Table.leaf
 Table.leaf)
 (Table.node 70388 [1001145729]
 Table.leaf
 Table.leaf))))
def tablePart305 : Table :=
(Table.node 70773 [278193009]
 (Table.node 70549 [67248128]
 (Table.node 70521 [2582936667]
 (Table.node 70472 [35012225]
 (Table.node 70451 [1487153811]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 70535 [35012288, 248898170]
 Table.leaf
 Table.leaf))
 (Table.node 70675 [1826924347]
 (Table.node 70668 [1800335666]
 Table.leaf
 Table.leaf)
 (Table.node 70731 [80777945]
 Table.leaf
 Table.leaf)))
 (Table.node 70990 [296075874, 1625862521]
 (Table.node 70927 [160426514]
 (Table.node 70871 [7129811]
 Table.leaf
 Table.leaf)
 (Table.node 70934 [1672804416]
 Table.leaf
 Table.leaf))
 (Table.node 71046 [196191929]
 (Table.node 71025 [18777216]
 Table.leaf
 Table.leaf)
 (Table.node 71060 [16777218]
 Table.leaf
 Table.leaf))))
def tablePart306 : Table :=
(Table.node 70416 [753141665]
 tablePart304
 tablePart305)
def tablePart307 : Table :=
(Table.node 70045 [1315621163]
 tablePart303
 tablePart306)
def tablePart308 : Table :=
(Table.node 71459 [1281622016]
 (Table.node 71242 [1580332610]
 (Table.node 71200 [35012953]
 (Table.node 71186 [16777344]
 (Table.node 71123 [16777281, 33601088, 1668569241]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 71214 [1564567616]
 Table.leaf
 Table.leaf))
 (Table.node 71347 [500550193, 636317139, 1085148074, 1482331098, 3438951617]
 (Table.node 71263 [762554432]
 Table.leaf
 Table.leaf)
 (Table.node 71452 [98543665]
 Table.leaf
 Table.leaf)))
 (Table.node 71606 [3248129]
 (Table.node 71543 [1444330667]
 (Table.node 71529 [1886337946]
 Table.leaf
 Table.leaf)
 (Table.node 71571 [898909931, 3252713474]
 Table.leaf
 Table.leaf))
 (Table.node 71669 [3248192, 2615291290]
 (Table.node 71613 [469255825]
 Table.leaf
 Table.leaf)
 (Table.node 71683 [1095383873]
 Table.leaf
 Table.leaf))))
def tablePart309 : Table :=
(Table.node 71956 [182310257]
 (Table.node 71872 [116897329, 843379904]
 (Table.node 71795 [3066475331]
 (Table.node 71788 [16777946]
 (Table.node 71767 [2307098]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 71851 [16778009]
 Table.leaf
 Table.leaf))
 (Table.node 71935 [48308025]
 (Table.node 71921 [416314083]
 Table.leaf
 Table.leaf)
 (Table.node 71942 [191369216]
 Table.leaf
 Table.leaf)))
 (Table.node 72040 [241134841]
 (Table.node 71984 [11483937]
 (Table.node 71977 [977029273]
 Table.leaf
 Table.leaf)
 (Table.node 71991 [1608804417]
 Table.leaf
 Table.leaf))
 (Table.node 72054 [1608804480]
 (Table.node 72047 [37013833]
 Table.leaf
 Table.leaf)
 (Table.node 72124 [740437281, 2970356427]
 Table.leaf
 Table.leaf))))
def tablePart310 : Table :=
(Table.node 71732 [114426560]
 tablePart308
 tablePart309)
def tablePart311 : Table :=
(Table.node 72439 [1439507954]
 (Table.node 72334 [3248857, 468197705]
 (Table.node 72264 [1469390625]
 (Table.node 72250 [191134226]
 (Table.node 72222 [1421625089]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 72278 [617847177]
 Table.leaf
 Table.leaf))
 (Table.node 72376 [419961657, 1303858594]
 (Table.node 72369 [666436305]
 Table.leaf
 Table.leaf)
 (Table.node 72432 [245958842]
 Table.leaf
 Table.leaf)))
 (Table.node 72509 [34543666]
 (Table.node 72460 [4543122]
 (Table.node 72446 [64308800]
 Table.leaf
 Table.leaf)
 (Table.node 72495 [196311027]
 Table.leaf
 Table.leaf))
 (Table.node 72530 [547846274]
 (Table.node 72516 [16778674]
 Table.leaf
 Table.leaf)
 (Table.node 72572 [34543729, 974912186]
 Table.leaf
 Table.leaf))))
def tablePart312 : Table :=
(Table.node 72838 [772203225]
 (Table.node 72719 [1608805145]
 (Table.node 72649 [322077962]
 (Table.node 72642 [244664913]
 (Table.node 72586 [793262144]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 72698 [645612761]
 Table.leaf
 Table.leaf))
 (Table.node 72796 [1779749219]
 (Table.node 72761 [1806220209]
 Table.leaf
 Table.leaf)
 (Table.node 72803 [422432713]
 Table.leaf
 Table.leaf)))
 (Table.node 73006 [25955786]
 (Table.node 72964 [63838722, 159957955]
 (Table.node 72943 [446433249]
 Table.leaf
 Table.leaf)
 (Table.node 72992 [2587762747]
 Table.leaf
 Table.leaf))
 (Table.node 73048 [1544804418]
 (Table.node 73013 [1546804416]
 Table.leaf
 Table.leaf)
 (Table.node 73062 [18308657]
 Table.leaf
 Table.leaf))))
def tablePart313 : Table :=
(Table.node 72579 [653259827]
 tablePart311
 tablePart312)
def tablePart314 : Table :=
(Table.node 72187 [249252769]
 tablePart310
 tablePart313)
def tablePart315 : Table :=
(Table.node 71109 [28895114]
 tablePart307
 tablePart314)
def tablePart316 : Table :=
(Table.node 69023 [325133210]
 tablePart300
 tablePart315)
def tablePart317 : Table :=
(Table.node 65089 [888550337]
 tablePart285
 tablePart316)
def tablePart318 : Table :=
(Table.node 73377 [65015625]
 (Table.node 73216 [24661857]
 (Table.node 73174 [1544804544]
 (Table.node 73146 [754909130]
 (Table.node 73111 [1544804481, 1561628288]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 73202 [85604025, 3092594816]
 Table.leaf
 Table.leaf))
 (Table.node 73251 [2290581632]
 (Table.node 73237 [34544394]
 Table.leaf
 Table.leaf)
 (Table.node 73370 [1559746163]
 Table.leaf
 Table.leaf)))
 (Table.node 73433 [355961658]
 (Table.node 73398 [165252594, 1382919744]
 (Table.node 73391 [403138865, 404197706]
 Table.leaf
 Table.leaf)
 (Table.node 73405 [1325742337]
 Table.leaf
 Table.leaf))
 (Table.node 73454 [404197769]
 (Table.node 73447 [2809649216]
 Table.leaf
 Table.leaf)
 (Table.node 73496 [355961721]
 Table.leaf
 Table.leaf))))
def tablePart319 : Table :=
(Table.node 73839 [1544805209]
 (Table.node 73706 [729262208]
 (Table.node 73643 [729262145]
 (Table.node 73622 [1196681601]
 (Table.node 73566 [308864]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 73671 [39839033, 2623411073]
 Table.leaf
 Table.leaf))
 (Table.node 73769 [113958001]
 (Table.node 73720 [297843339]
 Table.leaf
 Table.leaf)
 (Table.node 73776 [1544805146]
 Table.leaf
 Table.leaf)))
 (Table.node 73909 [842911345]
 (Table.node 73888 [2582940034]
 (Table.node 73853 [1670336706]
 Table.leaf
 Table.leaf)
 (Table.node 73895 [708203226]
 Table.leaf
 Table.leaf))
 (Table.node 73944 [34074505, 1339743107]
 (Table.node 73937 [86781250, 238195513, 390668617]
 Table.leaf
 Table.leaf)
 (Table.node 73958 [708203289]
 Table.leaf
 Table.leaf))))
def tablePart320 : Table :=
(Table.node 73503 [308801]
 tablePart318
 tablePart319)
def tablePart321 : Table :=
(Table.node 74252 [158782753]
 (Table.node 74119 [404198434]
 (Table.node 74084 [763027849]
 (Table.node 74077 [967148857, 1484098563]
 (Table.node 74007 [473728881]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 74098 [80781312]
 Table.leaf
 Table.leaf))
 (Table.node 74210 [2949652289]
 (Table.node 74161 [355962386]
 Table.leaf
 Table.leaf)
 (Table.node 74231 [309529]
 Table.leaf
 Table.leaf)))
 (Table.node 74371 [729262873]
 (Table.node 74294 [160429881]
 (Table.node 74259 [21604026]
 Table.leaf
 Table.leaf)
 (Table.node 74322 [21604089, 1996224905]
 Table.leaf
 Table.leaf))
 (Table.node 74434 [1015626]
 (Table.node 74413 [1303390035]
 Table.leaf
 Table.leaf)
 (Table.node 74448 [339138866]
 Table.leaf
 Table.leaf))))
def tablePart322 : Table :=
(Table.node 74896 [1143034931]
 (Table.node 74672 [193136681, 1329273074]
 (Table.node 74567 [35016320]
 (Table.node 74511 [339138929]
 (Table.node 74504 [1544805874]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 74623 [708203954]
 Table.leaf
 Table.leaf))
 (Table.node 74805 [8074937]
 (Table.node 74686 [2173639961]
 Table.leaf
 Table.leaf)
 (Table.node 74840 [421964154, 1546570945]
 Table.leaf
 Table.leaf)))
 (Table.node 74987 [21604754]
 (Table.node 74952 [1591865922]
 (Table.node 74938 [1201741824]
 Table.leaf
 Table.leaf)
 (Table.node 74966 [309962432]
 Table.leaf
 Table.leaf))
 (Table.node 75050 [1546335857]
 (Table.node 74994 [22781251, 1154799929]
 Table.leaf
 Table.leaf)
 (Table.node 75057 [22781314]
 Table.leaf
 Table.leaf))))
def tablePart323 : Table :=
(Table.node 74497 [1015689, 4074563]
 tablePart321
 tablePart322)
def tablePart324 : Table :=
(Table.node 73972 [47839466]
 tablePart320
 tablePart323)
def tablePart325 : Table :=
(Table.node 75246 [1109270018]
 (Table.node 75176 [339139594]
 (Table.node 75162 [1016354, 1015503681]
 (Table.node 75155 [16781313]
 (Table.node 75106 [312433201, 1038915776]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 75169 [1441275419]
 Table.leaf
 Table.leaf))
 (Table.node 75218 [16781376, 968561786, 1093505024]
 (Table.node 75190 [1613631225]
 Table.leaf
 Table.leaf)
 (Table.node 75239 [3818608832]
 Table.leaf
 Table.leaf)))
 (Table.node 75442 [907266881, 1932224969]
 (Table.node 75379 [1932224906]
 (Table.node 75372 [281138833]
 Table.leaf
 Table.leaf)
 (Table.node 75414 [64547066]
 Table.leaf
 Table.leaf))
 (Table.node 75470 [923031875]
 (Table.node 75456 [1617160961]
 Table.leaf
 Table.leaf)
 (Table.node 75575 [435259226]
 Table.leaf
 Table.leaf))))
def tablePart326 : Table :=
(Table.node 75883 [16782041]
 (Table.node 75736 [788912281]
 (Table.node 75708 [39370474]
 (Table.node 75701 [3252224]
 (Table.node 75631 [596085465]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 75722 [22781979, 791618194]
 Table.leaf
 Table.leaf))
 (Table.node 75799 [53017849]
 (Table.node 75764 [743382146]
 Table.leaf
 Table.leaf)
 (Table.node 75834 [387729289]
 Table.leaf
 Table.leaf)))
 (Table.node 75960 [1482571009]
 (Table.node 75918 [148313658]
 (Table.node 75897 [1482570946]
 Table.leaf
 Table.leaf)
 (Table.node 75946 [61135777]
 Table.leaf
 Table.leaf))
 (Table.node 75995 [1137741825, 2001756081]
 (Table.node 75974 [1116682633]
 Table.leaf
 Table.leaf)
 (Table.node 76009 [3017234]
 Table.leaf
 Table.leaf))))
def tablePart327 : Table :=
(Table.node 75603 [861972177]
 tablePart325
 tablePart326)
def tablePart328 : Table :=
(Table.node 76275 [1201037267]
 (Table.node 76177 [641969121]
 (Table.node 76107 [1932225634]
 (Table.node 76086 [1608808512]
 (Table.node 76072 [967739097]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 76149 [215256170]
 Table.leaf
 Table.leaf))
 (Table.node 76226 [1095623714]
 (Table.node 76219 [951503682]
 Table.leaf
 Table.leaf)
 (Table.node 76247 [1549631226]
 Table.leaf
 Table.leaf)))
 (Table.node 76471 [547067]
 (Table.node 76289 [307963722]
 (Table.node 76282 [951503745]
 Table.leaf
 Table.leaf)
 (Table.node 76310 [1549631289]
 Table.leaf
 Table.leaf))
 (Table.node 76534 [547130]
 (Table.node 76492 [141137643]
 Table.leaf
 Table.leaf)
 (Table.node 76576 [28429985]
 Table.leaf
 Table.leaf))))
def tablePart329 : Table :=
(Table.node 76779 [726559354]
 (Table.node 76660 [611616162]
 (Table.node 76625 [1482571674]
 (Table.node 76618 [2584707499]
 (Table.node 76604 [34547761]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 76632 [360788466]
 Table.leaf
 Table.leaf))
 (Table.node 76723 [1137742553]
 (Table.node 76702 [5135609, 309140625]
 Table.leaf
 Table.leaf)
 (Table.node 76765 [388436114, 1335157617]
 Table.leaf
 Table.leaf)))
 (Table.node 76947 [951504410]
 (Table.node 76842 [734088953]
 (Table.node 76828 [82548777]
 Table.leaf
 Table.leaf)
 (Table.node 76863 [87960666]
 Table.leaf
 Table.leaf))
 (Table.node 76989 [1148919474]
 (Table.node 76975 [1549631954]
 Table.leaf
 Table.leaf)
 (Table.node 77003 [309493873]
 Table.leaf
 Table.leaf))))
def tablePart330 : Table :=
(Table.node 76590 [409024514]
 tablePart328
 tablePart329)
def tablePart331 : Table :=
(Table.node 76058 [1137741888]
 tablePart327
 tablePart330)
def tablePart332 : Table :=
(Table.node 75099 [17840098, 3089655488]
 tablePart324
 tablePart331)
def tablePart333 : Table :=
(Table.node 77150 [215021873]
 (Table.node 77094 [713030034]
 (Table.node 77052 [1073741826]
 (Table.node 77031 [227021952]
 (Table.node 77024 [162197346]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 77087 [1545867298]
 Table.leaf
 Table.leaf))
 (Table.node 77129 [903739098]
 (Table.node 77115 [1073741889, 1090565696]
 Table.leaf
 Table.leaf)
 (Table.node 77143 [1038447217, 1544808513]
 Table.leaf
 Table.leaf)))
 (Table.node 77206 [1544808576, 2621532224]
 (Table.node 77192 [903739161]
 (Table.node 77178 [1073741952]
 Table.leaf
 Table.leaf)
 (Table.node 77199 [547795]
 Table.leaf
 Table.leaf))
 (Table.node 77255 [1819519040]
 (Table.node 77241 [889503681]
 Table.leaf
 Table.leaf)
 (Table.node 77269 [278199505]
 Table.leaf
 Table.leaf))))
def tablePart334 : Table :=
(Table.node 77451 [2338586624]
 (Table.node 77402 [887503809]
 (Table.node 77339 [887503746, 904327553]
 (Table.node 77325 [410201739]
 (Table.node 77297 [36783785]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 77367 [1291745738]
 Table.leaf
 Table.leaf))
 (Table.node 77430 [2435294081]
 (Table.node 77409 [1007152849]
 Table.leaf
 Table.leaf)
 (Table.node 77444 [3145188161]
 Table.leaf
 Table.leaf)))
 (Table.node 77528 [355965753]
 (Table.node 77479 [1633280897]
 (Table.node 77458 [26430834]
 Table.leaf
 Table.leaf)
 (Table.node 77486 [354318625, 404201801]
 Table.leaf
 Table.leaf))
 (Table.node 77633 [5842434, 785972953]
 (Table.node 77598 [312896]
 Table.leaf
 Table.leaf)
 (Table.node 77647 [343965674]
 Table.leaf
 Table.leaf))))
def tablePart335 : Table :=
(Table.node 77276 [89137569, 887503683]
 tablePart333
 tablePart334)
def tablePart336 : Table :=
(Table.node 77836 [779031865]
 (Table.node 77759 [245140626]
 (Table.node 77710 [2319645394]
 (Table.node 77696 [50078521]
 (Table.node 77675 [2152348481]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 77738 [729266240]
 Table.leaf
 Table.leaf))
 (Table.node 77780 [1073742554]
 (Table.node 77773 [1514926297]
 Table.leaf
 Table.leaf)
 (Table.node 77822 [245140689]
 Table.leaf
 Table.leaf)))
 (Table.node 77885 [18548778]
 (Table.node 77857 [903739826]
 (Table.node 77843 [58196449, 1073742617]
 Table.leaf
 Table.leaf)
 (Table.node 77871 [1544809241]
 Table.leaf
 Table.leaf))
 (Table.node 77906 [77906]
 (Table.node 77899 [1966110338]
 Table.leaf
 Table.leaf)
 (Table.node 77948 [18548841]
 Table.leaf
 Table.leaf))))
def tablePart337 : Table :=
(Table.node 78270 [151021937]
 (Table.node 78193 [27608059]
 (Table.node 78046 [729031250]
 (Table.node 78004 [887504411]
 (Table.node 77990 [708207321]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 78067 [887504474]
 Table.leaf
 Table.leaf))
 (Table.node 78214 [124786154, 2478589697]
 (Table.node 78207 [151021874]
 Table.leaf
 Table.leaf)
 (Table.node 78228 [1869991434]
 Table.leaf
 Table.leaf)))
 (Table.node 78354 [21608121]
 (Table.node 78326 [321260096, 1525162313]
 (Table.node 78277 [1835990922]
 Table.leaf
 Table.leaf)
 (Table.node 78333 [25137570]
 Table.leaf
 Table.leaf))
 (Table.node 78431 [5019689]
 (Table.node 78396 [25137633]
 Table.leaf
 Table.leaf)
 (Table.node 78438 [2292351554]
 Table.leaf
 Table.leaf))))
def tablePart338 : Table :=
(Table.node 77983 [787149793]
 tablePart336
 tablePart337)
def tablePart339 : Table :=
(Table.node 77668 [595616906]
 tablePart335
 tablePart338)
def tablePart340 : Table :=
(Table.node 78578 [1937051714]
 (Table.node 78543 [339142961]
 (Table.node 78529 [1019721]
 (Table.node 78508 [1073743282]
 (Table.node 78487 [245141354]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 78536 [196081770]
 Table.leaf
 Table.leaf))
 (Table.node 78557 [330084002]
 (Table.node 78550 [1338924170]
 Table.leaf
 Table.leaf)
 (Table.node 78564 [1556457185]
 Table.leaf
 Table.leaf)))
 (Table.node 78690 [1702577369]
 (Table.node 78613 [18549506]
 (Table.node 78599 [1358453953]
 Table.leaf
 Table.leaf)
 (Table.node 78648 [2139643362]
 Table.leaf
 Table.leaf))
 (Table.node 78739 [308672066]
 (Table.node 78732 [887505139]
 Table.leaf
 Table.leaf)
 (Table.node 78802 [387967555]
 Table.leaf
 Table.leaf))))
def tablePart341 : Table :=
(Table.node 79089 [22785346]
 (Table.node 78956 [1120803330]
 (Table.node 78914 [1516339226]
 (Table.node 78900 [679384226]
 (Table.node 78851 [1615987866]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 78935 [151022602]
 Table.leaf
 Table.leaf))
 (Table.node 79054 [1075273265]
 (Table.node 79047 [212082545]
 Table.leaf
 Table.leaf)
 (Table.node 79061 [25138298]
 Table.leaf
 Table.leaf)))
 (Table.node 79187 [941035889]
 (Table.node 79103 [2618592896]
 (Table.node 79096 [1487397754]
 Table.leaf
 Table.leaf)
 (Table.node 79180 [934565187]
 Table.leaf
 Table.leaf))
 (Table.node 79243 [392438658, 3347546240]
 (Table.node 79194 [1142568633]
 Table.leaf
 Table.leaf)
 (Table.node 79250 [16785408]
 Table.leaf
 Table.leaf))))
def tablePart342 : Table :=
(Table.node 78816 [1610575977]
 tablePart340
 tablePart341)
def tablePart343 : Table :=
(Table.node 79474 [459381170, 1932229001]
 (Table.node 79418 [956330490]
 (Table.node 79334 [36315226, 247142234]
 (Table.node 79327 [2432354753]
 (Table.node 79313 [88669010]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 79383 [1461162314]
 Table.leaf
 Table.leaf))
 (Table.node 79460 [1291159586]
 (Table.node 79446 [1461162377, 1554458034]
 Table.leaf
 Table.leaf)
 (Table.node 79467 [3161308097]
 Table.leaf
 Table.leaf)))
 (Table.node 79607 [1274924171]
 (Table.node 79509 [225377344]
 (Table.node 79495 [600795289]
 Table.leaf
 Table.leaf)
 (Table.node 79593 [47139193]
 Table.leaf
 Table.leaf))
 (Table.node 79670 [5373875, 1274924234]
 (Table.node 79656 [1294453954]
 Table.leaf
 Table.leaf)
 (Table.node 79719 [1294454017]
 Table.leaf
 Table.leaf))))
def tablePart344 : Table :=
(Table.node 79999 [1530693489]
 (Table.node 79908 [27139178]
 (Table.node 79859 [244672130]
 (Table.node 79817 [172435602]
 (Table.node 79796 [244672067]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 79873 [1505045881, 1546575978]
 Table.leaf
 Table.leaf))
 (Table.node 79985 [855741162, 1339513850]
 (Table.node 79936 [1546576041]
 Table.leaf
 Table.leaf)
 (Table.node 79992 [1482575041]
 Table.leaf
 Table.leaf)))
 (Table.node 80104 [148082546]
 (Table.node 80048 [239378114]
 (Table.node 80006 [1473516082]
 Table.leaf
 Table.leaf)
 (Table.node 80090 [632561114, 1137745920]
 Table.leaf
 Table.leaf))
 (Table.node 80167 [148082609]
 (Table.node 80111 [1461163042]
 Table.leaf
 Table.leaf)
 (Table.node 80188 [688915083]
 Table.leaf
 Table.leaf))))
def tablePart345 : Table :=
(Table.node 79733 [776092537]
 tablePart343
 tablePart344)
def tablePart346 : Table :=
(Table.node 79278 [889035122]
 tablePart342
 tablePart345)
def tablePart347 : Table :=
(Table.node 78480 [203493601]
 tablePart339
 tablePart346)
def tablePart348 : Table :=
(Table.node 77017 [1075741824]
 tablePart332
 tablePart347)
def tablePart349 : Table :=
(Table.node 80335 [1274924899]
 (Table.node 80265 [422557824]
 (Table.node 80251 [1078568634]
 (Table.node 80244 [877035890]
 (Table.node 80223 [1344455346]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 80258 [357733218]
 Table.leaf
 Table.leaf))
 (Table.node 80314 [951507777, 1078568697, 1849287296]
 (Table.node 80307 [877035953]
 Table.leaf
 Table.leaf)
 (Table.node 80328 [2080361, 908565906]
 Table.leaf
 Table.leaf)))
 (Table.node 80433 [24669074]
 (Table.node 80370 [24669011]
 (Table.node 80342 [1549635321]
 Table.leaf
 Table.leaf)
 (Table.node 80384 [1294454682]
 Table.leaf
 Table.leaf))
 (Table.node 80475 [892330491]
 (Table.node 80468 [731033705]
 Table.leaf
 Table.leaf)
 (Table.node 80496 [1355514625]
 Table.leaf
 Table.leaf))))
def tablePart350 : Table :=
(Table.node 80692 [1535870738]
 (Table.node 80573 [195613211]
 (Table.node 80559 [635738106]
 (Table.node 80538 [786432, 538442362, 892330554]
 (Table.node 80524 [244672795]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 80566 [551162]
 Table.leaf
 Table.leaf))
 (Table.node 80636 [2084467969]
 (Table.node 80601 [1546576706]
 Table.leaf
 Table.leaf)
 (Table.node 80664 [412558058]
 Table.leaf
 Table.leaf)))
 (Table.node 80958 [249967434]
 (Table.node 80832 [148083274]
 (Table.node 80720 [709974786]
 Table.leaf
 Table.leaf)
 (Table.node 80944 [446205952]
 Table.leaf
 Table.leaf))
 (Table.node 80979 [1078569362]
 (Table.node 80972 [877036618]
 Table.leaf
 Table.leaf)
 (Table.node 81084 [23375586]
 Table.leaf
 Table.leaf))))
def tablePart351 : Table :=
(Table.node 80517 [203025042]
 tablePart349
 tablePart350)
def tablePart352 : Table :=
(Table.node 81266 [1315867682]
 (Table.node 81224 [903743193]
 (Table.node 81203 [892331219]
 (Table.node 81147 [1073745921]
 (Table.node 81098 [24669739]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 81210 [1073745984, 2150469632]
 Table.leaf
 Table.leaf))
 (Table.node 81238 [1544812608]
 (Table.node 81231 [244202906]
 Table.leaf
 Table.leaf)
 (Table.node 81259 [2787186]
 Table.leaf
 Table.leaf)))
 (Table.node 81392 [597855961]
 (Table.node 81315 [888566563]
 (Table.node 81273 [340910426]
 Table.leaf
 Table.leaf)
 (Table.node 81371 [887507778, 973156250]
 Table.leaf
 Table.leaf))
 (Table.node 81434 [887507841, 1964231489]
 (Table.node 81406 [155848682]
 Table.leaf
 Table.leaf)
 (Table.node 81448 [320322026, 2674125569]
 Table.leaf
 Table.leaf))))
def tablePart353 : Table :=
(Table.node 81672 [2487887426]
 (Table.node 81560 [516795968]
 (Table.node 81546 [122436506]
 (Table.node 81539 [368911154]
 (Table.node 81532 [29964378, 1326809305]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 81553 [1291514626]
 Table.leaf
 Table.leaf))
 (Table.node 81658 [1777993346]
 (Table.node 81616 [1291514689]
 Table.leaf
 Table.leaf)
 (Table.node 81665 [114789440]
 Table.leaf
 Table.leaf)))
 (Table.node 81805 [24199850, 241379904]
 (Table.node 81714 [1848582802]
 (Table.node 81693 [2020467970]
 Table.leaf
 Table.leaf)
 (Table.node 81756 [2020468033]
 Table.leaf
 Table.leaf))
 (Table.node 81854 [245144721]
 (Table.node 81819 [24552811]
 Table.leaf
 Table.leaf)
 (Table.node 81861 [194438009]
 Table.leaf
 Table.leaf))))
def tablePart354 : Table :=
(Table.node 81455 [2616948162]
 tablePart352
 tablePart353)
def tablePart355 : Table :=
(Table.node 81091 [1074804706]
 tablePart351
 tablePart354)
def tablePart356 : Table :=
(Table.node 82085 [133143104]
 (Table.node 81987 [1681874442]
 (Table.node 81973 [2383768362]
 (Table.node 81945 [753153194]
 (Table.node 81938 [1662344659]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 81980 [18552873]
 Table.leaf
 Table.leaf))
 (Table.node 82022 [1339045291]
 (Table.node 82001 [382205953]
 Table.leaf
 Table.leaf)
 (Table.node 82064 [382206016]
 Table.leaf
 Table.leaf)))
 (Table.node 82134 [69024448]
 (Table.node 82113 [148908098]
 (Table.node 82099 [887508506]
 Table.leaf
 Table.leaf)
 (Table.node 82127 [632092555]
 Table.leaf
 Table.leaf))
 (Table.node 82232 [743859210]
 (Table.node 82204 [1933996466]
 Table.leaf
 Table.leaf)
 (Table.node 82239 [15376609]
 Table.leaf
 Table.leaf))))
def tablePart357 : Table :=
(Table.node 82575 [1264456378]
 (Table.node 82505 [1178690187]
 (Table.node 82428 [25141665]
 (Table.node 82421 [2020468698]
 (Table.node 82302 [151025969]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 82435 [535503034]
 Table.leaf
 Table.leaf))
 (Table.node 82547 [2163765306]
 (Table.node 82519 [296087403]
 Table.leaf
 Table.leaf)
 (Table.node 82568 [1085394593]
 Table.leaf
 Table.leaf)))
 (Table.node 82659 [491267234]
 (Table.node 82603 [58436507]
 (Table.node 82582 [1465989122]
 Table.leaf
 Table.leaf)
 (Table.node 82652 [1668580770]
 Table.leaf
 Table.leaf))
 (Table.node 82701 [412089499]
 (Table.node 82666 [58436570]
 Table.leaf
 Table.leaf)
 (Table.node 82722 [50789441, 1484342506]
 Table.leaf
 Table.leaf))))
def tablePart358 : Table :=
(Table.node 82281 [1291515354, 1364928330]
 tablePart356
 tablePart357)
def tablePart359 : Table :=
(Table.node 82995 [249498875]
 (Table.node 82855 [1144925274, 1299280762]
 (Table.node 82806 [1279750979]
 (Table.node 82792 [899156450]
 (Table.node 82785 [50789504]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 82820 [1139513385]
 Table.leaf
 Table.leaf))
 (Table.node 82876 [1482342627]
 (Table.node 82862 [177379905]
 Table.leaf
 Table.leaf)
 (Table.node 82925 [177379968]
 Table.leaf
 Table.leaf)))
 (Table.node 83107 [2147530304]
 (Table.node 83072 [1551402786]
 (Table.node 83044 [953275242]
 Table.leaf
 Table.leaf)
 (Table.node 83079 [958687131]
 Table.leaf
 Table.leaf))
 (Table.node 83233 [271264178]
 (Table.node 83177 [176203730]
 Table.leaf
 Table.leaf)
 (Table.node 83247 [2876483648]
 Table.leaf
 Table.leaf))))
def tablePart360 : Table :=
(Table.node 83471 [191380745, 2690245505]
 (Table.node 83331 [58437235, 1961292161]
 (Table.node 83296 [2318627]
 (Table.node 83289 [594916633]
 (Table.node 83275 [34554432]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 83303 [152909354]
 Table.leaf
 Table.leaf))
 (Table.node 83443 [881862698]
 (Table.node 83429 [1323869977]
 Table.leaf
 Table.leaf)
 (Table.node 83450 [50790169, 1083395442]
 Table.leaf
 Table.leaf)))
 (Table.node 83555 [1775054018]
 (Table.node 83499 [618093696]
 (Table.node 83478 [1461166409]
 Table.leaf
 Table.leaf)
 (Table.node 83548 [2044823168]
 Table.leaf
 Table.leaf))
 (Table.node 83590 [177380633]
 (Table.node 83569 [29495819, 2052823321]
 Table.leaf
 Table.leaf)
 (Table.node 83632 [374795697]
 Table.leaf
 Table.leaf))))
def tablePart361 : Table :=
(Table.node 83268 [37260352]
 tablePart359
 tablePart360)
def tablePart362 : Table :=
(Table.node 82729 [382206681]
 tablePart358
 tablePart361)
def tablePart363 : Table :=
(Table.node 81875 [1073746649]
 tablePart355
 tablePart362)
def tablePart364 : Table :=
(Table.node 83891 [244676162]
 (Table.node 83751 [1294458049]
 (Table.node 83695 [2504007362]
 (Table.node 83681 [1887291290]
 (Table.node 83674 [897157299]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 83702 [1274928266]
 Table.leaf
 Table.leaf))
 (Table.node 83877 [1075513386]
 (Table.node 83807 [51261122]
 Table.leaf
 Table.leaf)
 (Table.node 83884 [115379904, 1236692523, 1678935114]
 Table.leaf
 Table.leaf)))
 (Table.node 83968 [1439519483, 1546580073]
 (Table.node 83940 [1075513449]
 (Table.node 83919 [113379906]
 Table.leaf
 Table.leaf)
 (Table.node 83954 [905510658]
 Table.leaf
 Table.leaf))
 (Table.node 84024 [2407888458]
 (Table.node 83982 [113379969, 130203776]
 Table.leaf
 Table.leaf)
 (Table.node 84045 [113380032]
 Table.leaf
 Table.leaf))))
def tablePart365 : Table :=
(Table.node 84276 [14908050, 741390625]
 (Table.node 84171 [68555889]
 (Table.node 84136 [12437281]
 (Table.node 84122 [859157120]
 (Table.node 84101 [889275243]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 84164 [889275306]
 Table.leaf
 Table.leaf))
 (Table.node 84199 [148086641]
 (Table.node 84185 [64085241]
 Table.leaf
 Table.leaf)
 (Table.node 84269 [743390651]
 Table.leaf
 Table.leaf)))
 (Table.node 84346 [1078572729]
 (Table.node 84332 [769626441]
 (Table.node 84318 [1378224704]
 Table.leaf
 Table.leaf)
 (Table.node 84339 [877039985]
 Table.leaf
 Table.leaf))
 (Table.node 84542 [1191986561]
 (Table.node 84465 [24673106]
 Table.leaf
 Table.leaf)
 (Table.node 84556 [488327906]
 Table.leaf
 Table.leaf))))
def tablePart366 : Table :=
(Table.node 84073 [1661170304]
 tablePart364
 tablePart365)
def tablePart367 : Table :=
(Table.node 84752 [1296341434]
 (Table.node 84647 [113380634]
 (Table.node 84605 [1075514114]
 (Table.node 84598 [65262144]
 (Table.node 84584 [246912186]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 84626 [1319635810]
 Table.leaf
 Table.leaf))
 (Table.node 84703 [258088960]
 (Table.node 84696 [1217281250]
 Table.leaf
 Table.leaf)
 (Table.node 84710 [20320338, 113380697, 1578816641]
 Table.leaf
 Table.leaf)))
 (Table.node 84934 [445856995]
 (Table.node 84829 [889275971]
 (Table.node 84773 [564447026, 1578816704]
 Table.leaf
 Table.leaf)
 (Table.node 84892 [2025294778]
 Table.leaf
 Table.leaf))
 (Table.node 85039 [436915776]
 (Table.node 85032 [152793434]
 Table.leaf
 Table.leaf)
 (Table.node 85053 [438209929]
 Table.leaf
 Table.leaf))))
def tablePart368 : Table :=
(Table.node 85270 [997278194]
 (Table.node 85193 [564800393]
 (Table.node 85158 [26909130]
 (Table.node 85130 [268324850]
 (Table.node 85095 [389973881]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 85165 [34321024, 1704230930]
 Table.leaf
 Table.leaf))
 (Table.node 85242 [670213946, 1073750016]
 (Table.node 85200 [387032761]
 Table.leaf
 Table.leaf)
 (Table.node 85263 [1562581632]
 Table.leaf
 Table.leaf)))
 (Table.node 85347 [344443970]
 (Table.node 85312 [34085873]
 (Table.node 85305 [763274368]
 Table.leaf
 Table.leaf)
 (Table.node 85319 [328678976]
 Table.leaf
 Table.leaf))
 (Table.node 85417 [2582951563]
 (Table.node 85375 [113381362]
 Table.leaf
 Table.leaf)
 (Table.node 85438 [1578817369]
 Table.leaf
 Table.leaf))))
def tablePart369 : Table :=
(Table.node 85081 [1518227777]
 tablePart367
 tablePart368)
def tablePart370 : Table :=
(Table.node 84570 [892334586]
 tablePart366
 tablePart369)
def tablePart371 : Table :=
(Table.node 85802 [63263315]
 (Table.node 85704 [48321794]
 (Table.node 85648 [1291518721]
 (Table.node 85627 [80792841]
 (Table.node 85557 [742215449]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 85655 [1262145]
 Table.leaf
 Table.leaf))
 (Table.node 85760 [194088961]
 (Table.node 85718 [1262208, 1886822731]
 Table.leaf
 Table.leaf)
 (Table.node 85788 [2020472065]
 Table.leaf
 Table.leaf)))
 (Table.node 85970 [1658230976]
 (Table.node 85844 [540212403, 777275138]
 (Table.node 85823 [160441410, 194089024]
 Table.leaf
 Table.leaf)
 (Table.node 85921 [55616249, 114911345]
 Table.leaf
 Table.leaf))
 (Table.node 86061 [182206713]
 (Table.node 85977 [1912705770]
 Table.leaf
 Table.leaf)
 (Table.node 86089 [239148857]
 Table.leaf
 Table.leaf))))
def tablePart372 : Table :=
(Table.node 86362 [606214010]
 (Table.node 86208 [1462933874]
 (Table.node 86173 [11968722, 1592112441]
 (Table.node 86159 [372915840]
 (Table.node 86110 [373151089, 2387184320]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 86201 [1726467627]
 Table.leaf
 Table.leaf))
 (Table.node 86299 [606213947]
 (Table.node 86250 [500800394]
 Table.leaf
 Table.leaf)
 (Table.node 86313 [500800457, 740922066]
 Table.leaf
 Table.leaf)))
 (Table.node 86481 [1296225514]
 (Table.node 86418 [320209347]
 (Table.node 86383 [1262873]
 Table.leaf
 Table.leaf)
 (Table.node 86432 [1276695731]
 Table.leaf
 Table.leaf))
 (Table.node 86551 [1692702714]
 (Table.node 86488 [194089689]
 Table.leaf
 Table.leaf)
 (Table.node 86600 [255149632]
 Table.leaf
 Table.leaf))))
def tablePart373 : Table :=
(Table.node 86096 [35027849, 372915777, 382210048]
 tablePart371
 tablePart372)
def tablePart374 : Table :=
(Table.node 86796 [435505745]
 (Table.node 86698 [58440602, 1548347538]
 (Table.node 86656 [56793474]
 (Table.node 86635 [64793585]
 (Table.node 86621 [246443627]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 86684 [16792842]
 Table.leaf
 Table.leaf))
 (Table.node 86747 [16792905]
 (Table.node 86740 [984102976]
 Table.leaf
 Table.leaf)
 (Table.node 86775 [1506464571]
 Table.leaf
 Table.leaf)))
 (Table.node 86929 [149854106]
 (Table.node 86824 [372916505]
 (Table.node 86817 [50793536]
 Table.leaf
 Table.leaf)
 (Table.node 86866 [570331569]
 Table.leaf
 Table.leaf))
 (Table.node 86978 [500801122]
 (Table.node 86957 [177384000]
 Table.leaf
 Table.leaf)
 (Table.node 87027 [606214675]
 Table.leaf
 Table.leaf))))
def tablePart375 : Table :=
(Table.node 87216 [308915841, 325739648]
 (Table.node 87139 [148560177]
 (Table.node 87076 [1080340194]
 (Table.node 87069 [878807450]
 Table.leaf
 Table.leaf)
 (Table.node 87118 [118206714, 310915776]
 Table.leaf
 Table.leaf))
 (Table.node 87181 [118206777]
 (Table.node 87153 [308915778]
 Table.leaf
 Table.leaf)
 (Table.node 87195 [26440571]
 Table.leaf
 Table.leaf)))
 (Table.node 87293 [1683644483]
 (Table.node 87251 [3090608832]
 (Table.node 87230 [3263753]
 Table.leaf
 Table.leaf)
 (Table.node 87279 [308915904]
 Table.leaf
 Table.leaf))
 (Table.node 87307 [1856706176]
 (Table.node 87300 [894102051, 1562113073]
 Table.leaf
 Table.leaf)
 (Table.node 87356 [1054692992]
 Table.leaf
 Table.leaf))))
def tablePart376 : Table :=
(Table.node 87041 [1966237129]
 tablePart374
 tablePart375)
def tablePart377 : Table :=
(Table.node 86614 [2847663010]
 tablePart373
 tablePart376)
def tablePart378 : Table :=
(Table.node 85466 [887511873]
 tablePart370
 tablePart377)
def tablePart379 : Table :=
(Table.node 83653 [1642816640]
 tablePart363
 tablePart378)
def tablePart380 : Table :=
(Table.node 80216 [405969266]
 tablePart348
 tablePart379)
def tablePart381 : Table :=
(Table.node 73069 [312901760]
 tablePart317
 tablePart380)
def tablePart382 : Table :=
(Table.node 87755 [793649]
 (Table.node 87615 [1608820041]
 (Table.node 87559 [1516583169]
 (Table.node 87552 [1573760576]
 (Table.node 87412 [16793570]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 87580 [1784469963]
 Table.leaf
 Table.leaf))
 (Table.node 87692 [793586]
 (Table.node 87657 [191149633, 1171754048]
 Table.leaf
 Table.leaf)
 (Table.node 87720 [191149696]
 Table.leaf
 Table.leaf)))
 (Table.node 87860 [920103040]
 (Table.node 87797 [920102977]
 (Table.node 87776 [1387522433]
 Table.leaf
 Table.leaf)
 (Table.node 87846 [118207442]
 Table.leaf
 Table.leaf))
 (Table.node 87881 [308916506, 611862681, 985515905]
 (Table.node 87867 [1463641427]
 Table.leaf
 Table.leaf)
 (Table.node 87909 [1583643449]
 Table.leaf
 Table.leaf))))
def tablePart383 : Table :=
(Table.node 88196 [889279338]
 (Table.node 88077 [113384064, 1190107712]
 (Table.node 87986 [388682633]
 (Table.node 87972 [1075517481]
 (Table.node 87958 [114442786]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 88014 [113384001]
 Table.leaf
 Table.leaf))
 (Table.node 88126 [238680298]
 (Table.node 88091 [581509449]
 Table.leaf
 Table.leaf)
 (Table.node 88133 [34559290]
 Table.leaf
 Table.leaf)))
 (Table.node 88385 [191150361]
 (Table.node 88315 [1713763649]
 (Table.node 88301 [1003869569]
 Table.leaf
 Table.leaf)
 (Table.node 88378 [1293286186]
 Table.leaf
 Table.leaf))
 (Table.node 88427 [760336265]
 (Table.node 88420 [794314]
 Table.leaf
 Table.leaf)
 (Table.node 88462 [69971968]
 Table.leaf
 Table.leaf))))
def tablePart384 : Table :=
(Table.node 87944 [308916569]
 tablePart382
 tablePart383)
def tablePart385 : Table :=
(Table.node 88742 [113384729, 2827076563]
 (Table.node 88630 [993634435]
 (Table.node 88588 [1291992257]
 (Table.node 88581 [888220882]
 (Table.node 88525 [920103705]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 88609 [308917234]
 Table.leaf
 Table.leaf))
 (Table.node 88714 [1107754049]
 (Table.node 88672 [1544820042]
 Table.leaf
 Table.leaf)
 (Table.node 88735 [1544820105]
 Table.leaf
 Table.leaf)))
 (Table.node 88826 [383977513]
 (Table.node 88791 [937751321]
 (Table.node 88777 [1107754112]
 Table.leaf
 Table.leaf)
 (Table.node 88805 [1578820736]
 Table.leaf
 Table.leaf))
 (Table.node 88938 [921515906]
 (Table.node 88854 [6088953]
 Table.leaf
 Table.leaf)
 (Table.node 88952 [324917841]
 Table.leaf
 Table.leaf))))
def tablePart386 : Table :=
(Table.node 89267 [729277769, 1091519040]
 (Table.node 89148 [404566410]
 (Table.node 89057 [355977282]
 (Table.node 89015 [404213330]
 (Table.node 89001 [921515969]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 89127 [324425]
 Table.leaf
 Table.leaf))
 (Table.node 89169 [1233168338]
 (Table.node 89155 [158091762, 310447217]
 Table.leaf
 Table.leaf)
 (Table.node 89204 [1853766848]
 Table.leaf
 Table.leaf)))
 (Table.node 89344 [2582720192]
 (Table.node 89295 [377742585]
 (Table.node 89288 [3090140273]
 Table.leaf
 Table.leaf)
 (Table.node 89316 [2607073507]
 Table.leaf
 Table.leaf))
 (Table.node 89400 [1544820770]
 (Table.node 89393 [1046930195]
 Table.leaf
 Table.leaf)
 (Table.node 89421 [279152849]
 Table.leaf
 Table.leaf))))
def tablePart387 : Table :=
(Table.node 88959 [198915769]
 tablePart385
 tablePart386)
def tablePart388 : Table :=
(Table.node 88518 [2022239530]
 tablePart384
 tablePart387)
def tablePart389 : Table :=
(Table.node 89547 [52561001, 696336329]
 (Table.node 89491 [905280897]
 (Table.node 89449 [505627202]
 (Table.node 89442 [1107754777]
 (Table.node 89435 [125032673]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 89484 [696336266]
 Table.leaf
 Table.leaf))
 (Table.node 89519 [5971969, 708218850]
 (Table.node 89498 [611040755]
 Table.leaf
 Table.leaf)
 (Table.node 89526 [104914785]
 Table.leaf
 Table.leaf)))
 (Table.node 89722 [184563354]
 (Table.node 89666 [921516634]
 (Table.node 89582 [5972032]
 Table.leaf
 Table.leaf)
 (Table.node 89687 [179151465]
 Table.leaf
 Table.leaf))
 (Table.node 89785 [786926297]
 (Table.node 89750 [1266240]
 Table.leaf
 Table.leaf)
 (Table.node 89848 [51031865]
 Table.leaf
 Table.leaf))))
def tablePart390 : Table :=
(Table.node 90072 [260917905, 339154490]
 (Table.node 89995 [59149793]
 (Table.node 89974 [1187168384]
 (Table.node 89883 [21619650]
 (Table.node 89869 [185034097, 2139889881]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 89988 [578570121]
 Table.leaf
 Table.leaf))
 (Table.node 90023 [388214074]
 (Table.node 90009 [260917842]
 Table.leaf
 Table.leaf)
 (Table.node 90058 [1031250]
 Table.leaf
 Table.leaf)))
 (Table.node 90177 [1121049849]
 (Table.node 90114 [1916121728]
 (Table.node 90100 [765867441]
 Table.leaf
 Table.leaf)
 (Table.node 90128 [1307523465]
 Table.leaf
 Table.leaf))
 (Table.node 90198 [1000930241]
 (Table.node 90191 [372919872]
 Table.leaf
 Table.leaf)
 (Table.node 90212 [94091763, 696336994]
 Table.leaf
 Table.leaf))))
def tablePart391 : Table :=
(Table.node 89855 [194093056]
 tablePart389
 tablePart390)
def tablePart392 : Table :=
(Table.node 90415 [313742649]
 (Table.node 90352 [313742586]
 (Table.node 90338 [1729883585]
 (Table.node 90317 [123033522]
 (Table.node 90275 [94091826]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 90345 [500804489]
 Table.leaf
 Table.leaf))
 (Table.node 90394 [606218042]
 (Table.node 90359 [67032640]
 Table.leaf
 Table.leaf)
 (Table.node 90401 [934811706]
 Table.leaf
 Table.leaf)))
 (Table.node 90618 [22796875, 2376600418]
 (Table.node 90555 [247388753]
 (Table.node 90499 [795985984]
 Table.leaf
 Table.leaf)
 (Table.node 90583 [40914786]
 Table.leaf
 Table.leaf))
 (Table.node 90702 [1077284946]
 (Table.node 90646 [40914849]
 Table.leaf
 Table.leaf)
 (Table.node 90730 [219270817]
 Table.leaf
 Table.leaf))))
def tablePart393 : Table :=
(Table.node 90940 [94092491, 1852945041]
 (Table.node 90842 [2190362275]
 (Table.node 90786 [211858986]
 (Table.node 90779 [16796937]
 (Table.node 90744 [115151466]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 90807 [115151529]
 Table.leaf
 Table.leaf))
 (Table.node 90891 [5620394]
 (Table.node 90856 [195976441]
 Table.leaf
 Table.leaf)
 (Table.node 90926 [891046803]
 Table.leaf
 Table.leaf)))
 (Table.node 91080 [313743314]
 (Table.node 91003 [1932240530]
 (Table.node 90996 [924929785]
 Table.leaf
 Table.leaf)
 (Table.node 91045 [1495174537]
 Table.leaf
 Table.leaf))
 (Table.node 91185 [417862784]
 (Table.node 91129 [27385697]
 Table.leaf
 Table.leaf)
 (Table.node 91192 [309978658]
 Table.leaf
 Table.leaf))))
def tablePart394 : Table :=
(Table.node 90737 [260918570]
 tablePart392
 tablePart393)
def tablePart395 : Table :=
(Table.node 90247 [5972697]
 tablePart391
 tablePart394)
def tablePart396 : Table :=
(Table.node 89428 [60208067]
 tablePart388
 tablePart395)
def tablePart397 : Table :=
(Table.node 91458 [278684290]
 (Table.node 91304 [1091050481]
 (Table.node 91255 [2619546240]
 (Table.node 91248 [308919873]
 (Table.node 91213 [118210809]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 91269 [1308936394]
 Table.leaf
 Table.leaf))
 (Table.node 91318 [1328466177]
 (Table.node 91311 [40915514, 308919936, 1385643584]
 Table.leaf
 Table.leaf)
 (Table.node 91416 [3032641]
 Table.leaf
 Table.leaf)))
 (Table.node 91521 [1482586570]
 (Table.node 91479 [3032704, 2433308097]
 (Table.node 91472 [115152194]
 Table.leaf
 Table.leaf)
 (Table.node 91514 [1632941985]
 Table.leaf
 Table.leaf))
 (Table.node 91535 [1199405441, 1580588201]
 (Table.node 91528 [904812338]
 Table.leaf
 Table.leaf)
 (Table.node 91549 [1909299521]
 Table.leaf
 Table.leaf))))
def tablePart398 : Table :=
(Table.node 91850 [393392457]
 (Table.node 91787 [797681]
 (Table.node 91752 [191153728]
 (Table.node 91745 [48092537]
 (Table.node 91619 [731986048, 1137757449]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 91766 [182094769]
 Table.leaf
 Table.leaf))
 (Table.node 91822 [786457738]
 (Table.node 91815 [1083756754]
 Table.leaf
 Table.leaf)
 (Table.node 91843 [951519306]
 Table.leaf
 Table.leaf)))
 (Table.node 91906 [911048113]
 (Table.node 91885 [50563306, 777045881]
 (Table.node 91871 [1549646850]
 Table.leaf
 Table.leaf)
 (Table.node 91892 [920107072]
 Table.leaf
 Table.leaf))
 (Table.node 91976 [308920601]
 (Table.node 91913 [1112580857]
 Table.leaf
 Table.leaf)
 (Table.node 91997 [1788945042]
 Table.leaf
 Table.leaf))))
def tablePart399 : Table :=
(Table.node 91556 [731985985]
 tablePart397
 tablePart398)
def tablePart400 : Table :=
(Table.node 92319 [149035953]
 (Table.node 92144 [3033369]
 (Table.node 92109 [113388096]
 (Table.node 92095 [562691]
 (Table.node 92060 [1788945105]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 92137 [926342714]
 Table.leaf
 Table.leaf))
 (Table.node 92256 [64093312, 149035890]
 (Table.node 92235 [1355291066]
 Table.leaf
 Table.leaf)
 (Table.node 92284 [731986713]
 Table.leaf
 Table.leaf)))
 (Table.node 92452 [244449425]
 (Table.node 92382 [600102282]
 (Table.node 92340 [648338330]
 Table.leaf
 Table.leaf)
 (Table.node 92396 [793046656]
 Table.leaf
 Table.leaf))
 (Table.node 92536 [1522000000]
 (Table.node 92480 [3033705]
 Table.leaf
 Table.leaf)
 (Table.node 92543 [481512251]
 Table.leaf
 Table.leaf))))
def tablePart401 : Table :=
(Table.node 92725 [1788945770]
 (Table.node 92669 [320568545]
 (Table.node 92634 [1568942049]
 (Table.node 92592 [973402769]
 (Table.node 92585 [195860521]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 92648 [1356467969]
 Table.leaf
 Table.leaf))
 (Table.node 92683 [701163074]
 (Table.node 92676 [1073757450]
 Table.leaf
 Table.leaf)
 (Table.node 92718 [10798777, 1747298017]
 Table.leaf
 Table.leaf)))
 (Table.node 92774 [1739886186]
 (Table.node 92753 [903754722]
 (Table.node 92739 [1073757513]
 Table.leaf
 Table.leaf)
 (Table.node 92767 [1544824137]
 Table.leaf
 Table.leaf))
 (Table.node 92844 [952343850]
 (Table.node 92809 [1107758144]
 Table.leaf
 Table.leaf)
 (Table.node 92851 [705869202]
 Table.leaf
 Table.leaf))))
def tablePart402 : Table :=
(Table.node 92571 [1568941986]
 tablePart400
 tablePart401)
def tablePart403 : Table :=
(Table.node 92032 [58681234]
 tablePart399
 tablePart402)
def tablePart404 : Table :=
(Table.node 93124 [607985507]
 (Table.node 92984 [149036618]
 (Table.node 92956 [380099226]
 (Table.node 92921 [374687337]
 (Table.node 92914 [428335274]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 92963 [887519370]
 Table.leaf
 Table.leaf))
 (Table.node 93033 [921520001]
 (Table.node 93026 [24446369]
 Table.leaf
 Table.leaf)
 (Table.node 93075 [502571954]
 Table.leaf
 Table.leaf)))
 (Table.node 93236 [212567330]
 (Table.node 93208 [265744650, 1382704256]
 (Table.node 93166 [753399713]
 Table.leaf
 Table.leaf)
 (Table.node 93215 [1325526849]
 Table.leaf
 Table.leaf))
 (Table.node 93299 [1568942714]
 (Table.node 93292 [2619077681]
 Table.leaf
 Table.leaf)
 (Table.node 93313 [93313]
 Table.leaf
 Table.leaf))))
def tablePart405 : Table :=
(Table.node 93453 [729046657]
 (Table.node 93404 [1073758178]
 (Table.node 93383 [245156250]
 (Table.node 93376 [93376]
 (Table.node 93355 [2054480193]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 93397 [583279490]
 Table.leaf
 Table.leaf))
 (Table.node 93418 [732340794]
 (Table.node 93411 [98918571]
 Table.leaf
 Table.leaf)
 (Table.node 93432 [1196466113]
 Table.leaf
 Table.leaf)))
 (Table.node 93551 [318569394]
 (Table.node 93516 [729046720, 2432839538]
 (Table.node 93509 [18564402]
 Table.leaf
 Table.leaf)
 (Table.node 93544 [598809305]
 Table.leaf
 Table.leaf))
 (Table.node 93579 [696340361]
 (Table.node 93572 [1925419457]
 Table.leaf
 Table.leaf)
 (Table.node 93593 [1458000001]
 Table.leaf
 Table.leaf))))
def tablePart406 : Table :=
(Table.node 93348 [2111657600]
 tablePart404
 tablePart405)
def tablePart407 : Table :=
(Table.node 93831 [151037498]
 (Table.node 93740 [296333922]
 (Table.node 93663 [416218176]
 (Table.node 93656 [1458000064]
 (Table.node 93628 [887520035]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 93705 [1292467970]
 Table.leaf
 Table.leaf))
 (Table.node 93768 [1292468033]
 (Table.node 93747 [390453129]
 Table.leaf
 Table.leaf)
 (Table.node 93782 [45741594, 47623978]
 Table.leaf
 Table.leaf)))
 (Table.node 93922 [776577322]
 (Table.node 93887 [1119406473]
 (Table.node 93873 [1668827289]
 Table.leaf
 Table.leaf)
 (Table.node 93908 [641869203]
 Table.leaf
 Table.leaf))
 (Table.node 93957 [25153194]
 (Table.node 93943 [119978274, 266921875]
 Table.leaf
 Table.leaf)
 (Table.node 93971 [363276434, 641869266]
 Table.leaf
 Table.leaf))))
def tablePart408 : Table :=
(Table.node 94307 [94095858]
 (Table.node 94209 [139390625]
 (Table.node 94104 [260921937]
 (Table.node 94097 [1482589146]
 (Table.node 94041 [94041, 310687401]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 94181 [729047385]
 Table.leaf
 Table.leaf))
 (Table.node 94265 [92448730]
 (Table.node 94223 [2883318266]
 Table.leaf
 Table.leaf)
 (Table.node 94293 [148567331]
 Table.leaf
 Table.leaf)))
 (Table.node 94384 [84801664]
 (Table.node 94328 [2176365530]
 (Table.node 94321 [1458000729]
 Table.leaf
 Table.leaf)
 (Table.node 94356 [148567394]
 Table.leaf
 Table.leaf))
 (Table.node 94433 [1292468698]
 (Table.node 94419 [613398656]
 Table.leaf
 Table.leaf)
 (Table.node 94447 [313746681]
 Table.leaf
 Table.leaf))))
def tablePart409 : Table :=
(Table.node 93978 [310687338]
 tablePart407
 tablePart408)
def tablePart410 : Table :=
(Table.node 93614 [5976064]
 tablePart406
 tablePart409)
def tablePart411 : Table :=
(Table.node 92900 [887519307]
 tablePart403
 tablePart410)
def tablePart412 : Table :=
(Table.node 91199 [213035889]
 tablePart396
 tablePart411)
def tablePart413 : Table :=
(Table.node 94685 [1355999410]
 (Table.node 94615 [7859449]
 (Table.node 94524 [211392128]
 (Table.node 94517 [2565146, 46918819]
 (Table.node 94489 [31153825]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 94587 [536456378]
 Table.leaf
 Table.leaf))
 (Table.node 94636 [641869931]
 (Table.node 94622 [921874537]
 Table.leaf
 Table.leaf)
 (Table.node 94678 [40918881]
 Table.leaf
 Table.leaf)))
 (Table.node 94839 [115155561]
 (Table.node 94706 [310688066]
 (Table.node 94692 [191627264]
 Table.leaf
 Table.leaf)
 (Table.node 94755 [736812793]
 Table.leaf
 Table.leaf))
 (Table.node 94902 [1956362474]
 (Table.node 94846 [1726711570]
 Table.leaf
 Table.leaf)
 (Table.node 94944 [229745792, 1381882449]
 Table.leaf
 Table.leaf))))
def tablePart414 : Table :=
(Table.node 95329 [75390689]
 (Table.node 95231 [1274939795]
 (Table.node 95189 [1439766002]
 (Table.node 95168 [1195644306]
 (Table.node 95021 [148568059]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 95196 [1793771850]
 Table.leaf
 Table.leaf))
 (Table.node 95266 [75390626]
 (Table.node 95259 [2148483648]
 Table.leaf
 Table.leaf)
 (Table.node 95280 [1294469578]
 Table.leaf
 Table.leaf)))
 (Table.node 95455 [153862698]
 (Table.node 95420 [244687691, 1506708514]
 (Table.node 95343 [308923968]
 Table.leaf
 Table.leaf)
 (Table.node 95441 [595869977]
 Table.leaf
 Table.leaf))
 (Table.node 95497 [1546591602]
 (Table.node 95483 [1962245505]
 Table.leaf
 Table.leaf)
 (Table.node 95511 [3036736]
 Table.leaf
 Table.leaf))))
def tablePart415 : Table :=
(Table.node 95007 [1461177938]
 tablePart413
 tablePart414)
def tablePart416 : Table :=
(Table.node 95763 [923287466]
 (Table.node 95651 [731990080]
 (Table.node 95581 [147392129, 598340746, 1324823321]
 (Table.node 95539 [1109525609]
 (Table.node 95525 [50331648]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 95644 [147392192, 387513801]
 Table.leaf
 Table.leaf))
 (Table.node 95728 [148098170]
 (Table.node 95707 [1776007362]
 Table.leaf
 Table.leaf)
 (Table.node 95742 [975641250, 1291999411]
 Table.leaf
 Table.leaf)))
 (Table.node 95868 [877051514]
 (Table.node 95784 [1116467145]
 (Table.node 95770 [1573768794]
 Table.leaf
 Table.leaf)
 (Table.node 95805 [1291999474]
 Table.leaf
 Table.leaf))
 (Table.node 95924 [1845420489]
 (Table.node 95875 [1078584258]
 Table.leaf
 Table.leaf)
 (Table.node 95931 [1903068506]
 Table.leaf
 Table.leaf))))
def tablePart417 : Table :=
(Table.node 96239 [1029289691]
 (Table.node 96092 [1788949137]
 (Table.node 96064 [1317882513]
 (Table.node 96036 [272806418, 1679888458]
 (Table.node 96001 [1317882450]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 96078 [1147879722]
 Table.leaf
 Table.leaf))
 (Table.node 96134 [131157120]
 (Table.node 96099 [892346115]
 Table.leaf
 Table.leaf)
 (Table.node 96225 [1131644307]
 Table.leaf
 Table.leaf)))
 (Table.node 96344 [7743529]
 (Table.node 96309 [147392857, 698107826]
 (Table.node 96288 [13390625, 1131644370]
 Table.leaf
 Table.leaf)
 (Table.node 96323 [11390627]
 Table.leaf
 Table.leaf))
 (Table.node 96372 [1612828864]
 (Table.node 96351 [149039985]
 Table.leaf
 Table.leaf)
 (Table.node 96386 [11390690, 28214497]
 Table.leaf
 Table.leaf))))
def tablePart418 : Table :=
(Table.node 95994 [24684635, 75391354]
 tablePart416
 tablePart417)
def tablePart419 : Table :=
(Table.node 95518 [1161879393]
 tablePart415
 tablePart418)
def tablePart420 : Table :=
(Table.node 96652 [733873465, 927876666]
 (Table.node 96547 [1253646642]
 (Table.node 96512 [4920121]
 (Table.node 96477 [1559181025]
 (Table.node 96470 [1292000139, 2287663626]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 96526 [757167841]
 Table.leaf
 Table.leaf))
 (Table.node 96624 [535987819]
 (Table.node 96575 [1097879394]
 Table.leaf
 Table.leaf)
 (Table.node 96638 [1097879457, 2583198082]
 Table.leaf
 Table.leaf)))
 (Table.node 96729 [1317883178]
 (Table.node 96708 [489281250]
 (Table.node 96666 [1568946081]
 Table.leaf
 Table.leaf)
 (Table.node 96722 [1276235425]
 Table.leaf
 Table.leaf))
 (Table.node 96778 [1268823594]
 (Table.node 96771 [1073761545]
 Table.leaf
 Table.leaf)
 (Table.node 96792 [1462826809]
 Table.leaf
 Table.leaf))))
def tablePart421 : Table :=
(Table.node 96995 [887523402]
 (Table.node 96904 [1297294778]
 (Table.node 96848 [81039360]
 (Table.node 96841 [226806464]
 (Table.node 96834 [262689402]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 96862 [911641314]
 Table.leaf
 Table.leaf))
 (Table.node 96953 [1131645035]
 (Table.node 96946 [1089997282]
 Table.leaf
 Table.leaf)
 (Table.node 96981 [955759808]
 Table.leaf
 Table.leaf)))
 (Table.node 97051 [11391355]
 (Table.node 97037 [95863323]
 (Table.node 97002 [1082585451]
 Table.leaf
 Table.leaf)
 (Table.node 97044 [160687929]
 Table.leaf
 Table.leaf))
 (Table.node 97114 [11391418]
 (Table.node 97107 [646696011]
 Table.leaf
 Table.leaf)
 (Table.node 97156 [395162498]
 Table.leaf
 Table.leaf))))
def tablePart422 : Table :=
(Table.node 96799 [911641251]
 tablePart420
 tablePart421)
def tablePart423 : Table :=
(Table.node 97492 [153394139]
 (Table.node 97408 [97408, 42686346]
 (Table.node 97303 [1097880122]
 (Table.node 97296 [2148015089]
 (Table.node 97282 [269278194]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 97317 [35274368, 2020483594]
 Table.leaf
 Table.leaf))
 (Table.node 97478 [595401418]
 (Table.node 97422 [228101184]
 Table.leaf
 Table.leaf)
 (Table.node 97485 [1416238498]
 Table.leaf
 Table.leaf)))
 (Table.node 97548 [729050752]
 (Table.node 97520 [1961776946]
 (Table.node 97513 [1578358848]
 Table.leaf
 Table.leaf)
 (Table.node 97527 [911641979]
 Table.leaf
 Table.leaf))
 (Table.node 97597 [462811114]
 (Table.node 97569 [116923026]
 Table.leaf
 Table.leaf)
 (Table.node 97604 [1189646643]
 Table.leaf
 Table.leaf))))
def tablePart424 : Table :=
(Table.node 97800 [1292472065]
 (Table.node 97730 [175159442]
 (Table.node 97667 [1189646706]
 (Table.node 97653 [808934528]
 (Table.node 97625 [382221577]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 97688 [1458004096]
 Table.leaf
 Table.leaf))
 (Table.node 97758 [406928000]
 (Table.node 97744 [1775538803]
 Table.leaf
 Table.leaf)
 (Table.node 97779 [11392083]
 Table.leaf
 Table.leaf)))
 (Table.node 97919 [3431095706]
 (Table.node 97905 [17039361]
 (Table.node 97856 [49275138]
 Table.leaf
 Table.leaf)
 (Table.node 97912 [534812617]
 Table.leaf
 Table.leaf))
 (Table.node 97968 [17039424]
 (Table.node 97961 [640226170]
 Table.leaf
 Table.leaf)
 (Table.node 98003 [641873298]
 Table.leaf
 Table.leaf))))
def tablePart425 : Table :=
(Table.node 97618 [1324354762]
 tablePart423
 tablePart424)
def tablePart426 : Table :=
(Table.node 97177 [315514146, 1291530250]
 tablePart422
 tablePart425)
def tablePart427 : Table :=
(Table.node 96449 [11390753]
 tablePart419
 tablePart426)
def tablePart428 : Table :=
(Table.node 98346 [50805065]
 (Table.node 98241 [4804201]
 (Table.node 98178 [425281664]
 (Table.node 98171 [130688561]
 (Table.node 98122 [1659184320]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 98227 [58452131, 2412255674]
 Table.leaf
 Table.leaf))
 (Table.node 98332 [1189647371, 1705302938]
 (Table.node 98325 [12922066]
 Table.leaf
 Table.leaf)
 (Table.node 98339 [254926073]
 Table.leaf
 Table.leaf)))
 (Table.node 98451 [3510272, 2226017531]
 (Table.node 98381 [733757545]
 (Table.node 98374 [1556241697]
 Table.leaf
 Table.leaf)
 (Table.node 98388 [148571426]
 Table.leaf
 Table.leaf))
 (Table.node 98486 [177395529]
 (Table.node 98465 [80217434]
 Table.leaf
 Table.leaf)
 (Table.node 98514 [2285195041]
 Table.leaf
 Table.leaf))))
def tablePart429 : Table :=
(Table.node 98822 [1790716602]
 (Table.node 98745 [488812691]
 (Table.node 98654 [398811115]
 (Table.node 98633 [17040089]
 (Table.node 98605 [1538594578]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 98717 [398811178]
 Table.leaf
 Table.leaf))
 (Table.node 98780 [152218937]
 (Table.node 98752 [256102976]
 Table.leaf
 Table.leaf)
 (Table.node 98815 [342928001]
 Table.leaf
 Table.leaf)))
 (Table.node 98941 [1296826219]
 (Table.node 98878 [342928064]
 (Table.node 98836 [1609066560]
 Table.leaf
 Table.leaf)
 (Table.node 98906 [1485299882]
 Table.leaf
 Table.leaf))
 (Table.node 99081 [150807450]
 (Table.node 99053 [392223170]
 Table.leaf
 Table.leaf)
 (Table.node 99130 [1299061739]
 Table.leaf
 Table.leaf))))
def tablePart430 : Table :=
(Table.node 98556 [1519064795]
 tablePart428
 tablePart429)
def tablePart431 : Table :=
(Table.node 99396 [1570713546]
 (Table.node 99354 [34805809]
 (Table.node 99270 [468342290]
 (Table.node 99200 [1322709258]
 (Table.node 99193 [1121176514]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 99319 [225161856, 268809635]
 Table.leaf
 Table.leaf))
 (Table.node 99368 [326692992]
 (Table.node 99361 [75394721]
 Table.leaf
 Table.leaf)
 (Table.node 99382 [398811843]
 Table.leaf
 Table.leaf)))
 (Table.node 99522 [16217435]
 (Table.node 99459 [954115200]
 (Table.node 99424 [1136471115]
 Table.leaf
 Table.leaf)
 (Table.node 99501 [1075529010, 3106386048]
 Table.leaf
 Table.leaf))
 (Table.node 99585 [16217498]
 (Table.node 99543 [113395530, 342928729]
 Table.leaf
 Table.leaf)
 (Table.node 99606 [113395593]
 Table.leaf
 Table.leaf))))
def tablePart432 : Table :=
(Table.node 99935 [1577067131]
 (Table.node 99809 [192102977]
 (Table.node 99767 [901173458]
 (Table.node 99725 [889290867]
 (Table.node 99676 [147396224]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 99774 [1102706202]
 Table.leaf
 Table.leaf))
 (Table.node 99872 [192103040]
 (Table.node 99837 [1292003506]
 Table.leaf
 Table.leaf)
 (Table.node 99893 [48806579, 1545066561]
 Table.leaf
 Table.leaf)))
 (Table.node 100096 [1317886545]
 (Table.node 99998 [916468059]
 (Table.node 99956 [1545066624]
 Table.leaf
 Table.leaf)
 (Table.node 100075 [422342336]
 Table.leaf
 Table.leaf))
 (Table.node 100159 [1658715761]
 (Table.node 100138 [1864873]
 Table.leaf
 Table.leaf)
 (Table.node 100215 [1151295680]
 Table.leaf
 Table.leaf))))
def tablePart433 : Table :=
(Table.node 99627 [172220114]
 tablePart431
 tablePart432)
def tablePart434 : Table :=
(Table.node 99179 [1318591522]
 tablePart430
 tablePart433)
def tablePart435 : Table :=
(Table.node 100362 [12453507]
 (Table.node 100327 [1782953273]
 (Table.node 100278 [356223801, 730818217]
 (Table.node 100271 [113396258]
 (Table.node 100250 [16218163]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 100320 [1131648402]
 Table.leaf
 Table.leaf))
 (Table.node 100341 [444107667]
 (Table.node 100334 [1578832265]
 Table.leaf
 Table.leaf)
 (Table.node 100348 [570944]
 Table.leaf
 Table.leaf)))
 (Table.node 100481 [11394785, 1088118433]
 (Table.node 100418 [11394722, 1459771561]
 (Table.node 100376 [1141766272]
 Table.leaf
 Table.leaf)
 (Table.node 100474 [1816601034]
 Table.leaf
 Table.leaf))
 (Table.node 100502 [1535655250]
 (Table.node 100488 [729524288]
 Table.leaf
 Table.leaf)
 (Table.node 100530 [1294239530]
 Table.leaf
 Table.leaf))))
def tablePart436 : Table :=
(Table.node 100740 [708465369]
 (Table.node 100698 [1630362891]
 (Table.node 100642 [2264608594]
 (Table.node 100621 [1545067289]
 (Table.node 100600 [955528129]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 100670 [1097883489]
 Table.leaf
 Table.leaf))
 (Table.node 100719 [1611774370]
 (Table.node 100705 [901880290]
 Table.leaf
 Table.leaf)
 (Table.node 100733 [643640763]
 Table.leaf
 Table.leaf)))
 (Table.node 100950 [626346577]
 (Table.node 100803 [312458898, 1194473451]
 (Table.node 100789 [255634417]
 Table.leaf
 Table.leaf)
 (Table.node 100894 [911645346]
 Table.leaf
 Table.leaf))
 (Table.node 101076 [1315652194]
 (Table.node 100985 [786231603]
 Table.leaf
 Table.leaf)
 (Table.node 101104 [21866169]
 Table.leaf
 Table.leaf))))
def tablePart437 : Table :=
(Table.node 100537 [192103705]
 tablePart435
 tablePart436)
def tablePart438 : Table :=
(Table.node 101412 [620817536]
 (Table.node 101293 [339401009]
 (Table.node 101216 [2044605538]
 (Table.node 101181 [39984192]
 (Table.node 101146 [11395450, 730348489]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 101279 [1277769]
 Table.leaf
 Table.leaf))
 (Table.node 101384 [194104585]
 (Table.node 101356 [1854720192]
 Table.leaf
 Table.leaf)
 (Table.node 101405 [326224433]
 Table.leaf
 Table.leaf)))
 (Table.node 101552 [302577131]
 (Table.node 101517 [1107296256]
 (Table.node 101489 [4634413248]
 Table.leaf
 Table.leaf)
 (Table.node 101524 [406343521]
 Table.leaf
 Table.leaf))
 (Table.node 101699 [1189650738]
 (Table.node 101671 [294930065]
 Table.leaf
 Table.leaf)
 (Table.node 101720 [372931401]
 Table.leaf
 Table.leaf))))
def tablePart439 : Table :=
(Table.node 101909 [191634481]
 (Table.node 101839 [23043394]
 (Table.node 101811 [421520529]
 (Table.node 101790 [1587539747]
 Table.leaf
 Table.leaf)
 (Table.node 101818 [175045881]
 Table.leaf
 Table.leaf))
 (Table.node 101853 [403637923]
 (Table.node 101846 [191634418]
 Table.leaf
 Table.leaf)
 (Table.node 101874 [128103986, 500816018]
 Table.leaf
 Table.leaf)))
 (Table.node 102035 [802703513]
 (Table.node 102000 [17043456]
 (Table.node 101923 [606229571, 2960033114]
 Table.leaf
 Table.leaf)
 (Table.node 102014 [347754809]
 Table.leaf
 Table.leaf))
 (Table.node 102098 [66809081]
 (Table.node 102091 [77162186]
 Table.leaf
 Table.leaf)
 (Table.node 102126 [82574075, 1188121728]
 Table.leaf
 Table.leaf))))
def tablePart440 : Table :=
(Table.node 101741 [921058113]
 tablePart438
 tablePart439)
def tablePart441 : Table :=
(Table.node 101118 [150338891]
 tablePart437
 tablePart440)
def tablePart442 : Table :=
(Table.node 100236 [404459849]
 tablePart434
 tablePart441)
def tablePart443 : Table :=
(Table.node 98073 [310691433, 1679419899]
 tablePart427
 tablePart442)
def tablePart444 : Table :=
(Table.node 94482 [192921193, 759636426]
 tablePart412
 tablePart443)
def tablePart445 : Table :=
(Table.node 102511 [67985984]
 (Table.node 102350 [1001883585]
 (Table.node 102245 [74927009]
 (Table.node 102224 [1932487049]
 (Table.node 102147 [2773794971]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 102308 [16808466]
 Table.leaf
 Table.leaf))
 (Table.node 102385 [201517473]
 (Table.node 102378 [1085179105]
 Table.leaf
 Table.leaf)
 (Table.node 102406 [149163689]
 Table.leaf
 Table.leaf)))
 (Table.node 102602 [898940962]
 (Table.node 102567 [1293770971]
 (Table.node 102518 [1814132449]
 Table.leaf
 Table.leaf)
 (Table.node 102574 [191635146]
 Table.leaf
 Table.leaf))
 (Table.node 102742 [118222338, 1482833089, 1627894306]
 (Table.node 102721 [21044243]
 Table.leaf
 Table.leaf)
 (Table.node 102749 [398815210]
 Table.leaf
 Table.leaf))))
def tablePart446 : Table :=
(Table.node 103050 [1133415867]
 (Table.node 102910 [342932096]
 (Table.node 102868 [357520530]
 (Table.node 102840 [308931465, 1138003968]
 (Table.node 102826 [1319654010]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 102875 [111045882]
 Table.leaf
 Table.leaf))
 (Table.node 102938 [111045945]
 (Table.node 102931 [357520593]
 Table.leaf
 Table.leaf)
 (Table.node 103008 [196929785]
 Table.leaf
 Table.leaf)))
 (Table.node 103148 [13162187]
 (Table.node 103078 [37044864]
 (Table.node 103064 [951765825]
 Table.leaf
 Table.leaf)
 (Table.node 103092 [1549893369]
 Table.leaf
 Table.leaf))
 (Table.node 103218 [765998208]
 (Table.node 103211 [13162250]
 Table.leaf
 Table.leaf)
 (Table.node 103239 [2730971827]
 Table.leaf
 Table.leaf))))
def tablePart447 : Table :=
(Table.node 102777 [308931402]
 tablePart445
 tablePart446)
def tablePart448 : Table :=
(Table.node 103568 [3985985]
 (Table.node 103421 [920118601]
 (Table.node 103393 [1854251633]
 (Table.node 103316 [809210]
 (Table.node 103309 [617878208]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 103400 [1099650954]
 Table.leaf
 Table.leaf))
 (Table.node 103449 [228813105, 1346831552]
 (Table.node 103442 [137517474]
 Table.leaf
 Table.leaf)
 (Table.node 103505 [137517537, 308932130, 2635323456]
 Table.leaf
 Table.leaf)))
 (Table.node 103617 [16221530]
 (Table.node 103596 [357521258]
 (Table.node 103589 [315873505]
 Table.leaf
 Table.leaf)
 (Table.node 103603 [111046610]
 Table.leaf
 Table.leaf))
 (Table.node 103631 [3986048]
 (Table.node 103624 [913412811]
 Table.leaf
 Table.leaf)
 (Table.node 103638 [113399625]
 Table.leaf
 Table.leaf))))
def tablePart449 : Table :=
(Table.node 103974 [904001241]
 (Table.node 103904 [192107072]
 (Table.node 103876 [13162915]
 (Table.node 103729 [2449085313]
 (Table.node 103659 [1822957265]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 103897 [49045881, 1074003969]
 Table.leaf
 Table.leaf))
 (Table.node 103932 [47045883]
 (Table.node 103918 [183048113]
 Table.leaf
 Table.leaf)
 (Table.node 103960 [1074004032]
 Table.leaf
 Table.leaf)))
 (Table.node 104058 [47046009]
 (Table.node 103995 [47045946, 63869753]
 (Table.node 103988 [1545070656]
 Table.leaf
 Table.leaf)
 (Table.node 104023 [2330730713]
 Table.leaf
 Table.leaf))
 (Table.node 104121 [887765826]
 (Table.node 104086 [1594836281]
 Table.leaf
 Table.leaf)
 (Table.node 104135 [792823097]
 Table.leaf
 Table.leaf))))
def tablePart450 : Table :=
(Table.node 103645 [308461674]
 tablePart448
 tablePart449)
def tablePart451 : Table :=
(Table.node 103281 [191165257]
 tablePart447
 tablePart450)
def tablePart452 : Table :=
(Table.node 104408 [65046656]
 (Table.node 104296 [3986713, 1544835666]
 (Table.node 104184 [887765889]
 (Table.node 104177 [579054906]
 (Table.node 104170 [137518202]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 104233 [1602954209]
 Table.leaf
 Table.leaf))
 (Table.node 104338 [1107769673]
 (Table.node 104331 [1311890681]
 Table.leaf
 Table.leaf)
 (Table.node 104387 [1001415026]
 Table.leaf
 Table.leaf)))
 (Table.node 104548 [67517425, 794000000]
 (Table.node 104506 [164813106]
 (Table.node 104429 [1191418203]
 Table.leaf
 Table.leaf)
 (Table.node 104513 [11398817]
 Table.leaf
 Table.leaf))
 (Table.node 104562 [921531530]
 (Table.node 104555 [1125652538]
 Table.leaf
 Table.leaf)
 (Table.node 104569 [164813169]
 Table.leaf
 Table.leaf))))
def tablePart453 : Table :=
(Table.node 104975 [34105536]
 (Table.node 104723 [47046674]
 (Table.node 104688 [3874403907]
 (Table.node 104660 [47046611]
 (Table.node 104625 [1074004697]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 104709 [438229585]
 Table.leaf
 Table.leaf))
 (Table.node 104849 [887766554]
 (Table.node 104730 [18810921]
 Table.leaf
 Table.leaf)
 (Table.node 104898 [1372245185]
 Table.leaf
 Table.leaf)))
 (Table.node 105108 [696351890]
 (Table.node 105052 [151284017]
 (Table.node 105045 [196461226, 617056401]
 Table.leaf
 Table.leaf)
 (Table.node 105094 [1451893754]
 Table.leaf
 Table.leaf))
 (Table.node 105143 [5987593]
 (Table.node 105115 [763058880]
 Table.leaf
 Table.leaf)
 (Table.node 105178 [25399713]
 Table.leaf
 Table.leaf))))
def tablePart454 : Table :=
(Table.node 104604 [245402769]
 tablePart452
 tablePart453)
def tablePart455 : Table :=
(Table.node 105437 [1756840305]
 (Table.node 105283 [218226529]
 (Table.node 105248 [850354571]
 (Table.node 105234 [164813834]
 (Table.node 105206 [498466370]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 105255 [1492012224]
 Table.leaf
 Table.leaf))
 (Table.node 105367 [1326480193]
 (Table.node 105360 [1383657600]
 Table.leaf
 Table.leaf)
 (Table.node 105388 [47047339]
 Table.leaf
 Table.leaf)))
 (Table.node 105514 [722823321]
 (Table.node 105479 [400582675]
 (Table.node 105465 [1046657]
 Table.leaf
 Table.leaf)
 (Table.node 105493 [4163350656]
 Table.leaf
 Table.leaf))
 (Table.node 105570 [675881426]
 (Table.node 105528 [1046720]
 Table.leaf
 Table.leaf)
 (Table.node 105584 [1197419457]
 Table.leaf
 Table.leaf))))
def tablePart456 : Table :=
(Table.node 105836 [94107387]
 (Table.node 105717 [3977112513]
 (Table.node 105640 [344699561]
 (Table.node 105633 [260933466]
 (Table.node 105619 [397053345]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 105668 [3517489, 730000064]
 Table.leaf
 Table.leaf))
 (Table.node 105794 [614586521]
 (Table.node 105773 [524937962]
 Table.leaf
 Table.leaf)
 (Table.node 105822 [630351515]
 Table.leaf
 Table.leaf)))
 (Table.node 105955 [182579554, 1308245186]
 (Table.node 105934 [48577322]
 (Table.node 105899 [391406473]
 Table.leaf
 Table.leaf)
 (Table.node 105941 [191638513]
 Table.leaf
 Table.leaf))
 (Table.node 105983 [1591896953]
 (Table.node 105976 [313758210]
 Table.leaf
 Table.leaf)
 (Table.node 106018 [1308245249]
 Table.leaf
 Table.leaf))))
def tablePart457 : Table :=
(Table.node 105605 [3517426, 730000001]
 tablePart455
 tablePart456)
def tablePart458 : Table :=
(Table.node 105199 [744941018]
 tablePart454
 tablePart457)
def tablePart459 : Table :=
(Table.node 104163 [1187653169]
 tablePart451
 tablePart458)
def tablePart460 : Table :=
(Table.node 106326 [434466434]
 (Table.node 106193 [1047385]
 (Table.node 106123 [2320850297]
 (Table.node 106102 [553056402]
 (Table.node 106074 [115872690]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 106165 [553056465]
 Table.leaf
 Table.leaf))
 (Table.node 106228 [1461424457]
 (Table.node 106207 [40930410]
 Table.leaf
 Table.leaf)
 (Table.node 106263 [434466371]
 Table.leaf
 Table.leaf)))
 (Table.node 106445 [64578097]
 (Table.node 106347 [17988995]
 (Table.node 106333 [3518154, 730000729]
 Table.leaf
 Table.leaf)
 (Table.node 106368 [115167090]
 Table.leaf
 Table.leaf))
 (Table.node 106494 [1692840306]
 (Table.node 106452 [1275186314]
 Table.leaf
 Table.leaf)
 (Table.node 106501 [1294716097]
 Table.leaf
 Table.leaf))))
def tablePart461 : Table :=
(Table.node 106739 [333053409]
 (Table.node 106641 [142344282, 244934210]
 (Table.node 106606 [435290257]
 (Table.node 106585 [793531441]
 (Table.node 106571 [658823322]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 106634 [193874537, 658823385]
 Table.leaf
 Table.leaf))
 (Table.node 106683 [1308245914]
 (Table.node 106676 [333053346]
 Table.leaf
 Table.leaf)
 (Table.node 106718 [1546838121]
 Table.leaf
 Table.leaf)))
 (Table.node 106830 [553057130]
 (Table.node 106767 [8812793]
 (Table.node 106746 [1164243601]
 Table.leaf
 Table.leaf)
 (Table.node 106823 [511409377]
 Table.leaf
 Table.leaf))
 (Table.node 106872 [308935497]
 (Table.node 106837 [552233594]
 Table.leaf
 Table.leaf)
 (Table.node 106879 [503997546]
 Table.leaf
 Table.leaf))))
def tablePart462 : Table :=
(Table.node 106557 [1692840369]
 tablePart460
 tablePart461)
def tablePart463 : Table :=
(Table.node 107131 [51872691]
 (Table.node 106991 [434467099]
 (Table.node 106963 [357524625]
 (Table.node 106949 [148344689]
 (Table.node 106928 [109402849]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 106970 [111049977]
 Table.leaf
 Table.leaf))
 (Table.node 107089 [877298033]
 (Table.node 107040 [3048265]
 Table.leaf
 Table.leaf)
 (Table.node 107096 [1078830777]
 Table.leaf
 Table.leaf)))
 (Table.node 107222 [1692841034]
 (Table.node 107194 [51872754]
 (Table.node 107180 [215287201, 732001609]
 Table.leaf
 Table.leaf)
 (Table.node 107215 [24931154]
 Table.leaf
 Table.leaf))
 (Table.node 107299 [658824050]
 (Table.node 107243 [13166282, 181404352]
 Table.leaf
 Table.leaf)
 (Table.node 107320 [892592634, 944240545]
 Table.leaf
 Table.leaf))))
def tablePart464 : Table :=
(Table.node 107621 [1196950898, 1788960666]
 (Table.node 107509 [2164260864]
 (Table.node 107404 [333054074, 1326011634]
 (Table.node 107397 [1383189041]
 (Table.node 107348 [127756513]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 107502 [578098]
 Table.leaf
 Table.leaf))
 (Table.node 107565 [578161]
 (Table.node 107537 [137521569]
 Table.leaf
 Table.leaf)
 (Table.node 107593 [596823321]
 Table.leaf
 Table.leaf)))
 (Table.node 107691 [594823386, 611647193]
 (Table.node 107642 [729531442]
 (Table.node 107628 [594823323]
 Table.leaf
 Table.leaf)
 (Table.node 107663 [3990080, 1351894673]
 Table.leaf
 Table.leaf))
 (Table.node 107733 [1978022721]
 (Table.node 107705 [169639914, 729531505]
 Table.leaf
 Table.leaf)
 (Table.node 107754 [594823449]
 Table.leaf
 Table.leaf))))
def tablePart465 : Table :=
(Table.node 107341 [856239114]
 tablePart463
 tablePart464)
def tablePart466 : Table :=
(Table.node 106886 [2900272385]
 tablePart462
 tablePart465)
def tablePart467 : Table :=
(Table.node 107957 [1791784578]
 (Table.node 107887 [1165656530]
 (Table.node 107859 [51873419]
 (Table.node 107831 [1340600537]
 (Table.node 107796 [388467145]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 107880 [149051514]
 Table.leaf
 Table.leaf))
 (Table.node 107936 [390937914, 1117420489]
 (Table.node 107894 [487174754]
 Table.leaf
 Table.leaf)
 (Table.node 107943 [2836272386]
 Table.leaf
 Table.leaf)))
 (Table.node 108006 [2836272449]
 (Table.node 107985 [45402850]
 (Table.node 107971 [48108763]
 Table.leaf
 Table.leaf)
 (Table.node 107992 [1074008064]
 Table.leaf
 Table.leaf))
 (Table.node 108048 [45402913]
 (Table.node 108027 [47049978, 1859668121]
 Table.leaf
 Table.leaf)
 (Table.node 108090 [47050041, 1123773689]
 Table.leaf
 Table.leaf))))
def tablePart468 : Table :=
(Table.node 108356 [594824051]
 (Table.node 108286 [1695665674]
 (Table.node 108237 [1131891617]
 (Table.node 108230 [578826]
 (Table.node 108216 [887769921]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 108251 [1673429978]
 Table.leaf
 Table.leaf))
 (Table.node 108314 [937535546]
 (Table.node 108300 [1073773074]
 Table.leaf
 Table.leaf)
 (Table.node 108328 [1647429626]
 Table.leaf
 Table.leaf)))
 (Table.node 108419 [594824114]
 (Table.node 108384 [146934336]
 (Table.node 108370 [729532170]
 Table.leaf
 Table.leaf)
 (Table.node 108398 [1291776769]
 Table.leaf
 Table.leaf))
 (Table.node 108440 [170817139]
 (Table.node 108433 [940476890]
 Table.leaf
 Table.leaf)
 (Table.node 108461 [945653474]
 Table.leaf
 Table.leaf))))
def tablePart469 : Table :=
(Table.node 108195 [1568957610]
 tablePart467
 tablePart468)
def tablePart470 : Table :=
(Table.node 108790 [1999671194]
 (Table.node 108664 [5873465]
 (Table.node 108594 [821886859]
 (Table.node 108538 [29167841, 2020730113]
 (Table.node 108524 [887534931]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 108601 [164817201]
 Table.leaf
 Table.leaf))
 (Table.node 108713 [45403578]
 (Table.node 108671 [193405978, 2836273114]
 Table.leaf
 Table.leaf)
 (Table.node 108755 [47050706]
 Table.leaf
 Table.leaf)))
 (Table.node 108902 [1046243810]
 (Table.node 108825 [2080260794]
 (Table.node 108804 [8344234, 734826809]
 Table.leaf
 Table.leaf)
 (Table.node 108846 [382468096]
 Table.leaf
 Table.leaf))
 (Table.node 108958 [505058466]
 (Table.node 108937 [108937]
 Table.leaf
 Table.leaf)
 (Table.node 108993 [227759808]
 Table.leaf
 Table.leaf))))
def tablePart471 : Table :=
(Table.node 109301 [557883210]
 (Table.node 109161 [338232387]
 (Table.node 109084 [594824779]
 (Table.node 109077 [729062281]
 (Table.node 109042 [30109537]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 109154 [1313071994]
 Table.leaf
 Table.leaf))
 (Table.node 109245 [124817185]
 (Table.node 109217 [1458015625]
 Table.leaf
 Table.leaf)
 (Table.node 109266 [1223658866]
 Table.leaf
 Table.leaf)))
 (Table.node 109441 [1285777713]
 (Table.node 109343 [1630606834]
 (Table.node 109329 [1292483594]
 Table.leaf
 Table.leaf)
 (Table.node 109385 [853770529]
 Table.leaf
 Table.leaf))
 (Table.node 109462 [439293179]
 (Table.node 109448 [58698650]
 Table.leaf
 Table.leaf)
 (Table.node 109497 [3692288064]
 Table.leaf
 Table.leaf))))
def tablePart472 : Table :=
(Table.node 109007 [720473834]
 tablePart470
 tablePart471)
def tablePart473 : Table :=
(Table.node 108468 [250112593]
 tablePart469
 tablePart472)
def tablePart474 : Table :=
(Table.node 107782 [2142613721]
 tablePart466
 tablePart473)
def tablePart475 : Table :=
(Table.node 106067 [362347338]
 tablePart459
 tablePart474)
def tablePart476 : Table :=
(Table.node 109707 [177642048]
 (Table.node 109665 [1099539570]
 (Table.node 109602 [310702962]
 (Table.node 109567 [51051584]
 (Table.node 109560 [1050752]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 109630 [596354762]
 Table.leaf
 Table.leaf))
 (Table.node 109693 [359292090, 1697667114]
 (Table.node 109679 [2139674393]
 Table.leaf
 Table.leaf)
 (Table.node 109700 [3521521, 112817442, 730004096]
 Table.leaf
 Table.leaf)))
 (Table.node 109819 [2868627737]
 (Table.node 109735 [118229331]
 (Table.node 109721 [3506049921]
 Table.leaf
 Table.leaf)
 (Table.node 109770 [663650130]
 Table.leaf
 Table.leaf))
 (Table.node 109875 [337880154]
 (Table.node 109833 [387998586]
 Table.leaf
 Table.leaf)
 (Table.node 109889 [1314249219]
 Table.leaf
 Table.leaf))))
def tablePart477 : Table :=
(Table.node 110197 [553060497]
 (Table.node 110022 [982243874]
 (Table.node 109973 [14933747, 1116951930]
 (Table.node 109959 [982243811]
 (Table.node 109945 [3319811778]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 109987 [1120834361]
 Table.leaf
 Table.leaf))
 (Table.node 110106 [65052354]
 (Table.node 110050 [1308249281]
 Table.leaf
 Table.leaf)
 (Table.node 110127 [1849787705]
 Table.leaf
 Table.leaf)))
 (Table.node 110316 [432823338]
 (Table.node 110267 [139289034]
 (Table.node 110211 [934596218]
 Table.leaf
 Table.leaf)
 (Table.node 110274 [3223692874]
 Table.leaf
 Table.leaf))
 (Table.node 110351 [1663549562]
 (Table.node 110330 [56699499]
 Table.leaf
 Table.leaf)
 (Table.node 110358 [434470466]
 Table.leaf
 Table.leaf))))
def tablePart478 : Table :=
(Table.node 109917 [148582955]
 tablePart476
 tablePart477)
def tablePart479 : Table :=
(Table.node 110582 [323292385]
 (Table.node 110505 [976126609]
 (Table.node 110477 [376940224]
 (Table.node 110393 [5757545]
 (Table.node 110372 [1674961536]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 110498 [1221777714]
 Table.leaf
 Table.leaf))
 (Table.node 110561 [1221777777]
 (Table.node 110526 [1557195041]
 Table.leaf
 Table.leaf)
 (Table.node 110575 [28699282, 1051774986]
 Table.leaf
 Table.leaf)))
 (Table.node 110701 [5404906]
 (Table.node 110666 [658827417]
 (Table.node 110589 [1692844401]
 Table.leaf
 Table.leaf)
 (Table.node 110687 [982244539]
 Table.leaf
 Table.leaf))
 (Table.node 110757 [48817443]
 (Table.node 110722 [1035539571, 1075775529]
 Table.leaf
 Table.leaf)
 (Table.node 110764 [113642049]
 Table.leaf
 Table.leaf))))
def tablePart480 : Table :=
(Table.node 111002 [271880192]
 (Table.node 110841 [734358250]
 (Table.node 110820 [48817506]
 (Table.node 110792 [2774038914]
 (Table.node 110785 [1035539634]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 110827 [113642112, 599650131]
 Table.leaf
 Table.leaf))
 (Table.node 110939 [27170209]
 (Table.node 110890 [75406250, 599650194, 2429209793]
 Table.leaf
 Table.leaf)
 (Table.node 110946 [889537386, 2033085666]
 Table.leaf
 Table.leaf)))
 (Table.node 111142 [2841099194]
 (Table.node 111079 [756123553]
 (Table.node 111030 [227291249]
 Table.leaf
 Table.leaf)
 (Table.node 111114 [2242971650]
 Table.leaf
 Table.leaf))
 (Table.node 111198 [351528761]
 (Table.node 111184 [50229658]
 Table.leaf
 Table.leaf)
 (Table.node 111205 [147407753, 393176514]
 Table.leaf
 Table.leaf))))
def tablePart481 : Table :=
(Table.node 110771 [333057441]
 tablePart479
 tablePart480)
def tablePart482 : Table :=
(Table.node 110365 [247173265]
 tablePart478
 tablePart481)
def tablePart483 : Table :=
(Table.node 111597 [582193]
 (Table.node 111485 [48818171]
 (Table.node 111450 [1035540299]
 (Table.node 111366 [1292015035]
 (Table.node 111331 [166584666]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 111471 [226115200]
 Table.leaf
 Table.leaf))
 (Table.node 111520 [1813082610]
 (Table.node 111492 [113642777]
 Table.leaf
 Table.leaf)
 (Table.node 111555 [599650859, 1579078784]
 Table.leaf
 Table.leaf)))
 (Table.node 111667 [595886203]
 (Table.node 111625 [1317898074]
 (Table.node 111618 [342470208]
 Table.leaf
 Table.leaf)
 (Table.node 111653 [299057762]
 Table.leaf
 Table.leaf))
 (Table.node 111737 [729535537]
 (Table.node 111723 [594827418]
 Table.leaf
 Table.leaf)
 (Table.node 111779 [173173458]
 Table.leaf
 Table.leaf))))
def tablePart484 : Table :=
(Table.node 112122 [47054073, 207880256]
 (Table.node 112038 [2836276481]
 (Table.node 112010 [11406314, 1485312986, 2365209857]
 (Table.node 111947 [11406251, 2365209794]
 (Table.node 111849 [1131659931]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 112024 [2195207066]
 Table.leaf
 Table.leaf))
 (Table.node 112080 [45406945]
 (Table.node 112059 [207880193]
 Table.leaf
 Table.leaf)
 (Table.node 112094 [1593079554]
 Table.leaf
 Table.leaf)))
 (Table.node 112234 [2178971714]
 (Table.node 112199 [1097895018]
 (Table.node 112171 [2178971651]
 Table.leaf
 Table.leaf)
 (Table.node 112227 [423295680]
 Table.leaf
 Table.leaf))
 (Table.node 112290 [2818217, 1369664299]
 (Table.node 112262 [244233937]
 Table.leaf
 Table.leaf)
 (Table.node 112360 [3202988736]
 Table.leaf
 Table.leaf))))
def tablePart485 : Table :=
(Table.node 111786 [594827481, 1671551129]
 tablePart483
 tablePart484)
def tablePart486 : Table :=
(Table.node 112619 [1049306401]
 (Table.node 112500 [1524288]
 (Table.node 112451 [594828146]
 (Table.node 112430 [5288986, 731771561]
 (Table.node 112423 [911656875]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 112479 [320353057]
 Table.leaf
 Table.leaf))
 (Table.node 112563 [1556726482]
 (Table.node 112542 [1702140625]
 Table.leaf
 Table.leaf)
 (Table.node 112605 [194351104]
 Table.leaf
 Table.leaf)))
 (Table.node 112787 [207880921]
 (Table.node 112675 [11406979, 2365210522]
 (Table.node 112654 [1536608594]
 Table.leaf
 Table.leaf)
 (Table.node 112780 [1310016746]
 Table.leaf
 Table.leaf))
 (Table.node 112836 [24230881]
 (Table.node 112829 [1609198202]
 Table.leaf
 Table.leaf)
 (Table.node 112857 [886009827]
 Table.leaf
 Table.leaf))))
def tablePart487 : Table :=
(Table.node 113116 [1482137569]
 (Table.node 113053 [1422960059]
 (Table.node 112976 [753184225]
 (Table.node 112941 [373177920]
 (Table.node 112927 [554827962]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 112990 [1799907392]
 Table.leaf
 Table.leaf))
 (Table.node 113095 [501062537]
 (Table.node 113088 [436237931]
 Table.leaf
 Table.leaf)
 (Table.node 113102 [1442489842]
 Table.leaf
 Table.leaf)))
 (Table.node 113242 [392707955]
 (Table.node 113158 [987070619]
 (Table.node 113144 [606476090]
 Table.leaf
 Table.leaf)
 (Table.node 113228 [1189662267, 1316605538]
 Table.leaf
 Table.leaf))
 (Table.node 113396 [660594882]
 (Table.node 113319 [1694611866]
 Table.leaf
 Table.leaf)
 (Table.node 113431 [666006771]
 Table.leaf
 Table.leaf))))
def tablePart488 : Table :=
(Table.node 112899 [2178972379]
 tablePart486
 tablePart487)
def tablePart489 : Table :=
(Table.node 112402 [973187281]
 tablePart485
 tablePart488)
def tablePart490 : Table :=
(Table.node 111226 [51876786, 1221778442]
 tablePart482
 tablePart489)
def tablePart491 : Table :=
(Table.node 113816 [172704899]
 (Table.node 113683 [1668611801]
 (Table.node 113550 [296118434]
 (Table.node 113529 [17054985]
 (Table.node 113508 [225646641]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 113606 [1870497408]
 Table.leaf
 Table.leaf))
 (Table.node 113697 [1226604522]
 (Table.node 113690 [1025071778]
 Table.leaf
 Table.leaf)
 (Table.node 113725 [3034987329]
 Table.leaf
 Table.leaf)))
 (Table.node 113949 [2848749186]
 (Table.node 113907 [1482373658]
 (Table.node 113823 [2397565145]
 Table.leaf
 Table.leaf)
 (Table.node 113921 [1040366379]
 Table.leaf
 Table.leaf))
 (Table.node 113963 [118468857]
 (Table.node 113956 [53644251]
 Table.leaf
 Table.leaf)
 (Table.node 113998 [309177921]
 Table.leaf
 Table.leaf))))
def tablePart492 : Table :=
(Table.node 114327 [2349658]
 (Table.node 114173 [2662511043]
 (Table.node 114061 [309177984]
 (Table.node 114054 [982247906]
 (Table.node 114047 [1735907393, 2211327002]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 114110 [1735907456]
 Table.leaf
 Table.leaf))
 (Table.node 114264 [422827121]
 (Table.node 114215 [319531250]
 Table.leaf
 Table.leaf)
 (Table.node 114278 [398826739, 2752630282]
 Table.leaf
 Table.leaf)))
 (Table.node 114439 [342943625]
 (Table.node 114390 [595300681]
 (Table.node 114376 [1203898944]
 Table.leaf
 Table.leaf)
 (Table.node 114432 [547064633]
 Table.leaf
 Table.leaf))
 (Table.node 114467 [731303002]
 (Table.node 114453 [596594883]
 Table.leaf
 Table.leaf)
 (Table.node 114481 [192000000]
 Table.leaf
 Table.leaf))))
def tablePart493 : Table :=
(Table.node 114026 [604476939]
 tablePart491
 tablePart492)
def tablePart494 : Table :=
(Table.node 114726 [309178649]
 (Table.node 114593 [1221781809]
 (Table.node 114537 [1055729, 145058105]
 (Table.node 114530 [391532753, 1086132449]
 (Table.node 114516 [596594946]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 114551 [2585921922]
 Table.leaf
 Table.leaf))
 (Table.node 114642 [920365120]
 (Table.node 114600 [1017660801]
 Table.leaf
 Table.leaf)
 (Table.node 114691 [1536140035]
 Table.leaf
 Table.leaf)))
 (Table.node 114775 [1735908121]
 (Table.node 114761 [83763200]
 (Table.node 114754 [899894306]
 Table.leaf
 Table.leaf)
 (Table.node 114768 [2838043946]
 Table.leaf
 Table.leaf))
 (Table.node 114810 [47174410]
 (Table.node 114789 [99528194]
 Table.leaf
 Table.leaf)
 (Table.node 114817 [1035543666]
 Table.leaf
 Table.leaf))))
def tablePart495 : Table :=
(Table.node 115146 [16233059, 2370036602]
 (Table.node 114957 [163411769]
 (Table.node 114922 [599654226]
 (Table.node 114894 [899306201]
 (Table.node 114859 [113646144]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 114950 [1562023074]
 Table.leaf
 Table.leaf))
 (Table.node 115104 [171529697]
 (Table.node 114999 [1439550514]
 Table.leaf
 Table.leaf)
 (Table.node 115139 [2168503858]
 Table.leaf
 Table.leaf)))
 (Table.node 115230 [37998208]
 (Table.node 115174 [1375784931]
 (Table.node 115167 [113411154]
 Table.leaf
 Table.leaf)
 (Table.node 115181 [596595611]
 Table.leaf
 Table.leaf))
 (Table.node 115265 [1316136979]
 (Table.node 115258 [212707001]
 Table.leaf
 Table.leaf)
 (Table.node 115272 [255531251]
 Table.leaf
 Table.leaf))))
def tablePart496 : Table :=
(Table.node 114852 [48821538]
 tablePart494
 tablePart495)
def tablePart497 : Table :=
(Table.node 114502 [191411776, 2566392139]
 tablePart493
 tablePart496)
def tablePart498 : Table :=
(Table.node 115594 [81058106, 3398524608]
 (Table.node 115517 [1545082185]
 (Table.node 115447 [530241841]
 (Table.node 115433 [192118601]
 (Table.node 115370 [2183798459]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 115461 [618831552]
 Table.leaf
 Table.leaf))
 (Table.node 115538 [128000001]
 (Table.node 115524 [1342020018]
 Table.leaf
 Table.leaf)
 (Table.node 115559 [1108016192]
 Table.leaf
 Table.leaf)))
 (Table.node 115783 [921778049]
 (Table.node 115657 [81058169]
 (Table.node 115601 [128000064]
 Table.leaf
 Table.leaf)
 (Table.node 115748 [1155781875]
 Table.leaf
 Table.leaf))
 (Table.node 115846 [35528195]
 (Table.node 115818 [19763201, 594831513]
 Table.leaf
 Table.leaf)
 (Table.node 115881 [19763264]
 Table.leaf
 Table.leaf))))
def tablePart499 : Table :=
(Table.node 116266 [128000729, 2178975746]
 (Table.node 116098 [1122016962]
 (Table.node 116042 [11410346, 2365213889]
 (Table.node 116000 [255531979]
 (Table.node 115993 [213884226]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 116049 [206472395]
 Table.leaf
 Table.leaf))
 (Table.node 116154 [207884288]
 (Table.node 116147 [64823097]
 Table.leaf
 Table.leaf)
 (Table.node 116168 [198825329]
 Table.leaf
 Table.leaf)))
 (Table.node 116364 [6234112, 2731926144]
 (Table.node 116322 [81058834, 935778819]
 (Table.node 116308 [325415793]
 Table.leaf
 Table.leaf)
 (Table.node 116329 [696598409]
 Table.leaf
 Table.leaf))
 (Table.node 116448 [2582982594]
 (Table.node 116378 [2123327881]
 Table.leaf
 Table.leaf)
 (Table.node 116546 [19763929]
 Table.leaf
 Table.leaf))))
def tablePart500 : Table :=
(Table.node 115909 [35528258]
 tablePart498
 tablePart499)
def tablePart501 : Table :=
(Table.node 116784 [984015371]
 (Table.node 116595 [64000002]
 (Table.node 116574 [35528923]
 (Table.node 116567 [1085663890]
 (Table.node 116560 [66000000]
 Table.leaf
 Table.leaf)
 Table.leaf)
 (Table.node 116588 [2545688001, 3311935938]
 Table.leaf
 Table.leaf))
 (Table.node 116721 [64000128]
 (Table.node 116658 [64000065, 80823872]
 Table.leaf
 Table.leaf)
 (Table.node 116749 [1611790400]
 Table.leaf
 Table.leaf)))
 (Table.node 116896 [1673673921]
 (Table.node 116798 [809777216]
 (Table.node 116791 [899425747]
 Table.leaf
 Table.leaf)
 (Table.node 116854 [160472441, 261179985]
 Table.leaf
 Table.leaf))
 (Table.node 117057 [94353906]
 (Table.node 116994 [889425785, 1328844800]
 Table.leaf
 Table.leaf)
 (Table.node 117127 [35058880, 1213784211]
 Table.leaf
 Table.leaf))))
def tablePart502 : Table :=
(Table.node 117470 [191650042]
 (Table.node 117323 [64000730, 1223549274]
 (Table.node 117246 [1740734201]
 (Table.node 117218 [1142606657]
 Table.leaf
 Table.leaf)
 (Table.node 117267 [37529649, 764012224]
 Table.leaf
 Table.leaf))
 (Table.node 117386 [64000793]
 (Table.node 117365 [261415794]
 Table.leaf
 Table.leaf)
 (Table.node 117428 [41176929, 261415857]
 Table.leaf
 Table.leaf)))
 (Table.node 117589 [115413609]
 (Table.node 117547 [1037311131]
 (Table.node 117498 [618362993, 1349904475]
 Table.leaf
 Table.leaf)
 (Table.node 117582 [50589003]
 Table.leaf
 Table.leaf))
 (Table.node 117610 [1399434816]
 (Table.node 117603 [642951739]
 Table.leaf
 Table.leaf)
 (Table.node 117617 [2000001, 1342257409]
 Table.leaf
 Table.leaf))))
def tablePart503 : Table :=
(Table.node 117197 [314004729]
 tablePart501
 tablePart502)
def tablePart504 : Table :=
(Table.node 116553 [1433787267]
 tablePart500
 tablePart503)
def tablePart505 : Table :=
(Table.node 115335 [255531314]
 tablePart497
 tablePart504)
def tablePart506 : Table :=
(Table.node 113501 [334824906, 3221225472]
 tablePart490
 tablePart505)
def tablePart507 : Table :=
(Table.node 109532 [285055410, 641884827]
 tablePart475
 tablePart506)
def tablePart508 : Table :=
(Table.node 102140 [579523465]
 tablePart444
 tablePart507)
def tablePart509 : Table :=
(Table.node 87370 [215502689]
 tablePart381
 tablePart508)
def tablePart510 : Table :=
(Table.node 57683 [116412544]
 tablePart254
 tablePart509)
def table : Table := tablePart510

def checkTriple (s : ℕ) : Bool :=
  (lookup table (s % modulus)).contains s

def checkQuad (r : ℕ) : Bool :=
  (lookup table ((target - r) % modulus)).all fun s =>
    (target < r || target < r+s || !(multSums.contains ((target-r-s)/modulus)))

theorem checkT0 : verify checkTriple 2 (alphabet.drop 0) 1 = true := by rfl
theorem checkT1 : verify checkTriple 2 (alphabet.drop 1) 64 = true := by rfl
theorem checkT2 : verify checkTriple 2 (alphabet.drop 2) 729 = true := by rfl
theorem checkT3 : verify checkTriple 2 (alphabet.drop 3) 4096 = true := by rfl
theorem checkT4 : verify checkTriple 2 (alphabet.drop 4) 15625 = true := by rfl
theorem checkT5 : verify checkTriple 2 (alphabet.drop 5) 46656 = true := by rfl
theorem checkT6 : verify checkTriple 2 (alphabet.drop 6) 262144 = true := by rfl
theorem checkT7 : verify checkTriple 2 (alphabet.drop 7) 531441 = true := by rfl
theorem checkT8 : verify checkTriple 2 (alphabet.drop 8) 1000000 = true := by rfl
theorem checkT9 : verify checkTriple 2 (alphabet.drop 9) 1771561 = true := by rfl
theorem checkT10 : verify checkTriple 2 (alphabet.drop 10) 2985984 = true := by rfl
theorem checkT11 : verify checkTriple 2 (alphabet.drop 11) 4826809 = true := by rfl
theorem checkT12 : verify checkTriple 2 (alphabet.drop 12) 11390625 = true := by rfl
theorem checkT13 : verify checkTriple 2 (alphabet.drop 13) 16777216 = true := by rfl
theorem checkT14 : verify checkTriple 2 (alphabet.drop 14) 24137569 = true := by rfl
theorem checkT15 : verify checkTriple 2 (alphabet.drop 15) 34012224 = true := by rfl
theorem checkT16 : verify checkTriple 2 (alphabet.drop 16) 47045881 = true := by rfl
theorem checkT17 : verify checkTriple 2 (alphabet.drop 17) 64000000 = true := by rfl
theorem checkT18 : verify checkTriple 2 (alphabet.drop 18) 113379904 = true := by rfl
theorem checkT19 : verify checkTriple 2 (alphabet.drop 19) 148035889 = true := by rfl
theorem checkT20 : verify checkTriple 2 (alphabet.drop 20) 191102976 = true := by rfl
theorem checkT21 : verify checkTriple 2 (alphabet.drop 21) 244140625 = true := by rfl
theorem checkT22 : verify checkTriple 2 (alphabet.drop 22) 308915776 = true := by rfl
theorem checkT23 : verify checkTriple 2 (alphabet.drop 23) 387420489 = true := by rfl
theorem checkT24 : verify checkTriple 2 (alphabet.drop 24) 594823321 = true := by rfl
theorem checkT25 : verify checkTriple 2 (alphabet.drop 25) 729000000 = true := by rfl
theorem checkT26 : verify checkTriple 2 (alphabet.drop 26) 887503681 = true := by rfl
theorem checkT27 : verify checkTriple 2 (alphabet.drop 27) 1073741824 = true := by rfl
theorem checkT28 : verify checkTriple 2 (alphabet.drop 28) 1291467969 = true := by rfl
theorem checkT29 : verify checkTriple 2 (alphabet.drop 29) 1544804416 = true := by rfl
theorem allTriples : verify checkTriple 3 alphabet 0 = true := by
  apply verify_cons_true
  · exact checkT0
  apply verify_cons_true
  · exact checkT1
  apply verify_cons_true
  · exact checkT2
  apply verify_cons_true
  · exact checkT3
  apply verify_cons_true
  · exact checkT4
  apply verify_cons_true
  · exact checkT5
  apply verify_cons_true
  · exact checkT6
  apply verify_cons_true
  · exact checkT7
  apply verify_cons_true
  · exact checkT8
  apply verify_cons_true
  · exact checkT9
  apply verify_cons_true
  · exact checkT10
  apply verify_cons_true
  · exact checkT11
  apply verify_cons_true
  · exact checkT12
  apply verify_cons_true
  · exact checkT13
  apply verify_cons_true
  · exact checkT14
  apply verify_cons_true
  · exact checkT15
  apply verify_cons_true
  · exact checkT16
  apply verify_cons_true
  · exact checkT17
  apply verify_cons_true
  · exact checkT18
  apply verify_cons_true
  · exact checkT19
  apply verify_cons_true
  · exact checkT20
  apply verify_cons_true
  · exact checkT21
  apply verify_cons_true
  · exact checkT22
  apply verify_cons_true
  · exact checkT23
  apply verify_cons_true
  · exact checkT24
  apply verify_cons_true
  · exact checkT25
  apply verify_cons_true
  · exact checkT26
  apply verify_cons_true
  · exact checkT27
  apply verify_cons_true
  · exact checkT28
  apply verify_cons_true
  · exact checkT29
  rfl
theorem checkQ0_0 : verify checkQuad 2 (alphabet.drop 0) 2 = true := by rfl
theorem checkQ0_1 : verify checkQuad 2 (alphabet.drop 1) 65 = true := by rfl
theorem checkQ0_2 : verify checkQuad 2 (alphabet.drop 2) 730 = true := by rfl
theorem checkQ0_3 : verify checkQuad 2 (alphabet.drop 3) 4097 = true := by rfl
theorem checkQ0_4 : verify checkQuad 2 (alphabet.drop 4) 15626 = true := by rfl
theorem checkQ0_5 : verify checkQuad 2 (alphabet.drop 5) 46657 = true := by rfl
theorem checkQ0_6 : verify checkQuad 2 (alphabet.drop 6) 262145 = true := by rfl
theorem checkQ0_7 : verify checkQuad 2 (alphabet.drop 7) 531442 = true := by rfl
theorem checkQ0_8 : verify checkQuad 2 (alphabet.drop 8) 1000001 = true := by rfl
theorem checkQ0_9 : verify checkQuad 2 (alphabet.drop 9) 1771562 = true := by rfl
theorem checkQ0_10 : verify checkQuad 2 (alphabet.drop 10) 2985985 = true := by rfl
theorem checkQ0_11 : verify checkQuad 2 (alphabet.drop 11) 4826810 = true := by rfl
theorem checkQ0_12 : verify checkQuad 2 (alphabet.drop 12) 11390626 = true := by rfl
theorem checkQ0_13 : verify checkQuad 2 (alphabet.drop 13) 16777217 = true := by rfl
theorem checkQ0_14 : verify checkQuad 2 (alphabet.drop 14) 24137570 = true := by rfl
theorem checkQ0_15 : verify checkQuad 2 (alphabet.drop 15) 34012225 = true := by rfl
theorem checkQ0_16 : verify checkQuad 2 (alphabet.drop 16) 47045882 = true := by rfl
theorem checkQ0_17 : verify checkQuad 2 (alphabet.drop 17) 64000001 = true := by rfl
theorem checkQ0_18 : verify checkQuad 2 (alphabet.drop 18) 113379905 = true := by rfl
theorem checkQ0_19 : verify checkQuad 2 (alphabet.drop 19) 148035890 = true := by rfl
theorem checkQ0_20 : verify checkQuad 2 (alphabet.drop 20) 191102977 = true := by rfl
theorem checkQ0_21 : verify checkQuad 2 (alphabet.drop 21) 244140626 = true := by rfl
theorem checkQ0_22 : verify checkQuad 2 (alphabet.drop 22) 308915777 = true := by rfl
theorem checkQ0_23 : verify checkQuad 2 (alphabet.drop 23) 387420490 = true := by rfl
theorem checkQ0_24 : verify checkQuad 2 (alphabet.drop 24) 594823322 = true := by rfl
theorem checkQ0_25 : verify checkQuad 2 (alphabet.drop 25) 729000001 = true := by rfl
theorem checkQ0_26 : verify checkQuad 2 (alphabet.drop 26) 887503682 = true := by rfl
theorem checkQ0_27 : verify checkQuad 2 (alphabet.drop 27) 1073741825 = true := by rfl
theorem checkQ0_28 : verify checkQuad 2 (alphabet.drop 28) 1291467970 = true := by rfl
theorem checkQ0_29 : verify checkQuad 2 (alphabet.drop 29) 1544804417 = true := by rfl
theorem checkRow0 : verify checkQuad 3 (alphabet.drop 0) 1 = true := by
  apply verify_cons_true
  · exact checkQ0_0
  apply verify_cons_true
  · exact checkQ0_1
  apply verify_cons_true
  · exact checkQ0_2
  apply verify_cons_true
  · exact checkQ0_3
  apply verify_cons_true
  · exact checkQ0_4
  apply verify_cons_true
  · exact checkQ0_5
  apply verify_cons_true
  · exact checkQ0_6
  apply verify_cons_true
  · exact checkQ0_7
  apply verify_cons_true
  · exact checkQ0_8
  apply verify_cons_true
  · exact checkQ0_9
  apply verify_cons_true
  · exact checkQ0_10
  apply verify_cons_true
  · exact checkQ0_11
  apply verify_cons_true
  · exact checkQ0_12
  apply verify_cons_true
  · exact checkQ0_13
  apply verify_cons_true
  · exact checkQ0_14
  apply verify_cons_true
  · exact checkQ0_15
  apply verify_cons_true
  · exact checkQ0_16
  apply verify_cons_true
  · exact checkQ0_17
  apply verify_cons_true
  · exact checkQ0_18
  apply verify_cons_true
  · exact checkQ0_19
  apply verify_cons_true
  · exact checkQ0_20
  apply verify_cons_true
  · exact checkQ0_21
  apply verify_cons_true
  · exact checkQ0_22
  apply verify_cons_true
  · exact checkQ0_23
  apply verify_cons_true
  · exact checkQ0_24
  apply verify_cons_true
  · exact checkQ0_25
  apply verify_cons_true
  · exact checkQ0_26
  apply verify_cons_true
  · exact checkQ0_27
  apply verify_cons_true
  · exact checkQ0_28
  apply verify_cons_true
  · exact checkQ0_29
  rfl
theorem checkQ1_1 : verify checkQuad 2 (alphabet.drop 1) 128 = true := by rfl
theorem checkQ1_2 : verify checkQuad 2 (alphabet.drop 2) 793 = true := by rfl
theorem checkQ1_3 : verify checkQuad 2 (alphabet.drop 3) 4160 = true := by rfl
theorem checkQ1_4 : verify checkQuad 2 (alphabet.drop 4) 15689 = true := by rfl
theorem checkQ1_5 : verify checkQuad 2 (alphabet.drop 5) 46720 = true := by rfl
theorem checkQ1_6 : verify checkQuad 2 (alphabet.drop 6) 262208 = true := by rfl
theorem checkQ1_7 : verify checkQuad 2 (alphabet.drop 7) 531505 = true := by rfl
theorem checkQ1_8 : verify checkQuad 2 (alphabet.drop 8) 1000064 = true := by rfl
theorem checkQ1_9 : verify checkQuad 2 (alphabet.drop 9) 1771625 = true := by rfl
theorem checkQ1_10 : verify checkQuad 2 (alphabet.drop 10) 2986048 = true := by rfl
theorem checkQ1_11 : verify checkQuad 2 (alphabet.drop 11) 4826873 = true := by rfl
theorem checkQ1_12 : verify checkQuad 2 (alphabet.drop 12) 11390689 = true := by rfl
theorem checkQ1_13 : verify checkQuad 2 (alphabet.drop 13) 16777280 = true := by rfl
theorem checkQ1_14 : verify checkQuad 2 (alphabet.drop 14) 24137633 = true := by rfl
theorem checkQ1_15 : verify checkQuad 2 (alphabet.drop 15) 34012288 = true := by rfl
theorem checkQ1_16 : verify checkQuad 2 (alphabet.drop 16) 47045945 = true := by rfl
theorem checkQ1_17 : verify checkQuad 2 (alphabet.drop 17) 64000064 = true := by rfl
theorem checkQ1_18 : verify checkQuad 2 (alphabet.drop 18) 113379968 = true := by rfl
theorem checkQ1_19 : verify checkQuad 2 (alphabet.drop 19) 148035953 = true := by rfl
theorem checkQ1_20 : verify checkQuad 2 (alphabet.drop 20) 191103040 = true := by rfl
theorem checkQ1_21 : verify checkQuad 2 (alphabet.drop 21) 244140689 = true := by rfl
theorem checkQ1_22 : verify checkQuad 2 (alphabet.drop 22) 308915840 = true := by rfl
theorem checkQ1_23 : verify checkQuad 2 (alphabet.drop 23) 387420553 = true := by rfl
theorem checkQ1_24 : verify checkQuad 2 (alphabet.drop 24) 594823385 = true := by rfl
theorem checkQ1_25 : verify checkQuad 2 (alphabet.drop 25) 729000064 = true := by rfl
theorem checkQ1_26 : verify checkQuad 2 (alphabet.drop 26) 887503745 = true := by rfl
theorem checkQ1_27 : verify checkQuad 2 (alphabet.drop 27) 1073741888 = true := by rfl
theorem checkQ1_28 : verify checkQuad 2 (alphabet.drop 28) 1291468033 = true := by rfl
theorem checkQ1_29 : verify checkQuad 2 (alphabet.drop 29) 1544804480 = true := by rfl
theorem checkRow1 : verify checkQuad 3 (alphabet.drop 1) 64 = true := by
  apply verify_cons_true
  · exact checkQ1_1
  apply verify_cons_true
  · exact checkQ1_2
  apply verify_cons_true
  · exact checkQ1_3
  apply verify_cons_true
  · exact checkQ1_4
  apply verify_cons_true
  · exact checkQ1_5
  apply verify_cons_true
  · exact checkQ1_6
  apply verify_cons_true
  · exact checkQ1_7
  apply verify_cons_true
  · exact checkQ1_8
  apply verify_cons_true
  · exact checkQ1_9
  apply verify_cons_true
  · exact checkQ1_10
  apply verify_cons_true
  · exact checkQ1_11
  apply verify_cons_true
  · exact checkQ1_12
  apply verify_cons_true
  · exact checkQ1_13
  apply verify_cons_true
  · exact checkQ1_14
  apply verify_cons_true
  · exact checkQ1_15
  apply verify_cons_true
  · exact checkQ1_16
  apply verify_cons_true
  · exact checkQ1_17
  apply verify_cons_true
  · exact checkQ1_18
  apply verify_cons_true
  · exact checkQ1_19
  apply verify_cons_true
  · exact checkQ1_20
  apply verify_cons_true
  · exact checkQ1_21
  apply verify_cons_true
  · exact checkQ1_22
  apply verify_cons_true
  · exact checkQ1_23
  apply verify_cons_true
  · exact checkQ1_24
  apply verify_cons_true
  · exact checkQ1_25
  apply verify_cons_true
  · exact checkQ1_26
  apply verify_cons_true
  · exact checkQ1_27
  apply verify_cons_true
  · exact checkQ1_28
  apply verify_cons_true
  · exact checkQ1_29
  rfl
theorem checkQ2_2 : verify checkQuad 2 (alphabet.drop 2) 1458 = true := by rfl
theorem checkQ2_3 : verify checkQuad 2 (alphabet.drop 3) 4825 = true := by rfl
theorem checkQ2_4 : verify checkQuad 2 (alphabet.drop 4) 16354 = true := by rfl
theorem checkQ2_5 : verify checkQuad 2 (alphabet.drop 5) 47385 = true := by rfl
theorem checkQ2_6 : verify checkQuad 2 (alphabet.drop 6) 262873 = true := by rfl
theorem checkQ2_7 : verify checkQuad 2 (alphabet.drop 7) 532170 = true := by rfl
theorem checkQ2_8 : verify checkQuad 2 (alphabet.drop 8) 1000729 = true := by rfl
theorem checkQ2_9 : verify checkQuad 2 (alphabet.drop 9) 1772290 = true := by rfl
theorem checkQ2_10 : verify checkQuad 2 (alphabet.drop 10) 2986713 = true := by rfl
theorem checkQ2_11 : verify checkQuad 2 (alphabet.drop 11) 4827538 = true := by rfl
theorem checkQ2_12 : verify checkQuad 2 (alphabet.drop 12) 11391354 = true := by rfl
theorem checkQ2_13 : verify checkQuad 2 (alphabet.drop 13) 16777945 = true := by rfl
theorem checkQ2_14 : verify checkQuad 2 (alphabet.drop 14) 24138298 = true := by rfl
theorem checkQ2_15 : verify checkQuad 2 (alphabet.drop 15) 34012953 = true := by rfl
theorem checkQ2_16 : verify checkQuad 2 (alphabet.drop 16) 47046610 = true := by rfl
theorem checkQ2_17 : verify checkQuad 2 (alphabet.drop 17) 64000729 = true := by rfl
theorem checkQ2_18 : verify checkQuad 2 (alphabet.drop 18) 113380633 = true := by rfl
theorem checkQ2_19 : verify checkQuad 2 (alphabet.drop 19) 148036618 = true := by rfl
theorem checkQ2_20 : verify checkQuad 2 (alphabet.drop 20) 191103705 = true := by rfl
theorem checkQ2_21 : verify checkQuad 2 (alphabet.drop 21) 244141354 = true := by rfl
theorem checkQ2_22 : verify checkQuad 2 (alphabet.drop 22) 308916505 = true := by rfl
theorem checkQ2_23 : verify checkQuad 2 (alphabet.drop 23) 387421218 = true := by rfl
theorem checkQ2_24 : verify checkQuad 2 (alphabet.drop 24) 594824050 = true := by rfl
theorem checkQ2_25 : verify checkQuad 2 (alphabet.drop 25) 729000729 = true := by rfl
theorem checkQ2_26 : verify checkQuad 2 (alphabet.drop 26) 887504410 = true := by rfl
theorem checkQ2_27 : verify checkQuad 2 (alphabet.drop 27) 1073742553 = true := by rfl
theorem checkQ2_28 : verify checkQuad 2 (alphabet.drop 28) 1291468698 = true := by rfl
theorem checkQ2_29 : verify checkQuad 2 (alphabet.drop 29) 1544805145 = true := by rfl
theorem checkRow2 : verify checkQuad 3 (alphabet.drop 2) 729 = true := by
  apply verify_cons_true
  · exact checkQ2_2
  apply verify_cons_true
  · exact checkQ2_3
  apply verify_cons_true
  · exact checkQ2_4
  apply verify_cons_true
  · exact checkQ2_5
  apply verify_cons_true
  · exact checkQ2_6
  apply verify_cons_true
  · exact checkQ2_7
  apply verify_cons_true
  · exact checkQ2_8
  apply verify_cons_true
  · exact checkQ2_9
  apply verify_cons_true
  · exact checkQ2_10
  apply verify_cons_true
  · exact checkQ2_11
  apply verify_cons_true
  · exact checkQ2_12
  apply verify_cons_true
  · exact checkQ2_13
  apply verify_cons_true
  · exact checkQ2_14
  apply verify_cons_true
  · exact checkQ2_15
  apply verify_cons_true
  · exact checkQ2_16
  apply verify_cons_true
  · exact checkQ2_17
  apply verify_cons_true
  · exact checkQ2_18
  apply verify_cons_true
  · exact checkQ2_19
  apply verify_cons_true
  · exact checkQ2_20
  apply verify_cons_true
  · exact checkQ2_21
  apply verify_cons_true
  · exact checkQ2_22
  apply verify_cons_true
  · exact checkQ2_23
  apply verify_cons_true
  · exact checkQ2_24
  apply verify_cons_true
  · exact checkQ2_25
  apply verify_cons_true
  · exact checkQ2_26
  apply verify_cons_true
  · exact checkQ2_27
  apply verify_cons_true
  · exact checkQ2_28
  apply verify_cons_true
  · exact checkQ2_29
  rfl
theorem checkQ3_3 : verify checkQuad 2 (alphabet.drop 3) 8192 = true := by rfl
theorem checkQ3_4 : verify checkQuad 2 (alphabet.drop 4) 19721 = true := by rfl
theorem checkQ3_5 : verify checkQuad 2 (alphabet.drop 5) 50752 = true := by rfl
theorem checkQ3_6 : verify checkQuad 2 (alphabet.drop 6) 266240 = true := by rfl
theorem checkQ3_7 : verify checkQuad 2 (alphabet.drop 7) 535537 = true := by rfl
theorem checkQ3_8 : verify checkQuad 2 (alphabet.drop 8) 1004096 = true := by rfl
theorem checkQ3_9 : verify checkQuad 2 (alphabet.drop 9) 1775657 = true := by rfl
theorem checkQ3_10 : verify checkQuad 2 (alphabet.drop 10) 2990080 = true := by rfl
theorem checkQ3_11 : verify checkQuad 2 (alphabet.drop 11) 4830905 = true := by rfl
theorem checkQ3_12 : verify checkQuad 2 (alphabet.drop 12) 11394721 = true := by rfl
theorem checkQ3_13 : verify checkQuad 2 (alphabet.drop 13) 16781312 = true := by rfl
theorem checkQ3_14 : verify checkQuad 2 (alphabet.drop 14) 24141665 = true := by rfl
theorem checkQ3_15 : verify checkQuad 2 (alphabet.drop 15) 34016320 = true := by rfl
theorem checkQ3_16 : verify checkQuad 2 (alphabet.drop 16) 47049977 = true := by rfl
theorem checkQ3_17 : verify checkQuad 2 (alphabet.drop 17) 64004096 = true := by rfl
theorem checkQ3_18 : verify checkQuad 2 (alphabet.drop 18) 113384000 = true := by rfl
theorem checkQ3_19 : verify checkQuad 2 (alphabet.drop 19) 148039985 = true := by rfl
theorem checkQ3_20 : verify checkQuad 2 (alphabet.drop 20) 191107072 = true := by rfl
theorem checkQ3_21 : verify checkQuad 2 (alphabet.drop 21) 244144721 = true := by rfl
theorem checkQ3_22 : verify checkQuad 2 (alphabet.drop 22) 308919872 = true := by rfl
theorem checkQ3_23 : verify checkQuad 2 (alphabet.drop 23) 387424585 = true := by rfl
theorem checkQ3_24 : verify checkQuad 2 (alphabet.drop 24) 594827417 = true := by rfl
theorem checkQ3_25 : verify checkQuad 2 (alphabet.drop 25) 729004096 = true := by rfl
theorem checkQ3_26 : verify checkQuad 2 (alphabet.drop 26) 887507777 = true := by rfl
theorem checkQ3_27 : verify checkQuad 2 (alphabet.drop 27) 1073745920 = true := by rfl
theorem checkQ3_28 : verify checkQuad 2 (alphabet.drop 28) 1291472065 = true := by rfl
theorem checkQ3_29 : verify checkQuad 2 (alphabet.drop 29) 1544808512 = true := by rfl
theorem checkRow3 : verify checkQuad 3 (alphabet.drop 3) 4096 = true := by
  apply verify_cons_true
  · exact checkQ3_3
  apply verify_cons_true
  · exact checkQ3_4
  apply verify_cons_true
  · exact checkQ3_5
  apply verify_cons_true
  · exact checkQ3_6
  apply verify_cons_true
  · exact checkQ3_7
  apply verify_cons_true
  · exact checkQ3_8
  apply verify_cons_true
  · exact checkQ3_9
  apply verify_cons_true
  · exact checkQ3_10
  apply verify_cons_true
  · exact checkQ3_11
  apply verify_cons_true
  · exact checkQ3_12
  apply verify_cons_true
  · exact checkQ3_13
  apply verify_cons_true
  · exact checkQ3_14
  apply verify_cons_true
  · exact checkQ3_15
  apply verify_cons_true
  · exact checkQ3_16
  apply verify_cons_true
  · exact checkQ3_17
  apply verify_cons_true
  · exact checkQ3_18
  apply verify_cons_true
  · exact checkQ3_19
  apply verify_cons_true
  · exact checkQ3_20
  apply verify_cons_true
  · exact checkQ3_21
  apply verify_cons_true
  · exact checkQ3_22
  apply verify_cons_true
  · exact checkQ3_23
  apply verify_cons_true
  · exact checkQ3_24
  apply verify_cons_true
  · exact checkQ3_25
  apply verify_cons_true
  · exact checkQ3_26
  apply verify_cons_true
  · exact checkQ3_27
  apply verify_cons_true
  · exact checkQ3_28
  apply verify_cons_true
  · exact checkQ3_29
  rfl
theorem checkQ4_4 : verify checkQuad 2 (alphabet.drop 4) 31250 = true := by rfl
theorem checkQ4_5 : verify checkQuad 2 (alphabet.drop 5) 62281 = true := by rfl
theorem checkQ4_6 : verify checkQuad 2 (alphabet.drop 6) 277769 = true := by rfl
theorem checkQ4_7 : verify checkQuad 2 (alphabet.drop 7) 547066 = true := by rfl
theorem checkQ4_8 : verify checkQuad 2 (alphabet.drop 8) 1015625 = true := by rfl
theorem checkQ4_9 : verify checkQuad 2 (alphabet.drop 9) 1787186 = true := by rfl
theorem checkQ4_10 : verify checkQuad 2 (alphabet.drop 10) 3001609 = true := by rfl
theorem checkQ4_11 : verify checkQuad 2 (alphabet.drop 11) 4842434 = true := by rfl
theorem checkQ4_12 : verify checkQuad 2 (alphabet.drop 12) 11406250 = true := by rfl
theorem checkQ4_13 : verify checkQuad 2 (alphabet.drop 13) 16792841 = true := by rfl
theorem checkQ4_14 : verify checkQuad 2 (alphabet.drop 14) 24153194 = true := by rfl
theorem checkQ4_15 : verify checkQuad 2 (alphabet.drop 15) 34027849 = true := by rfl
theorem checkQ4_16 : verify checkQuad 2 (alphabet.drop 16) 47061506 = true := by rfl
theorem checkQ4_17 : verify checkQuad 2 (alphabet.drop 17) 64015625 = true := by rfl
theorem checkQ4_18 : verify checkQuad 2 (alphabet.drop 18) 113395529 = true := by rfl
theorem checkQ4_19 : verify checkQuad 2 (alphabet.drop 19) 148051514 = true := by rfl
theorem checkQ4_20 : verify checkQuad 2 (alphabet.drop 20) 191118601 = true := by rfl
theorem checkQ4_21 : verify checkQuad 2 (alphabet.drop 21) 244156250 = true := by rfl
theorem checkQ4_22 : verify checkQuad 2 (alphabet.drop 22) 308931401 = true := by rfl
theorem checkQ4_23 : verify checkQuad 2 (alphabet.drop 23) 387436114 = true := by rfl
theorem checkQ4_24 : verify checkQuad 2 (alphabet.drop 24) 594838946 = true := by rfl
theorem checkQ4_25 : verify checkQuad 2 (alphabet.drop 25) 729015625 = true := by rfl
theorem checkQ4_26 : verify checkQuad 2 (alphabet.drop 26) 887519306 = true := by rfl
theorem checkQ4_27 : verify checkQuad 2 (alphabet.drop 27) 1073757449 = true := by rfl
theorem checkQ4_28 : verify checkQuad 2 (alphabet.drop 28) 1291483594 = true := by rfl
theorem checkQ4_29 : verify checkQuad 2 (alphabet.drop 29) 1544820041 = true := by rfl
theorem checkRow4 : verify checkQuad 3 (alphabet.drop 4) 15625 = true := by
  apply verify_cons_true
  · exact checkQ4_4
  apply verify_cons_true
  · exact checkQ4_5
  apply verify_cons_true
  · exact checkQ4_6
  apply verify_cons_true
  · exact checkQ4_7
  apply verify_cons_true
  · exact checkQ4_8
  apply verify_cons_true
  · exact checkQ4_9
  apply verify_cons_true
  · exact checkQ4_10
  apply verify_cons_true
  · exact checkQ4_11
  apply verify_cons_true
  · exact checkQ4_12
  apply verify_cons_true
  · exact checkQ4_13
  apply verify_cons_true
  · exact checkQ4_14
  apply verify_cons_true
  · exact checkQ4_15
  apply verify_cons_true
  · exact checkQ4_16
  apply verify_cons_true
  · exact checkQ4_17
  apply verify_cons_true
  · exact checkQ4_18
  apply verify_cons_true
  · exact checkQ4_19
  apply verify_cons_true
  · exact checkQ4_20
  apply verify_cons_true
  · exact checkQ4_21
  apply verify_cons_true
  · exact checkQ4_22
  apply verify_cons_true
  · exact checkQ4_23
  apply verify_cons_true
  · exact checkQ4_24
  apply verify_cons_true
  · exact checkQ4_25
  apply verify_cons_true
  · exact checkQ4_26
  apply verify_cons_true
  · exact checkQ4_27
  apply verify_cons_true
  · exact checkQ4_28
  apply verify_cons_true
  · exact checkQ4_29
  rfl
theorem checkQ5_5 : verify checkQuad 2 (alphabet.drop 5) 93312 = true := by rfl
theorem checkQ5_6 : verify checkQuad 2 (alphabet.drop 6) 308800 = true := by rfl
theorem checkQ5_7 : verify checkQuad 2 (alphabet.drop 7) 578097 = true := by rfl
theorem checkQ5_8 : verify checkQuad 2 (alphabet.drop 8) 1046656 = true := by rfl
theorem checkQ5_9 : verify checkQuad 2 (alphabet.drop 9) 1818217 = true := by rfl
theorem checkQ5_10 : verify checkQuad 2 (alphabet.drop 10) 3032640 = true := by rfl
theorem checkQ5_11 : verify checkQuad 2 (alphabet.drop 11) 4873465 = true := by rfl
theorem checkQ5_12 : verify checkQuad 2 (alphabet.drop 12) 11437281 = true := by rfl
theorem checkQ5_13 : verify checkQuad 2 (alphabet.drop 13) 16823872 = true := by rfl
theorem checkQ5_14 : verify checkQuad 2 (alphabet.drop 14) 24184225 = true := by rfl
theorem checkQ5_15 : verify checkQuad 2 (alphabet.drop 15) 34058880 = true := by rfl
theorem checkQ5_16 : verify checkQuad 2 (alphabet.drop 16) 47092537 = true := by rfl
theorem checkQ5_17 : verify checkQuad 2 (alphabet.drop 17) 64046656 = true := by rfl
theorem checkQ5_18 : verify checkQuad 2 (alphabet.drop 18) 113426560 = true := by rfl
theorem checkQ5_19 : verify checkQuad 2 (alphabet.drop 19) 148082545 = true := by rfl
theorem checkQ5_20 : verify checkQuad 2 (alphabet.drop 20) 191149632 = true := by rfl
theorem checkQ5_21 : verify checkQuad 2 (alphabet.drop 21) 244187281 = true := by rfl
theorem checkQ5_22 : verify checkQuad 2 (alphabet.drop 22) 308962432 = true := by rfl
theorem checkQ5_23 : verify checkQuad 2 (alphabet.drop 23) 387467145 = true := by rfl
theorem checkQ5_24 : verify checkQuad 2 (alphabet.drop 24) 594869977 = true := by rfl
theorem checkQ5_25 : verify checkQuad 2 (alphabet.drop 25) 729046656 = true := by rfl
theorem checkQ5_26 : verify checkQuad 2 (alphabet.drop 26) 887550337 = true := by rfl
theorem checkQ5_27 : verify checkQuad 2 (alphabet.drop 27) 1073788480 = true := by rfl
theorem checkQ5_28 : verify checkQuad 2 (alphabet.drop 28) 1291514625 = true := by rfl
theorem checkQ5_29 : verify checkQuad 2 (alphabet.drop 29) 1544851072 = true := by rfl
theorem checkRow5 : verify checkQuad 3 (alphabet.drop 5) 46656 = true := by
  apply verify_cons_true
  · exact checkQ5_5
  apply verify_cons_true
  · exact checkQ5_6
  apply verify_cons_true
  · exact checkQ5_7
  apply verify_cons_true
  · exact checkQ5_8
  apply verify_cons_true
  · exact checkQ5_9
  apply verify_cons_true
  · exact checkQ5_10
  apply verify_cons_true
  · exact checkQ5_11
  apply verify_cons_true
  · exact checkQ5_12
  apply verify_cons_true
  · exact checkQ5_13
  apply verify_cons_true
  · exact checkQ5_14
  apply verify_cons_true
  · exact checkQ5_15
  apply verify_cons_true
  · exact checkQ5_16
  apply verify_cons_true
  · exact checkQ5_17
  apply verify_cons_true
  · exact checkQ5_18
  apply verify_cons_true
  · exact checkQ5_19
  apply verify_cons_true
  · exact checkQ5_20
  apply verify_cons_true
  · exact checkQ5_21
  apply verify_cons_true
  · exact checkQ5_22
  apply verify_cons_true
  · exact checkQ5_23
  apply verify_cons_true
  · exact checkQ5_24
  apply verify_cons_true
  · exact checkQ5_25
  apply verify_cons_true
  · exact checkQ5_26
  apply verify_cons_true
  · exact checkQ5_27
  apply verify_cons_true
  · exact checkQ5_28
  apply verify_cons_true
  · exact checkQ5_29
  rfl
theorem checkQ6_6 : verify checkQuad 2 (alphabet.drop 6) 524288 = true := by rfl
theorem checkQ6_7 : verify checkQuad 2 (alphabet.drop 7) 793585 = true := by rfl
theorem checkQ6_8 : verify checkQuad 2 (alphabet.drop 8) 1262144 = true := by rfl
theorem checkQ6_9 : verify checkQuad 2 (alphabet.drop 9) 2033705 = true := by rfl
theorem checkQ6_10 : verify checkQuad 2 (alphabet.drop 10) 3248128 = true := by rfl
theorem checkQ6_11 : verify checkQuad 2 (alphabet.drop 11) 5088953 = true := by rfl
theorem checkQ6_12 : verify checkQuad 2 (alphabet.drop 12) 11652769 = true := by rfl
theorem checkQ6_13 : verify checkQuad 2 (alphabet.drop 13) 17039360 = true := by rfl
theorem checkQ6_14 : verify checkQuad 2 (alphabet.drop 14) 24399713 = true := by rfl
theorem checkQ6_15 : verify checkQuad 2 (alphabet.drop 15) 34274368 = true := by rfl
theorem checkQ6_16 : verify checkQuad 2 (alphabet.drop 16) 47308025 = true := by rfl
theorem checkQ6_17 : verify checkQuad 2 (alphabet.drop 17) 64262144 = true := by rfl
theorem checkQ6_18 : verify checkQuad 2 (alphabet.drop 18) 113642048 = true := by rfl
theorem checkQ6_19 : verify checkQuad 2 (alphabet.drop 19) 148298033 = true := by rfl
theorem checkQ6_20 : verify checkQuad 2 (alphabet.drop 20) 191365120 = true := by rfl
theorem checkQ6_21 : verify checkQuad 2 (alphabet.drop 21) 244402769 = true := by rfl
theorem checkQ6_22 : verify checkQuad 2 (alphabet.drop 22) 309177920 = true := by rfl
theorem checkQ6_23 : verify checkQuad 2 (alphabet.drop 23) 387682633 = true := by rfl
theorem checkQ6_24 : verify checkQuad 2 (alphabet.drop 24) 595085465 = true := by rfl
theorem checkQ6_25 : verify checkQuad 2 (alphabet.drop 25) 729262144 = true := by rfl
theorem checkQ6_26 : verify checkQuad 2 (alphabet.drop 26) 887765825 = true := by rfl
theorem checkQ6_27 : verify checkQuad 2 (alphabet.drop 27) 1074003968 = true := by rfl
theorem checkQ6_28 : verify checkQuad 2 (alphabet.drop 28) 1291730113 = true := by rfl
theorem checkQ6_29 : verify checkQuad 2 (alphabet.drop 29) 1545066560 = true := by rfl
theorem checkRow6 : verify checkQuad 3 (alphabet.drop 6) 262144 = true := by
  apply verify_cons_true
  · exact checkQ6_6
  apply verify_cons_true
  · exact checkQ6_7
  apply verify_cons_true
  · exact checkQ6_8
  apply verify_cons_true
  · exact checkQ6_9
  apply verify_cons_true
  · exact checkQ6_10
  apply verify_cons_true
  · exact checkQ6_11
  apply verify_cons_true
  · exact checkQ6_12
  apply verify_cons_true
  · exact checkQ6_13
  apply verify_cons_true
  · exact checkQ6_14
  apply verify_cons_true
  · exact checkQ6_15
  apply verify_cons_true
  · exact checkQ6_16
  apply verify_cons_true
  · exact checkQ6_17
  apply verify_cons_true
  · exact checkQ6_18
  apply verify_cons_true
  · exact checkQ6_19
  apply verify_cons_true
  · exact checkQ6_20
  apply verify_cons_true
  · exact checkQ6_21
  apply verify_cons_true
  · exact checkQ6_22
  apply verify_cons_true
  · exact checkQ6_23
  apply verify_cons_true
  · exact checkQ6_24
  apply verify_cons_true
  · exact checkQ6_25
  apply verify_cons_true
  · exact checkQ6_26
  apply verify_cons_true
  · exact checkQ6_27
  apply verify_cons_true
  · exact checkQ6_28
  apply verify_cons_true
  · exact checkQ6_29
  rfl
theorem checkQ7_7 : verify checkQuad 2 (alphabet.drop 7) 1062882 = true := by rfl
theorem checkQ7_8 : verify checkQuad 2 (alphabet.drop 8) 1531441 = true := by rfl
theorem checkQ7_9 : verify checkQuad 2 (alphabet.drop 9) 2303002 = true := by rfl
theorem checkQ7_10 : verify checkQuad 2 (alphabet.drop 10) 3517425 = true := by rfl
theorem checkQ7_11 : verify checkQuad 2 (alphabet.drop 11) 5358250 = true := by rfl
theorem checkQ7_12 : verify checkQuad 2 (alphabet.drop 12) 11922066 = true := by rfl
theorem checkQ7_13 : verify checkQuad 2 (alphabet.drop 13) 17308657 = true := by rfl
theorem checkQ7_14 : verify checkQuad 2 (alphabet.drop 14) 24669010 = true := by rfl
theorem checkQ7_15 : verify checkQuad 2 (alphabet.drop 15) 34543665 = true := by rfl
theorem checkQ7_16 : verify checkQuad 2 (alphabet.drop 16) 47577322 = true := by rfl
theorem checkQ7_17 : verify checkQuad 2 (alphabet.drop 17) 64531441 = true := by rfl
theorem checkQ7_18 : verify checkQuad 2 (alphabet.drop 18) 113911345 = true := by rfl
theorem checkQ7_19 : verify checkQuad 2 (alphabet.drop 19) 148567330 = true := by rfl
theorem checkQ7_20 : verify checkQuad 2 (alphabet.drop 20) 191634417 = true := by rfl
theorem checkQ7_21 : verify checkQuad 2 (alphabet.drop 21) 244672066 = true := by rfl
theorem checkQ7_22 : verify checkQuad 2 (alphabet.drop 22) 309447217 = true := by rfl
theorem checkQ7_23 : verify checkQuad 2 (alphabet.drop 23) 387951930 = true := by rfl
theorem checkQ7_24 : verify checkQuad 2 (alphabet.drop 24) 595354762 = true := by rfl
theorem checkQ7_25 : verify checkQuad 2 (alphabet.drop 25) 729531441 = true := by rfl
theorem checkQ7_26 : verify checkQuad 2 (alphabet.drop 26) 888035122 = true := by rfl
theorem checkQ7_27 : verify checkQuad 2 (alphabet.drop 27) 1074273265 = true := by rfl
theorem checkQ7_28 : verify checkQuad 2 (alphabet.drop 28) 1291999410 = true := by rfl
theorem checkQ7_29 : verify checkQuad 2 (alphabet.drop 29) 1545335857 = true := by rfl
theorem checkRow7 : verify checkQuad 3 (alphabet.drop 7) 531441 = true := by
  apply verify_cons_true
  · exact checkQ7_7
  apply verify_cons_true
  · exact checkQ7_8
  apply verify_cons_true
  · exact checkQ7_9
  apply verify_cons_true
  · exact checkQ7_10
  apply verify_cons_true
  · exact checkQ7_11
  apply verify_cons_true
  · exact checkQ7_12
  apply verify_cons_true
  · exact checkQ7_13
  apply verify_cons_true
  · exact checkQ7_14
  apply verify_cons_true
  · exact checkQ7_15
  apply verify_cons_true
  · exact checkQ7_16
  apply verify_cons_true
  · exact checkQ7_17
  apply verify_cons_true
  · exact checkQ7_18
  apply verify_cons_true
  · exact checkQ7_19
  apply verify_cons_true
  · exact checkQ7_20
  apply verify_cons_true
  · exact checkQ7_21
  apply verify_cons_true
  · exact checkQ7_22
  apply verify_cons_true
  · exact checkQ7_23
  apply verify_cons_true
  · exact checkQ7_24
  apply verify_cons_true
  · exact checkQ7_25
  apply verify_cons_true
  · exact checkQ7_26
  apply verify_cons_true
  · exact checkQ7_27
  apply verify_cons_true
  · exact checkQ7_28
  apply verify_cons_true
  · exact checkQ7_29
  rfl
theorem checkQ8_8 : verify checkQuad 2 (alphabet.drop 8) 2000000 = true := by rfl
theorem checkQ8_9 : verify checkQuad 2 (alphabet.drop 9) 2771561 = true := by rfl
theorem checkQ8_10 : verify checkQuad 2 (alphabet.drop 10) 3985984 = true := by rfl
theorem checkQ8_11 : verify checkQuad 2 (alphabet.drop 11) 5826809 = true := by rfl
theorem checkQ8_12 : verify checkQuad 2 (alphabet.drop 12) 12390625 = true := by rfl
theorem checkQ8_13 : verify checkQuad 2 (alphabet.drop 13) 17777216 = true := by rfl
theorem checkQ8_14 : verify checkQuad 2 (alphabet.drop 14) 25137569 = true := by rfl
theorem checkQ8_15 : verify checkQuad 2 (alphabet.drop 15) 35012224 = true := by rfl
theorem checkQ8_16 : verify checkQuad 2 (alphabet.drop 16) 48045881 = true := by rfl
theorem checkQ8_17 : verify checkQuad 2 (alphabet.drop 17) 65000000 = true := by rfl
theorem checkQ8_18 : verify checkQuad 2 (alphabet.drop 18) 114379904 = true := by rfl
theorem checkQ8_19 : verify checkQuad 2 (alphabet.drop 19) 149035889 = true := by rfl
theorem checkQ8_20 : verify checkQuad 2 (alphabet.drop 20) 192102976 = true := by rfl
theorem checkQ8_21 : verify checkQuad 2 (alphabet.drop 21) 245140625 = true := by rfl
theorem checkQ8_22 : verify checkQuad 2 (alphabet.drop 22) 309915776 = true := by rfl
theorem checkQ8_23 : verify checkQuad 2 (alphabet.drop 23) 388420489 = true := by rfl
theorem checkQ8_24 : verify checkQuad 2 (alphabet.drop 24) 595823321 = true := by rfl
theorem checkQ8_25 : verify checkQuad 2 (alphabet.drop 25) 730000000 = true := by rfl
theorem checkQ8_26 : verify checkQuad 2 (alphabet.drop 26) 888503681 = true := by rfl
theorem checkQ8_27 : verify checkQuad 2 (alphabet.drop 27) 1074741824 = true := by rfl
theorem checkQ8_28 : verify checkQuad 2 (alphabet.drop 28) 1292467969 = true := by rfl
theorem checkQ8_29 : verify checkQuad 2 (alphabet.drop 29) 1545804416 = true := by rfl
theorem checkRow8 : verify checkQuad 3 (alphabet.drop 8) 1000000 = true := by
  apply verify_cons_true
  · exact checkQ8_8
  apply verify_cons_true
  · exact checkQ8_9
  apply verify_cons_true
  · exact checkQ8_10
  apply verify_cons_true
  · exact checkQ8_11
  apply verify_cons_true
  · exact checkQ8_12
  apply verify_cons_true
  · exact checkQ8_13
  apply verify_cons_true
  · exact checkQ8_14
  apply verify_cons_true
  · exact checkQ8_15
  apply verify_cons_true
  · exact checkQ8_16
  apply verify_cons_true
  · exact checkQ8_17
  apply verify_cons_true
  · exact checkQ8_18
  apply verify_cons_true
  · exact checkQ8_19
  apply verify_cons_true
  · exact checkQ8_20
  apply verify_cons_true
  · exact checkQ8_21
  apply verify_cons_true
  · exact checkQ8_22
  apply verify_cons_true
  · exact checkQ8_23
  apply verify_cons_true
  · exact checkQ8_24
  apply verify_cons_true
  · exact checkQ8_25
  apply verify_cons_true
  · exact checkQ8_26
  apply verify_cons_true
  · exact checkQ8_27
  apply verify_cons_true
  · exact checkQ8_28
  apply verify_cons_true
  · exact checkQ8_29
  rfl
theorem checkQ9_9 : verify checkQuad 2 (alphabet.drop 9) 3543122 = true := by rfl
theorem checkQ9_10 : verify checkQuad 2 (alphabet.drop 10) 4757545 = true := by rfl
theorem checkQ9_11 : verify checkQuad 2 (alphabet.drop 11) 6598370 = true := by rfl
theorem checkQ9_12 : verify checkQuad 2 (alphabet.drop 12) 13162186 = true := by rfl
theorem checkQ9_13 : verify checkQuad 2 (alphabet.drop 13) 18548777 = true := by rfl
theorem checkQ9_14 : verify checkQuad 2 (alphabet.drop 14) 25909130 = true := by rfl
theorem checkQ9_15 : verify checkQuad 2 (alphabet.drop 15) 35783785 = true := by rfl
theorem checkQ9_16 : verify checkQuad 2 (alphabet.drop 16) 48817442 = true := by rfl
theorem checkQ9_17 : verify checkQuad 2 (alphabet.drop 17) 65771561 = true := by rfl
theorem checkQ9_18 : verify checkQuad 2 (alphabet.drop 18) 115151465 = true := by rfl
theorem checkQ9_19 : verify checkQuad 2 (alphabet.drop 19) 149807450 = true := by rfl
theorem checkQ9_20 : verify checkQuad 2 (alphabet.drop 20) 192874537 = true := by rfl
theorem checkQ9_21 : verify checkQuad 2 (alphabet.drop 21) 245912186 = true := by rfl
theorem checkQ9_22 : verify checkQuad 2 (alphabet.drop 22) 310687337 = true := by rfl
theorem checkQ9_23 : verify checkQuad 2 (alphabet.drop 23) 389192050 = true := by rfl
theorem checkQ9_24 : verify checkQuad 2 (alphabet.drop 24) 596594882 = true := by rfl
theorem checkQ9_25 : verify checkQuad 2 (alphabet.drop 25) 730771561 = true := by rfl
theorem checkQ9_26 : verify checkQuad 2 (alphabet.drop 26) 889275242 = true := by rfl
theorem checkQ9_27 : verify checkQuad 2 (alphabet.drop 27) 1075513385 = true := by rfl
theorem checkQ9_28 : verify checkQuad 2 (alphabet.drop 28) 1293239530 = true := by rfl
theorem checkQ9_29 : verify checkQuad 2 (alphabet.drop 29) 1546575977 = true := by rfl
theorem checkRow9 : verify checkQuad 3 (alphabet.drop 9) 1771561 = true := by
  apply verify_cons_true
  · exact checkQ9_9
  apply verify_cons_true
  · exact checkQ9_10
  apply verify_cons_true
  · exact checkQ9_11
  apply verify_cons_true
  · exact checkQ9_12
  apply verify_cons_true
  · exact checkQ9_13
  apply verify_cons_true
  · exact checkQ9_14
  apply verify_cons_true
  · exact checkQ9_15
  apply verify_cons_true
  · exact checkQ9_16
  apply verify_cons_true
  · exact checkQ9_17
  apply verify_cons_true
  · exact checkQ9_18
  apply verify_cons_true
  · exact checkQ9_19
  apply verify_cons_true
  · exact checkQ9_20
  apply verify_cons_true
  · exact checkQ9_21
  apply verify_cons_true
  · exact checkQ9_22
  apply verify_cons_true
  · exact checkQ9_23
  apply verify_cons_true
  · exact checkQ9_24
  apply verify_cons_true
  · exact checkQ9_25
  apply verify_cons_true
  · exact checkQ9_26
  apply verify_cons_true
  · exact checkQ9_27
  apply verify_cons_true
  · exact checkQ9_28
  apply verify_cons_true
  · exact checkQ9_29
  rfl
theorem checkQ10_10 : verify checkQuad 2 (alphabet.drop 10) 5971968 = true := by rfl
theorem checkQ10_11 : verify checkQuad 2 (alphabet.drop 11) 7812793 = true := by rfl
theorem checkQ10_12 : verify checkQuad 2 (alphabet.drop 12) 14376609 = true := by rfl
theorem checkQ10_13 : verify checkQuad 2 (alphabet.drop 13) 19763200 = true := by rfl
theorem checkQ10_14 : verify checkQuad 2 (alphabet.drop 14) 27123553 = true := by rfl
theorem checkQ10_15 : verify checkQuad 2 (alphabet.drop 15) 36998208 = true := by rfl
theorem checkQ10_16 : verify checkQuad 2 (alphabet.drop 16) 50031865 = true := by rfl
theorem checkQ10_17 : verify checkQuad 2 (alphabet.drop 17) 66985984 = true := by rfl
theorem checkQ10_18 : verify checkQuad 2 (alphabet.drop 18) 116365888 = true := by rfl
theorem checkQ10_19 : verify checkQuad 2 (alphabet.drop 19) 151021873 = true := by rfl
theorem checkQ10_20 : verify checkQuad 2 (alphabet.drop 20) 194088960 = true := by rfl
theorem checkQ10_21 : verify checkQuad 2 (alphabet.drop 21) 247126609 = true := by rfl
theorem checkQ10_22 : verify checkQuad 2 (alphabet.drop 22) 311901760 = true := by rfl
theorem checkQ10_23 : verify checkQuad 2 (alphabet.drop 23) 390406473 = true := by rfl
theorem checkQ10_24 : verify checkQuad 2 (alphabet.drop 24) 597809305 = true := by rfl
theorem checkQ10_25 : verify checkQuad 2 (alphabet.drop 25) 731985984 = true := by rfl
theorem checkQ10_26 : verify checkQuad 2 (alphabet.drop 26) 890489665 = true := by rfl
theorem checkQ10_27 : verify checkQuad 2 (alphabet.drop 27) 1076727808 = true := by rfl
theorem checkQ10_28 : verify checkQuad 2 (alphabet.drop 28) 1294453953 = true := by rfl
theorem checkQ10_29 : verify checkQuad 2 (alphabet.drop 29) 1547790400 = true := by rfl
theorem checkRow10 : verify checkQuad 3 (alphabet.drop 10) 2985984 = true := by
  apply verify_cons_true
  · exact checkQ10_10
  apply verify_cons_true
  · exact checkQ10_11
  apply verify_cons_true
  · exact checkQ10_12
  apply verify_cons_true
  · exact checkQ10_13
  apply verify_cons_true
  · exact checkQ10_14
  apply verify_cons_true
  · exact checkQ10_15
  apply verify_cons_true
  · exact checkQ10_16
  apply verify_cons_true
  · exact checkQ10_17
  apply verify_cons_true
  · exact checkQ10_18
  apply verify_cons_true
  · exact checkQ10_19
  apply verify_cons_true
  · exact checkQ10_20
  apply verify_cons_true
  · exact checkQ10_21
  apply verify_cons_true
  · exact checkQ10_22
  apply verify_cons_true
  · exact checkQ10_23
  apply verify_cons_true
  · exact checkQ10_24
  apply verify_cons_true
  · exact checkQ10_25
  apply verify_cons_true
  · exact checkQ10_26
  apply verify_cons_true
  · exact checkQ10_27
  apply verify_cons_true
  · exact checkQ10_28
  apply verify_cons_true
  · exact checkQ10_29
  rfl
theorem checkQ11_11 : verify checkQuad 2 (alphabet.drop 11) 9653618 = true := by rfl
theorem checkQ11_12 : verify checkQuad 2 (alphabet.drop 12) 16217434 = true := by rfl
theorem checkQ11_13 : verify checkQuad 2 (alphabet.drop 13) 21604025 = true := by rfl
theorem checkQ11_14 : verify checkQuad 2 (alphabet.drop 14) 28964378 = true := by rfl
theorem checkQ11_15 : verify checkQuad 2 (alphabet.drop 15) 38839033 = true := by rfl
theorem checkQ11_16 : verify checkQuad 2 (alphabet.drop 16) 51872690 = true := by rfl
theorem checkQ11_17 : verify checkQuad 2 (alphabet.drop 17) 68826809 = true := by rfl
theorem checkQ11_18 : verify checkQuad 2 (alphabet.drop 18) 118206713 = true := by rfl
theorem checkQ11_19 : verify checkQuad 2 (alphabet.drop 19) 152862698 = true := by rfl
theorem checkQ11_20 : verify checkQuad 2 (alphabet.drop 20) 195929785 = true := by rfl
theorem checkQ11_21 : verify checkQuad 2 (alphabet.drop 21) 248967434 = true := by rfl
theorem checkQ11_22 : verify checkQuad 2 (alphabet.drop 22) 313742585 = true := by rfl
theorem checkQ11_23 : verify checkQuad 2 (alphabet.drop 23) 392247298 = true := by rfl
theorem checkQ11_24 : verify checkQuad 2 (alphabet.drop 24) 599650130 = true := by rfl
theorem checkQ11_25 : verify checkQuad 2 (alphabet.drop 25) 733826809 = true := by rfl
theorem checkQ11_26 : verify checkQuad 2 (alphabet.drop 26) 892330490 = true := by rfl
theorem checkQ11_27 : verify checkQuad 2 (alphabet.drop 27) 1078568633 = true := by rfl
theorem checkQ11_28 : verify checkQuad 2 (alphabet.drop 28) 1296294778 = true := by rfl
theorem checkQ11_29 : verify checkQuad 2 (alphabet.drop 29) 1549631225 = true := by rfl
theorem checkRow11 : verify checkQuad 3 (alphabet.drop 11) 4826809 = true := by
  apply verify_cons_true
  · exact checkQ11_11
  apply verify_cons_true
  · exact checkQ11_12
  apply verify_cons_true
  · exact checkQ11_13
  apply verify_cons_true
  · exact checkQ11_14
  apply verify_cons_true
  · exact checkQ11_15
  apply verify_cons_true
  · exact checkQ11_16
  apply verify_cons_true
  · exact checkQ11_17
  apply verify_cons_true
  · exact checkQ11_18
  apply verify_cons_true
  · exact checkQ11_19
  apply verify_cons_true
  · exact checkQ11_20
  apply verify_cons_true
  · exact checkQ11_21
  apply verify_cons_true
  · exact checkQ11_22
  apply verify_cons_true
  · exact checkQ11_23
  apply verify_cons_true
  · exact checkQ11_24
  apply verify_cons_true
  · exact checkQ11_25
  apply verify_cons_true
  · exact checkQ11_26
  apply verify_cons_true
  · exact checkQ11_27
  apply verify_cons_true
  · exact checkQ11_28
  apply verify_cons_true
  · exact checkQ11_29
  rfl
theorem checkQ12_12 : verify checkQuad 2 (alphabet.drop 12) 22781250 = true := by rfl
theorem checkQ12_13 : verify checkQuad 2 (alphabet.drop 13) 28167841 = true := by rfl
theorem checkQ12_14 : verify checkQuad 2 (alphabet.drop 14) 35528194 = true := by rfl
theorem checkQ12_15 : verify checkQuad 2 (alphabet.drop 15) 45402849 = true := by rfl
theorem checkQ12_16 : verify checkQuad 2 (alphabet.drop 16) 58436506 = true := by rfl
theorem checkQ12_17 : verify checkQuad 2 (alphabet.drop 17) 75390625 = true := by rfl
theorem checkQ12_18 : verify checkQuad 2 (alphabet.drop 18) 124770529 = true := by rfl
theorem checkQ12_19 : verify checkQuad 2 (alphabet.drop 19) 159426514 = true := by rfl
theorem checkQ12_20 : verify checkQuad 2 (alphabet.drop 20) 202493601 = true := by rfl
theorem checkQ12_21 : verify checkQuad 2 (alphabet.drop 21) 255531250 = true := by rfl
theorem checkQ12_22 : verify checkQuad 2 (alphabet.drop 22) 320306401 = true := by rfl
theorem checkQ12_23 : verify checkQuad 2 (alphabet.drop 23) 398811114 = true := by rfl
theorem checkQ12_24 : verify checkQuad 2 (alphabet.drop 24) 606213946 = true := by rfl
theorem checkQ12_25 : verify checkQuad 2 (alphabet.drop 25) 740390625 = true := by rfl
theorem checkQ12_26 : verify checkQuad 2 (alphabet.drop 26) 898894306 = true := by rfl
theorem checkQ12_27 : verify checkQuad 2 (alphabet.drop 27) 1085132449 = true := by rfl
theorem checkQ12_28 : verify checkQuad 2 (alphabet.drop 28) 1302858594 = true := by rfl
theorem checkQ12_29 : verify checkQuad 2 (alphabet.drop 29) 1556195041 = true := by rfl
theorem checkRow12 : verify checkQuad 3 (alphabet.drop 12) 11390625 = true := by
  apply verify_cons_true
  · exact checkQ12_12
  apply verify_cons_true
  · exact checkQ12_13
  apply verify_cons_true
  · exact checkQ12_14
  apply verify_cons_true
  · exact checkQ12_15
  apply verify_cons_true
  · exact checkQ12_16
  apply verify_cons_true
  · exact checkQ12_17
  apply verify_cons_true
  · exact checkQ12_18
  apply verify_cons_true
  · exact checkQ12_19
  apply verify_cons_true
  · exact checkQ12_20
  apply verify_cons_true
  · exact checkQ12_21
  apply verify_cons_true
  · exact checkQ12_22
  apply verify_cons_true
  · exact checkQ12_23
  apply verify_cons_true
  · exact checkQ12_24
  apply verify_cons_true
  · exact checkQ12_25
  apply verify_cons_true
  · exact checkQ12_26
  apply verify_cons_true
  · exact checkQ12_27
  apply verify_cons_true
  · exact checkQ12_28
  apply verify_cons_true
  · exact checkQ12_29
  rfl
theorem checkQ13_13 : verify checkQuad 2 (alphabet.drop 13) 33554432 = true := by rfl
theorem checkQ13_14 : verify checkQuad 2 (alphabet.drop 14) 40914785 = true := by rfl
theorem checkQ13_15 : verify checkQuad 2 (alphabet.drop 15) 50789440 = true := by rfl
theorem checkQ13_16 : verify checkQuad 2 (alphabet.drop 16) 63823097 = true := by rfl
theorem checkQ13_17 : verify checkQuad 2 (alphabet.drop 17) 80777216 = true := by rfl
theorem checkQ13_18 : verify checkQuad 2 (alphabet.drop 18) 130157120 = true := by rfl
theorem checkQ13_19 : verify checkQuad 2 (alphabet.drop 19) 164813105 = true := by rfl
theorem checkQ13_20 : verify checkQuad 2 (alphabet.drop 20) 207880192 = true := by rfl
theorem checkQ13_21 : verify checkQuad 2 (alphabet.drop 21) 260917841 = true := by rfl
theorem checkQ13_22 : verify checkQuad 2 (alphabet.drop 22) 325692992 = true := by rfl
theorem checkQ13_23 : verify checkQuad 2 (alphabet.drop 23) 404197705 = true := by rfl
theorem checkQ13_24 : verify checkQuad 2 (alphabet.drop 24) 611600537 = true := by rfl
theorem checkQ13_25 : verify checkQuad 2 (alphabet.drop 25) 745777216 = true := by rfl
theorem checkQ13_26 : verify checkQuad 2 (alphabet.drop 26) 904280897 = true := by rfl
theorem checkQ13_27 : verify checkQuad 2 (alphabet.drop 27) 1090519040 = true := by rfl
theorem checkQ13_28 : verify checkQuad 2 (alphabet.drop 28) 1308245185 = true := by rfl
theorem checkQ13_29 : verify checkQuad 2 (alphabet.drop 29) 1561581632 = true := by rfl
theorem checkRow13 : verify checkQuad 3 (alphabet.drop 13) 16777216 = true := by
  apply verify_cons_true
  · exact checkQ13_13
  apply verify_cons_true
  · exact checkQ13_14
  apply verify_cons_true
  · exact checkQ13_15
  apply verify_cons_true
  · exact checkQ13_16
  apply verify_cons_true
  · exact checkQ13_17
  apply verify_cons_true
  · exact checkQ13_18
  apply verify_cons_true
  · exact checkQ13_19
  apply verify_cons_true
  · exact checkQ13_20
  apply verify_cons_true
  · exact checkQ13_21
  apply verify_cons_true
  · exact checkQ13_22
  apply verify_cons_true
  · exact checkQ13_23
  apply verify_cons_true
  · exact checkQ13_24
  apply verify_cons_true
  · exact checkQ13_25
  apply verify_cons_true
  · exact checkQ13_26
  apply verify_cons_true
  · exact checkQ13_27
  apply verify_cons_true
  · exact checkQ13_28
  apply verify_cons_true
  · exact checkQ13_29
  rfl
theorem checkQ14_14 : verify checkQuad 2 (alphabet.drop 14) 48275138 = true := by rfl
theorem checkQ14_15 : verify checkQuad 2 (alphabet.drop 15) 58149793 = true := by rfl
theorem checkQ14_16 : verify checkQuad 2 (alphabet.drop 16) 71183450 = true := by rfl
theorem checkQ14_17 : verify checkQuad 2 (alphabet.drop 17) 88137569 = true := by rfl
theorem checkQ14_18 : verify checkQuad 2 (alphabet.drop 18) 137517473 = true := by rfl
theorem checkQ14_19 : verify checkQuad 2 (alphabet.drop 19) 172173458 = true := by rfl
theorem checkQ14_20 : verify checkQuad 2 (alphabet.drop 20) 215240545 = true := by rfl
theorem checkQ14_21 : verify checkQuad 2 (alphabet.drop 21) 268278194 = true := by rfl
theorem checkQ14_22 : verify checkQuad 2 (alphabet.drop 22) 333053345 = true := by rfl
theorem checkQ14_23 : verify checkQuad 2 (alphabet.drop 23) 411558058 = true := by rfl
theorem checkQ14_24 : verify checkQuad 2 (alphabet.drop 24) 618960890 = true := by rfl
theorem checkQ14_25 : verify checkQuad 2 (alphabet.drop 25) 753137569 = true := by rfl
theorem checkQ14_26 : verify checkQuad 2 (alphabet.drop 26) 911641250 = true := by rfl
theorem checkQ14_27 : verify checkQuad 2 (alphabet.drop 27) 1097879393 = true := by rfl
theorem checkQ14_28 : verify checkQuad 2 (alphabet.drop 28) 1315605538 = true := by rfl
theorem checkQ14_29 : verify checkQuad 2 (alphabet.drop 29) 1568941985 = true := by rfl
theorem checkRow14 : verify checkQuad 3 (alphabet.drop 14) 24137569 = true := by
  apply verify_cons_true
  · exact checkQ14_14
  apply verify_cons_true
  · exact checkQ14_15
  apply verify_cons_true
  · exact checkQ14_16
  apply verify_cons_true
  · exact checkQ14_17
  apply verify_cons_true
  · exact checkQ14_18
  apply verify_cons_true
  · exact checkQ14_19
  apply verify_cons_true
  · exact checkQ14_20
  apply verify_cons_true
  · exact checkQ14_21
  apply verify_cons_true
  · exact checkQ14_22
  apply verify_cons_true
  · exact checkQ14_23
  apply verify_cons_true
  · exact checkQ14_24
  apply verify_cons_true
  · exact checkQ14_25
  apply verify_cons_true
  · exact checkQ14_26
  apply verify_cons_true
  · exact checkQ14_27
  apply verify_cons_true
  · exact checkQ14_28
  apply verify_cons_true
  · exact checkQ14_29
  rfl
theorem checkQ15_15 : verify checkQuad 2 (alphabet.drop 15) 68024448 = true := by rfl
theorem checkQ15_16 : verify checkQuad 2 (alphabet.drop 16) 81058105 = true := by rfl
theorem checkQ15_17 : verify checkQuad 2 (alphabet.drop 17) 98012224 = true := by rfl
theorem checkQ15_18 : verify checkQuad 2 (alphabet.drop 18) 147392128 = true := by rfl
theorem checkQ15_19 : verify checkQuad 2 (alphabet.drop 19) 182048113 = true := by rfl
theorem checkQ15_20 : verify checkQuad 2 (alphabet.drop 20) 225115200 = true := by rfl
theorem checkQ15_21 : verify checkQuad 2 (alphabet.drop 21) 278152849 = true := by rfl
theorem checkQ15_22 : verify checkQuad 2 (alphabet.drop 22) 342928000 = true := by rfl
theorem checkQ15_23 : verify checkQuad 2 (alphabet.drop 23) 421432713 = true := by rfl
theorem checkQ15_24 : verify checkQuad 2 (alphabet.drop 24) 628835545 = true := by rfl
theorem checkQ15_25 : verify checkQuad 2 (alphabet.drop 25) 763012224 = true := by rfl
theorem checkQ15_26 : verify checkQuad 2 (alphabet.drop 26) 921515905 = true := by rfl
theorem checkQ15_27 : verify checkQuad 2 (alphabet.drop 27) 1107754048 = true := by rfl
theorem checkQ15_28 : verify checkQuad 2 (alphabet.drop 28) 1325480193 = true := by rfl
theorem checkQ15_29 : verify checkQuad 2 (alphabet.drop 29) 1578816640 = true := by rfl
theorem checkRow15 : verify checkQuad 3 (alphabet.drop 15) 34012224 = true := by
  apply verify_cons_true
  · exact checkQ15_15
  apply verify_cons_true
  · exact checkQ15_16
  apply verify_cons_true
  · exact checkQ15_17
  apply verify_cons_true
  · exact checkQ15_18
  apply verify_cons_true
  · exact checkQ15_19
  apply verify_cons_true
  · exact checkQ15_20
  apply verify_cons_true
  · exact checkQ15_21
  apply verify_cons_true
  · exact checkQ15_22
  apply verify_cons_true
  · exact checkQ15_23
  apply verify_cons_true
  · exact checkQ15_24
  apply verify_cons_true
  · exact checkQ15_25
  apply verify_cons_true
  · exact checkQ15_26
  apply verify_cons_true
  · exact checkQ15_27
  apply verify_cons_true
  · exact checkQ15_28
  apply verify_cons_true
  · exact checkQ15_29
  rfl
theorem checkQ16_16 : verify checkQuad 2 (alphabet.drop 16) 94091762 = true := by rfl
theorem checkQ16_17 : verify checkQuad 2 (alphabet.drop 17) 111045881 = true := by rfl
theorem checkQ16_18 : verify checkQuad 2 (alphabet.drop 18) 160425785 = true := by rfl
theorem checkQ16_19 : verify checkQuad 2 (alphabet.drop 19) 195081770 = true := by rfl
theorem checkQ16_20 : verify checkQuad 2 (alphabet.drop 20) 238148857 = true := by rfl
theorem checkQ16_21 : verify checkQuad 2 (alphabet.drop 21) 291186506 = true := by rfl
theorem checkQ16_22 : verify checkQuad 2 (alphabet.drop 22) 355961657 = true := by rfl
theorem checkQ16_23 : verify checkQuad 2 (alphabet.drop 23) 434466370 = true := by rfl
theorem checkQ16_24 : verify checkQuad 2 (alphabet.drop 24) 641869202 = true := by rfl
theorem checkQ16_25 : verify checkQuad 2 (alphabet.drop 25) 776045881 = true := by rfl
theorem checkQ16_26 : verify checkQuad 2 (alphabet.drop 26) 934549562 = true := by rfl
theorem checkQ16_27 : verify checkQuad 2 (alphabet.drop 27) 1120787705 = true := by rfl
theorem checkQ16_28 : verify checkQuad 2 (alphabet.drop 28) 1338513850 = true := by rfl
theorem checkQ16_29 : verify checkQuad 2 (alphabet.drop 29) 1591850297 = true := by rfl
theorem checkRow16 : verify checkQuad 3 (alphabet.drop 16) 47045881 = true := by
  apply verify_cons_true
  · exact checkQ16_16
  apply verify_cons_true
  · exact checkQ16_17
  apply verify_cons_true
  · exact checkQ16_18
  apply verify_cons_true
  · exact checkQ16_19
  apply verify_cons_true
  · exact checkQ16_20
  apply verify_cons_true
  · exact checkQ16_21
  apply verify_cons_true
  · exact checkQ16_22
  apply verify_cons_true
  · exact checkQ16_23
  apply verify_cons_true
  · exact checkQ16_24
  apply verify_cons_true
  · exact checkQ16_25
  apply verify_cons_true
  · exact checkQ16_26
  apply verify_cons_true
  · exact checkQ16_27
  apply verify_cons_true
  · exact checkQ16_28
  apply verify_cons_true
  · exact checkQ16_29
  rfl
theorem checkQ17_17 : verify checkQuad 2 (alphabet.drop 17) 128000000 = true := by rfl
theorem checkQ17_18 : verify checkQuad 2 (alphabet.drop 18) 177379904 = true := by rfl
theorem checkQ17_19 : verify checkQuad 2 (alphabet.drop 19) 212035889 = true := by rfl
theorem checkQ17_20 : verify checkQuad 2 (alphabet.drop 20) 255102976 = true := by rfl
theorem checkQ17_21 : verify checkQuad 2 (alphabet.drop 21) 308140625 = true := by rfl
theorem checkQ17_22 : verify checkQuad 2 (alphabet.drop 22) 372915776 = true := by rfl
theorem checkQ17_23 : verify checkQuad 2 (alphabet.drop 23) 451420489 = true := by rfl
theorem checkQ17_24 : verify checkQuad 2 (alphabet.drop 24) 658823321 = true := by rfl
theorem checkQ17_25 : verify checkQuad 2 (alphabet.drop 25) 793000000 = true := by rfl
theorem checkQ17_26 : verify checkQuad 2 (alphabet.drop 26) 951503681 = true := by rfl
theorem checkQ17_27 : verify checkQuad 2 (alphabet.drop 27) 1137741824 = true := by rfl
theorem checkQ17_28 : verify checkQuad 2 (alphabet.drop 28) 1355467969 = true := by rfl
theorem checkQ17_29 : verify checkQuad 2 (alphabet.drop 29) 1608804416 = true := by rfl
theorem checkRow17 : verify checkQuad 3 (alphabet.drop 17) 64000000 = true := by
  apply verify_cons_true
  · exact checkQ17_17
  apply verify_cons_true
  · exact checkQ17_18
  apply verify_cons_true
  · exact checkQ17_19
  apply verify_cons_true
  · exact checkQ17_20
  apply verify_cons_true
  · exact checkQ17_21
  apply verify_cons_true
  · exact checkQ17_22
  apply verify_cons_true
  · exact checkQ17_23
  apply verify_cons_true
  · exact checkQ17_24
  apply verify_cons_true
  · exact checkQ17_25
  apply verify_cons_true
  · exact checkQ17_26
  apply verify_cons_true
  · exact checkQ17_27
  apply verify_cons_true
  · exact checkQ17_28
  apply verify_cons_true
  · exact checkQ17_29
  rfl
theorem checkQ18_18 : verify checkQuad 2 (alphabet.drop 18) 226759808 = true := by rfl
theorem checkQ18_19 : verify checkQuad 2 (alphabet.drop 19) 261415793 = true := by rfl
theorem checkQ18_20 : verify checkQuad 2 (alphabet.drop 20) 304482880 = true := by rfl
theorem checkQ18_21 : verify checkQuad 2 (alphabet.drop 21) 357520529 = true := by rfl
theorem checkQ18_22 : verify checkQuad 2 (alphabet.drop 22) 422295680 = true := by rfl
theorem checkQ18_23 : verify checkQuad 2 (alphabet.drop 23) 500800393 = true := by rfl
theorem checkQ18_24 : verify checkQuad 2 (alphabet.drop 24) 708203225 = true := by rfl
theorem checkQ18_25 : verify checkQuad 2 (alphabet.drop 25) 842379904 = true := by rfl
theorem checkQ18_26 : verify checkQuad 2 (alphabet.drop 26) 1000883585 = true := by rfl
theorem checkQ18_27 : verify checkQuad 2 (alphabet.drop 27) 1187121728 = true := by rfl
theorem checkQ18_28 : verify checkQuad 2 (alphabet.drop 28) 1404847873 = true := by rfl
theorem checkQ18_29 : verify checkQuad 2 (alphabet.drop 29) 1658184320 = true := by rfl
theorem checkRow18 : verify checkQuad 3 (alphabet.drop 18) 113379904 = true := by
  apply verify_cons_true
  · exact checkQ18_18
  apply verify_cons_true
  · exact checkQ18_19
  apply verify_cons_true
  · exact checkQ18_20
  apply verify_cons_true
  · exact checkQ18_21
  apply verify_cons_true
  · exact checkQ18_22
  apply verify_cons_true
  · exact checkQ18_23
  apply verify_cons_true
  · exact checkQ18_24
  apply verify_cons_true
  · exact checkQ18_25
  apply verify_cons_true
  · exact checkQ18_26
  apply verify_cons_true
  · exact checkQ18_27
  apply verify_cons_true
  · exact checkQ18_28
  apply verify_cons_true
  · exact checkQ18_29
  rfl
theorem checkQ19_19 : verify checkQuad 2 (alphabet.drop 19) 296071778 = true := by rfl
theorem checkQ19_20 : verify checkQuad 2 (alphabet.drop 20) 339138865 = true := by rfl
theorem checkQ19_21 : verify checkQuad 2 (alphabet.drop 21) 392176514 = true := by rfl
theorem checkQ19_22 : verify checkQuad 2 (alphabet.drop 22) 456951665 = true := by rfl
theorem checkQ19_23 : verify checkQuad 2 (alphabet.drop 23) 535456378 = true := by rfl
theorem checkQ19_24 : verify checkQuad 2 (alphabet.drop 24) 742859210 = true := by rfl
theorem checkQ19_25 : verify checkQuad 2 (alphabet.drop 25) 877035889 = true := by rfl
theorem checkQ19_26 : verify checkQuad 2 (alphabet.drop 26) 1035539570 = true := by rfl
theorem checkQ19_27 : verify checkQuad 2 (alphabet.drop 27) 1221777713 = true := by rfl
theorem checkQ19_28 : verify checkQuad 2 (alphabet.drop 28) 1439503858 = true := by rfl
theorem checkQ19_29 : verify checkQuad 2 (alphabet.drop 29) 1692840305 = true := by rfl
theorem checkRow19 : verify checkQuad 3 (alphabet.drop 19) 148035889 = true := by
  apply verify_cons_true
  · exact checkQ19_19
  apply verify_cons_true
  · exact checkQ19_20
  apply verify_cons_true
  · exact checkQ19_21
  apply verify_cons_true
  · exact checkQ19_22
  apply verify_cons_true
  · exact checkQ19_23
  apply verify_cons_true
  · exact checkQ19_24
  apply verify_cons_true
  · exact checkQ19_25
  apply verify_cons_true
  · exact checkQ19_26
  apply verify_cons_true
  · exact checkQ19_27
  apply verify_cons_true
  · exact checkQ19_28
  apply verify_cons_true
  · exact checkQ19_29
  rfl
theorem checkQ20_20 : verify checkQuad 2 (alphabet.drop 20) 382205952 = true := by rfl
theorem checkQ20_21 : verify checkQuad 2 (alphabet.drop 21) 435243601 = true := by rfl
theorem checkQ20_22 : verify checkQuad 2 (alphabet.drop 22) 500018752 = true := by rfl
theorem checkQ20_23 : verify checkQuad 2 (alphabet.drop 23) 578523465 = true := by rfl
theorem checkQ20_24 : verify checkQuad 2 (alphabet.drop 24) 785926297 = true := by rfl
theorem checkQ20_25 : verify checkQuad 2 (alphabet.drop 25) 920102976 = true := by rfl
theorem checkQ20_26 : verify checkQuad 2 (alphabet.drop 26) 1078606657 = true := by rfl
theorem checkQ20_27 : verify checkQuad 2 (alphabet.drop 27) 1264844800 = true := by rfl
theorem checkQ20_28 : verify checkQuad 2 (alphabet.drop 28) 1482570945 = true := by rfl
theorem checkQ20_29 : verify checkQuad 2 (alphabet.drop 29) 1735907392 = true := by rfl
theorem checkRow20 : verify checkQuad 3 (alphabet.drop 20) 191102976 = true := by
  apply verify_cons_true
  · exact checkQ20_20
  apply verify_cons_true
  · exact checkQ20_21
  apply verify_cons_true
  · exact checkQ20_22
  apply verify_cons_true
  · exact checkQ20_23
  apply verify_cons_true
  · exact checkQ20_24
  apply verify_cons_true
  · exact checkQ20_25
  apply verify_cons_true
  · exact checkQ20_26
  apply verify_cons_true
  · exact checkQ20_27
  apply verify_cons_true
  · exact checkQ20_28
  apply verify_cons_true
  · exact checkQ20_29
  rfl
theorem checkQ21_21 : verify checkQuad 2 (alphabet.drop 21) 488281250 = true := by rfl
theorem checkQ21_22 : verify checkQuad 2 (alphabet.drop 22) 553056401 = true := by rfl
theorem checkQ21_23 : verify checkQuad 2 (alphabet.drop 23) 631561114 = true := by rfl
theorem checkQ21_24 : verify checkQuad 2 (alphabet.drop 24) 838963946 = true := by rfl
theorem checkQ21_25 : verify checkQuad 2 (alphabet.drop 25) 973140625 = true := by rfl
theorem checkQ21_26 : verify checkQuad 2 (alphabet.drop 26) 1131644306 = true := by rfl
theorem checkQ21_27 : verify checkQuad 2 (alphabet.drop 27) 1317882449 = true := by rfl
theorem checkQ21_28 : verify checkQuad 2 (alphabet.drop 28) 1535608594 = true := by rfl
theorem checkQ21_29 : verify checkQuad 2 (alphabet.drop 29) 1788945041 = true := by rfl
theorem checkRow21 : verify checkQuad 3 (alphabet.drop 21) 244140625 = true := by
  apply verify_cons_true
  · exact checkQ21_21
  apply verify_cons_true
  · exact checkQ21_22
  apply verify_cons_true
  · exact checkQ21_23
  apply verify_cons_true
  · exact checkQ21_24
  apply verify_cons_true
  · exact checkQ21_25
  apply verify_cons_true
  · exact checkQ21_26
  apply verify_cons_true
  · exact checkQ21_27
  apply verify_cons_true
  · exact checkQ21_28
  apply verify_cons_true
  · exact checkQ21_29
  rfl
theorem checkQ22_22 : verify checkQuad 2 (alphabet.drop 22) 617831552 = true := by rfl
theorem checkQ22_23 : verify checkQuad 2 (alphabet.drop 23) 696336265 = true := by rfl
theorem checkQ22_24 : verify checkQuad 2 (alphabet.drop 24) 903739097 = true := by rfl
theorem checkQ22_25 : verify checkQuad 2 (alphabet.drop 25) 1037915776 = true := by rfl
theorem checkQ22_26 : verify checkQuad 2 (alphabet.drop 26) 1196419457 = true := by rfl
theorem checkQ22_27 : verify checkQuad 2 (alphabet.drop 27) 1382657600 = true := by rfl
theorem checkQ22_28 : verify checkQuad 2 (alphabet.drop 28) 1600383745 = true := by rfl
theorem checkQ22_29 : verify checkQuad 2 (alphabet.drop 29) 1853720192 = true := by rfl
theorem checkRow22 : verify checkQuad 3 (alphabet.drop 22) 308915776 = true := by
  apply verify_cons_true
  · exact checkQ22_22
  apply verify_cons_true
  · exact checkQ22_23
  apply verify_cons_true
  · exact checkQ22_24
  apply verify_cons_true
  · exact checkQ22_25
  apply verify_cons_true
  · exact checkQ22_26
  apply verify_cons_true
  · exact checkQ22_27
  apply verify_cons_true
  · exact checkQ22_28
  apply verify_cons_true
  · exact checkQ22_29
  rfl
theorem checkQ23_23 : verify checkQuad 2 (alphabet.drop 23) 774840978 = true := by rfl
theorem checkQ23_24 : verify checkQuad 2 (alphabet.drop 24) 982243810 = true := by rfl
theorem checkQ23_25 : verify checkQuad 2 (alphabet.drop 25) 1116420489 = true := by rfl
theorem checkQ23_26 : verify checkQuad 2 (alphabet.drop 26) 1274924170 = true := by rfl
theorem checkQ23_27 : verify checkQuad 2 (alphabet.drop 27) 1461162313 = true := by rfl
theorem checkQ23_28 : verify checkQuad 2 (alphabet.drop 28) 1678888458 = true := by rfl
theorem checkQ23_29 : verify checkQuad 2 (alphabet.drop 29) 1932224905 = true := by rfl
theorem checkRow23 : verify checkQuad 3 (alphabet.drop 23) 387420489 = true := by
  apply verify_cons_true
  · exact checkQ23_23
  apply verify_cons_true
  · exact checkQ23_24
  apply verify_cons_true
  · exact checkQ23_25
  apply verify_cons_true
  · exact checkQ23_26
  apply verify_cons_true
  · exact checkQ23_27
  apply verify_cons_true
  · exact checkQ23_28
  apply verify_cons_true
  · exact checkQ23_29
  rfl
theorem checkQ24_24 : verify checkQuad 2 (alphabet.drop 24) 1189646642 = true := by rfl
theorem checkQ24_25 : verify checkQuad 2 (alphabet.drop 25) 1323823321 = true := by rfl
theorem checkQ24_26 : verify checkQuad 2 (alphabet.drop 26) 1482327002 = true := by rfl
theorem checkQ24_27 : verify checkQuad 2 (alphabet.drop 27) 1668565145 = true := by rfl
theorem checkQ24_28 : verify checkQuad 2 (alphabet.drop 28) 1886291290 = true := by rfl
theorem checkQ24_29 : verify checkQuad 2 (alphabet.drop 29) 2139627737 = true := by rfl
theorem checkRow24 : verify checkQuad 3 (alphabet.drop 24) 594823321 = true := by
  apply verify_cons_true
  · exact checkQ24_24
  apply verify_cons_true
  · exact checkQ24_25
  apply verify_cons_true
  · exact checkQ24_26
  apply verify_cons_true
  · exact checkQ24_27
  apply verify_cons_true
  · exact checkQ24_28
  apply verify_cons_true
  · exact checkQ24_29
  rfl
theorem checkQ25_25 : verify checkQuad 2 (alphabet.drop 25) 1458000000 = true := by rfl
theorem checkQ25_26 : verify checkQuad 2 (alphabet.drop 26) 1616503681 = true := by rfl
theorem checkQ25_27 : verify checkQuad 2 (alphabet.drop 27) 1802741824 = true := by rfl
theorem checkQ25_28 : verify checkQuad 2 (alphabet.drop 28) 2020467969 = true := by rfl
theorem checkQ25_29 : verify checkQuad 2 (alphabet.drop 29) 2273804416 = true := by rfl
theorem checkRow25 : verify checkQuad 3 (alphabet.drop 25) 729000000 = true := by
  apply verify_cons_true
  · exact checkQ25_25
  apply verify_cons_true
  · exact checkQ25_26
  apply verify_cons_true
  · exact checkQ25_27
  apply verify_cons_true
  · exact checkQ25_28
  apply verify_cons_true
  · exact checkQ25_29
  rfl
theorem checkQ26_26 : verify checkQuad 2 (alphabet.drop 26) 1775007362 = true := by rfl
theorem checkQ26_27 : verify checkQuad 2 (alphabet.drop 27) 1961245505 = true := by rfl
theorem checkQ26_28 : verify checkQuad 2 (alphabet.drop 28) 2178971650 = true := by rfl
theorem checkQ26_29 : verify checkQuad 2 (alphabet.drop 29) 2432308097 = true := by rfl
theorem checkRow26 : verify checkQuad 3 (alphabet.drop 26) 887503681 = true := by
  apply verify_cons_true
  · exact checkQ26_26
  apply verify_cons_true
  · exact checkQ26_27
  apply verify_cons_true
  · exact checkQ26_28
  apply verify_cons_true
  · exact checkQ26_29
  rfl
theorem checkQ27_27 : verify checkQuad 2 (alphabet.drop 27) 2147483648 = true := by rfl
theorem checkQ27_28 : verify checkQuad 2 (alphabet.drop 28) 2365209793 = true := by rfl
theorem checkQ27_29 : verify checkQuad 2 (alphabet.drop 29) 2618546240 = true := by rfl
theorem checkRow27 : verify checkQuad 3 (alphabet.drop 27) 1073741824 = true := by
  apply verify_cons_true
  · exact checkQ27_27
  apply verify_cons_true
  · exact checkQ27_28
  apply verify_cons_true
  · exact checkQ27_29
  rfl
theorem checkQ28_28 : verify checkQuad 2 (alphabet.drop 28) 2582935938 = true := by rfl
theorem checkQ28_29 : verify checkQuad 2 (alphabet.drop 29) 2836272385 = true := by rfl
theorem checkRow28 : verify checkQuad 3 (alphabet.drop 28) 1291467969 = true := by
  apply verify_cons_true
  · exact checkQ28_28
  apply verify_cons_true
  · exact checkQ28_29
  rfl
theorem checkQ29_29 : verify checkQuad 2 (alphabet.drop 29) 3089608832 = true := by rfl
theorem checkRow29 : verify checkQuad 3 (alphabet.drop 29) 1544804416 = true := by
  apply verify_cons_true
  · exact checkQ29_29
  rfl
theorem allQuads : verify checkQuad 4 alphabet 0 = true := by
  apply verify_cons_true
  · exact checkRow0
  apply verify_cons_true
  · exact checkRow1
  apply verify_cons_true
  · exact checkRow2
  apply verify_cons_true
  · exact checkRow3
  apply verify_cons_true
  · exact checkRow4
  apply verify_cons_true
  · exact checkRow5
  apply verify_cons_true
  · exact checkRow6
  apply verify_cons_true
  · exact checkRow7
  apply verify_cons_true
  · exact checkRow8
  apply verify_cons_true
  · exact checkRow9
  apply verify_cons_true
  · exact checkRow10
  apply verify_cons_true
  · exact checkRow11
  apply verify_cons_true
  · exact checkRow12
  apply verify_cons_true
  · exact checkRow13
  apply verify_cons_true
  · exact checkRow14
  apply verify_cons_true
  · exact checkRow15
  apply verify_cons_true
  · exact checkRow16
  apply verify_cons_true
  · exact checkRow17
  apply verify_cons_true
  · exact checkRow18
  apply verify_cons_true
  · exact checkRow19
  apply verify_cons_true
  · exact checkRow20
  apply verify_cons_true
  · exact checkRow21
  apply verify_cons_true
  · exact checkRow22
  apply verify_cons_true
  · exact checkRow23
  apply verify_cons_true
  · exact checkRow24
  apply verify_cons_true
  · exact checkRow25
  apply verify_cons_true
  · exact checkRow26
  apply verify_cons_true
  · exact checkRow27
  apply verify_cons_true
  · exact checkRow28
  apply verify_cons_true
  · exact checkRow29
  rfl

theorem no_seven (m s r : ℕ) (hm : m ∈ sums 4 multAlphabet)
    (hs : s ∈ sums 3 alphabet) (hr : r ∈ sums 4 alphabet)
    (heq : modulus*m+s+r = target) : False := by
  have ht : checkTriple s = true := by
    simpa only [zero_add] using verify_sound allTriples hs
  have hq : checkQuad r = true := by
    simpa only [zero_add] using verify_sound allQuads hr
  have hmem : s ∈ lookup table (s % modulus) := List.contains_iff_mem.mp ht
  have hres : (target-r)%modulus = s%modulus := by
    unfold target modulus at *
    omega
  have hdiv : (target-r-s)/modulus = m := by
    unfold target modulus at *
    omega
  have hr1 : ¬ target < r := by omega
  have hr2 : ¬ target < r+s := by omega
  simp only [checkQuad, hres] at hq
  have hc := List.all_eq_true.mp hq s hmem
  simp [hr1, hr2, hdiv] at hc
  exact hc hm

theorem no_eleven : 15625 ∉ sums 11 multAlphabet := by
  have h : verify (fun n => n != 15625) 11 multAlphabet 0 = true := by rfl
  intro hm
  have hh := verify_sound h hm
  simp at hh

theorem classified (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 34) :
    (a^6%7=0 ∧ a^6%modulus=0 ∧ a^6/modulus ∈ multAlphabet) ∨
      (a^6%7=1 ∧ a^6 ∈ alphabet) := by
  interval_cases a <;> decide

theorem sum_mod7 (l : List ℕ) (h : ∀ a ∈ l, a%7=1) :
    l.sum%7 = l.length%7 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.add_mod a as.sum 7, h1, h2, Nat.add_comm as.length 1,
      Nat.add_mod 1 as.length 7]

theorem sum_scale (l : List ℕ) (h : ∀ a ∈ l, a%modulus=0) :
    modulus * (l.map (· / modulus)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have h2 := ih (fun b hb => h b (by simp [hb]))
    have hd := Nat.mod_add_div a modulus
    rw [h a (by simp), zero_add] at hd
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, h2, hd]

theorem bound (x : Fin 11 → ℕ) (hx : ∀ i, 0 < x i)
    (hs : ∑ i, x i ^ 6 = 35^6) (i : Fin 11) : x i ≤ 34 := by
  have he := Finset.sum_erase_add Finset.univ (fun j : Fin 11 => x j ^ 6)
    (a := i) (Finset.mem_univ i)
  rw [hs] at he
  have hne : (Finset.univ.erase i).Nonempty := by
    by_cases hi : i = 0
    · refine ⟨1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      rw [hi]
      decide
    · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩⟩
  have hpos : 0 < ∑ j ∈ Finset.univ.erase i, x j ^ 6 :=
    Finset.sum_pos (fun j _ => pow_pos (hx j) _) hne
  by_contra! hh
  have hpow : 35^6 ≤ x i ^ 6 := Nat.pow_le_pow_left (by omega) 6
  omega

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a301601_R1.H1 := by
  unfold OMA.R_oeis_a301601_R1.H1 OMA.S_oeis_a301601.IsTerm
  rintro ⟨x, hx, hs⟩
  let ps := List.ofFn (fun i : Fin 11 => x i ^ 6)
  let m := ps.filter (fun p => p%7 == 0)
  let n := ps.filter (fun p => !(p%7 == 0))
  let q := m.map (· / OMA.AuxStep.modulus)
  have hclass : ∀ p ∈ ps,
      (p%7=0 ∧ p%OMA.AuxStep.modulus=0 ∧ p/OMA.AuxStep.modulus ∈ OMA.AuxStep.multAlphabet) ∨
        (p%7=1 ∧ p ∈ OMA.AuxStep.alphabet) := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact OMA.AuxStep.classified _ (hx i) (OMA.AuxStep.bound x hx hs i)
  have hm : ∀ p ∈ m, p%OMA.AuxStep.modulus=0 ∧ p/OMA.AuxStep.modulus ∈ OMA.AuxStep.multAlphabet := by
    intro p hp
    have hh := List.mem_filter.mp hp
    have hz : p%7 = 0 := by simpa using hh.2
    rcases hclass p hh.1 with h | h
    · exact h.2
    · omega
  have hn : ∀ p ∈ n, p%7=1 ∧ p ∈ OMA.AuxStep.alphabet := by
    intro p hp
    have hh := List.mem_filter.mp hp
    have hz : p%7 ≠ 0 := by simpa using hh.2
    rcases hclass p hh.1 with h | h
    · exact (hz h.1).elim
    · exact h
  have hq : ∀ a ∈ q, a ∈ OMA.AuxStep.multAlphabet := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact (hm p hp).2
  have hperm : (m++n).Perm ps := List.filter_append_perm _ _
  have hlen : q.length+n.length=11 := by
    simpa [q, ps] using hperm.length_eq
  have hsum : OMA.AuxStep.modulus*q.sum+n.sum=OMA.AuxStep.target := by
    have hscale := OMA.AuxStep.sum_scale m (fun p hp => (hm p hp).1)
    change OMA.AuxStep.modulus*q.sum=m.sum at hscale
    rw [hscale]
    have h := hperm.sum_eq
    rw [List.sum_append] at h
    rw [h]
    change ps.sum = 35^6
    exact List.sum_ofFn.trans hs
  have hmodN := OMA.AuxStep.sum_mod7 n (fun p hp => (hn p hp).1)
  have hlenmod : n.length%7=0 := by
    unfold OMA.AuxStep.modulus OMA.AuxStep.target at hsum
    omega
  have hc : n.length=0 ∨ n.length=7 := by omega
  rcases hc with h0 | h7
  · have he : n = [] := List.length_eq_zero_iff.mp h0
    have hqsum : q.sum=15625 := by
      rw [he, List.sum_nil, add_zero] at hsum
      unfold OMA.AuxStep.modulus OMA.AuxStep.target at hsum
      omega
    have hmem := OMA.AuxStep.sum_mem_sums 11 OMA.AuxStep.multAlphabet q (by omega) hq
    rw [hqsum] at hmem
    exact OMA.AuxStep.no_eleven hmem
  · let l3 := n.take 3
    let l4 := n.drop 3
    have hs3 : l3.sum ∈ OMA.AuxStep.sums 3 OMA.AuxStep.alphabet :=
      OMA.AuxStep.sum_mem_sums 3 _ l3 (by simp [l3, h7])
        (fun p hp => (hn p (List.take_subset 3 n hp)).2)
    have hs4 : l4.sum ∈ OMA.AuxStep.sums 4 OMA.AuxStep.alphabet :=
      OMA.AuxStep.sum_mem_sums 4 _ l4 (by simp [l4, h7])
        (fun p hp => (hn p (List.drop_subset 3 n hp)).2)
    have hm4 := OMA.AuxStep.sum_mem_sums 4 OMA.AuxStep.multAlphabet q (by omega) hq
    have hsplit : l3.sum + l4.sum = n.sum := List.sum_take_add_sum_drop n 3
    exact OMA.AuxStep.no_seven _ _ _ hm4 hs3 hs4 (by omega)
