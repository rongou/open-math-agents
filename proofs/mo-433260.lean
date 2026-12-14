import OMAStatements.S_mo_433260
/- References:
THC, Baer involutions fixing the same plane, MathOverflow (2022), https://mathoverflow.net/questions/433260
A. Blokhuis, I. Kovács, G. P. Nagy and T. Szőnyi, Inherited conics in Hall planes (2018), https://arxiv.org/abs/1805.09984
-/

namespace Mo433260

open OMA.S_mo_433260

def incidence {n : ℕ} (rows : Fin n → ℕ) : Inc n :=
  fun l p => (rows l).testBit p.val

def allFin (n : ℕ) (f : Fin n → Bool) : Bool :=
  (List.finRange n).all f

lemma allFin_sound {n : ℕ} {f : Fin n → Bool} (h : allFin n f = true) (i : Fin n) :
    f i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

-- A shared incidence mask must have exactly one set bit, at a valid index.
def pairCheck (n x y : ℕ) : Bool :=
  let z := x &&& y
  z == 2 ^ z.log2 && decide (z.log2 < n)

lemma pairCheck_sound {n x y : ℕ} (h : pairCheck n x y = true) :
    ∃! j : Fin n, x.testBit j.val = true ∧ y.testBit j.val = true := by
  have hm : x &&& y = 2 ^ (x &&& y).log2 ∧ (x &&& y).log2 < n := by
    simpa [pairCheck, Bool.and_eq_true] using h
  have hbits (j : Fin n) :
      x.testBit j.val = true ∧ y.testBit j.val = true ↔ (x &&& y).log2 = j.val := by
    rw [← Bool.and_eq_true, ← Nat.testBit_and]
    rw [show (x &&& y).testBit j.val = (2 ^ (x &&& y).log2).testBit j.val from
      congrArg (fun z => z.testBit j.val) hm.1]
    simp only [Nat.testBit_two_pow, decide_eq_true_eq]
  refine ⟨⟨_, hm.2⟩, (hbits _).2 rfl, ?_⟩
  intro j hj
  exact Fin.ext ((hbits j).1 hj).symm

def rowCheck {n : ℕ} (masks : Fin n → ℕ) (i : Fin n) : Bool :=
  (List.finRange n).any (fun j => !(masks i).testBit j.val) &&
    allFin n (fun j => i == j || pairCheck n (masks i) (masks j))

lemma rowCheck_outside {n : ℕ} {masks : Fin n → ℕ} (i : Fin n)
    (h : rowCheck masks i = true) : ∃ j : Fin n, (masks i).testBit j.val ≠ true := by
  have h' := (Bool.and_eq_true _ _ ▸ h).1
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h'
  exact ⟨j, by simpa using hj⟩

lemma rowCheck_intersection {n : ℕ} {masks : Fin n → ℕ} {i j : Fin n} (hne : i ≠ j)
    (h : rowCheck masks i = true) :
    ∃! k : Fin n, (masks i).testBit k.val = true ∧ (masks j).testBit k.val = true := by
  have h' := allFin_sound (Bool.and_eq_true _ _ ▸ h).2 j
  exact pairCheck_sound (by simpa [hne] using h')

def hasConfig {n : ℕ} (inc : Inc n) : Prop :=
  ∃ p₁ p₂ p₃ l₁ l₂ l₃,
    inc l₂ p₁ ≠ true ∧ inc l₃ p₁ ≠ true ∧ inc l₁ p₂ ≠ true ∧ inc l₂ p₂ = true ∧
    inc l₃ p₂ = true ∧ inc l₁ p₃ ≠ true ∧ inc l₂ p₃ = true ∧ inc l₃ p₃ ≠ true

lemma planeOfChecks {n : ℕ} {rows cols : Fin n → ℕ}
    (htrans : ∀ l p, incidence rows l p = incidence cols p l)
    (hr : ∀ i, rowCheck rows i = true) (hc : ∀ i, rowCheck cols i = true)
    (hconfig : hasConfig (incidence rows)) : isPlane (incidence rows) := by
  classical
  let _ : Membership (Fin n) (Fin n) := ⟨fun l p => incidence rows l p = true⟩
  change Nonempty (Configuration.ProjectivePlane (Fin n) (Fin n))
  have meet {l m : Fin n} (h : l ≠ m) :
      ∃! p : Fin n, incidence rows l p = true ∧ incidence rows m p = true :=
    rowCheck_intersection h (hr l)
  have join {p q : Fin n} (h : p ≠ q) :
      ∃! l : Fin n, incidence rows l p = true ∧ incidence rows l q = true := by
    simp only [htrans]
    exact rowCheck_intersection h (hc p)
  refine ⟨{
    exists_point := fun l => rowCheck_outside l (hr l)
    exists_line := fun p => ?_
    eq_or_eq := ?_
    mkPoint := fun h => (meet h).exists.choose
    mkPoint_ax := fun h => (meet h).exists.choose_spec
    mkLine := fun h => (join h).exists.choose
    mkLine_ax := fun h => (join h).exists.choose_spec
    exists_config := hconfig }⟩
  · change ∃ l, incidence rows l p ≠ true
    simp only [htrans]
    exact rowCheck_outside p (hc p)
  · intro p q l m hpl hql hpm hqm
    by_cases hlm : l = m
    · exact Or.inr hlm
    · obtain ⟨w, _, hw⟩ := meet hlm
      exact Or.inl ((hw p ⟨hpl, hpm⟩).trans (hw q ⟨hql, hqm⟩).symm)

-- The Hall spread over F₉ replaces the four F₃ directions with subspaces U × U,
-- for the four one-dimensional F₃-subspaces U of F₉.
-- The rows and columns encode incidence by bit position.
-- Point and line labels below 13 are those of the fixed subplane.

def hallRows : Fin 91 → ℕ := fun i =>
  (#[
    2437194452343092416207658496, 1616929287, 27127563197350456,
    455124987315589698552768, 83010353279495603273, 21250650439550874158226,
    5440166512525023784207652, 20551738938233770575202577, 314819628351992367202,
    80280230227548680751244, 47224385404636832075937, 12089258196157287031116042,
    184470255529812299860, 15091335680, 120730681856,
    253190589841932800, 2025524718735458816, 4247833214945503853150720,
    33982665719564030825202176, 168326549705643860992, 336653099411287720960,
    43091596724644828152832, 86183193449289656304640, 11031448761509076006863872,
    22062897523018152013726720, 7404670646863637927831552, 10578100924090911325472768,
    113427660215056074752, 162039514592937248768, 28924494714337392330752,
    41320706734767703328768, 78510540735208733323264, 24792802337434336841728,
    20098391751111489689227264, 6346860552982575691337728, 306681799818312945664,
    96846884153151459328, 48361758610395792473587713, 58037888974525106120302600,
    43523691266110518584164416, 38874539356247190335946756, 39063452440912302960607264,
    38704524928231748948590848, 39895290061248862301192194, 41104953642456488067203088,
    39290162996553326114373760, 77977043540852255777357825, 78580473443122841001140352,
    79789768181856912581607456, 82216402844678719816106000, 87045024951335524591796228,
    96718787971761166081982528, 77446829342408028476145920, 77541295695410703563751432,
    77711272354268386331459586, 155063644314333351916863489, 154780320808156068499693824,
    154969187869346315552964624, 157160504412366509199884416, 155347853841219090405982216,
    155952686261946555455111172, 174087681515845048330354720, 159582935180811296362201090,
    164423356219696707129049152, 311978424010295793330159617, 310108362345702928903315520,
    310731716915820370059083784, 328829040996785053717528578, 314320723476169729014562944,
    319157025409047529168961552, 309796981166417114994835460, 309487444810157739588714752,
    309640995489377493336457248, 619123791989590433403502593, 619277047827515912969265168,
    618979613102565709513244928, 620197839540494078400561184, 621425650222947899073953856,
    619650042740366681466601474, 628641463133627853442384000, 638313432348890368662044676,
    623806922105880433705091080, 1242776369771301234376966145, 1247612635657589138382659616,
    1257282870855532964940365952, 1237945056945009583682781440, 1238100673571055078104694786,
    1238244779574039167539216392, 1238582286891659169764737040, 1239224523256988579026960448,
    1240376783272915691864326148
  ]).getD i.val 0

def hallCols : Fin 91 → ℕ := fun i =>
  (#[
    4845166494267632900899986, 77673636113901727181179170, 1239150146850664125510455874,
    157160430922346313986083348, 309504489727782636226613412, 9751689093252500579943748,
    619121181489254499939782936, 19947571459952858747635240, 38725766419338117286725832,
    516111, 33030257, 2113930113,
    135291476993, 9690332988535267983360002, 19380665977070535966720002,
    38761331954141065421791248, 77522663908282130709880960, 155045327816564252863374336,
    310090655633128509986062352, 620181311266257011382699008, 1240362622532514024778645632,
    154818367150196865433075714, 38837334565815731236110338, 621389051945879328522248224,
    1238546863522614873188999424, 310698658043612651946256384, 9709204514237733211750432,
    19352295893774607358904320, 4854666820726972817096960, 311905222934300171790450690,
    619579205496008491795480578, 19361730258897686721732672, 4873521427684689916731904,
    9680929693083870506790912, 154893768356333084945170496, 38988152866787518192832512,
    77447400687001087124718080, 39290108755155983886974980, 78580215461173175247699972,
    1237978413124882555369193488, 309494611351921324750045696, 618989206562441273390696448,
    19649767008421697581809680, 4912441880207321769510912, 9824883504210848523551232,
    619007946185695599980969988, 1237949779240569452277792772, 4991542529818628529881120,
    9974818900679601986502784, 19420732755276704230969344, 39894635057703730978816032,
    79789124847297744057995264, 155347009325936623648571520, 19495114044667400361607172,
    5140305140117487250046980, 77975789190418068041400384, 155951449249686969913475328,
    41103514905635423585862656, 618980054977711289413992512, 1237959076906229245119890432,
    309523085063042048704184576, 1238242346833666358131556360, 309560590744627318958850056,
    10880627686570861185335312, 21761255089407248728457472, 5440313843285413413916672,
    77392504257747413394259984, 154785006497327902427451392, 38696252128873706631201024,
    6045219970634530638790664, 12089406923108352333447176, 154754313133849170573131808,
    38709242674020441793888768, 77410221202755203981509632, 1238015634087634735793963040,
    309636199425846285344965632, 619272269692958857331212800, 77385419707908371590938632,
    154762575022270142170005512, 309787278746303187514425408, 619045652446463401987801216,
    1238091173748105620620445696, 7253854677842489751371840, 10276468987032780966987776,
    20551888815496378158678144, 70231305224193, 35958428274786305,
    18410715276690587649, 9426286221665580875777, 4826258545492777408397313,
    2471044375292302033099423745
  ]).getD i.val 0

-- On affine points the two maps are (x, y) ↦ (x, -y) and (x, y) ↦ (x + y, -y).
def pointReflection : Fin 91 → Fin 91 := fun i =>
  (#[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    14, 13, 18, 20, 19, 15, 17, 16, 22, 21, 26, 28, 27,
    23, 25, 24, 30, 29, 34, 36, 35, 31, 33, 32, 38, 37,
    42, 44, 43, 39, 41, 40, 46, 45, 50, 52, 51, 47, 49,
    48, 54, 53, 58, 60, 59, 55, 57, 56, 62, 61, 66, 68,
    67, 63, 65, 64, 70, 69, 74, 76, 75, 71, 73, 72, 78,
    77, 82, 84, 83, 79, 81, 80, 88, 90, 89, 85, 87, 86
  ]).getD i.val 0

def lineReflection : Fin 91 → Fin 91 := fun i =>
  (#[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    14, 13, 16, 15, 18, 17, 20, 19, 22, 21, 24, 23, 26,
    25, 28, 27, 30, 29, 32, 31, 34, 33, 36, 35, 64, 66,
    65, 70, 72, 71, 67, 69, 68, 82, 84, 83, 88, 90, 89,
    85, 87, 86, 73, 75, 74, 79, 81, 80, 76, 78, 77, 37,
    39, 38, 43, 45, 44, 40, 42, 41, 55, 57, 56, 61, 63,
    62, 58, 60, 59, 46, 48, 47, 52, 54, 53, 49, 51, 50
  ]).getD i.val 0

def pointShearedReflection : Fin 91 → Fin 91 := fun i =>
  (#[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    22, 29, 42, 52, 59, 63, 73, 80, 30, 13, 50, 60, 43,
    71, 81, 64, 14, 21, 58, 44, 51, 79, 65, 72, 46, 53,
    66, 76, 83, 15, 25, 32, 54, 37, 74, 84, 67, 23, 33,
    16, 38, 45, 82, 68, 75, 31, 17, 24, 70, 77, 18, 28,
    35, 39, 49, 56, 78, 61, 26, 36, 19, 47, 57, 40, 62,
    69, 34, 20, 27, 55, 41, 48, 86, 85, 90, 89, 88, 87
  ]).getD i.val 0

def lineShearedReflection : Fin 91 → Fin 91 := fun i =>
  (#[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    16, 17, 18, 13, 14, 15, 22, 23, 24, 19, 20, 21, 28,
    29, 30, 25, 26, 27, 34, 35, 36, 31, 32, 33, 46, 53,
    51, 50, 48, 52, 54, 49, 47, 37, 45, 41, 44, 40, 39,
    42, 38, 43, 82, 85, 88, 84, 87, 90, 83, 86, 89, 73,
    77, 81, 78, 79, 74, 80, 75, 76, 64, 69, 71, 72, 65,
    67, 68, 70, 66, 55, 61, 58, 56, 62, 59, 57, 63, 60
  ]).getD i.val 0

-- Check thirteen rows at a time to keep each kernel computation small.
def blockCheck (f : Fin 91 → Bool) (block : Fin 7) : Bool :=
  allFin 13 fun j => f ⟨13 * block.val + j.val, by omega⟩

lemma blockCheck_sound {f : Fin 91 → Bool} (h : ∀ block, blockCheck f block = true)
    (i : Fin 91) : f i = true := by
  let block : Fin 7 := ⟨i.val / 13, by omega⟩
  let offset : Fin 13 := ⟨i.val % 13, Nat.mod_lt _ (by decide)⟩
  have hvalue : (⟨13 * block.val + offset.val, by omega⟩ : Fin 91) = i :=
    Fin.ext (Nat.div_add_mod i.val 13)
  simpa only [hvalue] using allFin_sound (h block) offset

def hallPairChecks (i : Fin 91) : Bool :=
  rowCheck hallRows i && rowCheck hallCols i

def reflectionCheck (lines points : Fin 91 → Fin 91) (i : Fin 91) : Bool :=
  allFin 91 (fun j => incidence hallRows (lines i) (points j) == incidence hallRows i j)

def hallIncidenceChecks (i : Fin 91) : Bool :=
  allFin 91 (fun j => incidence hallRows i j == incidence hallCols j i) &&
  reflectionCheck lineReflection pointReflection i &&
  reflectionCheck lineShearedReflection pointShearedReflection i

lemma pairsBlock0 : blockCheck hallPairChecks 0 = true := by decide +kernel
lemma pairsBlock1 : blockCheck hallPairChecks 1 = true := by decide +kernel
lemma pairsBlock2 : blockCheck hallPairChecks 2 = true := by decide +kernel
lemma pairsBlock3 : blockCheck hallPairChecks 3 = true := by decide +kernel
lemma pairsBlock4 : blockCheck hallPairChecks 4 = true := by decide +kernel
lemma pairsBlock5 : blockCheck hallPairChecks 5 = true := by decide +kernel
lemma pairsBlock6 : blockCheck hallPairChecks 6 = true := by decide +kernel

lemma hallPairChecks_ok (i : Fin 91) : hallPairChecks i = true := by
  apply blockCheck_sound ?_ i
  intro block
  fin_cases block
  · exact pairsBlock0
  · exact pairsBlock1
  · exact pairsBlock2
  · exact pairsBlock3
  · exact pairsBlock4
  · exact pairsBlock5
  · exact pairsBlock6

lemma incidenceBlock0 : blockCheck hallIncidenceChecks 0 = true := by decide +kernel
lemma incidenceBlock1 : blockCheck hallIncidenceChecks 1 = true := by decide +kernel
lemma incidenceBlock2 : blockCheck hallIncidenceChecks 2 = true := by decide +kernel
lemma incidenceBlock3 : blockCheck hallIncidenceChecks 3 = true := by decide +kernel
lemma incidenceBlock4 : blockCheck hallIncidenceChecks 4 = true := by decide +kernel
lemma incidenceBlock5 : blockCheck hallIncidenceChecks 5 = true := by decide +kernel
lemma incidenceBlock6 : blockCheck hallIncidenceChecks 6 = true := by decide +kernel

lemma hallIncidenceChecks_ok (i : Fin 91) : hallIncidenceChecks i = true := by
  apply blockCheck_sound ?_ i
  intro block
  fin_cases block
  · exact incidenceBlock0
  · exact incidenceBlock1
  · exact incidenceBlock2
  · exact incidenceBlock3
  · exact incidenceBlock4
  · exact incidenceBlock5
  · exact incidenceBlock6

lemma hallRows_ok (i : Fin 91) : rowCheck hallRows i = true :=
  (Bool.and_eq_true _ _ ▸ hallPairChecks_ok i).1

lemma hallCols_ok (i : Fin 91) : rowCheck hallCols i = true :=
  (Bool.and_eq_true _ _ ▸ hallPairChecks_ok i).2

lemma hallTranspose (l p : Fin 91) : incidence hallRows l p = incidence hallCols p l := by
  have h := (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hallIncidenceChecks_ok l).1).1
  simpa using allFin_sound h p

lemma reflectionIncidence (l p : Fin 91) :
    incidence hallRows (lineReflection l) (pointReflection p) = incidence hallRows l p := by
  have h := (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hallIncidenceChecks_ok l).1).2
  simpa using allFin_sound h p

lemma shearedReflectionIncidence (l p : Fin 91) :
    incidence hallRows (lineShearedReflection l) (pointShearedReflection p) = incidence hallRows l p := by
  have h := (Bool.and_eq_true _ _ ▸ hallIncidenceChecks_ok l).2
  simpa using allFin_sound h p

def fixedEmbedding : Fin 13 → Fin 91 := Fin.castLE (by decide)

lemma fixedEmbedding_injective : Function.Injective fixedEmbedding := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun k : Fin 91 => k.val) hij

lemma mem_fixedEmbedding (p : Fin 91) : p ∈ Set.range fixedEmbedding ↔ p.val < 13 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro hp
    exact ⟨⟨p.val, hp⟩, Fin.ext rfl⟩

def subplaneMasks (masks : Fin 91 → ℕ) (i : Fin 13) : ℕ :=
  masks (fixedEmbedding i) % 2 ^ 13

lemma subplane_incidence (masks : Fin 91 → ℕ) (i j : Fin 13) :
    incidence (subplaneMasks masks) i j = incidence masks (fixedEmbedding i) (fixedEmbedding j) := by
  change (masks (fixedEmbedding i) % 2 ^ 13).testBit j.val =
    (masks (fixedEmbedding i)).testBit j.val
  rw [Nat.testBit_mod_two_pow]
  simp [j.isLt]

lemma hall_isPlane : isPlane (incidence hallRows) := by
  apply planeOfChecks hallTranspose hallRows_ok hallCols_ok
  refine ⟨4, 0, 1, 0, 1, 4, ?_⟩
  decide +kernel

lemma subplane_isPlane : isPlane (incidence (subplaneMasks hallRows)) := by
  apply planeOfChecks (cols := subplaneMasks hallCols)
  · intro l p
    simpa only [subplane_incidence] using hallTranspose (fixedEmbedding l) (fixedEmbedding p)
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · refine ⟨4, 0, 1, 0, 1, 4, ?_⟩
    decide +kernel

def involutionPerm {n : ℕ} (f : Fin n → Fin n) (h : Function.Involutive f) :
    Equiv.Perm (Fin n) :=
  ⟨f, f, h, h⟩

lemma pointReflection_involutive : Function.Involutive pointReflection := by
  intro p
  fin_cases p <;> decide +kernel

lemma lineReflection_involutive : Function.Involutive lineReflection := by
  intro l
  fin_cases l <;> decide +kernel

lemma pointShearedReflection_involutive : Function.Involutive pointShearedReflection := by
  intro p
  fin_cases p <;> decide +kernel

lemma lineShearedReflection_involutive : Function.Involutive lineShearedReflection := by
  intro l
  fin_cases l <;> decide +kernel

lemma pointReflection_fixed (p : Fin 91) : pointReflection p = p ↔ p.val < 13 := by
  fin_cases p <;> decide +kernel

lemma pointShearedReflection_fixed (p : Fin 91) :
    pointShearedReflection p = p ↔ p.val < 13 := by
  fin_cases p <;> decide +kernel

end Mo433260

open OMA.S_mo_433260 Mo433260

theorem OMA.solution : type_of% @OMA.S_mo_433260.main := by
  let σ := involutionPerm pointReflection pointReflection_involutive
  let α := involutionPerm pointShearedReflection pointShearedReflection_involutive
  refine ⟨3, by decide, incidence hallRows, incidence (subplaneMasks hallRows),
    fixedEmbedding, fixedEmbedding, σ, α, hall_isPlane, subplane_isPlane,
    fixedEmbedding_injective, fixedEmbedding_injective, subplane_incidence hallRows, ?_, ?_, ?_⟩
  · intro h
    have h' : pointReflection 13 = pointShearedReflection 13 :=
      congrArg (fun f : Equiv.Perm (Fin 91) => f 13) h
    exact (by decide +kernel : pointReflection 13 ≠ pointShearedReflection 13) h'
  · exact ⟨pointReflection_involutive,
      ⟨involutionPerm lineReflection lineReflection_involutive, reflectionIncidence⟩,
      fun p => (pointReflection_fixed p).trans (mem_fixedEmbedding p).symm⟩
  · exact ⟨pointShearedReflection_involutive,
      ⟨involutionPerm lineShearedReflection lineShearedReflection_involutive, shearedReflectionIncidence⟩,
      fun p => (pointShearedReflection_fixed p).trans (mem_fixedEmbedding p).symm⟩
