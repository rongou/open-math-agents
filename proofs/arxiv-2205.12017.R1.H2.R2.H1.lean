import OMAReductions.R_arxiv_2205_12017_R1_H2_R2

-- Five-element sequenceability, via an explicit kernel-checked matching certificate.
-- Sequenceability context: arXiv:2205.12017.
-- Credit: @jaykobdetar

namespace SeqFive
private def edge (i : Fin 10) : Fin 5 × Fin 5 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | _ => (3, 4)

private def pack (f : Fin 10 → Bool) : BitVec 10 :=
  BitVec.cast List.length_ofFn (BitVec.ofBoolListLE (List.ofFn f))

private theorem pack_bit (f : Fin 10 → Bool) (i : Fin 10) :
    (pack f).getLsbD i.val = f i := by
  rw [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  have hi : i.val < (List.ofFn f).length := by simp
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

private def blocked (x : BitVec 10) (i : Fin 10) : Prop := x.getLsbD i.val = true
private instance (x : BitVec 10) (i : Fin 10) : Decidable (blocked x i) := inferInstanceAs (Decidable (_ = _))

private def overlap (i j : Fin 10) : Prop :=
  (edge i).1 = (edge j).1 ∨ (edge i).1 = (edge j).2 ∨
    (edge i).2 = (edge j).1 ∨ (edge i).2 = (edge j).2
private instance (i j : Fin 10) : Decidable (overlap i j) := by unfold overlap; infer_instance

private def matching (x : BitVec 10) : Prop :=
  ∀ i j : Fin 10, i ≠ j → overlap i j → blocked x i → ¬ blocked x j
private instance (x : BitVec 10) : Decidable (matching x) := by unfold matching; infer_instance

private def allowedMasks : Array (BitVec 10) := #[0, 1, 2, 4, 8, 16, 20, 24, 32, 34, 40, 64, 66, 68, 128, 129, 136, 192, 256, 257, 260, 288, 512, 513, 514, 528]

private def allowed (i : Fin 26) : BitVec 10 := allowedMasks[i.val]?.getD 0

-- The same 30 overlap obligations, in a small executable form.
private def collisionPairs : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]
private def isMatching (x : BitVec 10) : Bool :=
  collisionPairs.all fun e => !(x.getLsbD e.1.val && x.getLsbD e.2.val)

private theorem collisions_valid :
    ∀ e ∈ collisionPairs, e.1 ≠ e.2 ∧ overlap e.1 e.2 := by
  intro e he
  have h : collisionPairs.all (fun e => decide (e.1 ≠ e.2 ∧ overlap e.1 e.2)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) e he)

private theorem isMatching_eq (x : BitVec 10) (h : matching x) :
    isMatching x = true := by
  rw [isMatching, List.all_eq_true]
  intro ⟨i,j⟩ hj
  have hh := collisions_valid (i,j) hj
  simp only [Bool.not_eq_true', Bool.and_eq_false_imp]
  cases hi : x.getLsbD i.val
  · simp
  · simpa [blocked] using h i j hh.1 hh.2 hi

private def allowedList : List (BitVec 10) := List.ofFn allowed

private def maskCheck (n : Nat) : Bool :=
  !(isMatching (BitVec.ofNat 10 n)) || allowedList.contains (BitVec.ofNat 10 n)

private def maskBlock (i : Nat) : Bool :=
  (List.range 64).all (fun j => maskCheck (i * 64 + j))

set_option maxHeartbeats 1000000 in
private theorem checkMasks : (List.range 16).all maskBlock = true := by decide

private theorem getMask (x : BitVec 10) (h : matching x) :
    ∃ i : Fin 26, allowed i = x := by
  have hi : x.toNat / 64 ∈ List.range 16 := List.mem_range.mpr (by have := x.isLt; omega)
  have hj : x.toNat % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hb : maskBlock (x.toNat / 64) = true := (List.all_eq_true.mp checkMasks) _ hi
  have hv := (List.all_eq_true.mp hb) _ hj
  have hn : (x.toNat / 64) * 64 + x.toNat % 64 = x.toNat := by omega
  rw [hn] at hv
  have he : BitVec.ofNat 10 x.toNat = x := by simp
  have hh := isMatching_eq x h
  simp only [maskCheck, he, hh, Bool.not_true, Bool.false_or] at hv
  exact List.mem_ofFn.mp (List.contains_iff_mem.mp hv)

private def edgeIndex (a b : Fin 5) : Fin 10 :=
  match min a.val b.val, max a.val b.val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 0, 4 => 3
  | 1, 2 => 4
  | 1, 3 => 5
  | 1, 4 => 6
  | 2, 3 => 7
  | 2, 4 => 8
  | 3, 4 => 9
  | _, _ => 0

private theorem edgeIndex_spec : ∀ a b : Fin 5, a ≠ b →
    edge (edgeIndex a b) = (a, b) ∨ edge (edgeIndex a b) = (b, a) := by decide
private theorem edge_ne : ∀ i : Fin 10, (edge i).1 ≠ (edge i).2 := by decide
private theorem edge_sorted : ∀ i : Fin 10, (edge i).1.val < (edge i).2.val := by decide
private theorem edge_inj : Function.Injective edge := by decide

-- Entries pack the five vertices into 3-bit fields (least significant first).
private def orders : Array Nat := #[18056, 12449, 9824, 14346, 17986, 17496, 13569, 17937, 16922, 14416, 10265, 14465, 16537, 13576, 13408, 17090, 17475, 16523, 18049, 16593, 17608, 5400, 8928, 14402, 10440, 6296, 17104, 13072, 5904, 8984, 5344, 14353, 17433, 9761]

private def order (i : Fin 34) (p : Fin 5) : Fin 5 :=
  Fin.ofNat 5 ((orders[i.val]?.getD 0 >>> (3 * p.val)) &&& 7)

private theorem order_inj : ∀ i, Function.Injective (order i) := by decide

private def good (x y : BitVec 10) (q : Fin 5) (i : Fin 34) : Prop :=
  let o := order i
  ¬ blocked x (edgeIndex (o 0) (o 1)) ∧ ¬ blocked x (edgeIndex (o 1) (o 2)) ∧
  ¬ blocked x (edgeIndex (o 2) (o 3)) ∧ ¬ blocked x (edgeIndex (o 3) (o 4)) ∧
  ¬ blocked y (edgeIndex (o 3) (o 4)) ∧ ¬ blocked y (edgeIndex (o 0) (o 4)) ∧
  ¬ blocked y (edgeIndex (o 0) (o 1)) ∧ o 0 ≠ q ∧ o 4 ≠ q
private instance (x y : BitVec 10) (q : Fin 5) (i : Fin 34) :
    Decidable (good x y q i) := by unfold good; infer_instance

-- For each pair of masks and omitted vertex, these six-bit entries give a witnessing order.
private def witnesses : Array Nat := #[102491216274691393893521818600405772116708580775302332142324043162354031812989550802736287447336289114299780661930034145155907480465474056806900415454486576991299387121807994653816608058891725726515760942374463645693437702013752180737,
  102491216274691393893521818600405772119172886838224246786516204952271215068123667680948347445852735162154828965841860277853196678881692153947884398440984634178891001689826749074062371106454777915998081718675414627651948332875245949057,
  201949436637415010821742615882798533356545157559053551987084134605290377116714289286728464121224530469555444062566699567577243188579565399643273701073965979805282159060302894550603760580737027525450511372138157594307634122460611215363,
  201973694742753891552640248506512723443791664062677579981580370490012596366523197444751410585956297966575780220519698164155215754232371582623585264714115554580379436391391739067627841149483221501432596969649698356140134775877233803267,
  107149907649805655011311638786388508649524435527597470913922879393350018637545523981866747818171062592360423138961012050463367099052201245116269271363774692419455808382250621923119036200209035861654784543642019501483574462734544142337,
  102491216279030138339332156257280959216724569557179187386224055309103066530470821602105894592929953906973343656224670983224448858201350675483535862013859512737431020666387069515606100981862230047651720043086946089889478173457698525313,
  201973694742753891552640248506512723446365517710997998859206937435270433725579340922473937122792230435557340813791049973144279224074250049659654820520120349913778166720593949472608958514679944599488882859892547251269538860653110386820,
  111808599029258660574911796629246432076794055018980132635857117948203642259727292871695965338533762115184681741906285501353593881770497489458876438634082261628779614999055504286770456491979044982526908427000813036970970545492195283201,
  111808599029258660574911796629246431308019036557300660762280970092520856425513547561105191119133607032297349776466644904899541846782922408230086420532497177643369480993270164908229852526555919388875594017212629875599699659676008316929,
  608735709116178556624426876047673838305161397436492608967819688162520089789393938537176904980822944675411383298386611665713550598746073743763333097784321360630645007799457386921864027442216135322099736748062538586448050818691650027523,
  111808599029258660574911796629246431756525217411005170676180913218273195545377631752367637921143142795461013107547931452124164003717379592501578270291416647173649866659690353608789639191705592350977122982626315371725749238265678921729,
  604052759641510760027127728597686485286615278046255426718629017910107485258837296930182208750325935594656841564661739446546665721410471496148321192654096103767927264939328580865896938798392319247605934870246001750190392146123059888131,
  604052759641510760027127728597686485286615278046255426730975751551644863599137602896222473675318697180461168330622802908489303619431463344572826209271528015871914378481323258290200105987550498472010111553042820405168316217489849581571,
  614950329884017746901409184172427562833439012307548261806830105743939039988086882502466512746025108160456422356446285874175168284605808341409979711682252832327378874626387532776026245407166598000534353552174386403749323767812194304003,
  107149907649805655011311638786388508209322752063315326341954717923836584524227085896591667764045977668883901338726816537403220091628054180051815755865843429129691723006625698888726386944837591805164331640940758236948909928277664075969,
  107149907649805655011311638786388508657830644598045671484283637612492029939677331873244693674363406681238388661508576933763375657884426991640553972060147169860109749915857350116077478245573650349658280784889123841788369575161091068225,
  107149907649805655011311638786388508657830643832256755958989819159929339201721213404746428104636312082100816110332696461554984100916939478007899641832412341337708896879545703706977514215774493383236022016888115965838224183300042264833,
  2392553756324126192831413880002860626639825861344496881324556871791310375672970355035592324313735629032433782468950029179430313704399817859507188292157140868125640623872787489556222789282873404039563774151127173851377493213392155988163,
  202119255893328659377792791204270788607750440431898962421211465714462155426018598019904356735395517080321489540955729314408429158561877243821825864303859774811724520459885376231258811208501510990057151414217537885387725046688702791683,
  202119279588660466169728285403770381413670184000952005942243265217314893094199276046456591303350073727418654404541195022603717206272857459353225062084357286121129830343090375023735704865236941751525754339985773271181903267284266807431,
  202119279588660466169728285403770381411205877938030091298082746260547708494542027642784814642091152232890333114673099551036205927591145004740493018134423528330415284275746073755582113810377211945736154314951752027810059569003222794243,
  1403819049720931226219578297186437708593132781355110302753993675024507088088312022042460309676441052442117169487762134420708494040353163412486831961228116805024794225075326854290861768500449701711473917699439044718277595629698068512771,
  102491216274691393893521818600405772119282438879131166666578106093886751081428948504654380703531984083118964535620516336889505493141998348724226525525806133061958617691222525041436781172028717876627388045153163062786583329826547437697,
  102491216274691393893521818600405772119300688641703658839166903349215704256833777542097562896535284437066254884881435913003125687121861327403467535198535328170417027889948175851993382530379988215384667508333212883362781769460003377281,
  201949436637415010821742615882798533359119015662882386511338259369497185606053662199069965574806732110845090658622229136243070817341959334410563004729877053480891238083146336322308793984010948683022053258538972566075859943164079526022,
  102491216279030138339332156257280959216724636389805422086349328373140259411231209569074759323884532238789717870006986532508296990188274528693552771873488565135702748136495189004202201108587854183858759565774783217100724072932973219969]

private def witness (i j : Fin 26) (q : Fin 5) : Fin 34 :=
  Fin.ofNat 34 ((witnesses[i.val]?.getD 0 >>> (6 * (5 * j.val + q.val))) &&& 63)

private def finiteRow (i : Fin 26) : Bool :=
  (List.finRange 26).all fun j => (List.finRange 5).all fun q =>
    decide (good (allowed i) (allowed j) q (witness i j q))

set_option maxHeartbeats 350000 in
private theorem row0 : finiteRow 0 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row1 : finiteRow 1 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row2 : finiteRow 2 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row3 : finiteRow 3 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row4 : finiteRow 4 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row5 : finiteRow 5 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row6 : finiteRow 6 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row7 : finiteRow 7 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row8 : finiteRow 8 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row9 : finiteRow 9 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row10 : finiteRow 10 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row11 : finiteRow 11 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row12 : finiteRow 12 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row13 : finiteRow 13 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row14 : finiteRow 14 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row15 : finiteRow 15 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row16 : finiteRow 16 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row17 : finiteRow 17 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row18 : finiteRow 18 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row19 : finiteRow 19 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row20 : finiteRow 20 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row21 : finiteRow 21 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row22 : finiteRow 22 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row23 : finiteRow 23 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row24 : finiteRow 24 = true := by decide

set_option maxHeartbeats 350000 in
private theorem row25 : finiteRow 25 = true := by decide

private theorem checkedRow (i : Fin 26) : finiteRow i = true := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25

private theorem finiteCheck (i j : Fin 26) (q : Fin 5) :
    ∃ o : Fin 34, good (allowed i) (allowed j) q o := by
  have hi := checkedRow i
  have hj : (List.finRange 5).all _ = true :=
    (List.all_eq_true.mp hi) j (List.mem_finRange j)
  have hq := (List.all_eq_true.mp hj) q (List.mem_finRange q)
  exact ⟨witness i j q, of_decide_eq_true hq⟩


-- Two distinct pairs with the same prescribed sum cannot share an endpoint.
private theorem matching_target {G : Type} [AddCommGroup G] [DecidableEq G]
    (x : Fin 5 → G) (hx : Function.Injective x) (z : G) :
    matching (pack (fun i => decide (x (edge i).1 + x (edge i).2 = z))) := by
  intro i j hij hover hi hj
  rw [blocked, pack_bit, decide_eq_true_eq] at hi hj
  rcases hover with h | h | h | h
  · apply hij (edge_inj (Prod.ext h (hx ?_)))
    apply add_left_cancel (a := x (edge j).1)
    rw [← h]
    exact hi.trans (by simpa [h] using hj.symm)
  · have hh : (edge i).2 = (edge j).1 := hx (add_left_cancel (a := x (edge i).1) (by
      rw [hi, h, add_comm]
      exact hj.symm))
    have h₁ := edge_sorted i
    have h₂ := edge_sorted j
    rw [h, hh] at h₁
    omega
  · have same : x (edge i).1 + x (edge i).2 = x (edge j).2 + x (edge i).2 := by
      calc _ = z := hi
           _ = _ := by simpa [h, add_comm] using hj.symm
    have hh : (edge i).1 = (edge j).2 := hx (add_right_cancel same)
    have h₁ := edge_sorted i
    have h₂ := edge_sorted j
    rw [h, hh] at h₁
    omega
  · have same : x (edge i).1 + x (edge j).2 = x (edge j).1 + x (edge j).2 := by
      simpa [h] using hi.trans hj.symm
    exact hij (edge_inj (Prod.ext (hx (add_right_cancel same)) h))

private theorem unblocked {G : Type} [AddCommGroup G] [DecidableEq G]
    (x : Fin 5 → G) (z : G) (a b : Fin 5) (hab : a ≠ b)
    (h : ¬ blocked (pack (fun i => decide (x (edge i).1 + x (edge i).2 = z))) (edgeIndex a b)) :
    x a + x b ≠ z := by
  rw [blocked, pack_bit, decide_eq_true_eq] at h
  rcases edgeIndex_spec a b hab with e | e
  · simpa [e] using h
  · simpa [e, add_comm] using h

private theorem five_list {G : Type} [AddCommGroup G] (a b c d e : G)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (hcd : c + d ≠ 0) (hde : d + e ≠ 0)
    (habc : a + b + c ≠ 0) (hbcd : b + c + d ≠ 0) (hcde : c + d + e ≠ 0)
    (habcd : a + b + c + d ≠ 0) (hbcde : b + c + d + e ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ [a,b,c,d,e].length →
      ([a,b,c,d,e].take i).sum = ([a,b,c,d,e].take j).sum →
      i = 0 ∧ j = [a,b,c,d,e].length := by
  intro i j hij hj h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hj; omega
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by simp at hj; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl <;> try omega
  all_goals
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil] at h ⊢
  · exact (ha h.symm).elim
  · exact (hab h.symm).elim
  · exact (habc (by simpa [add_assoc] using h.symm)).elim
  · exact (habcd (by simpa [add_assoc] using h.symm)).elim
  · trivial
  · exact (hb (add_left_cancel (by simpa using h.symm : a + b = a + 0))).elim
  · exact (hbc (add_left_cancel (by simpa using h.symm : a + (b + c) = a + 0))).elim
  · exact (hbcd (add_left_cancel (by simpa [add_assoc] using h.symm :
      a + (b + c + d) = a + 0))).elim
  · exact (hbcde (add_left_cancel (by simpa [add_assoc] using h.symm :
      a + (b + c + d + e) = a + 0))).elim
  · exact (hc (add_left_cancel (by simpa [add_assoc] using h.symm :
      (a + b) + c = (a + b) + 0))).elim
  · exact (hcd (add_left_cancel (by simpa [add_assoc] using h.symm :
      (a + b) + (c + d) = (a + b) + 0))).elim
  · exact (hcde (add_left_cancel (by simpa [add_assoc] using h.symm :
      (a + b) + (c + d + e) = (a + b) + 0))).elim
  · exact (hd (add_left_cancel (by simpa [add_assoc] using h.symm :
      (a + b + c) + d = (a + b + c) + 0))).elim
  · exact (hde (add_left_cancel (by simpa [add_assoc] using h.symm :
      (a + b + c) + (d + e) = (a + b + c) + 0))).elim
  · exact (he (add_left_cancel (by simpa [add_assoc] using h.symm :
      (a + b + c + d) + e = (a + b + c + d) + 0))).elim

private theorem perm_sum {G : Type} [AddCommGroup G] {a b : List G} (h : a.Perm b) :
    a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l =>
      simpa only [List.sum_cons, ← add_assoc] using
        (congrArg (fun x => x + l.sum) (add_comm b a))
  | trans _ _ ih ih' => exact ih.trans ih' 

private theorem main5 {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (h0 : (0 : G) ∉ A) (hcard : A.card = 5) :
    OMA.S_arxiv_2205_12017.Sequenceable A := by
  classical
  let idx := (A.equivFinOfCardEq hcard).symm
  let x : Fin 5 → G := fun i => (idx i).val
  have hx : Function.Injective x := fun _ _ h => idx.injective (Subtype.ext h)
  have hx0 : ∀ i, x i ≠ 0 := fun i h => h0 (h ▸ (idx i).property)
  let z := (List.ofFn x).sum
  let p := pack (fun i => decide (x (edge i).1 + x (edge i).2 = 0))
  let t := pack (fun i => decide (x (edge i).1 + x (edge i).2 = z))
  have ⟨i, hi⟩ := getMask p (matching_target x hx 0)
  have ⟨j, hj⟩ := getMask t (matching_target x hx z)
  let q : Fin 5 := if h : ∃ k, x k = z then h.choose else 0
  have hq {k : Fin 5} : k ≠ q → x k ≠ z := by
    intro h hk
    have h' : ∃ k, x k = z := ⟨k, hk⟩
    exact h (hx (hk.trans (by simpa only [q, dif_pos h'] using h'.choose_spec.symm)))
  obtain ⟨o, ho⟩ := finiteCheck i j q
  rw [hi, hj] at ho
  have oi := order_inj o
  let u : Fin 5 ≃ Fin 5 := Equiv.ofBijective (order o)
    ⟨oi, Finite.surjective_of_injective oi⟩
  let a := x (u 0)
  let b := x (u 1)
  let c := x (u 2)
  let d := x (u 3)
  let e := x (u 4)
  obtain ⟨hab, hbc, hcd, hde, habc, hbcd, hcde, habcd, hbcde⟩ := ho
  have hn (s r : Fin 5) (h : s ≠ r) : u s ≠ u r := fun h' => h (u.injective h')
  have h01 : a + b ≠ 0 := unblocked x 0 _ _ (hn 0 1 (by decide)) hab
  have h12 : b + c ≠ 0 := unblocked x 0 _ _ (hn 1 2 (by decide)) hbc
  have h23 : c + d ≠ 0 := unblocked x 0 _ _ (hn 2 3 (by decide)) hcd
  have h34 : d + e ≠ 0 := unblocked x 0 _ _ (hn 3 4 (by decide)) hde
  have h012 : d + e ≠ z := unblocked x z _ _ (hn 3 4 (by decide)) habc
  have h123 : a + e ≠ z := unblocked x z _ _ (hn 0 4 (by decide)) hbcd
  have h234 : a + b ≠ z := unblocked x z _ _ (hn 0 1 (by decide)) hcde
  have h0123 : e ≠ z := hq hbcde
  have h1234 : a ≠ z := hq habcd
  have enumerates (v : Fin 5 ≃ Fin 5) : (List.ofFn (x ∘ v)).toFinset = A := by
    ext g
    simp only [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨k, rfl⟩
      exact (idx (v k)).property
    · intro hg
      obtain ⟨k, hk⟩ := (v.trans idx).surjective ⟨g,hg⟩
      exact ⟨k, congrArg Subtype.val hk⟩
  let l := List.ofFn (x ∘ u)
  have hl : l = [a,b,c,d,e] := by rfl
  have hnodup : l.Nodup := List.nodup_ofFn_ofInjective (hx.comp u.injective)
  have hperm : (List.ofFn x).Perm l :=
    List.perm_of_nodup_nodup_toFinset_eq (List.nodup_ofFn_ofInjective hx) hnodup
      ((enumerates (Equiv.refl _)).trans (enumerates u).symm)
  have hz : z = a + b + c + d + e := by
    have hs := perm_sum hperm
    rw [hl] at hs
    simpa [z, add_assoc] using hs
  have h012' : a + b + c ≠ 0 := by
    intro h
    apply h012
    rw [hz]
    rw [h]
    simp
  have h123' : b + c + d ≠ 0 := by
    intro h
    apply h123
    rw [hz]
    calc
      a + e = a + (b + c + d) + e := by rw [h, add_zero]
      _ = _ := by simp only [add_assoc]
  have h234' : c + d + e ≠ 0 := by
    intro h
    apply h234
    rw [hz]
    calc
      a + b = a + b + (c + d + e) := by rw [h, add_zero]
      _ = _ := by simp only [add_assoc]
  have h0123' : a + b + c + d ≠ 0 := by
    intro h
    apply h0123
    simp [hz, h]
  have h1234' : b + c + d + e ≠ 0 := by
    intro h
    apply h1234
    rw [hz]
    calc
      a = a + (b + c + d + e) := by rw [h, add_zero]
      _ = _ := by simp only [add_assoc]
  refine ⟨l, hnodup, enumerates u, ?_⟩
  rw [hl]
  exact five_list a b c d e (hx0 _) (hx0 _) (hx0 _) (hx0 _) (hx0 _)
      h01 h12 h23 h34 h012' h123' h234' h0123' h1234'

end SeqFive

theorem OMA.solution : OMA.R_arxiv_2205_12017_R1_H2_R2.H1 := by
  intro G _ _ A h0 hcard
  exact SeqFive.main5 A h0 hcard
