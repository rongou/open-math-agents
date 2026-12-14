import OMAStatements.S_oeis_a399743

/-!
# An exact central-coefficient reduction for the signed Fibonacci row problem

The folding equivalence and certificates for 0–146 and 42 subsequent rows are
adapted from Connor Anderson (@connoranderson), Left to Solve reduction R1,
https://github.com/lefttosolve2/open-math-agents/pull/36770 .
The deterministic decoding of the outer sixth and its equivalence with the
bounded central-coefficient problem are new here. The additional row certificates were
found and checked independently for this submission by Kanash1i with Codex assistance.
The original conjecture is due to Felix Huber.
-/
namespace A399743.R2Base

open Finset

theorem fold_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (n+1), f i =
      ∑ k ∈ range (n/2+1), (f k + if 2*k=n then 0 else f (n-k)) := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => simp
  | one => simp [sum_range_succ]
  | more n ih _ =>
    have hdiv : (n+2)/2 = n/2+1 := by omega
    rw [hdiv, sum_range_succ f (n+2), sum_range_succ' f (n+1),
      sum_range_succ' (fun k => f k + if 2*k=n+2 then 0 else f (n+2-k)) (n/2+1),
      ih (fun k => f (k+1))]
    simp only [Nat.mul_zero, Nat.zero_ne_add_one, ↓reduceIte, Nat.sub_zero]
    have eq : (∑ k ∈ range (n/2+1), (f (k+1) + if 2*k=n then 0 else f (n-k+1))) =
        ∑ k ∈ range (n/2+1), (f (k+1) + if 2*(k+1)=n+2 then 0 else f (n+2-(k+1))) := by
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      simp only [show 2*(k+1)=n+2 ↔ 2*k=n by omega, show n+2-(k+1) = n-k+1 by omega]
    rw [eq]
    ac_rfl

private theorem full_sets {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℤ)
    (T : ℤ) (B : ℕ) :
    (∃ g : I → ℤ, (∀ i, (g i).natAbs ≤ 1) ∧ (∑ i, g i*c i)=T ∧
      (∑ i, (g i).natAbs) ≤ B) ↔
    ∃ p m : Finset I, Disjoint p m ∧ (∑ i ∈ p, c i)-(∑ i ∈ m, c i)=T ∧ p.card+m.card≤B := by
  classical
  constructor
  · rintro ⟨g,hg,ht,hb⟩
    let p := univ.filter (fun i => g i=1)
    let m := univ.filter (fun i => g i= -1)
    refine ⟨p,m,disjoint_left.mpr (fun i hi hm => ?_), ?_, ?_⟩
    · simp [p,m] at hi hm
      omega
    · rw [← ht]
      simp only [p,m,sum_filter,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h := hg i
      have : g i = -1 ∨ g i=0 ∨ g i=1 := by omega
      rcases this with h'|h'|h' <;> simp [h']
    · refine le_trans ?_ hb
      simp only [p,m,card_eq_sum_ones,sum_filter,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have h := hg i
      have : g i = -1 ∨ g i=0 ∨ g i=1 := by omega
      rcases this with h'|h'|h' <;> simp [h']
  · rintro ⟨p,m,hd,ht,hb⟩
    let g := fun i => if i ∈ p then (1:ℤ) else if i ∈ m then -1 else 0
    have hdis := disjoint_left.mp hd
    refine ⟨g, fun i => ?_, ?_, ?_⟩
    · by_cases h : i ∈ p
      · simp [g,h]
      · by_cases h' : i ∈ m <;> simp [g,h,h']
    · rw [← ht, ← univ_inter p, ← univ_inter m, ← filter_mem_eq_inter, ← filter_mem_eq_inter]
      simp only [sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hp : i∈p
      · simp [g,hp,hdis hp]
      · by_cases hm : i∈m <;> simp [g,hp,hm]
    · refine le_trans ?_ hb
      rw [← univ_inter p, ← univ_inter m, ← filter_mem_eq_inter, ← filter_mem_eq_inter]
      simp only [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hp : i∈p
      · simp [g,hp,hdis hp]
      · by_cases hm : i∈m <;> simp [g,hp,hm]

private theorem full_nat_sets (n : ℕ) (T : ℤ) (B : ℕ) :
    (∃ g : ℕ → ℤ, (∀ i ≤ n, (g i).natAbs ≤ 1) ∧
      (∑ i ∈ range (n+1), g i*(n.choose i:ℤ))=T ∧ (∑ i ∈ range (n+1), (g i).natAbs) ≤ B) ↔
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val:ℤ))-(∑ i ∈ m, (n.choose i.val:ℤ))=T ∧ p.card+m.card≤B := by
  rw [← full_sets]
  constructor
  · rintro ⟨g,hg,ht,hb⟩
    exact ⟨fun i => g i.val, fun i => hg _ (by omega),
      (Fin.sum_univ_eq_sum_range _ _).trans ht, (Fin.sum_univ_eq_sum_range _ _).trans_le hb⟩
  · rintro ⟨g,hg,ht,hb⟩
    let gn := fun i => if h:i<n+1 then g ⟨i,h⟩ else 0
    refine ⟨gn,fun i hi => ?_, ?_, ?_⟩
    · simpa only [gn, dif_pos (show i<n+1 by omega)] using hg ⟨i,by omega⟩
    · rw [← Fin.sum_univ_eq_sum_range]
      simpa only [gn, dif_pos (Fin.isLt _), Fin.eta] using ht
    · rw [← Fin.sum_univ_eq_sum_range]
      simpa only [gn, dif_pos (Fin.isLt _), Fin.eta] using hb

theorem folded_iff (n : ℕ) (T : ℤ) (B : ℕ) :
    (∃ w : ℕ → ℤ, (∀ k ≤ n/2, (w k).natAbs ≤ if 2*k=n then 1 else 2) ∧
      (∑ k ∈ range (n/2+1), w k*(n.choose k:ℤ)) = T ∧
      (∑ k ∈ range (n/2+1), (w k).natAbs) ≤ B) ↔
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val:ℤ))-(∑ i ∈ m, (n.choose i.val:ℤ))=T ∧ p.card+m.card≤B := by
  rw [← full_nat_sets]
  constructor
  · rintro ⟨w,hw,ht,hb⟩
    let f (z : ℤ) := if z< -1 then (-1:ℤ) else if 1<z then 1 else z
    let g (i : ℕ) := if i≤n/2 then f (w i) else w (n-i) - f (w (n-i))
    have vals (k : ℕ) (hk : k ≤ n/2) :
        w k = -2 ∨ w k = -1 ∨ w k = 0 ∨ w k = 1 ∨ w k = 2 := by
      have hk' := hw k hk
      split at hk' <;> omega
    have piece (k : ℕ) (hk : k≤n/2) :
        (g k + if 2*k=n then 0 else g (n-k)) = w k ∧
        ((g k).natAbs + if 2*k=n then 0 else (g (n-k)).natAbs) = (w k).natAbs := by
      by_cases hc : 2*k=n
      · have h1 := hw k hk
        rw [if_pos hc] at h1
        have hw1 : w k = -1 ∨ w k=0 ∨ w k=1 := by omega
        rcases hw1 with h|h|h <;> simp [g,hk,hc,h,f]
      · have hmirror : ¬ n-k≤n/2 := by omega
        have hinv : n-(n-k)=k := by omega
        rcases vals k hk with h|h|h|h|h <;> simp [g,hk,hc,hmirror,hinv,h,f]
    refine ⟨g,?_,?_,?_⟩
    · intro i hi
      by_cases h : i≤n/2
      · rcases vals i h with h'|h'|h'|h'|h' <;> simp [g,h,h',f]
      · rcases vals (n-i) (by omega) with h'|h'|h'|h'|h' <;> simp [g,h,h',f]
    · rw [fold_range, ← ht]
      apply sum_congr rfl
      intro k hk
      have hl := mem_range.mp hk
      have h := (piece k (by omega)).1
      by_cases hc : 2*k=n
      · simpa [hc] using congrArg (fun z : ℤ => z*(n.choose k:ℤ)) h
      · simpa [hc,add_mul,Nat.choose_symm (show k≤n by omega)] using
            congrArg (fun z : ℤ => z*(n.choose k:ℤ)) h
    · rw [fold_range]
      apply le_trans (le_of_eq ?_) hb
      exact sum_congr rfl fun k hk => (piece k (Nat.le_of_lt_succ (mem_range.mp hk))).2
  · rintro ⟨g,hg,ht,hb⟩
    let w (k : ℕ) := g k + if 2*k=n then 0 else g (n-k)
    refine ⟨w,?_,?_,?_⟩
    · intro k hk
      have hk0 := hg k (by omega)
      have hk1 := hg (n-k) (by omega)
      by_cases hc : 2*k=n
      · simpa [w,hc] using hk0
      · simp only [w, if_neg hc]
        exact (Int.natAbs_add_le _ _).trans (by omega)
    · rw [← ht,fold_range n]
      apply sum_congr rfl
      intro k hk
      have hl := mem_range.mp hk
      by_cases hc : 2*k=n <;> simp [w,hc,add_mul,Nat.choose_symm (show k≤n by omega)]
    · rw [fold_range] at hb
      refine le_trans (sum_le_sum (fun k hk => ?_)) hb
      by_cases hc : 2*k=n
      · simp [w,hc]
      · simpa [w,hc] using Int.natAbs_add_le (g k) (g (n-k))


/-- Connor Anderson's base-five certificates for rows zero through 146. -/
theorem initial_and_selected_checked : ∀ n : ℕ, (n < 147 ∨ n ∈ ([148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 175, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 201, 202, 203, 204, 205] : List ℕ)) →
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
    (∑ k ∈ p, (n.choose k.val : ℤ)) - (∑ k ∈ m, (n.choose k.val : ℤ)) = (Nat.fib n : ℤ) ∧
    p.card + m.card ≤ (n+2)/3+2 := by
  let quickChoose (n k : ℕ) : ℕ :=
    Nat.rec 1 (fun j prev => prev * (n-j) / (j+1)) k

  have quickChoose_eq (n k : ℕ) : quickChoose n k = n.choose k := by
    induction k with
    | zero => simp [quickChoose]
    | succ k ih =>
      change quickChoose n k * (n-k) / (k+1) = _
      rw [ih, ← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)


  let weightAt (code k : ℕ) : ℤ := ((code / 5^k % 5 : ℕ) : ℤ) - 2

  let rowCheck (n code : ℕ) : Bool := decide (
    (∀ i : Fin (n/2+1), (weightAt code i).natAbs ≤ (if 2*i.val=n then 1 else 2)) ∧
    (∑ i ∈ range (n/2+1), weightAt code i * (Int.ofNat (quickChoose n i))) = (Nat.fastFib n : ℤ) ∧
    (∑ i ∈ range (n/2+1), (weightAt code i).natAbs) ≤ (n+2)/3+2)

  let represented (n : ℕ) : Prop := ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
    (∑ i ∈ p, (n.choose i.val : ℤ)) - (∑ i ∈ m, (n.choose i.val : ℤ)) = (Nat.fib n : ℤ) ∧
    p.card + m.card ≤ (n+2)/3+2

  have rowCheck_sound (n code : ℕ) (hc : rowCheck n code = true) : represented n := by
    obtain ⟨hcap,ht,hcost⟩ := of_decide_eq_true hc
    apply (folded_iff n _ _).mp
    refine ⟨weightAt code, fun k hk => hcap ⟨k,by omega⟩, ?_, hcost⟩
    simpa only [Int.ofNat_eq_natCast,quickChoose_eq,Nat.fastFib_eq] using ht

  let codes0 : List ℕ := [2, 3, 13, 16, 66, 82, 331, 411, 1658, 2058]
  have checked0 : ∀ i : Fin 10, represented (0+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (0+i) (codes0[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes0]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes10 : List ℕ := [8292, 10293, 41463, 51466, 207316, 257332, 1036581, 1286661, 5182908, 6433308]
  have checked10 : ∀ i : Fin 10, represented (10+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (10+i) (codes10[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes10]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes20 : List ℕ := [25914542, 32166543, 129572713, 160832716, 647863566, 804163582, 3239317831, 4020817911, 16196589158, 20104089558]
  have checked20 : ∀ i : Fin 10, represented (20+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (20+i) (codes20[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes20]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes30 : List ℕ := [80982945792, 100520447793, 404914728963, 526784113966, 2024573644816, 2513011194832, 11885180189187, 12565055974161, 66714467629191, 61635141273433]
  have checked30 : ∀ i : Fin 10, represented (30+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (30+i) (codes30[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes30]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes40 : List ℕ := [253071705602042, 329220922976038, 1271286017075317, 1632266479342216, 5139548620020337, 8245718383401082, 28047256541990311, 40879433204094686, 151281368776404062, 197075213010749263]
  have checked40 : ∀ i : Fin 10, represented (40+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (40+i) (codes40[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes40]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes50 : List ℕ := [792728810230992667, 983475861164979043, 3689031447160964763, 6061792532010334186, 25504272842429566562, 14132413832705820287, 93368691700714648312, 65949605727915047811, 650423783704223141466, 709731345017199804683]
  have checked50 : ∀ i : Fin 10, represented (50+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (50+i) (codes50[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes50]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes60 : List ℕ := [3037650064500414782792, 2506551122672680038963, 16073816925271606053821, 15219002393881002930112, 61932901541365323222941, 63742107625810082974067, 291151613130598677053485, 171240504427781352836561, 1879315825721625120122912, 2144921554284859997132808]
  have checked60 : ∀ i : Fin 10, represented (60+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (60+i) (codes60[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes60]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes70 : List ℕ := [8314566809347153228710792, 7271672283525778552072588, 35225956350545827114262817, 22409964281128286747407216, 184577608841752963356413566, 254071786254453865350538582, 981094784705037979374802206, 1198187040465589102280271036, 4605644098645543249828747812, 2512541102672910885570899033]
  have checked70 : ∀ i : Fin 10, represented (70+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (70+i) (codes70[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes70]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes80 : List ℕ := [31817631300823927742797301663, 24552306654361966825327067793, 112231651705339192434770413963, 159088757347190980912055804591, 615578891244214732009878019816, 831809296553522061404425555912, 3096546692276746034701332925936, 3933206607303160562503236510311, 8353839709887650819774104976444, 9481552115286078210831186844213]
  have checked80 : ∀ i : Fin 10, represented (80+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (80+i) (codes80[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes80]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes90 : List ℕ := [72145652178170350339858482597692, 49435313822012394784621649336567, 378088290158117849093245530554568, 328946588735673580922317163319814, 1775309124577250464681428834941591, 1922956375836846678992842336464067, 7443922273221138269681778011148447, 10153940004495617598089218088945666, 44414514029914533404111830297948558, 59170017831746730178583756909570287]
  have checked90 : ∀ i : Fin 10, represented (90+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (90+i) (codes90[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes90]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes100 : List ℕ := [137352248645818697313585232786242062, 204346702415177162820192368063008313, 1021981529823749978130555349749200317, 1550758384574257117073285275211547841, 3266259612245805018933821028676660962, 7682652153956269239217066567749744832, 25655080098768148843113164865061584061, 38768982513814311045035505318002224161, 138859618963142800426691750717436560312, 183204277284917526189535890914242761433]
  have checked100 : ∀ i : Fin 10, represented (100+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (100+i) (codes100[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes100]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes110 : List ℕ := [704902110442817246999887155551639489163, 914158320331017871147782545094856385293, 4064051996124365657884329652034163137817, 1860086123638225866016132764840929141186, 18954836268185542717102979421586194611162, 22631984457452878889351626141119653772957, 94507280372522691910843937639844508849081, 118826067902655799721833335293838727885311, 605809758458804026638398603301750854095916, 612678493112775867057454616803659594895312]
  have checked110 : ∀ i : Fin 10, represented (110+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (110+i) (codes110[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes110]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes120 : List ℕ := [2995522613287611416366415832658164879085936, 2863627743068374539434408707379377909340313, 15171847090793734280576463501214802620500796, 14338957532443756607763977967019982297457716, 56985930489547296959062563592092477625892316, 58690903717818504411574763507257430543570942, 288544209640164913267771469868612297868945435, 73153311339170314568548875066132925373475911, 882570046939845603432308192996340410962713941, 796706446290018543142748531549685262231274683]
  have checked120 : ∀ i : Fin 10, represented (120+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (120+i) (codes120[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes120]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes130 : List ℕ := [7227318535503414402302872851165171623170898292, 6668551405342194108575944311626653665381788418, 44614995481379794799625233520357851183764654567, 34230878494718846540305241671591421402213485942, 183395246624274713826619846086652047502076001086, 153191289778158236370105919874163885877807711567, 847011994802455474987702617886865949843080799687, 901238735350071844428128782938858934256002524061, 4224322194069207817672540947874693327705573211562, 5319283642094925091381262356879213480021413144808]
  have checked130 : ∀ i : Fin 10, represented (130+i.val) := by
    have h : (List.range 10).all (fun i => rowCheck (130+i) (codes130[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes130]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  let codes140 : List ℕ := [22910612348239608113194805745888796572556965898292, 19482304227545602279013660351280135393874213885293, 96067197132650976766244119988997191212903237307088, 112601085995490679053435906688397377275319206438564, 522358686429832230772704214053656668901468149476470, 692023444019002051061102443782300625855442515101082, 2856022958425824133649374743702281009470781860054286]
  have checked140 : ∀ i : Fin 7, represented (140+i.val) := by
    have h : (List.range 7).all (fun i => rowCheck (140+i) (codes140[i]?.getD 0)) = true := by
      dsimp only [rowCheck,quickChoose,weightAt,codes140]
      decide +kernel
    intro i
    exact rowCheck_sound _ _ (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))

  have verified_initial (n : ℕ) (hn : n < 147) : represented n := by
    by_cases h10 : n < 10
    · have e : 0+(n-0)=n := by omega
      exact e ▸ checked0 ⟨n-0,by omega⟩
    by_cases h20 : n < 20
    · have e : 10+(n-10)=n := by omega
      exact e ▸ checked10 ⟨n-10,by omega⟩
    by_cases h30 : n < 30
    · have e : 20+(n-20)=n := by omega
      exact e ▸ checked20 ⟨n-20,by omega⟩
    by_cases h40 : n < 40
    · have e : 30+(n-30)=n := by omega
      exact e ▸ checked30 ⟨n-30,by omega⟩
    by_cases h50 : n < 50
    · have e : 40+(n-40)=n := by omega
      exact e ▸ checked40 ⟨n-40,by omega⟩
    by_cases h60 : n < 60
    · have e : 50+(n-50)=n := by omega
      exact e ▸ checked50 ⟨n-50,by omega⟩
    by_cases h70 : n < 70
    · have e : 60+(n-60)=n := by omega
      exact e ▸ checked60 ⟨n-60,by omega⟩
    by_cases h80 : n < 80
    · have e : 70+(n-70)=n := by omega
      exact e ▸ checked70 ⟨n-70,by omega⟩
    by_cases h90 : n < 90
    · have e : 80+(n-80)=n := by omega
      exact e ▸ checked80 ⟨n-80,by omega⟩
    by_cases h100 : n < 100
    · have e : 90+(n-90)=n := by omega
      exact e ▸ checked90 ⟨n-90,by omega⟩
    by_cases h110 : n < 110
    · have e : 100+(n-100)=n := by omega
      exact e ▸ checked100 ⟨n-100,by omega⟩
    by_cases h120 : n < 120
    · have e : 110+(n-110)=n := by omega
      exact e ▸ checked110 ⟨n-110,by omega⟩
    by_cases h130 : n < 130
    · have e : 120+(n-120)=n := by omega
      exact e ▸ checked120 ⟨n-120,by omega⟩
    by_cases h140 : n < 140
    · have e : 130+(n-130)=n := by omega
      exact e ▸ checked130 ⟨n-130,by omega⟩
    have e : 140+(n-140)=n := by omega
    exact e ▸ checked140 ⟨n-140,by omega⟩
  let more : List (ℕ × ℕ) := [
    (148, 9008398014997282080051479239819142462035476703310966),
    (149, 17431411269708734346650157859841265529843984947839558),
    (150, 87349676917485715272788068363849919059988357514088938),
    (151, 56013359895047823971137191071628876760764248608401713),
    (152, 329782612189159137877007046518119323392713761110335942),
    (153, 463212666756185059787250688795754937131567117310049067),
    (154, 1126192338961800672559092510172921877592782089040017212),
    (155, 1633159460581515972642920712484971014103154336606136447),
    (156, 7615599481602908588007418147860298250421648026737851585),
    (157, 5705094634951472581945020816540632692142724990446586561),
    (158, 38711035212034725944151221593660593271729149972485651658),
    (159, 61184037866859973380814706922122102812677488291881433308),
    (160, 223337859085675095177704202483686787549337150368040192563),
    (161, 289421962235706039386824912414410567377413504410152850936),
    (162, 1100279286914455447362441006386327961939722280502309510213),
    (163, 1361544964925833339092223112052072819004553536422712238966),
    (164, 5500332495205218411777687977676799184176653608340514617191),
    (165, 6813673317194744121534028138854242588887950220083625551436),
    (166, 27917292733983016962266648092268405422640278955606059871581),
    (167, 36189272238146089812528006585014113068159366750138297879061),
    (168, 129167435424167502314314900878002082172679215678634652466562),
    (169, 178970324789027928497483945687596968237587064318434692380888),
    (170, 689658525069531073749682127172030371439259144239578453648917),
    (172, 3270469165109412305133344434616380701715934654569442756682693),
    (173, 3179397527057265922682398880043023861071371349184769007167681),
    (174, 17485565389946777638142310705588102242594867271562484499360962),
    (175, 16941708818604568600688541522240827752331512743249890749101058),
    (177, 42512356953022459548261354800970932663480992170572347984977081),
    (178, 410141983710564116616673492458537027176994506495679854164728558),
    (179, 429530462940243994636534824882326239276153486224412157899761418),
    (180, 2013073350329241388643655083464364264855107022387170553586944696),
    (181, 2051527253036428232632722839897850790111633952661751172473616713),
    (182, 7674034749403640245435013396901194198460864213854549789489148442),
    (183, 10905359561938975545131636918340589742798135902756455636601020216),
    (184, 53781549352249710175371838633965223321014575236514233621272845337),
    (185, 52070358780453878741735095431133217184184784483246083443910647957),
    (186, 212080668631702050256199435419432208503210923960238321150463536581),
    (201, 20935635555154999891277671092390113350268656526051593879938157649354043),
    (202, 99932871234276593668333453515213367234386091392544527503255087287775838),
    (203, 129910094541538760815451342986709822782395814465558106142241293617863966),
    (204, 523315381828972866659728960189426049285786682063050334841488425940832316),
    (205, 652311875077486705260055458895486974535705644469952691062806773265101082)]
  have checkedMore : more.all (fun p => rowCheck p.1 p.2) = true := by
    dsimp only [more,rowCheck,quickChoose,weightAt]
    decide +kernel
  intro n hn
  rcases hn with h | h
  · exact verified_initial n h
  · have mem : n ∈ more.map Prod.fst := by exact h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact rowCheck_sound _ _ (List.all_eq_true.mp checkedMore p hp)

theorem initial_checked : ∀ n < 147, ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
    (∑ k ∈ p, (n.choose k.val : ℤ)) - (∑ k ∈ m, (n.choose k.val : ℤ)) = (Nat.fib n : ℤ) ∧
    p.card + m.card ≤ (n+2)/3+2 := by
  intro n hn
  exact initial_and_selected_checked n (Or.inl hn)

end A399743.R2Base

namespace A399743.LowDigits
open Finset

/-- Consecutive binomial weights increase at least fivefold on the outer sixth. -/
theorem five_mul_choose_le (n k : ℕ) (h : 6*(k+1) ≤ n+1) :
    5*n.choose k ≤ n.choose (k+1) := by
  refine Nat.le_of_mul_le_mul_right (c := k+1) ?_ (by omega)
  calc
    5 * n.choose k * (k+1) = n.choose k * (5*(k+1)) := by ring
    _ ≤ n.choose k * (n-k) := Nat.mul_le_mul_left _ (by omega)
    _ = n.choose (k+1) * (k+1) := (Nat.choose_succ_right_eq n k).symm

/-- The uncertainty in all lower digits is less than half the next binomial weight. -/
theorem error_bounds (n k : ℕ) (d : ℕ → ℤ) (hk : k ≤ (n+1)/6)
    (hd : ∀ i < k, (d i).natAbs ≤ 2) :
    (-(n.choose k : ℤ) < 2 * ∑ i ∈ range k, d i * (n.choose i : ℤ)) ∧
    (2 * ∑ i ∈ range k, d i * (n.choose i : ℤ) < (n.choose k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih (by omega) (fun i h => hd i (by omega))
    have growth : 5*(n.choose k:ℤ) ≤ (n.choose (k+1):ℤ) := by
      exact_mod_cast five_mul_choose_le n k (by omega)
    have hdk := hd k (by omega)
    have pos : 0 ≤ (n.choose k : ℤ) := by positivity
    have dl := mul_le_mul_of_nonneg_right (show (-2:ℤ) ≤ d k by omega) pos
    have du := mul_le_mul_of_nonneg_right (show d k ≤ (2:ℤ) by omega) pos
    rw [sum_range_succ]
    constructor <;> linarith

/-- On a valid expansion the rounded quotient is exactly its leading signed digit. -/
theorem leading_digit (n k : ℕ) (d : ℕ → ℤ) (hk : k ≤ (n+1)/6)
    (hd : ∀ i < k, (d i).natAbs ≤ 2) :
    (2*(∑ i ∈ range (k+1), d i*(n.choose i:ℤ)) + (n.choose k:ℤ)) /
      (2*(n.choose k:ℤ)) = d k := by
  obtain ⟨lo,hi⟩ := error_bounds n k d hk hd
  have hw : 0 < (n.choose k : ℤ) := by exact_mod_cast Nat.choose_pos (show k≤n by omega)
  apply (Int.ediv_eq_iff_of_pos (by positivity)).2
  rw [sum_range_succ]
  constructor <;> linarith

/-- Decoding a represented outer prefix recovers every digit in increasing index order. -/
theorem decode_of_representation (n len : ℕ) (d : ℕ → ℤ) (hcut : len ≤ (n+1)/6+1)
    (hd : ∀ k < len, (d k).natAbs ≤ 2) (tail : List ℤ) :
    (List.range len).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2*s.1+w)/(2*w)
      (s.1-q*w, q::s.2)) ((∑ k ∈ range len, d k*(n.choose k:ℤ)),tail) =
        (0,(List.range len).map d ++ tail) := by
  induction len generalizing tail with
  | zero => simp
  | succ k ih =>
    have hq := leading_digit n k d (by omega) (fun i hi => hd i (by omega))
    rw [List.range_succ,List.foldr_append]
    simp only [List.foldr_cons,List.foldr_nil,hq]
    rw [sum_range_succ,add_sub_cancel_right]
    rw [ih (by omega) (fun i hi => hd i (by omega))]
    simp

/-- For an arbitrary target, the decoded digits and the final residual account for its value. -/
theorem decode_witness (n len : ℕ) (T : ℤ) (tail : List ℤ) :
    ∃ (r : ℤ) (d : ℕ → ℤ),
      (List.range len).foldr (fun k (s : ℤ × List ℤ) =>
        let w : ℤ := n.choose k
        let q := (2*s.1+w)/(2*w)
        (s.1-q*w, q::s.2)) (T,tail) = (r,(List.range len).map d ++ tail) ∧
      r + ∑ k ∈ range len, d k*(n.choose k:ℤ) = T := by
  induction len generalizing T tail with
  | zero => exact ⟨T,fun _ => 0,by simp,by simp⟩
  | succ k ih =>
    let w : ℤ := n.choose k
    let q := (2*T+w)/(2*w)
    obtain ⟨r,d,hdec,hsum⟩ := ih (T-q*w) (q::tail)
    let d' (i : ℕ) := if i=k then q else d i
    have dm : (List.range k).map d' = (List.range k).map d := by
      apply List.map_congr_left
      intro i hi
      simp [d',ne_of_lt (List.mem_range.mp hi)]
    have ds : ∑ i ∈ range k, d' i*(n.choose i:ℤ) = ∑ i ∈ range k, d i*(n.choose i:ℤ) := by
      apply sum_congr rfl
      intro i hi
      simp [d',ne_of_lt (mem_range.mp hi)]
    refine ⟨r,d',?_,?_⟩
    · rw [List.range_succ,List.foldr_append]
      simp only [List.foldr_cons,List.foldr_nil]
      change _ = _ at hdec
      rw [show (((T-(2*T+(n.choose k:ℤ))/(2*(n.choose k:ℤ))*(n.choose k:ℤ)),
        ((2*T+(n.choose k:ℤ))/(2*(n.choose k:ℤ)))::tail) : ℤ × List ℤ) = (T-q*w,q::tail) by rfl]
      rw [hdec]
      simp [dm,d']
    · rw [sum_range_succ,ds]
      simp [d',← add_assoc,hsum,w]

/-- Any decoding (irrespective of capacity) accounts for every unit of the target. -/
theorem decode_conserves (n len : ℕ) (T : ℤ) :
    let s := (List.range len).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2*s.1+w)/(2*w)
      (s.1-q*w, q::s.2)) (T,[])
    s.2.length = len ∧
      s.1 + ∑ k ∈ range len, (s.2[k]?.getD 0)*(n.choose k:ℤ) = T := by
  obtain ⟨r,d,hdec,hsum⟩ := decode_witness n len T []
  dsimp only
  rw [hdec]
  simp only [List.append_nil,List.length_map,List.length_range,true_and]
  convert hsum using 2
  apply sum_congr rfl
  intro k hk
  simp [List.getElem?_eq_getElem (by simpa using mem_range.mp hk :
    k < ((List.range len).map d).length)]

end A399743.LowDigits

namespace A399743.LowDigits

/-- The last division uses the unit binomial coefficient, so it always exhausts the residual. -/
theorem decode_zero (n len : ℕ) (hl : 0 < len) (T : ℤ) :
    ((List.range len).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2*s.1+w)/(2*w)
      (s.1-q*w, q::s.2)) (T,[])).1 = 0 := by
  cases len with
  | zero => omega
  | succ k =>
    rw [List.range_succ_eq_map, List.foldr_cons]
    simp only [Nat.choose_zero_right,Nat.cast_one,mul_one]
    omega

end A399743.LowDigits

namespace A399743.R2Base
open Finset

private theorem split_at_cut {M : Type*} [AddCommMonoid M] {total : ℕ} (f : ℕ → M)
    (cut : ℕ) (h : cut ≤ total) :
    ∑ k ∈ range total, f k = (∑ k ∈ range cut, f k) + ∑ i : Fin (total-cut), f (cut+i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (cut+i)) (total-cut)]
  simpa only [Nat.add_sub_of_le h] using sum_range_add f cut (total-cut)

/-- Only the center coefficients are chosen freely. The residual determines every outer digit. -/
theorem central_iff (n : ℕ) (T : ℤ) (B : ℕ) :
    (let cut := (n+1)/6+1
  let width := n/2+1-cut
  ∃ c : Fin width → ℤ,
    let target := T - ∑ i, c i * (n.choose (cut+i.val) : ℤ)
    let s := (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2*s.1+w)/(2*w)
      (s.1-q*w,q::s.2)) (target,[])
    (∀ k < cut, (s.2[k]?.getD 0).natAbs ≤ if 2*k=n then 1 else 2) ∧
    (∀ i, (c i).natAbs ≤ if 2*(cut+i.val)=n then 1 else 2) ∧
    (∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs) + (∑ i, (c i).natAbs) ≤ B) ↔
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val:ℤ)) - (∑ i ∈ m, (n.choose i.val:ℤ)) = T ∧ p.card+m.card ≤ B := by
  let cut := (n+1)/6+1
  let width := n/2+1-cut
  have hcut : cut ≤ n/2+1 := by dsimp [cut]; omega
  have hi (i : Fin width) : cut+i.val ≤ n/2 := by
    have h := i.isLt
    dsimp [width] at h
    omega
  rw [← folded_iff]
  constructor
  · rintro ⟨c, lowCapacity, centerCapacity, cost⟩
    let T₀ : ℤ := T - ∑ i : Fin width, c i * (n.choose (cut+i.val):ℤ)
    let s := (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2*s.1+w)/(2*w)
      (s.1-q*w,q::s.2)) (T₀,[])
    have residual : s.1 = 0 := A399743.LowDigits.decode_zero n cut (by dsimp [cut]; omega) T₀
    change ∀ k < cut, (s.2[k]?.getD 0).natAbs ≤ _ at lowCapacity
    change (∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs) + _ ≤ B at cost
    let w (k : ℕ) : ℤ := if k < cut then s.2[k]?.getD 0 else
      if h : k-cut < width then c ⟨k-cut,h⟩ else 0
    have lower (k : ℕ) (h : k < cut) : w k = s.2[k]?.getD 0 := by simp [w,h]
    have upper (i : Fin width) : w (cut+i.val) = c i := by simp [w,i.isLt]
    refine ⟨w,?_,?_,?_⟩
    · intro k hk
      by_cases h : k < cut
      · simpa only [lower k h] using lowCapacity k h
      · have h' : k-cut < width := by dsimp [width]; omega
        let i : Fin width := ⟨k-cut,h'⟩
        have eq : cut+i.val=k := by dsimp [i]; omega
        simpa only [← eq,upper] using centerCapacity i
    · have hc := (A399743.LowDigits.decode_conserves n cut T₀).2
      change s.1 + ∑ k ∈ range cut, (s.2[k]?.getD 0)*(n.choose k:ℤ) = T₀ at hc
      rw [residual,zero_add] at hc
      rw [split_at_cut _ cut hcut]
      have low := sum_congr (s₂ := range cut) rfl (fun k hk =>
        congrArg (fun z : ℤ => z * (n.choose k:ℤ)) (lower k (mem_range.mp hk)))
      rw [low]
      simp only [upper]
      dsimp only [T₀] at hc
      linarith
    · rw [split_at_cut _ cut hcut]
      have low := sum_congr (s₂ := range cut) rfl (fun k hk =>
        congrArg Int.natAbs (lower k (mem_range.mp hk)))
      simpa only [low,upper] using cost
  · rintro ⟨w,cap,value,cost⟩
    let c (i : Fin width) := w (cut+i.val)
    refine ⟨c,?_⟩
    have lowCap (k : ℕ) (hk : k < cut) : (w k).natAbs ≤ 2 := by
      have h := cap k (by omega)
      split at h <;> omega
    rw [split_at_cut _ cut hcut] at value cost
    have ht : T - (∑ i : Fin width, c i*(n.choose (cut+i.val):ℤ)) =
        ∑ k ∈ range cut, w k*(n.choose k:ℤ) := by
      dsimp only [c]
      linarith
    dsimp only
    rw [ht,A399743.LowDigits.decode_of_representation n cut w (by rfl) lowCap []]
    simp only [List.append_nil]
    have get (k : ℕ) (hk : k < cut) : (((List.range cut).map w)[k]?.getD 0) = w k := by
      simp [List.getElem?_eq_getElem (by simpa using hk : k < ((List.range cut).map w).length)]
    refine ⟨fun k hk => ?_,fun i => cap _ (hi i),?_⟩
    · rw [get k hk]
      exact cap _ (by omega)
    · have low := sum_congr (s₂ := range cut) rfl (fun k hk =>
        congrArg Int.natAbs (get k (mem_range.mp hk)))
      change (∑ k ∈ range cut, (((List.range cut).map w)[k]?.getD 0).natAbs) +
        (∑ i : Fin width, (c i).natAbs) ≤ B
      rw [low]
      exact cost

end A399743.R2Base

namespace A399743.LowDigits
open Finset

/-- Exact criterion for universal recovery of the leading digit by rounding.
The allowed smaller digits can all attain the positive extreme. -/
theorem leading_digit_iff_radius (n k : ℕ) (hk : k≤n) :
    (∀ d : ℕ → ℤ, (∀ i < k, (d i).natAbs ≤ 2) →
      (2*(∑ i ∈ range (k+1), d i*(n.choose i:ℤ)) + (n.choose k:ℤ)) /
        (2*(n.choose k:ℤ)) = d k) ↔
    4*(∑ i ∈ range k, (n.choose i:ℤ)) < (n.choose k:ℤ) := by
  have hw : 0 < (n.choose k:ℤ) := by exact_mod_cast Nat.choose_pos hk
  constructor
  · intro all
    have eq := all (fun _ => 2) (by intro _ _; decide)
    have hi := ((Int.ediv_eq_iff_of_pos (by positivity)).1 eq).2
    rw [sum_range_succ,←mul_sum] at hi
    linarith
  · intro radius d hd
    have lo : ∑ i ∈ range k, (-2:ℤ)*(n.choose i:ℤ) ≤
        ∑ i ∈ range k, d i*(n.choose i:ℤ) := by
      apply sum_le_sum
      intro i hi
      have h := hd i (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have up : ∑ i ∈ range k, d i*(n.choose i:ℤ) ≤
        ∑ i ∈ range k, (2:ℤ)*(n.choose i:ℤ) := by
      apply sum_le_sum
      intro i hi
      have h := hd i (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [←mul_sum] at lo up
    apply (Int.ediv_eq_iff_of_pos (by positivity)).2
    rw [sum_range_succ]
    constructor <;> linarith

/-- The number of free coordinates never exceeds the ceiling of one third of the row index. -/
theorem center_width_bound (n : ℕ) : n/2+1-((n+1)/6+1) ≤ (n+2)/3 := by omega

end A399743.LowDigits

namespace A399743.R2Base
open Finset
/-- A base-five half-row certificate, in the encoding used by R1. -/
theorem explicit_row (n B code : ℕ)
    (h : let d := fun k : ℕ => ((code / 5^k % 5 : ℕ) : ℤ) - 2
       (∀ i : Fin (n/2+1), (d i.val).natAbs ≤ if 2*i.val=n then 1 else 2) ∧
       (∑ i ∈ range (n/2+1), d i * (n.fast_choose i : ℤ)) = (n.fastFib : ℤ) ∧
       (∑ i ∈ range (n/2+1), (d i).natAbs) ≤ B) :
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val : ℤ)) - (∑ i ∈ m, (n.choose i.val : ℤ)) = (Nat.fib n : ℤ) ∧
      p.card+m.card ≤ B := by
  apply (folded_iff n _ _).mp
  let d := fun k : ℕ => ((code / 5^k % 5 : ℕ) : ℤ) - 2
  obtain ⟨hc, he, hb⟩ := h
  refine ⟨d, fun k hk => hc ⟨k, by omega⟩, ?_, hb⟩
  simpa only [d, Nat.choose_eq_fast_choose, Nat.fastFib_eq] using he

/-- An explicit representation of row 147 with at most 51 positions. -/
theorem row_147 :
    ∃ p m : Finset (Fin (147+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 147 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 147 i.val : ℤ)) = (Nat.fib 147 : ℤ) ∧
      p.card+m.card ≤ 51 := by
  exact explicit_row 147 51 2692253567216499348620001102529930667164260855451571 (by decide +kernel)

/-- An explicit representation of row 171 with at most 58 positions. -/
theorem row_171 :
    ∃ p m : Finset (Fin (171+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 171 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 171 i.val : ℤ)) = (Nat.fib 171 : ℤ) ∧
      p.card+m.card ≤ 58 := by
  exact explicit_row 171 58 695961504177936035137635384623557337039651720953018677023314 (by decide +kernel)

/-- An explicit representation of row 176 with at most 61 positions. -/
theorem row_176 :
    ∃ p m : Finset (Fin (176+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 176 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 176 i.val : ℤ)) = (Nat.fib 176 : ℤ) ∧
      p.card+m.card ≤ 61 := by
  exact explicit_row 176 61 80986073077738841119459091051490416275091748694009598286226581 (by decide +kernel)

/-- An explicit representation of row 193 with at most 66 positions. -/
theorem row_193 :
    ∃ p m : Finset (Fin (193+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 193 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 193 i.val : ℤ)) = (Nat.fib 193 : ℤ) ∧
      p.card+m.card ≤ 66 := by
  exact explicit_row 193 66 19401503327337351203144506351846355224210967801075440932053839254466 (by decide +kernel)

/-- An explicit representation of row 194 with at most 65 positions. -/
theorem row_194 :
    ∃ p m : Finset (Fin (194+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 194 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 194 i.val : ℤ)) = (Nat.fib 194 : ℤ) ∧
      p.card+m.card ≤ 65 := by
  exact explicit_row 194 65 160096311393070048641541565290897581874682755733306260820085131351691 (by decide +kernel)

/-- An explicit representation of row 196 with at most 65 positions. -/
theorem row_196 :
    ∃ p m : Finset (Fin (196+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 196 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 196 i.val : ℤ)) = (Nat.fib 196 : ℤ) ∧
      p.card+m.card ≤ 65 := by
  exact explicit_row 196 65 1026288427444311096469758903908603470043657063839491478013993510820435 (by decide +kernel)

/-- An explicit representation of row 197 with at most 68 positions. -/
theorem row_197 :
    ∃ p m : Finset (Fin (197+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 197 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 197 i.val : ℤ)) = (Nat.fib 197 : ℤ) ∧
      p.card+m.card ≤ 68 := by
  exact explicit_row 197 68 901621773496885009606591199430797578385750057372775167219255928708536 (by decide +kernel)

/-- An explicit representation of row 198 with at most 64 positions. -/
theorem row_198 :
    ∃ p m : Finset (Fin (198+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 198 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 198 i.val : ℤ)) = (Nat.fib 198 : ℤ) ∧
      p.card+m.card ≤ 64 := by
  exact explicit_row 198 64 4007331933556188146761396950049502008184458646285068291425779477966562 (by decide +kernel)

/-- An explicit representation of row 199 with at most 69 positions. -/
theorem row_199 :
    ∃ p m : Finset (Fin (199+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 199 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 199 i.val : ℤ)) = (Nat.fib 199 : ℤ) ∧
      p.card+m.card ≤ 69 := by
  exact explicit_row 199 69 4247359210951141392337476818034241984824234364393640879489517270105183 (by decide +kernel)

/-- An explicit representation of row 200 with at most 66 positions. -/
theorem row_200 :
    ∃ p m : Finset (Fin (200+1)), Disjoint p m ∧
      (∑ i ∈ p, (Nat.choose 200 i.val : ℤ)) - (∑ i ∈ m, (Nat.choose 200 i.val : ℤ)) = (Nat.fib 200 : ℤ) ∧
      p.card+m.card ≤ 66 := by
  exact explicit_row 200 66 20922727668138676260503226410857443573335628134373102277001260397008292 (by decide +kernel)

theorem newly_checked (n : ℕ) (hn : n ∈ ([147, 171, 176, 193, 194, 196, 197, 198, 199, 200] : List ℕ)) :
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val : ℤ)) - (∑ i ∈ m, (n.choose i.val : ℤ)) = (Nat.fib n : ℤ) ∧
      p.card+m.card ≤ (n+2)/3+2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨p,m,hd,he,hb⟩ := row_147
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
  · obtain ⟨p,m,hd,he,hb⟩ := row_171
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
  · obtain ⟨p,m,hd,he,hb⟩ := row_176
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
  · obtain ⟨p,m,hd,he,hb⟩ := row_193
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
  · obtain ⟨p,m,hd,he,hb⟩ := row_194
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
  · obtain ⟨p,m,hd,he,hb⟩ := row_196
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
  · obtain ⟨p,m,hd,he,hb⟩ := row_197
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
  · obtain ⟨p,m,hd,he,hb⟩ := row_198
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
  · obtain ⟨p,m,hd,he,hb⟩ := row_199
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
  · obtain ⟨p,m,hd,he,hb⟩ := row_200
    exact ⟨p,m,hd,he,hb.trans (by decide)⟩
end A399743.R2Base

namespace A399743.R2Base
open Finset
/-- Unconditional coverage of the extended initial interval. -/
theorem checked_through_186 (n : ℕ) (hn : n ≤ 186) :
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val : ℤ)) - (∑ i ∈ m, (n.choose i.val : ℤ)) = (Nat.fib n : ℤ) ∧
      p.card + m.card ≤ (n+2)/3+2 := by
  have cover : ∀ i : Fin 187, (i.val < 147 ∨ i.val ∈ ([148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 175, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 201, 202, 203, 204, 205] : List ℕ)) ∨
      i.val ∈ ([147, 171, 176, 193, 194, 196, 197, 198, 199, 200] : List ℕ) := by decide +kernel
  rcases cover ⟨n, by omega⟩ with h | h
  · exact initial_and_selected_checked n h
  · exact newly_checked n h

end A399743.R2Base

namespace OMA.R_oeis_a399743_R2
open Finset
open A399743.R2Base

/-- A short central block whose rounded completion is an admissible even-row witness. -/
def H1 : Prop := ∀ m : ℕ, (205 < 2*m ∨ 2*m ∈ ([187, 188, 189, 190, 191, 192, 195] : List ℕ)) →
  let n := 2*m
  let cut := (n+1)/6+1
  let width := n/2+1-cut
  ∃ c : Fin width → ℤ,
    let target := (Nat.fib n : ℤ) - ∑ i, c i * (n.choose (cut+i.val) : ℤ)
    let s := (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2*s.1+w)/(2*w)
      (s.1-q*w,q::s.2)) (target,[])
    (∀ k < cut, (s.2[k]?.getD 0).natAbs ≤ if 2*k=n then 1 else 2) ∧
    (∀ i, (c i).natAbs ≤ if 2*(cut+i.val)=n then 1 else 2) ∧
    (∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs) + (∑ i, (c i).natAbs) ≤ (n+2)/3+2

/-- A short central block whose rounded completion is an admissible odd-row witness. -/
def H2 : Prop := ∀ m : ℕ, (205 < 2*m+1 ∨ 2*m+1 ∈ ([187, 188, 189, 190, 191, 192, 195] : List ℕ)) →
  let n := 2*m+1
  let cut := (n+1)/6+1
  let width := n/2+1-cut
  ∃ c : Fin width → ℤ,
    let target := (Nat.fib n : ℤ) - ∑ i, c i * (n.choose (cut+i.val) : ℤ)
    let s := (List.range cut).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2*s.1+w)/(2*w)
      (s.1-q*w,q::s.2)) (target,[])
    (∀ k < cut, (s.2[k]?.getD 0).natAbs ≤ if 2*k=n then 1 else 2) ∧
    (∀ i, (c i).natAbs ≤ if 2*(cut+i.val)=n then 1 else 2) ∧
    (∑ k ∈ range cut, (s.2[k]?.getD 0).natAbs) + (∑ i, (c i).natAbs) ≤ (n+2)/3+2


/-- Every solution of the original problem supplies the required central coefficients. -/
theorem central_coefficients_necessary (all_rows : ∀ n : ℕ,
    ∃ p m : Finset (Fin (n+1)), Disjoint p m ∧
      (∑ i ∈ p, (n.choose i.val:ℤ)) - (∑ i ∈ m, (n.choose i.val:ℤ)) = (Nat.fib n:ℤ) ∧
      p.card+m.card ≤ (n+2)/3+2) : H1 ∧ H2 := by
  constructor
  · intro m _
    exact (central_iff _ _ _).mpr (all_rows (2*m))
  · intro m _
    exact (central_iff _ _ _).mpr (all_rows (2*m+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399743.main := by
  intro h₁ h₂ n
  by_cases todo : (205 < n ∨ n ∈ ([187, 188, 189, 190, 191, 192, 195] : List ℕ))
  · by_cases even : n%2=0
    · have e : 2*(n/2)=n := by omega
      have h := (central_iff _ _ _).mp (h₁ (n/2) (by simpa only [e] using todo))
      exact e ▸ h
    · have e : 2*(n/2)+1=n := by omega
      have h := (central_iff _ _ _).mp (h₂ (n/2) (by simpa only [e] using todo))
      exact e ▸ h
  · have cover : ∀ i : Fin 206, (i.val < 147 ∨ i.val ∈ ([148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 172, 173, 174, 175, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 201, 202, 203, 204, 205] : List ℕ)) ∨
        i.val ∈ ([147, 171, 176, 193, 194, 196, 197, 198, 199, 200] : List ℕ) ∨ i.val ∈ ([187, 188, 189, 190, 191, 192, 195] : List ℕ) := by decide +kernel
    have hn : n < 206 := by
      by_contra! hn
      exact todo (Or.inl (by omega))
    rcases cover ⟨n,hn⟩ with previous | fresh | unresolved
    · exact initial_and_selected_checked n previous
    · exact newly_checked n fresh
    · exact (todo (Or.inr unresolved)).elim

end OMA.R_oeis_a399743_R2
