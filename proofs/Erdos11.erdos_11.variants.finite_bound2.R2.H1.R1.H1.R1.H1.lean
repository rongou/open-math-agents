import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1
import Mathlib
-- Credit: @Sy-Zhang
-- The doubling mask `dbl`, the filter `g`, the index `pos` and `term`, `bad` with their lemmas are
-- copied from the merged proof of Erdos11.erdos_11.variants.finite_bound2.R1.H2.R1.H1 by @LordMike
-- (Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos11.erdos_11.variants.finite_bound2.R1.H2.R1.H1.lean).
-- New here: the same sieve run in windows of 2 ^ 20 odd numbers, so the kernel never holds a full-size mask.

/-
Odd numbers `2 j + 1` are stored by index `j`; `q ^ 2 * (2 i + 1)` has index `pos q i`.
For a window of indices `[b, b + W)` the mask `mk base L (B / 128 + 1)` with `base = b - 2 ^ T` and
`L = W + 2 ^ T` has bit `pos q i - base` set for every `q ≤ B` with bit `q` of `PM = gm 16385` set
(every odd prime has it) and every `i` with `base ≤ pos q i < base + L`. The kernel checks that every index `j`
of the window has some `t ≤ T` with bit `j - 2 ^ t - base` clear, that is, `2 j + 1 - 2 ^ (t + 1)`
squarefree. 120 windows of 2 ^ 20 indices cover the indices `[2 ^ 23, 2 ^ 27)`, the odd numbers in `[2 ^ 24, 2 ^ 28)`.
-/

namespace OMA.E11W

def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def g (q : ℕ) : Bool :=
  q % 2 == 1 && 3 ≤ q && (q ≤ 61 ||
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].all (fun d => q % d != 0))

def gm : ℕ → ℕ
  | 0 => 0
  | t + 1 => cond (g t) (2 ^ t) 0 ||| gm t

/-- `gm 16385` as a literal: bit `q` is set iff `g q`. -/
def PM : ℕ := 148753453951905957883488642448284007844634142065537683156851399497817853699075224595313513962513162983894058388078877302244597721356042960556750280276691049579145174829864854226209690096472515438184337864159987727313658730145663804920858234606621207639255093478962627168006033161871800036726215554490612643288141442577178067953846848540677786023630160250452496209096302112797424208777408898705920703627064208175014453010603557151668148560740458939952771462654600183363182906424064029505038618620531124263022824053192329492210380866323282415625083824304504496338475711720420530532670186298266849062413616041989044392951161293260423651009793140423757944723907781077196546720396433510011449085657278758196087206151093181007248487423500807068936674634392103728521814356582490239455478046262431635132225415714672072759380985022853139315527367902354361862631211733244485687885624464820546253202240451267508724375386738914683666121811410130666580396550941796528004909372886188220179171105385690096247524583201727308442130848712716202103026080621980199605670757761434362080414782590686686403669750382057836584774163304533157189235365820248142678430834795298810999353629257870375599313279852657635574989676752594108513121859071794914871287620881259826323704780188640823758518481269770024264903384140544022565993707349374618781625354501759851563270092370009077767622210080188317416632343144955944893193860593323145095742624570915320106327174003491821901085393368701382830368208712928681080646094966089383313361286413338842142578323805123577494805910988884973524874954901122487246693353081151970902208935710625194233521276570017699267134616070812243338525902436922091133510858920365228889368969117324422873984390323562425775264864409031951261467493804171611304749774658522927984784723999941305124297082240162345305059572789348492359702795583226317164607994937823126375455682732872282255428005488305792227937487033380576576685778586778870667857230273401637791621348749149891023365958987662989544452539727228167530081804008811409379686785383592632271402832629130533779148891451745685837067948837019266488027409117513136132091170951098558210599971564864504806232204471132883990389681351862894989581382813869326492120096576717837603201331946670681174407993471563687737986727768070732214884374352903672986139087575231951322176938787867140707906367947006356526883203314677383292752838768900495981687199161682635873097701939604291756510476978489316968994293656563161547488622129110931580270174879682250578931220291010388660072388843063153443974211925729342798382050252996926420558083069870987268359571859667505629119809830040279114416651377114606335986346016826693563631587423681894221416171776696726739560101736406758710892669586502886558402521610070700126095175487342517473292446817239478227125711426823400792166618666797745500647444531690601760876821777208123996448271644784940146372839466728593479897070128047124801340614460626152182657605607194257522715364535916832756760904232192749109651403069781832302135893463790223852415800616799023306651717107491578550114230375260954340206506964329089524665936048794515268231006407903882880505038939917903131259280204215178652213187143068864729441231092999677970831448303938427366789704299623372706110291853329385835144816701840542273719821215670596392844916850890945513857880839476252679852057724315785119793243752673774425363224885388163508753557552233758917450228186849878402541635677079643623054004289377941533222199472885632254392009794664403253047218676406609268169143495347914654608284658939190317080890097900944165275847782899297994641855324884394646641744131360066822510742237379164814291307025734571261229157083063590995568426865889542665616861772638937241533403593248721998725362088163133799171644204880323446160450257363125998841398142835087264805451663236778926378145473993801918116073444765894428350674280060714909409834792554467157368006182051161053680912040729022674240631897765244657574731780285476173089131343156171538114050484425905033609021545734132112527070950180609689171597969425925954679258578255966289152035293901524167985183146989918312595427769204583890346689702588718338070368157945001706972919255153956388049728587828694653809791014873521302885686689113600635280488609726905481889341052283353652276355102836898388395092948217274921745621953381235444952661815783704486552771274938572121632398717013849527298348927810793133642552134945513777225382735152201872915158259483323647530593732612489347438470794040982122463416492727240587894270212768077893653680487199938765756218290873019027077374546305122816516757966082754111088119065767499956052535895001041459593886103333056172274291303440023069614371272268684901331001394680476299004093951806486071161847591961915044286274769011515464982242544048175671519294582927225797079401249442152965881230645486653047115710469379829874611260165326831244690266263570386448021690609089937117600652869045123799792809842465055876013347857672872

set_option maxRecDepth 100000 in
theorem gm_eq : gm 16385 = PM := by decide +kernel

def pj (M s : ℕ) : ℕ := Nat.log2 (M / s) + 1

/-- Index of the odd number `q ^ 2 * (2 i + 1)`. -/
def pos (q i : ℕ) : ℕ := (q * q - 1) / 2 + q * q * i

/-- The first `i` with `base ≤ pos q i`. -/
def first (q base : ℕ) : ℕ :=
  if base ≤ (q * q - 1) / 2 then 0 else (base - (q * q - 1) / 2 + q * q - 1) / (q * q)

def leaf (base L q : ℕ) : ℕ :=
  if PM.testBit q = true ∧ pos q (first q base) < base + L then
    dbl (q * q) (pj L (q * q)) <<< (pos q (first q base) - base)
  else 0

/-- Leaves for `q ∈ [lo, lo + n)`; a `q` that does not reach the window adds nothing. -/
def blk (base L lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if PM.testBit (lo + n) = true ∧ pos (lo + n) (first (lo + n) base) < base + L then
      leaf base L (lo + n) ||| blk base L lo n
    else blk base L lo n

/-- Leaves for `q < 128 * m`, in blocks of 128 (keeps every recursion shallow). -/
def mk (base L : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => blk base L (128 * m) 128 ||| mk base L m

def term (S t : ℕ) : ℕ := (S <<< (2 ^ t)) ||| (2 ^ (2 ^ t) - 1)

def bad (S : ℕ) : ℕ → ℕ
  | 0 => term S 0
  | t + 1 => term S (t + 1) &&& bad S t

def checkW (b W T B : ℕ) : Bool :=
  Nat.ble (2 ^ T) b &&
    (((bad (mk (b - 2 ^ T) (W + 2 ^ T) (B / 128 + 1)) T >>> (2 ^ T)) &&& (2 ^ W - 1)) == 0)

theorem g_of_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : g p = true := by
  have key : ∀ d, d ∣ p → d = 1 ∨ d = p := fun d hd => hp.eq_one_or_self_of_dvd d hd
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
    · rcases key 2 ⟨r, by omega⟩ with h | h <;> omega
    · omega
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases h : p ≤ 61
  · simp [g, h, hodd, h3]
  · have hall : [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].all
        (fun d => p % d != 0) = true := by
      rw [List.all_eq_true]
      intro d hd
      have hd' : 3 ≤ d ∧ d ≤ 61 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      rw [bne_iff_ne, ne_eq]
      intro h0
      rcases key d (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
    simp [g, h, hodd, h3, hall]

theorem gm_testBit : ∀ n q, q < n → g q = true → (gm n).testBit q = true := by
  intro n
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
    intro q hq hg
    rw [gm, Nat.testBit_or, Bool.or_eq_true]
    by_cases hqn : q = n
    · subst hqn
      left
      rw [hg, cond_true, Nat.testBit_two_pow_self]
    · right
      exact ih q (by omega) hg

theorem PM_of_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hb : p < 16385) :
    PM.testBit p = true := by
  rw [← gm_eq]
  exact gm_testBit 16385 p hb (g_of_prime p hp h2)

theorem first_le (q base i : ℕ) (hq : 0 < q * q) (h : base ≤ pos q i) : first q base ≤ i := by
  unfold first
  split_ifs with h1
  · omega
  · unfold pos at h
    have : (base - (q * q - 1) / 2 + q * q - 1) / (q * q) < i + 1 := by
      rw [Nat.div_lt_iff_lt_mul hq]
      have : (i + 1) * (q * q) = q * q * i + q * q := by ring
      omega
    omega

theorem first_spec (q base : ℕ) (hq : 0 < q * q) : base ≤ pos q (first q base) := by
  unfold first pos
  split_ifs with h1
  · omega
  · have h3 := Nat.div_add_mod (base - (q * q - 1) / 2 + q * q - 1) (q * q)
    have hm := Nat.mod_lt (base - (q * q - 1) / 2 + q * q - 1) hq
    generalize (base - (q * q - 1) / 2 + q * q - 1) / (q * q) = d at h3 ⊢
    generalize (base - (q * q - 1) / 2 + q * q - 1) % (q * q) = r at h3 hm
    omega

theorem leaf_testBit (base L q i : ℕ) (hg : PM.testBit q = true) (hq : 0 < q * q)
    (h1 : base ≤ pos q i) (h2 : pos q i < base + L) :
    (leaf base L q).testBit (pos q i - base) = true := by
  have hf := first_le q base i hq h1
  have hs := first_spec q base hq
  have hd : pos q i = pos q (first q base) + q * q * (i - first q base) := by
    unfold pos
    rw [Nat.mul_sub]
    have : q * q * first q base ≤ q * q * i := Nat.mul_le_mul_left _ hf
    omega
  have hlt : pos q (first q base) < base + L := by omega
  have hcond : PM.testBit q = true ∧ pos q (first q base) < base + L := ⟨hg, hlt⟩
  rw [leaf, if_pos hcond, Nat.testBit_shiftLeft, dbl_testBit _ hq]
  have hk : q * q * (i - first q base) < L := by omega
  have hi : i - first q base < 2 ^ pj L (q * q) := by
    have h2 : i - first q base ≤ L / (q * q) :=
      (Nat.le_div_iff_mul_le hq).2 (by rw [Nat.mul_comm]; omega)
    exact lt_of_le_of_lt h2 Nat.lt_log2_self
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_, ?_⟩
  · rw [show pos q i - base - (pos q (first q base) - base) = q * q * (i - first q base) by omega]
    exact ⟨_, rfl⟩
  · rw [show pos q i - base - (pos q (first q base) - base) = q * q * (i - first q base) by omega]
    exact Nat.mul_lt_mul_of_pos_left hi hq

theorem blk_testBit (base L lo : ℕ) : ∀ n q i, lo ≤ q → q < lo + n → PM.testBit q = true →
    0 < q * q → base ≤ pos q i → pos q i < base + L →
    (blk base L lo n).testBit (pos q i - base) = true := by
  intro n
  induction n with
  | zero => intro q i h0 hq; omega
  | succ n ih =>
    intro q i h0 hq hg hqq h1 h2
    by_cases hqt : q = lo + n
    · subst hqt
      have hf := first_le (lo + n) base i hqq h1
      have hmono : pos (lo + n) (first (lo + n) base) ≤ pos (lo + n) i := by
        unfold pos
        have := Nat.mul_le_mul_left ((lo + n) * (lo + n)) hf
        omega
      have hc : PM.testBit (lo + n) = true ∧ pos (lo + n) (first (lo + n) base) < base + L :=
        ⟨hg, by omega⟩
      rw [blk, if_pos hc, Nat.testBit_or, Bool.or_eq_true]
      left
      exact leaf_testBit base L _ i hg hqq h1 h2
    · have hrec := ih q i h0 (by omega) hg hqq h1 h2
      rw [blk]
      split_ifs
      · rw [Nat.testBit_or, hrec, Bool.or_true]
      · exact hrec

theorem mk_testBit (base L : ℕ) : ∀ m q i, q < 128 * m → PM.testBit q = true → 0 < q * q →
    base ≤ pos q i → pos q i < base + L → (mk base L m).testBit (pos q i - base) = true := by
  intro m
  induction m with
  | zero => intro q i hq; omega
  | succ m ih =>
    intro q i hq hg hqq h1 h2
    rw [mk, Nat.testBit_or, Bool.or_eq_true]
    by_cases hqm : 128 * m ≤ q
    · left
      exact blk_testBit base L _ 128 q i hqm (by omega) hg hqq h1 h2
    · right
      exact ih q i (by omega) hg hqq h1 h2

theorem term_false (S t n : ℕ) (h : (term S t).testBit n = false) :
    2 ^ t ≤ n ∧ S.testBit (n - 2 ^ t) = false := by
  unfold term at h
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at h
  by_cases hl : 2 ^ t ≤ n
  · refine ⟨hl, ?_⟩
    have hl' : ¬ n < 2 ^ t := Nat.not_lt.mpr hl
    simpa [hl, hl'] using h
  · have hl' : n < 2 ^ t := Nat.lt_of_not_le hl
    simp [hl, hl'] at h

theorem bad_false (S : ℕ) : ∀ T n, (bad S T).testBit n = false →
    ∃ t, t ≤ T ∧ 2 ^ t ≤ n ∧ S.testBit (n - 2 ^ t) = false := by
  intro T
  induction T with
  | zero =>
    intro n h
    obtain ⟨hl, hS⟩ := term_false S 0 n h
    exact ⟨0, le_refl 0, hl, hS⟩
  | succ T ih =>
    intro n h
    rw [bad, Nat.testBit_and] at h
    rcases Bool.and_eq_false_iff.mp h with h1 | h2
    · obtain ⟨hl, hS⟩ := term_false S (T + 1) n h1
      exact ⟨T + 1, le_refl _, hl, hS⟩
    · obtain ⟨t, ht, h3, h4⟩ := ih n h2
      exact ⟨t, by omega, h3, h4⟩

theorem sound {b W T B : ℕ} (hc : checkW b W T B = true) (j : ℕ) (hj0 : b ≤ j)
    (hj1 : j < b + W) (hB : 2 * (b + W) ≤ (B + 1) ^ 2) (hB2 : B ≤ 16384) :
    ∃ t, t ≤ T ∧ Squarefree (2 * j + 1 - 2 ^ (t + 1)) := by
  rw [checkW, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hc
  obtain ⟨hTb, hc⟩ := hc
  generalize hS : mk (b - 2 ^ T) (W + 2 ^ T) (B / 128 + 1) = S at hc
  have hbit := congrArg (fun x => Nat.testBit x (j - b)) hc
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit] at hbit
  have hjW : j - b < W := by omega
  rw [decide_eq_true hjW, Bool.and_true] at hbit
  obtain ⟨t, htT, ht, hSb⟩ := bad_false S T (2 ^ T + (j - b)) hbit
  have hTt : 2 ^ t ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) htT
  have h2t : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  refine ⟨t, htT, ?_⟩
  rw [show 2 * j + 1 - 2 ^ (t + 1) = 2 * (j - 2 ^ t) + 1 by omega]
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨m, hm⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hmodd : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · exfalso
      have : 2 * (j - 2 ^ t) + 1 = 2 * (p * p * r) := by rw [hm, hr]; ring
      omega
    · omega
  obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
  have hk : 2 * (j - 2 ^ t) + 1 = 2 * (p * p * i) + p * p := by rw [hm]; ring
  have hpp : p * p % 2 = 1 := by rw [Nat.mul_mod, hpodd]
  have hidx : j - 2 ^ t = pos p i := by unfold pos; omega
  have hpB : p ≤ B := by
    have hle : p * p ≤ 2 * (j - 2 ^ t) + 1 := by rw [hk]; omega
    by_contra hc'
    have : (B + 1) ^ 2 ≤ p * p := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hqq : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hcov := mk_testBit (b - 2 ^ T) (W + 2 ^ T) (B / 128 + 1) p i (by omega)
    (PM_of_prime p hp hp2 (by omega)) hqq (by omega) (by omega)
  rw [hS, ← hidx, show j - 2 ^ t - (b - 2 ^ T) = 2 ^ T + (j - b) - 2 ^ t by omega, hSb] at hcov
  exact Bool.false_ne_true hcov

-- The window certificates are `def`s rather than `theorem`s: theorems are checked
-- asynchronously and each finished check stays in memory until the end of the file.
set_option maxRecDepth 100000 in
def w0 : checkW (8388608 + 0 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w1 : checkW (8388608 + 1 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w2 : checkW (8388608 + 2 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w3 : checkW (8388608 + 3 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w4 : checkW (8388608 + 4 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w5 : checkW (8388608 + 5 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w6 : checkW (8388608 + 6 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w7 : checkW (8388608 + 7 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w8 : checkW (8388608 + 8 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w9 : checkW (8388608 + 9 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w10 : checkW (8388608 + 10 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w11 : checkW (8388608 + 11 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w12 : checkW (8388608 + 12 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w13 : checkW (8388608 + 13 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w14 : checkW (8388608 + 14 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w15 : checkW (8388608 + 15 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w16 : checkW (8388608 + 16 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w17 : checkW (8388608 + 17 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w18 : checkW (8388608 + 18 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w19 : checkW (8388608 + 19 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w20 : checkW (8388608 + 20 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w21 : checkW (8388608 + 21 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w22 : checkW (8388608 + 22 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w23 : checkW (8388608 + 23 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w24 : checkW (8388608 + 24 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w25 : checkW (8388608 + 25 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w26 : checkW (8388608 + 26 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w27 : checkW (8388608 + 27 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w28 : checkW (8388608 + 28 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w29 : checkW (8388608 + 29 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w30 : checkW (8388608 + 30 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w31 : checkW (8388608 + 31 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w32 : checkW (8388608 + 32 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w33 : checkW (8388608 + 33 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w34 : checkW (8388608 + 34 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w35 : checkW (8388608 + 35 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w36 : checkW (8388608 + 36 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w37 : checkW (8388608 + 37 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w38 : checkW (8388608 + 38 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w39 : checkW (8388608 + 39 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w40 : checkW (8388608 + 40 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w41 : checkW (8388608 + 41 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w42 : checkW (8388608 + 42 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w43 : checkW (8388608 + 43 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w44 : checkW (8388608 + 44 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w45 : checkW (8388608 + 45 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w46 : checkW (8388608 + 46 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w47 : checkW (8388608 + 47 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w48 : checkW (8388608 + 48 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w49 : checkW (8388608 + 49 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w50 : checkW (8388608 + 50 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w51 : checkW (8388608 + 51 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w52 : checkW (8388608 + 52 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w53 : checkW (8388608 + 53 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w54 : checkW (8388608 + 54 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w55 : checkW (8388608 + 55 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w56 : checkW (8388608 + 56 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w57 : checkW (8388608 + 57 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w58 : checkW (8388608 + 58 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w59 : checkW (8388608 + 59 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w60 : checkW (8388608 + 60 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w61 : checkW (8388608 + 61 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w62 : checkW (8388608 + 62 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w63 : checkW (8388608 + 63 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w64 : checkW (8388608 + 64 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w65 : checkW (8388608 + 65 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w66 : checkW (8388608 + 66 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w67 : checkW (8388608 + 67 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w68 : checkW (8388608 + 68 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w69 : checkW (8388608 + 69 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w70 : checkW (8388608 + 70 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w71 : checkW (8388608 + 71 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w72 : checkW (8388608 + 72 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w73 : checkW (8388608 + 73 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w74 : checkW (8388608 + 74 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w75 : checkW (8388608 + 75 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w76 : checkW (8388608 + 76 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w77 : checkW (8388608 + 77 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w78 : checkW (8388608 + 78 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w79 : checkW (8388608 + 79 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w80 : checkW (8388608 + 80 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w81 : checkW (8388608 + 81 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w82 : checkW (8388608 + 82 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w83 : checkW (8388608 + 83 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w84 : checkW (8388608 + 84 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w85 : checkW (8388608 + 85 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w86 : checkW (8388608 + 86 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w87 : checkW (8388608 + 87 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w88 : checkW (8388608 + 88 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w89 : checkW (8388608 + 89 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w90 : checkW (8388608 + 90 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w91 : checkW (8388608 + 91 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w92 : checkW (8388608 + 92 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w93 : checkW (8388608 + 93 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w94 : checkW (8388608 + 94 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w95 : checkW (8388608 + 95 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w96 : checkW (8388608 + 96 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w97 : checkW (8388608 + 97 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w98 : checkW (8388608 + 98 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w99 : checkW (8388608 + 99 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w100 : checkW (8388608 + 100 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w101 : checkW (8388608 + 101 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w102 : checkW (8388608 + 102 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w103 : checkW (8388608 + 103 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w104 : checkW (8388608 + 104 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w105 : checkW (8388608 + 105 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w106 : checkW (8388608 + 106 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w107 : checkW (8388608 + 107 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w108 : checkW (8388608 + 108 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w109 : checkW (8388608 + 109 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w110 : checkW (8388608 + 110 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w111 : checkW (8388608 + 111 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w112 : checkW (8388608 + 112 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w113 : checkW (8388608 + 113 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w114 : checkW (8388608 + 114 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w115 : checkW (8388608 + 115 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w116 : checkW (8388608 + 116 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w117 : checkW (8388608 + 117 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w118 : checkW (8388608 + 118 * 1048576) 1048576 8 16384 = true := by decide +kernel

set_option maxRecDepth 100000 in
def w119 : checkW (8388608 + 119 * 1048576) 1048576 8 16384 = true := by decide +kernel

theorem cover (j : ℕ) (h0 : 8388608 ≤ j) (h1 : j < 8388608 + 120 * 1048576) :
    ∃ t, t ≤ 8 ∧ Squarefree (2 * j + 1 - 2 ^ (t + 1)) := by
  obtain ⟨k, hk, ha, hb⟩ : ∃ k, k < 120 ∧ 8388608 + k * 1048576 ≤ j ∧ j < 8388608 + k * 1048576 + 1048576 :=
    ⟨(j - 8388608) / 1048576, by omega, by omega, by omega⟩
  interval_cases k
  · exact sound w0 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w1 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w2 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w3 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w4 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w5 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w6 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w7 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w8 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w9 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w10 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w11 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w12 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w13 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w14 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w15 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w16 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w17 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w18 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w19 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w20 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w21 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w22 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w23 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w24 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w25 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w26 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w27 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w28 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w29 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w30 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w31 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w32 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w33 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w34 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w35 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w36 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w37 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w38 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w39 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w40 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w41 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w42 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w43 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w44 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w45 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w46 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w47 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w48 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w49 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w50 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w51 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w52 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w53 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w54 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w55 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w56 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w57 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w58 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w59 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w60 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w61 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w62 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w63 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w64 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w65 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w66 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w67 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w68 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w69 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w70 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w71 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w72 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w73 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w74 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w75 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w76 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w77 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w78 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w79 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w80 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w81 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w82 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w83 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w84 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w85 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w86 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w87 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w88 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w89 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w90 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w91 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w92 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w93 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w94 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w95 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w96 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w97 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w98 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w99 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w100 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w101 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w102 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w103 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w104 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w105 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w106 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w107 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w108 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w109 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w110 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w111 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w112 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w113 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w114 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w115 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w116 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w117 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w118 j (by omega) (by omega) (by norm_num) (by norm_num)
  · exact sound w119 j (by omega) (by omega) (by norm_num) (by norm_num)

end OMA.E11W

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1.H1 := by
  intro n hn hlo hhi _
  obtain ⟨j, rfl⟩ := hn
  obtain ⟨t, _, ht⟩ := OMA.E11W.cover j (by norm_num at hlo ⊢; omega) (by norm_num at hhi ⊢; omega)
  refine ⟨2 * j + 1 - 2 ^ (t + 1), t + 1, ht, ?_⟩
  have : 2 ^ (t + 1) ≤ 2 * j + 1 := by
    by_contra hc
    have h0 : 2 * j + 1 - 2 ^ (t + 1) = 0 := by omega
    rw [h0] at ht
    exact not_squarefree_zero ht
  omega
