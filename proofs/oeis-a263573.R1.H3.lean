import OMAReductions.R_oeis_a263573_R1

-- Credit: @dzako, Codex with gpt-6-astra and gpt-6.1-terra.
-- Finite certificates exhaust products of the first eleven primorials below the bound.
-- Every arithmetic row is checked by kernel reduction.

namespace AreaCertificate


open Finset

noncomputable def prim (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nth13 : Nat.nth Nat.Prime 5 = 13 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 13 by norm_num)
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nth17 : Nat.nth Nat.Prime 6 = 17 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 17 by norm_num)
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nth19 : Nat.nth Nat.Prime 7 = 19 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 19 by norm_num)
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nth23 : Nat.nth Nat.Prime 8 = 23 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 23 by norm_num)
  have hc : Nat.count Nat.Prime 23 = 8 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nth29 : Nat.nth Nat.Prime 9 = 29 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 29 by norm_num)
  have hc : Nat.count Nat.Prime 29 = 9 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nth31 : Nat.nth Nat.Prime 10 = 31 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 31 by norm_num)
  have hc : Nat.count Nat.Prime 31 = 10 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nth37 : Nat.nth Nat.Prime 11 = 37 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 37 by norm_num)
  have hc : Nat.count Nat.Prime 37 = 11 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prim_twelve : prim 12 = 7420738134810 := by
  norm_num [prim, Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prim_pos (k : ℕ) : 0 < prim k := by
  unfold prim
  apply Finset.prod_pos
  intro i hi
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i).pos

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prim_mono : Monotone prim := by
  intro a b hab
  unfold prim
  apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hab)
  intro i hi hnot
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i).pos

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma factor_le_product (s : Finset ℕ) (k : ℕ) (hk : k ∈ s) :
    prim k ≤ ∏ j ∈ s, prim j := by
  exact Finset.single_le_prod' (fun i hi => prim_pos i) hk

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounded_support (s : Finset ℕ) (hs : 0 ∉ s)
    (bound : (∏ j ∈ s, prim j) ≤ 401120980260) : s ⊆ Finset.Icc 1 11 := by
  intro k hk
  have hkpos : 1 ≤ k := by
    have : k ≠ 0 := by intro h; exact hs (h ▸ hk)
    omega
  have hkbound : k ≤ 11 := by
    by_contra hn
    have h12 : 12 ≤ k := by omega
    have := (prim_mono h12).trans ((factor_le_product s k hk).trans bound)
    rw [prim_twelve] at this
    omega
  exact Finset.mem_Icc.mpr ⟨hkpos, hkbound⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finite_candidates (s : Finset ℕ) (hs : 0 ∉ s)
    (bound : (∏ j ∈ s, prim j) ≤ 401120980260) :
    (∏ j ∈ s, prim j) ∈ (Finset.Icc 1 11).powerset.image (fun t => ∏ j ∈ t, prim j) := by
  apply Finset.mem_image.mpr
  exact ⟨s, Finset.mem_powerset.mpr (bounded_support s hs bound), rfl⟩

def subproducts : List ℕ → List ℕ
  | [] => [1]
  | q :: qs => subproducts qs ++ (subproducts qs).map (q * ·)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma product_mem_subproducts (l : List ℕ) (s : Finset ℕ) (h : ∀ i ∈ s, i ∈ l) :
    (∏ i ∈ s, prim i) ∈ subproducts (l.map prim) := by
  induction l generalizing s with
  | nil =>
    have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simpa using h i hi
    simp [he, subproducts]
  | cons a l ih =>
    by_cases ha : a ∈ s
    · have htail : ∀ i ∈ s.erase a, i ∈ l := by
        intro i hi
        have hi' := Finset.mem_erase.mp hi
        have hl := h i hi'.2
        simp only [List.mem_cons] at hl
        exact hl.resolve_left hi'.1
      have ht := ih (s.erase a) htail
      have hp : (∏ i ∈ s, prim i) = prim a * ∏ i ∈ s.erase a, prim i := by
        rw [Finset.mul_prod_erase _ _ ha]
      simp only [List.map_cons, subproducts, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ht, hp.symm⟩
    · have htail : ∀ i ∈ s, i ∈ l := by
        intro i hi
        have hl := h i hi
        simp only [List.mem_cons] at hl
        have hne : a ≠ i := by intro e; exact ha (e ▸ hi)
        exact hl.resolve_left (Ne.symm hne)
      simp only [List.map_cons, subproducts, List.mem_append]
      exact Or.inl (ih s htail)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma explicit_factors : ([1,2,3,4,5,6,7,8,9,10,11] : List ℕ).map prim =
  [2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130] := by
  norm_num [prim, Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bounded_subproducts (s : Finset ℕ) (hs : 0 ∉ s)
    (bound : (∏ j ∈ s, prim j) ≤ 401120980260) :
    (∏ j ∈ s, prim j) ∈ subproducts
      [2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130] := by
  have hsub := bounded_support s hs bound
  have hm := product_mem_subproducts [1,2,3,4,5,6,7,8,9,10,11] s (by
    intro i hi
    rcases Finset.mem_Icc.mp (hsub hi) with ⟨hl, hu⟩
    interval_cases i <;> simp)
  rw [explicit_factors] at hm
  exact hm

def smallDivisors (q : ℕ) : List ℕ :=
  (List.range (q + 1)).filter fun d => decide (0 < d ∧ q % d = 0)

def allDivisors : List ℕ → List ℕ
  | [] => [1]
  | q :: qs => (smallDivisors q).flatMap fun a => (allDivisors qs).map (a * ·)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mem_smallDivisors {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    d ∈ smallDivisors q := by
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  have hle : d ≤ q := Nat.le_of_dvd hq hd
  simp only [smallDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨by omega, hpos, Nat.mod_eq_zero_of_dvd hd⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mem_allDivisors {qs : List ℕ} (hp : ∀ q ∈ qs, 0 < q) {d : ℕ}
    (hd : d ∣ qs.prod) : d ∈ allDivisors qs := by
  induction qs generalizing d with
  | nil =>
    have : d = 1 := Nat.dvd_one.mp hd
    simp [allDivisors, this]
  | cons q qs ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have haq : a ∈ smallDivisors q := mem_smallDivisors (hp q (by simp)) ha
    have hbq : b ∈ allDivisors qs := ih (fun r hr => hp r (by simp [hr])) hb
    simp only [allDivisors, List.mem_flatMap, List.mem_map]
    exact ⟨a, haq, b, hbq, hab.symm⟩

def areaCheck (qs : List ℕ) : Bool :=
  (allDivisors qs).any fun a =>
    let b := qs.prod / a
    decide (0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      Nat.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem areaCheck_of_witness {qs : List ℕ} (hp : ∀ q ∈ qs, 0 < q)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hpy : a ^ 2 + b ^ 2 = c ^ 2)
    (hc : Nat.Coprime a b) (heq : qs.prod = a * b) : areaCheck qs = true := by
  have hmem : a ∈ allDivisors qs := mem_allDivisors hp (heq ▸ dvd_mul_right a b)
  have hdiv : qs.prod / a = b := by rw [heq, Nat.mul_div_right _ ha]
  apply List.any_eq_true.mpr
  refine ⟨a, hmem, ?_⟩
  simp only [hdiv, decide_eq_true_eq]
  refine ⟨ha, hb, hc, ?_⟩
  rw [hpy, Nat.sqrt_eq']


def expectedAreas : Finset ℕ := {6, 30, 60, 180, 210, 2310, 4620, 60060, 510510, 10810800, 116396280, 200560490130, 401120980260}

def certificate : List (ℕ × List ℕ) := [
  (1, [2]),
  (2, [4]),
  (6, [4, 3]),
  (12, [8, 3]),
  (30, [4, 3, 5]),
  (60, [8, 3, 5]),
  (180, [8, 9, 5]),
  (210, [4, 3, 5, 7]),
  (360, [16, 9, 5]),
  (420, [8, 3, 5, 7]),
  (1260, [8, 9, 5, 7]),
  (2310, [4, 3, 5, 7, 11]),
  (2520, [16, 9, 5, 7]),
  (4620, [8, 3, 5, 7, 11]),
  (6300, [8, 9, 25, 7]),
  (12600, [16, 9, 25, 7]),
  (13860, [8, 9, 5, 7, 11]),
  (27720, [16, 9, 5, 7, 11]),
  (30030, [4, 3, 5, 7, 11, 13]),
  (37800, [16, 27, 25, 7]),
  (60060, [8, 3, 5, 7, 11, 13]),
  (69300, [8, 9, 25, 7, 11]),
  (75600, [32, 27, 25, 7]),
  (138600, [16, 9, 25, 7, 11]),
  (180180, [8, 9, 5, 7, 11, 13]),
  (360360, [16, 9, 5, 7, 11, 13]),
  (415800, [16, 27, 25, 7, 11]),
  (485100, [8, 9, 25, 49, 11]),
  (510510, [4, 3, 5, 7, 11, 13, 17]),
  (831600, [32, 27, 25, 7, 11]),
  (900900, [8, 9, 25, 7, 11, 13]),
  (970200, [16, 9, 25, 49, 11]),
  (1021020, [8, 3, 5, 7, 11, 13, 17]),
  (1801800, [16, 9, 25, 7, 11, 13]),
  (2910600, [16, 27, 25, 49, 11]),
  (3063060, [8, 9, 5, 7, 11, 13, 17]),
  (5405400, [16, 27, 25, 7, 11, 13]),
  (5821200, [32, 27, 25, 49, 11]),
  (6126120, [16, 9, 5, 7, 11, 13, 17]),
  (6306300, [8, 9, 25, 49, 11, 13]),
  (9699690, [4, 3, 5, 7, 11, 13, 17, 19]),
  (10810800, [32, 27, 25, 7, 11, 13]),
  (12612600, [16, 9, 25, 49, 11, 13]),
  (14553000, [16, 27, 125, 49, 11]),
  (15315300, [8, 9, 25, 7, 11, 13, 17]),
  (19399380, [8, 3, 5, 7, 11, 13, 17, 19]),
  (29106000, [32, 27, 125, 49, 11]),
  (30630600, [16, 9, 25, 7, 11, 13, 17]),
  (37837800, [16, 27, 25, 49, 11, 13]),
  (58198140, [8, 9, 5, 7, 11, 13, 17, 19]),
  (69369300, [8, 9, 25, 49, 121, 13]),
  (75675600, [32, 27, 25, 49, 11, 13]),
  (87318000, [32, 81, 125, 49, 11]),
  (91891800, [16, 27, 25, 7, 11, 13, 17]),
  (107207100, [8, 9, 25, 49, 11, 13, 17]),
  (116396280, [16, 9, 5, 7, 11, 13, 17, 19]),
  (138738600, [16, 9, 25, 49, 121, 13]),
  (174636000, [64, 81, 125, 49, 11]),
  (183783600, [32, 27, 25, 7, 11, 13, 17]),
  (189189000, [16, 27, 125, 49, 11, 13]),
  (214414200, [16, 9, 25, 49, 11, 13, 17]),
  (223092870, [4, 3, 5, 7, 11, 13, 17, 19, 23]),
  (290990700, [8, 9, 25, 7, 11, 13, 17, 19]),
  (378378000, [32, 27, 125, 49, 11, 13]),
  (416215800, [16, 27, 25, 49, 121, 13]),
  (446185740, [8, 3, 5, 7, 11, 13, 17, 19, 23]),
  (581981400, [16, 9, 25, 7, 11, 13, 17, 19]),
  (643242600, [16, 27, 25, 49, 11, 13, 17]),
  (832431600, [32, 27, 25, 49, 121, 13]),
  (1135134000, [32, 81, 125, 49, 11, 13]),
  (1179278100, [8, 9, 25, 49, 121, 13, 17]),
  (1286485200, [32, 27, 25, 49, 11, 13, 17]),
  (1338557220, [8, 9, 5, 7, 11, 13, 17, 19, 23]),
  (1745944200, [16, 27, 25, 7, 11, 13, 17, 19]),
  (2036934900, [8, 9, 25, 49, 11, 13, 17, 19]),
  (2081079000, [16, 27, 125, 49, 121, 13]),
  (2270268000, [64, 81, 125, 49, 11, 13]),
  (2358556200, [16, 9, 25, 49, 121, 13, 17]),
  (2677114440, [16, 9, 5, 7, 11, 13, 17, 19, 23]),
  (3216213000, [16, 27, 125, 49, 11, 13, 17]),
  (3491888400, [32, 27, 25, 7, 11, 13, 17, 19]),
  (4073869800, [16, 9, 25, 49, 11, 13, 17, 19]),
  (4162158000, [32, 27, 125, 49, 121, 13]),
  (6432426000, [32, 27, 125, 49, 11, 13, 17]),
  (6469693230, [4, 3, 5, 7, 11, 13, 17, 19, 23, 29]),
  (6692786100, [8, 9, 25, 7, 11, 13, 17, 19, 23]),
  (7075668600, [16, 27, 25, 49, 121, 13, 17]),
  (12221609400, [16, 27, 25, 49, 11, 13, 17, 19]),
  (12486474000, [32, 81, 125, 49, 121, 13]),
  (12939386460, [8, 3, 5, 7, 11, 13, 17, 19, 23, 29]),
  (13385572200, [16, 9, 25, 7, 11, 13, 17, 19, 23]),
  (14151337200, [32, 27, 25, 49, 121, 13, 17]),
  (14567553000, [16, 27, 125, 343, 121, 13]),
  (15330615300, [8, 9, 25, 49, 121, 169, 17]),
  (19297278000, [32, 81, 125, 49, 11, 13, 17]),
  (22406283900, [8, 9, 25, 49, 121, 13, 17, 19]),
  (24443218800, [32, 27, 25, 49, 11, 13, 17, 19]),
  (24972948000, [64, 81, 125, 49, 121, 13]),
  (29135106000, [32, 27, 125, 343, 121, 13]),
  (30661230600, [16, 9, 25, 49, 121, 169, 17]),
  (35378343000, [16, 27, 125, 49, 121, 13, 17]),
  (38594556000, [64, 81, 125, 49, 11, 13, 17]),
  (38818159380, [8, 9, 5, 7, 11, 13, 17, 19, 23, 29]),
  (40156716600, [16, 27, 25, 7, 11, 13, 17, 19, 23]),
  (44812567800, [16, 9, 25, 49, 121, 13, 17, 19]),
  (46849502700, [8, 9, 25, 49, 11, 13, 17, 19, 23]),
  (61108047000, [16, 27, 125, 49, 11, 13, 17, 19]),
  (70756686000, [32, 27, 125, 49, 121, 13, 17]),
  (77636318760, [16, 9, 5, 7, 11, 13, 17, 19, 23, 29]),
  (80313433200, [32, 27, 25, 7, 11, 13, 17, 19, 23]),
  (87405318000, [32, 81, 125, 343, 121, 13]),
  (91983691800, [16, 27, 25, 49, 121, 169, 17]),
  (93699005400, [16, 9, 25, 49, 11, 13, 17, 19, 23]),
  (122216094000, [32, 27, 125, 49, 11, 13, 17, 19]),
  (134437703400, [16, 27, 25, 49, 121, 13, 17, 19]),
  (174810636000, [64, 81, 125, 343, 121, 13]),
  (183967383600, [32, 27, 25, 49, 121, 169, 17]),
  (194090796900, [8, 9, 25, 7, 11, 13, 17, 19, 23, 29]),
  (200560490130, [4, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]),
  (212270058000, [32, 81, 125, 49, 121, 13, 17]),
  (247648401000, [16, 27, 125, 343, 121, 13, 17]),
  (268875406800, [32, 27, 25, 49, 121, 13, 17, 19]),
  (281097016200, [16, 27, 25, 49, 11, 13, 17, 19, 23]),
  (291281690700, [8, 9, 25, 49, 121, 169, 17, 19]),
  (366648282000, [32, 81, 125, 49, 11, 13, 17, 19]),
  (388181593800, [16, 9, 25, 7, 11, 13, 17, 19, 23, 29]),
  (401120980260, [8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31])
]

def validRow (r : ℕ × List ℕ) : Bool :=
  decide ((∀ q ∈ r.2, 0 < q) ∧ r.2.prod = 2 * r.1 ∧
    (r.1 ∈ expectedAreas ∨ areaCheck r.2 = false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_0 : validRow (1, [2]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_1 : validRow (2, [4]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_2 : validRow (6, [4, 3]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_3 : validRow (12, [8, 3]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_4 : validRow (30, [4, 3, 5]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_5 : validRow (60, [8, 3, 5]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_6 : validRow (180, [8, 9, 5]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_7 : validRow (210, [4, 3, 5, 7]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_8 : validRow (360, [16, 9, 5]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_9 : validRow (420, [8, 3, 5, 7]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_10 : validRow (1260, [8, 9, 5, 7]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_11 : validRow (2310, [4, 3, 5, 7, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_12 : validRow (2520, [16, 9, 5, 7]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_13 : validRow (4620, [8, 3, 5, 7, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_14 : validRow (6300, [8, 9, 25, 7]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_15 : validRow (12600, [16, 9, 25, 7]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_16 : validRow (13860, [8, 9, 5, 7, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_17 : validRow (27720, [16, 9, 5, 7, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_18 : validRow (30030, [4, 3, 5, 7, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_19 : validRow (37800, [16, 27, 25, 7]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_20 : validRow (60060, [8, 3, 5, 7, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_21 : validRow (69300, [8, 9, 25, 7, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_22 : validRow (75600, [32, 27, 25, 7]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_23 : validRow (138600, [16, 9, 25, 7, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_24 : validRow (180180, [8, 9, 5, 7, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_25 : validRow (360360, [16, 9, 5, 7, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_26 : validRow (415800, [16, 27, 25, 7, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_27 : validRow (485100, [8, 9, 25, 49, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_28 : validRow (510510, [4, 3, 5, 7, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_29 : validRow (831600, [32, 27, 25, 7, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_30 : validRow (900900, [8, 9, 25, 7, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_31 : validRow (970200, [16, 9, 25, 49, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_32 : validRow (1021020, [8, 3, 5, 7, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_33 : validRow (1801800, [16, 9, 25, 7, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_34 : validRow (2910600, [16, 27, 25, 49, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_35 : validRow (3063060, [8, 9, 5, 7, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_36 : validRow (5405400, [16, 27, 25, 7, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_37 : validRow (5821200, [32, 27, 25, 49, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_38 : validRow (6126120, [16, 9, 5, 7, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_39 : validRow (6306300, [8, 9, 25, 49, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_40 : validRow (9699690, [4, 3, 5, 7, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_41 : validRow (10810800, [32, 27, 25, 7, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_42 : validRow (12612600, [16, 9, 25, 49, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_43 : validRow (14553000, [16, 27, 125, 49, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_44 : validRow (15315300, [8, 9, 25, 7, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_45 : validRow (19399380, [8, 3, 5, 7, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_46 : validRow (29106000, [32, 27, 125, 49, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_47 : validRow (30630600, [16, 9, 25, 7, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_48 : validRow (37837800, [16, 27, 25, 49, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_49 : validRow (58198140, [8, 9, 5, 7, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_50 : validRow (69369300, [8, 9, 25, 49, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_51 : validRow (75675600, [32, 27, 25, 49, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_52 : validRow (87318000, [32, 81, 125, 49, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_53 : validRow (91891800, [16, 27, 25, 7, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_54 : validRow (107207100, [8, 9, 25, 49, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_55 : validRow (116396280, [16, 9, 5, 7, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_56 : validRow (138738600, [16, 9, 25, 49, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_57 : validRow (174636000, [64, 81, 125, 49, 11]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_58 : validRow (183783600, [32, 27, 25, 7, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_59 : validRow (189189000, [16, 27, 125, 49, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_60 : validRow (214414200, [16, 9, 25, 49, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_61 : validRow (223092870, [4, 3, 5, 7, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_62 : validRow (290990700, [8, 9, 25, 7, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_63 : validRow (378378000, [32, 27, 125, 49, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_64 : validRow (416215800, [16, 27, 25, 49, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_65 : validRow (446185740, [8, 3, 5, 7, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_66 : validRow (581981400, [16, 9, 25, 7, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_67 : validRow (643242600, [16, 27, 25, 49, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_68 : validRow (832431600, [32, 27, 25, 49, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_69 : validRow (1135134000, [32, 81, 125, 49, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_70 : validRow (1179278100, [8, 9, 25, 49, 121, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_71 : validRow (1286485200, [32, 27, 25, 49, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_72 : validRow (1338557220, [8, 9, 5, 7, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_73 : validRow (1745944200, [16, 27, 25, 7, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_74 : validRow (2036934900, [8, 9, 25, 49, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_75 : validRow (2081079000, [16, 27, 125, 49, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_76 : validRow (2270268000, [64, 81, 125, 49, 11, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_77 : validRow (2358556200, [16, 9, 25, 49, 121, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_78 : validRow (2677114440, [16, 9, 5, 7, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_79 : validRow (3216213000, [16, 27, 125, 49, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_80 : validRow (3491888400, [32, 27, 25, 7, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_81 : validRow (4073869800, [16, 9, 25, 49, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_82 : validRow (4162158000, [32, 27, 125, 49, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_83 : validRow (6432426000, [32, 27, 125, 49, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_84 : validRow (6469693230, [4, 3, 5, 7, 11, 13, 17, 19, 23, 29]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_85 : validRow (6692786100, [8, 9, 25, 7, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_86 : validRow (7075668600, [16, 27, 25, 49, 121, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_87 : validRow (12221609400, [16, 27, 25, 49, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_88 : validRow (12486474000, [32, 81, 125, 49, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_89 : validRow (12939386460, [8, 3, 5, 7, 11, 13, 17, 19, 23, 29]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_90 : validRow (13385572200, [16, 9, 25, 7, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_91 : validRow (14151337200, [32, 27, 25, 49, 121, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_92 : validRow (14567553000, [16, 27, 125, 343, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_93 : validRow (15330615300, [8, 9, 25, 49, 121, 169, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_94 : validRow (19297278000, [32, 81, 125, 49, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_95 : validRow (22406283900, [8, 9, 25, 49, 121, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_96 : validRow (24443218800, [32, 27, 25, 49, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_97 : validRow (24972948000, [64, 81, 125, 49, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_98 : validRow (29135106000, [32, 27, 125, 343, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_99 : validRow (30661230600, [16, 9, 25, 49, 121, 169, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_100 : validRow (35378343000, [16, 27, 125, 49, 121, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_101 : validRow (38594556000, [64, 81, 125, 49, 11, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_102 : validRow (38818159380, [8, 9, 5, 7, 11, 13, 17, 19, 23, 29]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_103 : validRow (40156716600, [16, 27, 25, 7, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_104 : validRow (44812567800, [16, 9, 25, 49, 121, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_105 : validRow (46849502700, [8, 9, 25, 49, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_106 : validRow (61108047000, [16, 27, 125, 49, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_107 : validRow (70756686000, [32, 27, 125, 49, 121, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_108 : validRow (77636318760, [16, 9, 5, 7, 11, 13, 17, 19, 23, 29]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_109 : validRow (80313433200, [32, 27, 25, 7, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_110 : validRow (87405318000, [32, 81, 125, 343, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_111 : validRow (91983691800, [16, 27, 25, 49, 121, 169, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_112 : validRow (93699005400, [16, 9, 25, 49, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_113 : validRow (122216094000, [32, 27, 125, 49, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_114 : validRow (134437703400, [16, 27, 25, 49, 121, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_115 : validRow (174810636000, [64, 81, 125, 343, 121, 13]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_116 : validRow (183967383600, [32, 27, 25, 49, 121, 169, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_117 : validRow (194090796900, [8, 9, 25, 7, 11, 13, 17, 19, 23, 29]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_118 : validRow (200560490130, [4, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_119 : validRow (212270058000, [32, 81, 125, 49, 121, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_120 : validRow (247648401000, [16, 27, 125, 343, 121, 13, 17]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_121 : validRow (268875406800, [32, 27, 25, 49, 121, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_122 : validRow (281097016200, [16, 27, 25, 49, 11, 13, 17, 19, 23]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_123 : validRow (291281690700, [8, 9, 25, 49, 121, 169, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_124 : validRow (366648282000, [32, 81, 125, 49, 11, 13, 17, 19]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_125 : validRow (388181593800, [16, 9, 25, 7, 11, 13, 17, 19, 23, 29]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_126 : validRow (401120980260, [8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allRowsValid : certificate.all validRow = true := by
  simp only [certificate, List.all_cons, List.all_nil, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18, row_19, row_20, row_21, row_22, row_23, row_24, row_25, row_26, row_27, row_28, row_29, row_30, row_31, row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39, row_40, row_41, row_42, row_43, row_44, row_45, row_46, row_47, row_48, row_49, row_50, row_51, row_52, row_53, row_54, row_55, row_56, row_57, row_58, row_59, row_60, row_61, row_62, row_63, row_64, row_65, row_66, row_67, row_68, row_69, row_70, row_71, row_72, row_73, row_74, row_75, row_76, row_77, row_78, row_79, row_80, row_81, row_82, row_83, row_84, row_85, row_86, row_87, row_88, row_89, row_90, row_91, row_92, row_93, row_94, row_95, row_96, row_97, row_98, row_99, row_100, row_101, row_102, row_103, row_104, row_105, row_106, row_107, row_108, row_109, row_110, row_111, row_112, row_113, row_114, row_115, row_116, row_117, row_118, row_119, row_120, row_121, row_122, row_123, row_124, row_125, row_126, Bool.and_true]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem member_of_row {n a b c : ℕ} (hmem : n ∈ certificate.map Prod.fst)
    (ha : 0 < a) (hb : 0 < b) (hpy : a ^ 2 + b ^ 2 = c ^ 2)
    (hc : Nat.Coprime a b) (heq : 2 * n = a * b) : n ∈ expectedAreas := by
  obtain ⟨r, hr, hn⟩ := List.mem_map.mp hmem
  have hv := List.all_eq_true.mp allRowsValid r hr
  change decide ((∀ q ∈ r.2, 0 < q) ∧ r.2.prod = 2 * r.1 ∧
    (r.1 ∈ expectedAreas ∨ areaCheck r.2 = false)) = true at hv
  have hv' := of_decide_eq_true hv
  have hac : areaCheck r.2 = true := by
    apply areaCheck_of_witness hv'.1 ha hb hpy hc
    rw [hv'.2.1, hn, heq]
  rcases hv'.2.2 with hg | hbad
  · exact hn ▸ hg
  · simp [hac] at hbad



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nth_from_bounded_certificate (S : Set ℕ) (bound value index : ℕ)
    (listed : Finset ℕ)
    (hcert : ∀ x ≤ bound, x ∈ S ↔ x ∈ listed)
    (hvalue : value ∈ listed) (hbound : value ≤ bound)
    (hcount : (listed.filter fun x => x < value).card = index) :
    Nat.nth (fun x => x ∈ S) index = value := by
  classical
  have hmem : value ∈ S := (hcert value hbound).mpr hvalue
  have hc : Nat.count (fun x => x ∈ S) value = index := by
    rw [Nat.count_eq_card_filter_range]
    have heq : (Finset.range value).filter (fun x => x ∈ S) =
        listed.filter (fun x => x < value) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hx, hxs⟩
        exact ⟨(hcert x (by omega)).mp hxs, hx⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨hlt, (hcert x (by omega)).mpr hx⟩
    rw [heq, hcount]
  rw [← hc]
  exact Nat.nth_count hmem


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_indices_from_certificate (S : Set ℕ)
    (hcert : ∀ x ≤ 401120980260, x ∈ S ↔ x ∈ expectedAreas) :
    Nat.nth (fun x => x ∈ S) 11 = 200560490130 ∧
    Nat.nth (fun x => x ∈ S) 12 = 401120980260 := by
  constructor
  · apply nth_from_bounded_certificate S 401120980260 200560490130 11 expectedAreas hcert
    all_goals decide
  · apply nth_from_bounded_certificate S 401120980260 401120980260 12 expectedAreas hcert
    all_goals decide

def boundedProducts : List ℕ :=
  (subproducts [2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130]).filter
    fun n => decide (n ≤ 401120980260)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundedProducts_covered :
    boundedProducts.all (fun n => decide (n ∈ certificate.map Prod.fst)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem listed_is_source (n : ℕ) (hn : n ∈ expectedAreas) :
    n ∈ OMA.S_oeis_a263573.S := by
  simp only [expectedAreas, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨3, 4, 5, by decide +kernel⟩
    · refine ⟨({2} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨5, 12, 13, by decide +kernel⟩
    · refine ⟨({3} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨8, 15, 17, by decide +kernel⟩
    · refine ⟨({1, 3} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨9, 40, 41, by decide +kernel⟩
    · refine ⟨({2, 3} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨12, 35, 37, by decide +kernel⟩
    · refine ⟨({4} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨21, 220, 221, by decide +kernel⟩
    · refine ⟨({5} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨88, 105, 137, by decide +kernel⟩
    · refine ⟨({1, 5} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨231, 520, 569, by decide +kernel⟩
    · refine ⟨({1, 6} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨715, 1428, 1597, by decide +kernel⟩
    · refine ⟨({7} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨351, 61600, 61601, by decide +kernel⟩
    · refine ⟨({1, 2, 3, 6} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨9945, 23408, 25433, by decide +kernel⟩
    · refine ⟨({1, 2, 8} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨168245, 2384148, 2390077, by decide +kernel⟩
    · refine ⟨({11} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨108680, 7381689, 7382489, by decide +kernel⟩
    · refine ⟨({1, 11} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_bounded (n : ℕ) (hbound : n ≤ 401120980260) :
    n ∈ OMA.S_oeis_a263573.S ↔ n ∈ expectedAreas := by
  constructor
  · intro hn
    obtain ⟨ha, hp⟩ := hn
    obtain ⟨s, hs, heq⟩ := hp
    have hsub : n ∈ subproducts
        [2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130] := by
      rw [heq]
      exact bounded_subproducts s hs (heq ▸ hbound)
    have hbounded : n ∈ boundedProducts := List.mem_filter.mpr ⟨hsub, by simpa using hbound⟩
    have hcert := List.all_eq_true.mp boundedProducts_covered n hbounded
    have hcert' := of_decide_eq_true hcert
    obtain ⟨a, b, c, hapos, hbpos, hpy, hcop, hab⟩ := ha
    exact member_of_row hcert' hapos hbpos hpy hcop hab
  · exact listed_is_source n

end AreaCertificate

theorem OMA.solution : OMA.R_oeis_a263573_R1.H3 := by
  exact (AreaCertificate.target_indices_from_certificate OMA.S_oeis_a263573.S AreaCertificate.exact_bounded).2
