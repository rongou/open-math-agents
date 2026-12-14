import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R1
import Mathlib

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 32000000 in
private theorem level3_impossible {n z : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (zp : z.Prime) (hz : 7 ≤ z)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z)
    (a : 10 ≤ n.factorization 2) (no5 : ¬ 5 ∣ n)
    (opts : z = 11 ∨ z = 43 ∨ z = 257) (h257 : 257 ∣ n) : False := by
  classical
  let baseline (p : ℕ) : ℚ := (p : ℚ) / (p - 1)
  let keys : List ℕ := [7, 11, 13, 31, 43, 61, 103, 127, 257]
  let continuation (p : ℕ) : ℚ :=
    min (baseline p) (if p ∈ keys then
      if p = 257 then 1001 / 1000 else if p = 127 then 381 / 380 else if p = 103 then 309 / 308
      else if p = 61 then 244 / 243 else if p = 43 then 129129 / 128500 else if p = 31 then 248 / 243
      else if p = 13 then 78 / 77 else if p = 11 then 33033 / 32125 else if p = 7 then 12 / 11
      else baseline p
      else baseline p)
  let gridValue (k : ℕ) (x : ℕ × ℕ) := 2 ^ (x.1 + 1) * k ^ x.2
  let weight (k : ℕ) (x : ℕ × ℕ) : ℚ :=
    let v := gridValue k x
    let p := v - 1
    if k = 128 ∧ x.2 ≠ 0 then (v : ℚ) / (v - 2) else
      if 7 ≤ p ∧ p ≠ k ∧ p % 3 = 1 ∧ (2000 < p ∨ p.minFac = p) then
        ((p : ℚ) + 1) / p * continuation p else 1

  have continuation_le (p : ℕ) : continuation p ≤ baseline p := min_le_left _ _

  have baseline_one {p : ℕ} (hp : 3 < p) : 1 ≤ baseline p := by
    have h : (3 : ℚ) < p := by exact_mod_cast hp
    dsimp only [baseline]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith

  let rowOK (q : ℕ) : Bool :=
    decide (1 ≤ continuation q ∧ (32 * (q : ℚ)) / (32 * q - 2) ≤ continuation q ∧
      ∀ k : Fin 32, 2 ≤ k.val → (q * k.val - 1).minFac = q * k.val - 1 →
        ((↑(q * k.val - 1 : ℕ) : ℚ) + 1) / (↑(q * k.val - 1 : ℕ) : ℚ) * continuation (q * k.val - 1) ≤ continuation q)

  have rows_ok : keys.all rowOK = true := by
    dsimp only [keys, rowOK, continuation, baseline]; decide +kernel

  have valid {q : ℕ} (hq : q ∈ keys) :
      1 ≤ continuation q ∧ (32 * (q : ℚ)) / (32 * q - 2) ≤ continuation q ∧
      ∀ k : Fin 32, 2 ≤ k.val → (q * k.val - 1).minFac = q * k.val - 1 →
        ((↑(q * k.val - 1 : ℕ) : ℚ) + 1) / (↑(q * k.val - 1 : ℕ) : ℚ) * continuation (q * k.val - 1) ≤ continuation q := by
    have h := List.all_eq_true.mp rows_ok q hq
    exact of_decide_eq_true h

  have continuation_one {p : ℕ} (hp : 3 < p) : 1 ≤ continuation p := by
    by_cases h : p ∈ keys
    · exact (valid h).1
    · simpa only [continuation, if_neg h, min_self] using baseline_one hp

  have forest_edge {q p : ℕ} (hq : 3 < q) (hp : p.Prime)
      (hd : q ∣ p + 1) (he : 2 * q ≤ p + 1) :
      ((p : ℚ) + 1) / p * continuation p ≤ continuation q := by
    have pq : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have qq : (3 : ℚ) < q := by exact_mod_cast hq
    have hle : ((p : ℚ) + 1) / p * continuation p ≤ ((p : ℚ) + 1) / (p - 1) := by
      have := mul_le_mul_of_nonneg_left (continuation_le p) (by positivity : 0 ≤ ((p : ℚ) + 1) / p)
      simpa only [baseline, div_mul_div_cancel₀ (by positivity : (p : ℚ) ≠ 0)] using this
    by_cases special : q ∈ keys
    · obtain ⟨k, hk⟩ := hd
      by_cases low : k < 32
      · have hk0 : 2 ≤ k := by by_contra! hh; interval_cases k <;> simp_all <;> omega
        have heq : q * k - 1 = p := by omega
        have v := (valid special).2.2 ⟨k, low⟩ hk0
        simpa only [heq] using v (heq.symm ▸ hp.minFac_eq)
      · apply hle.trans (le_trans _ (valid special).2.1)
        have hh := Nat.mul_le_mul_left q (show 32 ≤ k by omega)
        rw [← hk] at hh
        have hr : (q : ℚ) * 32 ≤ p + 1 := by exact_mod_cast hh
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith
    · have eq : continuation q = baseline q := by simp only [continuation, if_neg special, min_self]
      rw [eq]
      dsimp only [baseline]
      apply hle.trans
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      have hh : (2 : ℚ) * q ≤ p + 1 := by exact_mod_cast he
      nlinarith

  let box : Finset (ℕ × ℕ) := range 12 ×ˢ range 4
  let boxProd (k : ℕ) : ℚ := ∏ x ∈ box, weight k x

  have box_11 : boxProd 11 < 29 / 20 := by
    dsimp only [boxProd, box, weight, gridValue, continuation, baseline, keys]; decide +kernel
  have box_43 : boxProd 43 < 29 / 20 := by
    dsimp only [boxProd, box, weight, gridValue, continuation, baseline, keys]; decide +kernel
  have large_core_box : boxProd 257 < 133 / 100 := by
    dsimp only [boxProd, box, weight, gridValue, continuation, baseline, keys]; decide +kernel

  have envelope {v : ℚ} (h : 4 ≤ v) :
      1 ≤ v / (v - 2) ∧ v / (v - 2) ≤ 1 + 4 / v := by
    constructor
    · apply (le_div_iff₀ (by linarith)).mpr; linarith
    · apply (div_le_iff₀ (by linarith)).mpr
      field_simp
      nlinarith

  have weight_bounds {k : ℕ} (hk : 7 ≤ k) (x : ℕ × ℕ) :
      1 ≤ weight k x ∧ weight k x ≤ 1 + 4 / (gridValue k x : ℚ) := by
    let v := gridValue k x
    let p := v - 1
    have vk : 0 < v := by dsimp [v, gridValue]; positivity
    change 1 ≤ (if k = 128 ∧ x.2 ≠ 0 then (v : ℚ) / (v - 2) else
      if 7 ≤ p ∧ p ≠ k ∧ p % 3 = 1 ∧ (2000 < p ∨ p.minFac = p) then ((p : ℚ) + 1) / p * continuation p else 1) ∧ _
    unfold weight
    change _ ∧ (if k = 128 ∧ x.2 ≠ 0 then (v : ℚ) / (v - 2) else
      if 7 ≤ p ∧ p ≠ k ∧ p % 3 = 1 ∧ (2000 < p ∨ p.minFac = p) then ((p : ℚ) + 1) / p * continuation p else 1) ≤ 1 + 4 / (v : ℚ)
    split_ifs with big ok
    · have hv : 4 ≤ v := by
        obtain ⟨e, j⟩ := big
        have kpow := Nat.le_self_pow j k
        have two : 0 < 2 ^ (x.1 + 1) := by positivity
        dsimp [v, gridValue]; nlinarith
      exact envelope (by exact_mod_cast hv)
    · have p7 := ok.1
      have pv : p + 1 = v := by dsimp [p]; omega
      have pp : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
      have pr : (3 : ℚ) < p := by exact_mod_cast (show 3 < p by omega)
      have cp := continuation_le p
      change continuation p ≤ (p : ℚ) / (p - 1) at cp
      constructor
      · apply one_le_mul_of_one_le_of_one_le _ (continuation_one (by omega))
        apply (le_div_iff₀ pp).mpr; linarith
      · calc
          _ ≤ ((p : ℚ) + 1) / p * ((p : ℚ) / (p - 1)) := mul_le_mul_of_nonneg_left cp (by positivity)
          _ = (v : ℚ) / (v - 2) := by rw [← pv, Nat.cast_add, Nat.cast_one]; field_simp; ring
          _ ≤ _ := (envelope (by exact_mod_cast (show 4 ≤ v by omega))).2
    · exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩

  have terminal_grid_upper {k : ℕ} (hk : 7 ≤ k)
      (B : ℚ) (cert : boxProd k < B) (hB : 0 < B)
      (s : Finset (ℕ × ℕ)) : (∏ x ∈ s, (weight k x : ℝ)) < (250 / 249) * (B : ℝ) := by
    classical
    let gridWeight := weight k
    have weight_ge_one (x : ℕ × ℕ) : 1 ≤ gridWeight x := (weight_bounds hk x).1
    let tailWeight (x : (ℕ × ℕ)) : ℝ := 2 * (1 / 2 : ℝ) ^ x.1 * (1 / 7 : ℝ) ^ x.2

    have geom (c : ℝ) (pos : 0 ≤ c) (small : c < 1) (N : ℕ) :
        ∑ i ∈ range N, c ^ i ≤ (1 - c)⁻¹ := by
      rw [← tsum_geometric_of_lt_one pos small]
      apply (summable_geometric_of_lt_one pos small).sum_le_tsum
      intro _ _; positivity

    have grid_sum (s : Finset (ℕ × ℕ)) : ∑ x ∈ s, tailWeight x ≤ 5 := by
      let M := s.sup Prod.fst + 1
      let N := s.sup Prod.snd + 1
      have sub : s ⊆ range M ×ˢ range N := by
        intro x hx
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Prod.fst) hx)),
          mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Prod.snd) hx))⟩
      apply le_trans (sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; dsimp [tailWeight]; positivity))
      rw [sum_product]
      simp only [tailWeight, ← mul_sum, ← sum_mul]
      have h1 := geom (1 / 2) (by norm_num) (by norm_num) M
      have h2 := geom (1 / 7) (by norm_num) (by norm_num) N
      norm_num at h1 h2
      calc
        _ ≤ 2 * 2 * (7 / 6 : ℝ) := by gcongr
        _ ≤ _ := by norm_num

    have shift_first (s : Finset (ℕ × ℕ)) (high : ∀ x ∈ s, 12 ≤ x.1) :
        ∑ x ∈ s, tailWeight x ≤ 5 / 2 ^ 12 := by
      let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1 - 12, x.2)
      have inj : Set.InjOn f s := by
        intro x hx y hy eq
        have a := congrArg Prod.fst eq
        have b := congrArg Prod.snd eq
        dsimp [f] at a b
        exact Prod.ext (by have := high x hx; have := high y hy; omega) b
      have h := grid_sum (s.image f)
      rw [sum_image inj] at h
      have same (x : (ℕ × ℕ)) (mem : x ∈ s) : tailWeight x = (1 / 2 : ℝ) ^ 12 * tailWeight (f x) := by
        have eq : x.1 = 12 + (x.1 - 12) := by have := high x mem; omega
        dsimp [tailWeight, f]; nth_rw 1 [eq]; rw [pow_add]; ring
      rw [sum_congr rfl same, ← mul_sum]
      norm_num
      linarith

    have shift_second (s : Finset (ℕ × ℕ)) (high : ∀ x ∈ s, 4 ≤ x.2) :
        ∑ x ∈ s, tailWeight x ≤ 5 / 7 ^ 4 := by
      let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1, x.2 - 4)
      have inj : Set.InjOn f s := by
        intro x hx y hy eq
        have a := congrArg Prod.fst eq
        have b := congrArg Prod.snd eq
        dsimp [f] at a b
        exact Prod.ext a (by have := high x hx; have := high y hy; omega)
      have h := grid_sum (s.image f)
      rw [sum_image inj] at h
      have same (x : (ℕ × ℕ)) (mem : x ∈ s) : tailWeight x = (1 / 7 : ℝ) ^ 4 * tailWeight (f x) := by
        have eq : x.2 = 4 + (x.2 - 4) := by have := high x mem; omega
        dsimp [tailWeight, f]; nth_rw 1 [eq]; rw [pow_add]; ring
      rw [sum_congr rfl same, ← mul_sum]
      norm_num
      linarith

    have tail_sum (s : Finset (ℕ × ℕ)) (out : ∀ x ∈ s, x ∉ box) :
        ∑ x ∈ s, tailWeight x < 1 / 250 := by
      let t := s.filter (fun x => 12 ≤ x.1)
      have sub : t ⊆ s := filter_subset ..
      have first := shift_first t (fun x h => (mem_filter.mp h).2)
      have second := shift_second (s \ t) (by
        intro x hx
        obtain ⟨ms, mt⟩ := mem_sdiff.mp hx
        have low : x.1 < 12 := by by_contra! no; exact mt (mem_filter.mpr ⟨ms, no⟩)
        have outside := out x ms
        simp [box, low] at outside
        exact outside)
      rw [← sum_sdiff sub]
      linarith

    have weight_upper (x : ℕ × ℕ) : (gridWeight x : ℝ) ≤ 1 + tailWeight x := by
      have h := (Rat.cast_le (K := ℝ)).mpr (weight_bounds hk x).2
      push_cast at h
      apply h.trans
      have hpow := Nat.pow_le_pow_left hk x.2
      have le : 2 ^ (x.1 + 1) * 7 ^ x.2 ≤ gridValue k x := Nat.mul_le_mul_left _ hpow
      have rle : (2 : ℝ) ^ (x.1 + 1) * 7 ^ x.2 ≤ gridValue k x := by exact_mod_cast le
      have rr := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity) rle
      have same : 4 / ((2 : ℝ) ^ (x.1 + 1) * 7 ^ x.2) = tailWeight x := by
        dsimp [tailWeight]; rw [pow_succ]; simp only [div_pow, one_pow]; ring
      linarith

    have product_aux (s : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → ℝ) (pos : ∀ x, 0 ≤ f x) :
        (∏ x ∈ s, (1 + f x)) * (1 - ∑ x ∈ s, f x) ≤ 1 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [prod_insert hx, sum_insert hx]
        have ps : 0 ≤ ∏ y ∈ s, (1 + f y) := prod_nonneg (fun y _ => by linarith [pos y])
        have ss : 0 ≤ ∑ y ∈ s, f y := sum_nonneg (fun y _ => pos y)
        have step : (1 + f x) * (1 - (f x + ∑ y ∈ s, f y)) ≤ 1 - ∑ y ∈ s, f y := by
          nlinarith [mul_nonneg ss (pos x), sq_nonneg (f x)]
        calc
          _ = (∏ y ∈ s, (1 + f y)) * ((1 + f x) * (1 - (f x + ∑ y ∈ s, f y))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left step ps
          _ ≤ 1 := ih

    let t := s ∩ box
    have st : t ⊆ s := inter_subset_left
    have tb : t ⊆ box := inter_subset_right
    have tail := tail_sum (s \ t) (by intro x hx b; exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1, b⟩))
    have pos (x : (ℕ × ℕ)) : 0 ≤ tailWeight x := by unfold tailWeight; positivity
    have fpos (x : (ℕ × ℕ)) : 0 ≤ (gridWeight x : ℝ) := by exact_mod_cast (zero_le_one.trans (weight_ge_one x))
    have boxprod : ∏ x ∈ t, (gridWeight x : ℝ) < (B : ℝ) := by
      have lim : ∏ x ∈ box, (gridWeight x : ℝ) < B := by
        have cert' : ∏ x ∈ box, gridWeight x < B := cert
        have c := (Rat.cast_lt (K := ℝ)).mpr cert'
        push_cast at c
        exact c
      apply lt_of_le_of_lt _ lim
      exact prod_le_prod_of_subset_of_one_le tb (fun x _ => fpos x)
        (fun x _ _ => by exact_mod_cast weight_ge_one x)
    have prelim := product_aux (s \ t) tailWeight pos
    have pp : 0 ≤ ∏ x ∈ s \ t, (1 + tailWeight x) := prod_nonneg (fun y _ => by linarith [pos y])
    have rem : ∏ x ∈ s \ t, (1 + tailWeight x) ≤ 250 / 249 := by
      nlinarith [mul_nonneg pp (show 0 ≤ 1 / 250 - ∑ x ∈ s \ t, tailWeight x by linarith)]
    have tailprod : ∏ x ∈ s \ t, (gridWeight x : ℝ) ≤ 250 / 249 :=
      (prod_le_prod (fun x _ => fpos x) (fun x _ => weight_upper x)).trans rem
    rw [← prod_sdiff st]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right tailprod (prod_nonneg (fun x _ => fpos x)))
      (mul_lt_mul_of_pos_left boxprod (by norm_num))

  have root_major {z r : ℕ} (x : ℕ × ℕ) (zp : z.Prime)
      (hv : gridValue z x = r + 1) (hr : 7 ≤ r) (hrz : r ≠ z) (hr3 : r % 3 = 1) (hp : r.Prime) :
      (((r : ℝ) + 1) / r) * (continuation r : ℝ) ≤ (weight z x : ℝ) := by
    have ne : z ≠ 128 := fun h => (by decide : ¬ Nat.Prime 128) (h ▸ zp)
    dsimp only [weight]
    rw [if_neg (by simp [ne]), hv, Nat.add_sub_cancel, if_pos ⟨hr, hrz, hr3, Or.inr hp.minFac_eq⟩]
    push_cast; rfl

  have supplier_contradiction {n z P : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
      (pz : z.Prime) (hz : 7 ≤ z) (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z)
      (a : 10 ≤ n.factorization 2) (no5 : ¬ 5 ∣ n)
      (pbig : 3 < P)
      (residue : ∀ r ∈ n.primeFactors, 3 < r → r ≠ z → r ≠ P → r % 3 = 1)
      {B D Z : ℝ} (bpos : 0 < B) (oneD : 1 ≤ D)
      (dp : (if P = 23 then (24 / 23) * (115 / 114) else if P = 11 then (12 / 11) * (33033 / 32125) else ((P : ℝ) + 1) / (P - 1)) ≤ D)
      (zb : (1 + (z : ℝ) ^ 2) / (z : ℝ) ^ 2 ≤ Z) (cap : (1025 / 1024) * (4 / 3 * (Z * (D * B))) < 2)
      (grid : ∀ s : Finset (ℕ × ℕ), (∏ x ∈ s, (weight z x : ℝ)) < B) : False := by
    classical
    have child_lt {p q : ℕ} (hp : p.Prime) (large : 3 < p) (hq : q ∈ (p + 1).primeFactors) : q < p := by
      have prime := Nat.prime_of_mem_primeFactors hq
      have div := Nat.dvd_of_mem_primeFactors hq
      have le := Nat.le_of_dvd (by omega : 0 < p + 1) div
      by_contra! hi
      by_cases eq : q = p
      · subst q
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr div)
      · have ⟨j, odd⟩ := hp.odd_of_ne_two (by omega)
        have ⟨k, odd'⟩ := prime.odd_of_ne_two (by omega)
        omega

    have collision {n a b q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
        (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors) (ab : a ≠ b)
        (pq : q.Prime) (odd : q ≠ 2)
        (da : q ∣ 1 + a ^ n.factorization a) (db : q ∣ 1 + b ^ n.factorization b) : q ^ 2 ∣ n := by
      let f := fun p => 1 + p ^ n.factorization p
      have both := Finset.prod_dvd_prod_of_subset {a, b} n.primeFactors f
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      have div : q ^ 2 ∣ 2 * n := by
        rw [← prod_eq_two_mul unit, sq]
        apply (mul_dvd_mul da db).trans
        simpa [f, ab] using both
      have cop := ((Nat.coprime_primes pq Nat.prime_two).mpr odd).pow_left 2
      exact cop.dvd_of_dvd_mul_left div

    let potential (p : ℕ) : ℝ := if p = P ∧ P = 23 then 115 / 114 else (continuation p : ℝ)
    have potOne {q : ℕ} (big : 3 < q) : 1 ≤ potential q := by
      dsimp [potential]; split_ifs
      · norm_num
      · exact_mod_cast continuation_one big
    have potLe {q : ℕ} : potential q ≤ (continuation q : ℝ) := by
      dsimp [potential]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        have h := (Rat.cast_le (K := ℝ)).mpr (show (115 / 114 : ℚ) ≤ continuation 23 by dsimp only [continuation, keys, baseline]; decide +kernel)
        push_cast at h; exact h
      · rfl
    let gain (p : ℕ) : ℝ := ((p : ℝ) + 1) / p
    have budget_edge {q p : ℕ} (qpos : 3 < q) (hp : p.Prime) (hd : q ∣ p + 1) (edge : 2 * q ≤ p + 1) (res : p ≠ P → p % 3 = 1) :
        gain p * potential p ≤ potential q := by
      apply le_trans (mul_le_mul_of_nonneg_left potLe (by dsimp [gain]; positivity))
      dsimp only [potential]
      split_ifs with special
      · obtain ⟨rfl, rfl⟩ := special
        have rem := res (by omega)
        have lo : 229 ≤ p := by
          by_contra! h
          have ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
          have poss : p = 91 := by omega
          exact (by decide : ¬ Nat.Prime 91) (poss ▸ hp)
        have pp : (229 : ℝ) ≤ p := by exact_mod_cast lo
        have h := (Rat.cast_le (K := ℝ)).mpr (continuation_le p)
        change (continuation p : ℝ) ≤ (↑((p : ℚ) / (p - 1)) : ℝ) at h
        push_cast at h
        calc
          _ ≤ ((p : ℝ) + 1) / p * (p / (p - 1)) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = ((p : ℝ) + 1) / (p - 1) := div_mul_div_cancel₀ (by linarith)
          _ ≤ _ := by apply (div_le_iff₀ (by linarith)).mpr; linarith
      · have hh := (Rat.cast_le (K := ℝ)).mpr (forest_edge qpos hp hd edge)
        push_cast at hh
        exact hh

    have abundance_le_terminal (S : Finset ℕ) (large : ∀ q ∈ S, 3 < q)
        (I : Finset ℕ) (sub : I ⊆ S) (child : ℕ → ℕ)
        (into : ∀ p ∈ I, child p ∈ S) (inj : Set.InjOn child I)
        (edgePrime : ∀ p ∈ I, p.Prime) (edgeDvd : ∀ p ∈ I, child p ∣ p + 1)
        (edge : ∀ p ∈ I, 2 * child p ≤ p + 1) (res : ∀ p ∈ I, p ≠ P → p % 3 = 1) :
        ∏ p ∈ S, gain p ≤ ∏ r ∈ S \ I, (gain r * potential r) := by
      have pot (p : ℕ) (m : p ∈ S) : 1 ≤ potential p := potOne (large p m)
      have nonneg {p : ℕ} (mem : p ∈ S) : 0 ≤ gain p * potential p :=
        mul_nonneg (by unfold gain; positivity) (by linarith [pot p mem])
      have injectprod : (∏ p ∈ I, potential (child p)) ≤ ∏ q ∈ S, potential q := by
        rw [← Finset.prod_image inj]
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro q m; obtain ⟨p, mem, rfl⟩ := mem_image.mp m; exact into p mem
        · intro q m; obtain ⟨p, mem, rfl⟩ := mem_image.mp m; linarith [pot _ (into p mem)]
        · intro q m _; exact pot q m
      have bounded : (∏ p ∈ I, gain p * potential p) ≤ ∏ q ∈ S, potential q :=
        le_trans (Finset.prod_le_prod (fun i hi => nonneg (sub hi))
          (fun p hp => budget_edge (large _ (into p hp)) (edgePrime p hp) (edgeDvd p hp) (edge p hp) (res p hp))) injectprod
      have pp : 0 < ∏ q ∈ S, potential q :=
        Finset.prod_pos (fun p mem => by linarith [pot p mem])
      apply le_of_mul_le_mul_right _ pp
      rw [← Finset.prod_mul_distrib, ← Finset.prod_sdiff sub]
      exact mul_le_mul_of_nonneg_left bounded
        (Finset.prod_nonneg (fun i hi => nonneg (mem_sdiff.mp hi).1))

    let ordinarySet (n : ℕ) := n.primeFactors.filter (fun q => 3 < q ∧ q ≠ z)
    let nonterminalSet (n : ℕ) := (ordinarySet n).filter (fun p => ∃ q ∈ (p + 1).primeFactors, 3 < q ∧ q ≠ z)

    have unitary_terminal_bound (unit : Erdos1052.IsUnitaryPerfect n)
        (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
        ∏ p ∈ ordinarySet n, gain p ≤ ∏ r ∈ ordinarySet n \ nonterminalSet n, (gain r * potential r) := by
      classical
      let S := ordinarySet n
      let I := nonterminalSet n
      have sub : I ⊆ S := filter_subset ..
      have large {p} (m : p ∈ S) : 3 < p := (mem_filter.mp m).2.1
      have pf {p} (m : p ∈ S) : p ∈ n.primeFactors := (mem_filter.mp m).1
      have exp1 {p} (m : p ∈ S) : n.factorization p = 1 := by
        have prime := Nat.prime_of_mem_primeFactors (pf m)
        have pos := prime.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors (pf m))
        have gt := large m
        have diff := (mem_filter.mp m).2.2
        by_contra bad
        have sq := (prime.pow_dvd_iff_le_factorization unit.2.ne').mpr (show 2 ≤ n.factorization p by omega)
        have := (rep p).mp ⟨prime, by omega, sq⟩
        omega
      have pick (p : ℕ) (hp : p ∈ I) : ∃ q ∈ (p + 1).primeFactors, 3 < q ∧ q ≠ z := (mem_filter.mp hp).2
      let child (p : ℕ) := if hp : p ∈ I then (pick p hp).choose else 0
      have spec (p : ℕ) (hp : p ∈ I) : child p ∈ (p + 1).primeFactors ∧ 3 < child p ∧ child p ≠ z := by
        simpa [child, hp] using (pick p hp).choose_spec
      have component {p} (hp : p ∈ I) : child p ∣ 1 + p ^ n.factorization p := by
        simpa [exp1 (sub hp), Nat.add_comm] using Nat.dvd_of_mem_primeFactors (spec p hp).1
      refine abundance_le_terminal S (fun _ m => large m) I sub child ?_ ?_ ?_ ?_ ?_ ?_
      · intro p hp
        have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
        have gt := (spec p hp).2.1
        have diff := (spec p hp).2.2
        have d := (component hp).trans (Finset.dvd_prod_of_mem (fun i => 1 + i ^ n.factorization i) (pf (sub hp)))
        rw [prod_eq_two_mul unit] at d
        have nd : ¬ child p ∣ 2 := by intro div; have := Nat.le_of_dvd (by decide : 0 < 2) div; omega
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, (prime.dvd_mul.mp d).resolve_left nd, unit.2.ne'⟩, gt, diff⟩
      · intro p hp r hr eq
        by_contra distinct
        have gt := (spec p hp).2.1
        have diff := (spec p hp).2.2
        have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
        have dup := collision unit (pf (sub hp)) (pf (sub hr)) distinct prime (by omega)
          (component hp) (eq.symm ▸ component hr)
        have := (rep _).mp ⟨prime, by omega, dup⟩
        omega
      · exact fun p hp => Nat.prime_of_mem_primeFactors (pf (sub hp))
      · exact fun p hp => Nat.dvd_of_mem_primeFactors (spec p hp).1
      · intro p hp
        have smaller := child_lt (Nat.prime_of_mem_primeFactors (pf (sub hp))) (large (sub hp)) (spec p hp).1
        have ⟨k, mul⟩ := Nat.dvd_of_mem_primeFactors (spec p hp).1
        have hk : 2 ≤ k := by
          by_contra! h
          interval_cases k <;> simp only [Nat.mul_zero, Nat.mul_one] at mul <;> omega
        simpa [Nat.mul_comm, mul] using Nat.mul_le_mul_left (child p) hk
      · intro p hp
        exact residue p (pf (sub hp)) (large (sub hp)) (mem_filter.mp (sub hp)).2.2

    have simple {q : ℕ} (mem : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : q ≠ z) :
        n.factorization q = 1 := by
      have prime := Nat.prime_of_mem_primeFactors mem
      have pos := prime.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors mem)
      by_contra h
      exact qz ((rep q).mp ⟨prime, q2, (prime.pow_dvd_iff_le_factorization unit.2.ne').mpr (by omega)⟩)
    have onlyP {r : ℕ} (mem : r ∈ ordinarySet n) (ne : r ≠ P) : r % 3 = 1 := by
      obtain ⟨m, h, d⟩ := mem_filter.mp mem
      exact residue r m h d ne
    let encode (p : ℕ) : (ℕ × ℕ) := ((p + 1).factorization 2 - 1, (p + 1).factorization z)

    have terminal_decode {p : ℕ} (mem : p ∈ ordinarySet n \ nonterminalSet n) (ne : p ≠ P) :
        gridValue z (encode p) = p + 1 := by
      obtain ⟨ord, nt⟩ := mem_sdiff.mp mem
      have pf := Nat.prime_of_mem_primeFactors (mem_filter.mp ord).1
      have large : 3 < p := (mem_filter.mp ord).2.1
      have only {q} (mq : q ∈ (p + 1).primeFactors) : q = 2 ∨ q = z := by
        have lo := (Nat.prime_of_mem_primeFactors mq).two_le
        have no : ¬ (3 < q ∧ q ≠ z) := fun h => nt (mem_filter.mpr ⟨ord, q, mq, h⟩)
        have res := onlyP ord ne
        have dvd := Nat.dvd_of_mem_primeFactors mq
        by_cases eq : q = 3
        · subst q; omega
        · omega
      have two : 2 ∣ p + 1 := by
        have ⟨k, eq⟩ := pf.odd_of_ne_two (by omega)
        exact ⟨k + 1, by omega⟩
      have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : p + 1 ≠ 0) two
      have e : (p + 1).factorization 2 - 1 + 1 = (p + 1).factorization 2 := by omega
      simp only [gridValue, encode, e]
      apply Nat.eq_of_factorization_eq (by positivity) (by omega)
      intro q
      rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
        Nat.factorization_pow, Nat.prime_two.factorization, pz.factorization]
      by_cases e2 : q = 2
      · subst q; simp [Finsupp.smul_single, show 2 ≠ z by omega, show z ≠ 2 by omega]
      by_cases e3 : q = z
      · subst q; simp [Finsupp.smul_single, show 2 ≠ z by omega, show z ≠ 2 by omega]
      have absent : (p + 1).factorization q = 0 := by
        by_contra nz
        have memq : q ∈ (p + 1).primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr nz
        exact (only memq).elim e2 e3
      simp [Finsupp.smul_single, e2, e3, absent]

    let T := ordinarySet n \ nonterminalSet n
    let U := T.erase P
    have validU {q : ℕ} (m : q ∈ U) : q ∈ T ∧ q ≠ P := ⟨(mem_erase.mp m).2, (mem_erase.mp m).1⟩
    have inj : Set.InjOn encode U := by
      intro x hx y hy eq
      have e := congrArg (gridValue z) eq
      rw [terminal_decode (validU hx).1 (validU hx).2, terminal_decode (validU hy).1 (validU hy).2] at e
      omega
    have boundU : ∏ r ∈ U, (gain r * potential r) < B := by
      have bound := grid (U.image encode)
      rw [prod_image inj] at bound
      apply lt_of_le_of_lt _ bound
      apply prod_le_prod
      · intro r m'
        apply mul_nonneg (by dsimp [gain]; positivity)
        have big := (mem_filter.mp (mem_sdiff.mp (validU m').1).1).2.1
        exact zero_le_one.trans (potOne big)
      · intro r m
        obtain ⟨pf, big, diff⟩ := mem_filter.mp (mem_sdiff.mp (validU m).1).1
        have prime := Nat.prime_of_mem_primeFactors pf
        have d := Nat.dvd_of_mem_primeFactors pf
        have seven : 7 ≤ r := by
          by_contra! h
          interval_cases r <;> first | omega | norm_num at prime | exact no5 d
        apply le_trans (mul_le_mul_of_nonneg_left potLe (by dsimp [gain]; positivity))
        exact root_major _ pz (terminal_decode (validU m).1 (validU m).2) seven diff
          (onlyP (mem_sdiff.mp (validU m).1).1 (validU m).2) prime
    have boundT : ∏ r ∈ T, (gain r * potential r) < D * B := by
      by_cases mem : P ∈ T
      · rw [← mul_prod_erase T (fun r => gain r * potential r) mem]
        have pp : (3 : ℝ) < P := by exact_mod_cast pbig
        have h := (Rat.cast_le (K := ℝ)).mpr (continuation_le P)
        change (continuation P : ℝ) ≤ (↑((P : ℚ) / (P - 1)) : ℝ) at h
        push_cast at h
        have maxP : gain P * potential P ≤ D := by
          by_cases h23 : P = 23
          · subst P; norm_num [gain, potential] at dp ⊢; exact dp
          rw [if_neg h23] at dp
          by_cases h11 : P = 11
          · subst P
            have h11c := (Rat.cast_le (K := ℝ)).mpr (show continuation 11 ≤ (33033 / 32125 : ℚ) by dsimp only [continuation, keys, baseline]; decide +kernel)
            push_cast at h11c
            simp [gain, potential] at dp ⊢
            linarith
          rw [if_neg h11] at dp
          dsimp only [gain, potential]; rw [if_neg (by simp [h23])]
          calc
            _ ≤ ((P : ℝ) + 1) / P * (P / (P - 1)) := mul_le_mul_of_nonneg_left h (by positivity)
            _ = ((P : ℝ) + 1) / (P - 1) := div_mul_div_cancel₀ (by linarith)
            _ ≤ _ := dp
        have pos : 0 ≤ ∏ r ∈ U, (gain r * potential r) := by
          apply prod_nonneg; intro r m
          have large := (mem_filter.mp (mem_sdiff.mp (validU m).1).1).2.1
          exact mul_nonneg (by dsimp [gain]; positivity) (zero_le_one.trans (potOne large))
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right maxP pos) (mul_lt_mul_of_pos_left boundU (by linarith))
      · have same : U = T := erase_eq_of_notMem mem
        rw [← same]
        exact lt_of_lt_of_le boundU (le_mul_of_one_le_left bpos.le oneD)
    have ordBound := (unitary_terminal_bound unit rep).trans_lt boundT
    let component (q e : ℕ) : ℝ := (1 + (q : ℝ) ^ e) / (q : ℝ) ^ e
    have nz := unit.2.ne'
    have m2 : 2 ∈ n.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have sqz := ((rep z).mpr rfl).2.2
    have ez := (pz.pow_dvd_iff_le_factorization nz).mp sqz
    have mz : z ∈ n.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have pr : ∏ q ∈ n.primeFactors, (1 + (q : ℝ) ^ n.factorization q) = 2 * n := by exact_mod_cast prod_eq_two_mul unit
    have pdn : ∏ q ∈ n.primeFactors, (q : ℝ) ^ n.factorization q = n := by exact_mod_cast prod_primeFactors_pow_self nz
    have val : ∏ q ∈ n.primeFactors, component q (n.factorization q) = 2 := by
      simp only [component, prod_div_distrib, pr, pdn]; field_simp
    let enlarged := insert 3 n.primeFactors
    have split : enlarged = insert 2 (insert 3 (insert z (ordinarySet n))) := by
      ext q
      by_cases q3 : q = 3
      · subst q; simp [enlarged]
      by_cases q2 : q = 2
      · subst q; simp [enlarged, m2]
      by_cases qz : q = z
      · subst q; simp [enlarged, mz]
      simp only [enlarged, ordinarySet, mem_insert, q2, q3, qz, mem_filter, false_or, not_false_eq_true, and_true, iff_self_and]
      intro m; have := (Nat.prime_of_mem_primeFactors m).two_le; omega
    have zs : z ∉ ordinarySet n := by simp [ordinarySet]
    have ts : 3 ∉ insert z (ordinarySet n) := by simp [ordinarySet, show 3 ≠ z by omega]
    have ss : 2 ∉ insert 3 (insert z (ordinarySet n)) := by simp [ordinarySet, show 2 ≠ z by omega]
    let actual (q : ℕ) := if q = 3 then (4 / 3 : ℝ) else component q (n.factorization q)
    have val' : 2 ≤ ∏ q ∈ enlarged, actual q := by
      by_cases m : 3 ∈ n.primeFactors
      · have eq : enlarged = n.primeFactors := insert_eq_of_mem m
        rw [eq, ← val]
        apply le_of_eq
        apply prod_congr rfl
        intro q h
        by_cases q3 : q = 3
        · subst q; norm_num [actual, component, simple m (by decide) (by omega)]
        · simp [actual, q3]
      · rw [show enlarged = insert 3 n.primeFactors from rfl, prod_insert m]
        have eq : ∏ q ∈ n.primeFactors, actual q = 2 := by
          rw [← val]; apply prod_congr rfl
          intro q h; have ne : q ≠ 3 := fun eq => m (eq ▸ h); simp [actual, ne]
        rw [eq]; norm_num [actual]
    rw [split, prod_insert ss, prod_insert ts, prod_insert zs] at val'
    simp only [actual, if_neg (show 2 ≠ 3 by decide), if_pos rfl, if_neg (show z ≠ 3 by omega)] at val'
    have agree (r : ℕ) (m : r ∈ ordinarySet n) : component r (n.factorization r) = gain r := by
      obtain ⟨pf, big, diff⟩ := mem_filter.mp m
      simp [simple pf (by omega) diff, component, gain, add_comm]
    have agree' (r : ℕ) (m : r ∈ ordinarySet n) :
        (if r = 3 then (4 / 3 : ℝ) else component r (n.factorization r)) = gain r := by
      have h := (mem_filter.mp m).2.1
      rw [if_neg (by omega), agree r m]
    rw [prod_congr rfl agree'] at val'
    have upper (q e d : ℕ) (hq : 1 < q) (hh : d ≤ e) : component q e ≤ component q d := by
      have hq' : (1 : ℝ) < q := by exact_mod_cast hq
      have pw := pow_le_pow_right₀ (le_of_lt hq') hh
      dsimp [component]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith
    have b2 := upper 2 _ 10 (by decide) a
    have bz := upper z _ 2 (by omega) ez
    have pos (q e : ℕ) : 0 ≤ component q e := by dsimp [component]; positivity
    have pg : 0 ≤ ∏ r ∈ ordinarySet n, gain r := prod_nonneg (fun r _ => by dsimp [gain]; positivity)
    have total := mul_le_mul b2 (mul_le_mul_of_nonneg_left
      (mul_le_mul (bz.trans zb) ordBound.le pg (le_trans (pos z 2) zb)) (by norm_num : (0 : ℝ) ≤ 4 / 3))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (mul_nonneg (pos z _) pg)) (pos 2 10)
    have hh := val'.trans total
    norm_num [component] at hh cap ⊢ <;> linarith

  let UniqueCore (n z : ℕ) := ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z

  have simple_exp {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rep : UniqueCore n z)
      (mem : q ∈ n.primeFactors) (h2 : q ≠ 2) (hz : q ≠ z) : n.factorization q = 1 := by
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    by_contra h
    exact hz ((rep q).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

  have simple_div {n z q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rep : UniqueCore n z)
      (mem : q ∈ n.primeFactors) (h2 : q ≠ 2) (hz : q ≠ z) (cop : d.Coprime 2) (hd : d ∣ q + 1) : d ∣ n := by
    apply cop.dvd_of_dvd_mul_left
    rw [← prod_eq_two_mul hn]
    apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun i => 1 + i ^ n.factorization i) mem)
    simpa [simple_exp hn rep mem h2 hz, add_comm] using hd

  have unique_residue {n z P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : 7 ≤ z)
      (rep : UniqueCore n z) (mP : P ∈ n.primeFactors) (bP : 3 < P) (diff : P ≠ z) (modP : P % 3 = 2) :
      ∀ r ∈ n.primeFactors, 3 < r → r ≠ z → r ≠ P → r % 3 = 1 := by
    intro r mr br dr ne
    have prime := Nat.prime_of_mem_primeFactors mr
    have not3 : ¬ 3 ∣ r := fun h => (by omega : r ≠ 3) ((prime.dvd_iff_eq (by decide : 3 ≠ 1)).mp h)
    by_contra h
    let f := fun i => 1 + i ^ n.factorization i
    have one : 3 ∣ f r := by dsimp [f]; rw [simple_exp hn rep mr (by omega) dr, pow_one]; omega
    have two : 3 ∣ f P := by dsimp [f]; rw [simple_exp hn rep mP (by omega) diff, pow_one]; omega
    have both := Finset.prod_dvd_prod_of_subset {r, P} n.primeFactors f
      (by intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption)
    have d : 9 ∣ 2 * n := by
      rw [← prod_eq_two_mul hn]; apply (mul_dvd_mul one two).trans
      simpa [f, ne] using both
    have sq : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left d
    exact (by omega : 3 ≠ z) ((rep 3).mp ⟨Nat.prime_three, by decide, sq⟩)

  have upper_ratio {p : ℕ} {m : ℝ} (pm : m ≤ (p : ℝ)) (two : 2 ≤ m) :
      ((p : ℝ) + 1) / (p - 1) ≤ (m + 1) / (m - 1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith

  have core_ratio {z : ℕ} {m : ℝ} (zm : m ≤ (z : ℝ)) (pos : 0 < m) :
      (1 + (z : ℝ) ^ 2) / (z : ℝ) ^ 2 ≤ (1 + m ^ 2) / m ^ 2 := by
    have zpos : 0 < (z : ℝ) := by linarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg ((z : ℝ) - m), mul_nonneg (sub_nonneg.mpr zm) pos.le]

  have hz257 : z = 257 := by
    by_contra ne
    have hz11_43 : z = 11 ∨ z = 43 := by omega
    have bbz : boxProd z < 29 / 20 := by
      rcases hz11_43 with rfl | rfl
      · exact box_11
      · exact box_43
    have m := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 257), h257, hn.2.ne'⟩
    have res := unique_residue hn hz rep m (by decide) (Ne.symm ne) (by decide)
    apply supplier_contradiction hn zp hz rep a no5 (by decide : 3 < 257) res
      (B := (250 / 249) * (29 / 20)) (D := 258 / 256) (Z := 50 / 49) (by norm_num) (by norm_num) (by norm_num)
      (by have h := core_ratio (by exact_mod_cast hz : (7 : ℝ) ≤ z) (by norm_num); norm_num at h ⊢; exact h) (by norm_num)
    intro s
    have h := terminal_grid_upper hz (29 / 20) bbz (by norm_num) s
    norm_num at h ⊢
    exact h

  subst z
  have zp257 : Nat.Prime 257 := zp
  have source : 11 ∣ n ∧ ∀ r ∈ n.primeFactors, 3 < r → r ≠ 257 → r ≠ 11 → r % 3 = 1 := by
    have bound {P : ℕ} (bp : 41 ≤ P ∨ P = 23) (res : ∀ r ∈ n.primeFactors, 3 < r → r ≠ 257 → r ≠ P → r % 3 = 1) : False := by
      apply supplier_contradiction hn zp257 (by decide) rep a no5 (by omega : 3 < P) res
        (B := (250 / 249) * (141 / 100)) (D := (24 / 23) * (115 / 114)) (Z := 290 / 289)
        (by norm_num) (by norm_num)
        (by by_cases h : P = 23
            · simp [h]
            · rw [if_neg h, if_neg (by omega : P ≠ 11)]
              have hh : (41 : ℝ) ≤ P := by exact_mod_cast (by omega : 41 ≤ P)
              have v := upper_ratio hh (by norm_num)
              norm_num at v ⊢; linarith)
        (by norm_num) (by norm_num)
      have bb : boxProd 257 < 141 / 100 := large_core_box.trans (by norm_num)
      intro s
      have h := terminal_grid_upper (by decide : 7 ≤ 257) (141 / 100) bb (by norm_num) s
      norm_num at h ⊢
      exact h
    by_cases some : ∃ P ∈ n.primeFactors, 3 < P ∧ P ≠ 257 ∧ P % 3 = 2
    · obtain ⟨P, mem, bP, diff, modP⟩ := some
      have res := unique_residue hn (by decide) rep mem bP diff modP
      have small : P < 41 := by by_contra! h; exact bound (Or.inl h) res
      have prime := Nat.prime_of_mem_primeFactors mem
      have dv := Nat.dvd_of_mem_primeFactors mem
      have popts : P = 11 ∨ P = 17 ∨ P = 23 ∨ P = 29 := by
        interval_cases P <;> first | omega | norm_num at prime | exact (no5 dv).elim
      rcases popts with rfl | rfl | rfl | rfl
      · exact ⟨dv, res⟩
      · have h9 := simple_div hn rep mem (by decide) diff (by decide : Nat.Coprime 9 2) (by decide)
        exact ((by decide : 3 ≠ 257) ((rep 3).mp ⟨Nat.prime_three, by decide, h9⟩)).elim
      · exact (bound (Or.inr rfl) res).elim
      · exact (no5 (simple_div hn rep mem (by decide) diff (by decide : Nat.Coprime 5 2) (by decide))).elim
    · exfalso
      apply bound (P := 41) (Or.inl (by decide))
      intro r m b d _
      have prime := Nat.prime_of_mem_primeFactors m
      have nd : ¬ 3 ∣ r := fun h => (by omega : r ≠ 3) ((prime.dvd_iff_eq (by decide : 3 ≠ 1)).mp h)
      have h : r % 3 ≠ 2 := fun h => some ⟨r, m, b, d, h⟩
      omega

  apply supplier_contradiction hn zp257 (by decide) rep a no5 (by decide : 3 < 11) source.2
    (B := (250 / 249) * (133 / 100)) (D := (12 / 11) * (33033 / 32125)) (Z := 66050 / 66049)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro s
  have h := terminal_grid_upper (by decide : 7 ≤ 257) (133 / 100) large_core_box (by norm_num) s
  norm_num at h ⊢
  exact h

theorem A1Anc.rootMain : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1.H2 := by
  refine ⟨9, ?_⟩
  intro n hn z zp hz _ rep _ _ _ _ _ _ _ _ _ _ _ _ no5 t u p k data ht hthree
  by_cases small : padicValNat 2 n ≤ 9
  · exact small
  have a : 10 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  obtain ⟨opts, eq⟩ := hthree ht
  have dv257 : 257 ∣ n := eq ▸ data.2.2.2.2.1
  exact (level3_impossible hn zp hz rep a no5 opts dv257).elim

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R1.H2
  first
    | (intros; apply A1Anc.rootMain <;> assumption)
    | (obtain ⟨A, hA⟩ := A1Anc.rootMain; exact ⟨A, by intros; apply hA <;> assumption⟩)
