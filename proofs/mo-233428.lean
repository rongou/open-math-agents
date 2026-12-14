import OMAStatements.S_mo_233428
import Mathlib

open scoped BigOperators

namespace OMA.Mo233428

open OMA.S_mo_233428

private theorem split_data {d r l : ℕ} {p : (Fin l → ℕ) × (Fin l → ℕ)}
    (hp : p ∈ validSplit d r l) :
    (∀ i, 2 ≤ p.2 i ∧ p.2 i ≤ p.1 i) ∧
      (∑ i, p.1 i) = d - 2 ∧ (∑ i, p.2 i) = r + l :=
  (Finset.mem_filter.mp hp).2

private theorem split_degree {d r l : ℕ} {p : (Fin l → ℕ) × (Fin l → ℕ)}
    (hp : p ∈ validSplit d r l) (i : Fin l) : p.1 i ≤ d - 2 := by
  rw [← (split_data hp).2.1]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (p.1 j)) (Finset.mem_univ i)

private def rank (p : ℕ × ℕ) : ℕ := p.1 + p.2

private theorem split_rank {d r l : ℕ} {p : (Fin l → ℕ) × (Fin l → ℕ)}
    (hp : p ∈ validSplit d r l) (i : Fin l) :
    rank (p.1 i, p.2 i) < rank (d, r) := by
  have hd := split_degree hp i
  have hdi := (split_data hp).1 i
  have hl := i.isLt
  have hle : (∑ _j ∈ (Finset.univ.erase i), (1 : ℕ)) ≤
      ∑ j ∈ (Finset.univ.erase i), p.2 j :=
    Finset.sum_le_sum fun j _ => by have := (split_data hp).1 j; omega
  have hc : (Finset.univ.erase i).card = l - 1 := by simp
  have hle' : l - 1 ≤ ∑ j ∈ (Finset.univ.erase i), p.2 j := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, hc] using hle
  have hs := Finset.sum_erase_add (s := Finset.univ) p.2 (Finset.mem_univ i)
  rw [(split_data hp).2.2] at hs
  change p.1 i + p.2 i < d + r
  omega

private theorem rhs_congr {F G : ℕ → ℕ → ℝ} {d r : ℕ}
    (h : ∀ a b, rank (a,b) < rank (d,r) → F a b = G a b) (hr : 1 ≤ r) :
    chRecurrenceRHS F d r = chRecurrenceRHS G d r := by
  unfold chRecurrenceRHS
  rw [h d (r - 1) (by change d + (r - 1) < d + r; omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [h _ _ (split_rank hp i)]

private theorem rhs_nonneg {F : ℕ → ℕ → ℝ}
    (h : ∀ d r, 0 ≤ F d r) (d r : ℕ) : 0 ≤ chRecurrenceRHS F d r := by
  unfold chRecurrenceRHS
  refine add_nonneg (mul_nonneg (by positivity) (h _ _)) ?_
  refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun p _ => ?_
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
  exact div_nonneg (mul_nonneg (by positivity) (h _ _)) (by positivity)

private theorem rankWF : WellFounded (fun p q => rank p < rank q) :=
  (measure rank).wf

private noncomputable def build (b : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  rankWF.fix (C := fun _ => ℝ) (fun p rec =>
    if p.1 = 0 ∨ p.1 < p.2 then 0 else
    if p.2 = 0 then b p.1 else
    chRecurrenceRHS
      (fun a c => if h : rank (a,c) < rank p then rec (a,c) h else 0) p.1 p.2) p

private theorem build_eq (b : ℕ → ℝ) (d r : ℕ) :
    build b (d,r) =
      if d = 0 ∨ d < r then 0 else
      if r = 0 then b d else chRecurrenceRHS (fun a c => build b (a,c)) d r := by
  conv_lhs => unfold build; rw [WellFounded.fix_eq]
  by_cases ho : d = 0 ∨ d < r
  · simp [ho]
  by_cases hr : r = 0
  · simp [hr]
  simp only [ho, hr, if_false]
  apply rhs_congr
  · intro a c h
    rw [dif_pos h]
    rfl
  · omega

private theorem wellposed (b : ℕ → ℝ) (hb : ∀ d, 0 ≤ b d) :
    ∃! N : ℕ → ℕ → ℝ,
      SatisfiesCHRecurrence N ∧
      (∀ d, 1 ≤ d → N d 0 = b d) ∧
      (∀ d r, d = 0 ∨ d < r → N d r = 0) := by
  let F : ℕ → ℕ → ℝ := fun d r => build b (d,r)
  have he (d r : ℕ) : F d r = if d = 0 ∨ d < r then 0 else
      if r = 0 then b d else chRecurrenceRHS F d r := build_eq b d r
  have hn : ∀ p : ℕ × ℕ, 0 ≤ F p.1 p.2 := by
    intro p
    induction p using rankWF.induction with
    | h p ih =>
      rcases p with ⟨d,r⟩
      change 0 ≤ F d r
      rw [he]
      split
      · exact le_rfl
      split
      · exact hb d
      rename_i ho hr
      have hh : 1 ≤ r := by omega
      let G (a c : ℕ) := if rank (a,c) < rank (d,r) then F a c else 0
      have hG : ∀ a c, 0 ≤ G a c := by
        intro a c
        unfold G
        split
        · rename_i h
          exact ih (a,c) h
        · exact le_rfl
      rw [← rhs_congr (F := G) (G := F) (fun a c ha => if_pos ha) hh]
      exact rhs_nonneg hG d r
  refine ⟨F, ⟨⟨fun d r => hn (d,r), ?_⟩, ?_, ?_⟩, ?_⟩
  · intro d r hd hr hrd
    rw [he, if_neg (by omega), if_neg (by omega)]
  · intro d hd
    rw [he, if_neg (by omega), if_pos rfl]
  · intro d r h
    rw [he, if_pos h]
  · intro G hG
    have hu : ∀ p : ℕ × ℕ, G p.1 p.2 = F p.1 p.2 := by
      intro p
      induction p using rankWF.induction with
      | h p ih =>
        rcases p with ⟨d,r⟩
        change G d r = F d r
        rw [he]
        split
        · exact hG.2.2 _ _ (by assumption)
        split
        · rename_i ho hr
          subst r
          exact hG.2.1 _ (by omega)
        rename_i ho hr
        rw [hG.1.2 d r (by omega) (by omega) (by omega)]
        exact rhs_congr (fun a c ha => ih (a,c) ha) (by omega)
    exact funext fun d => funext fun r => hu (d,r)

private noncomputable def pairWeight (p : ℕ × ℕ) : ℝ :=
  if p.2 ≤ p.1 then 2 / (((p.1 : ℝ) + 1)^2 * ((p.1 : ℝ) + 2)) else 0

private theorem pairWeight_nonneg (p : ℕ × ℕ) : 0 ≤ pairWeight p := by
  unfold pairWeight
  split <;> positivity

private theorem pairWeight_zero : pairWeight (0,0) = 1 := by
  norm_num [pairWeight]

private theorem pairWeight_ge {a b : ℕ} (h : b ≤ a) :
    (b : ℝ) / ((a : ℝ) + 1)^4 ≤ pairWeight (a,b) := by
  rw [pairWeight, if_pos h]
  have hb : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (show b ≤ a + 1 by omega)
  calc
    _ ≤ ((a : ℝ) + 1) / ((a : ℝ) + 1)^4 :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = 1 / ((a : ℝ) + 1)^3 := by field_simp
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_nonneg (sq_nonneg ((a : ℝ) + 1)) (Nat.cast_nonneg a)]

private theorem pairWeight_sum (d : ℕ) :
    (∑ p ∈ Finset.range (d+1) ×ˢ Finset.range (d+1), pairWeight p) ≤ 2 := by
  rw [Finset.sum_product]
  have hrow (a : ℕ) (ha : a ∈ Finset.range (d+1)) :
      (∑ b ∈ Finset.range (d+1), pairWeight (a,b)) =
        2 / ((a : ℝ) + 1) - 2 / ((a : ℝ) + 2) := by
    have hfilter : ((Finset.range (d+1)).filter fun b => b ≤ a) = Finset.range (a+1) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range] at *
      omega
    simp only [pairWeight, ← Finset.sum_filter, hfilter, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  calc
    _ = ∑ a ∈ Finset.range (d+1), (2 / ((a : ℝ) + 1) - 2 / ((a : ℝ) + 2)) :=
      Finset.sum_congr rfl hrow
    _ = 2 - 2 / (((d+1 : ℕ) : ℝ) + 1) := by
      have hh (n : ℕ) : 2 / ((n : ℝ) + 2) = 2 / (((n+1 : ℕ) : ℝ) + 1) := by
        push_cast
        ring
      simp_rw [hh]
      rw [Finset.sum_range_sub']
      norm_num
    _ ≤ _ := sub_le_self _ (by positivity)

private def erasePair {l : ℕ} (j : Fin l) (p : (Fin l → ℕ) × (Fin l → ℕ))
    (i : Fin l) : ℕ × ℕ := if i = j then (0,0) else (p.1 i,p.2 i)

private theorem erasePair_inj {d r l : ℕ} (j : Fin l) :
    Set.InjOn (erasePair j) (validSplit d r l : Set ((Fin l → ℕ) × (Fin l → ℕ))) := by
  intro p hp q hq he
  have hh (i : Fin l) (hi : i ≠ j) : p.1 i = q.1 i ∧ p.2 i = q.2 i := by
    simpa [erasePair, hi] using congrFun he i
  have hs₁ : ∑ i ∈ Finset.univ.erase j, p.1 i = ∑ i ∈ Finset.univ.erase j, q.1 i :=
    Finset.sum_congr rfl fun i hi => (hh i (Finset.mem_erase.mp hi).1).1
  have hs₂ : ∑ i ∈ Finset.univ.erase j, p.2 i = ∑ i ∈ Finset.univ.erase j, q.2 i :=
    Finset.sum_congr rfl fun i hi => (hh i (Finset.mem_erase.mp hi).1).2
  have sum₁ (x : Fin l → ℕ) := Finset.sum_erase_add (s := Finset.univ) x (Finset.mem_univ j)
  have he₁ := sum₁ p.1
  have he₂ := sum₁ q.1
  have he₃ := sum₁ p.2
  have he₄ := sum₁ q.2
  rw [(split_data hp).2.1, hs₁] at he₁
  rw [(split_data hq).2.1] at he₂
  rw [(split_data hp).2.2, hs₂] at he₃
  rw [(split_data hq).2.2] at he₄
  have hj : p.1 j = q.1 j ∧ p.2 j = q.2 j := by omega
  apply Prod.ext
  · funext i
    by_cases hi : i = j
    · simpa [hi] using hj.1
    · exact (hh i hi).1
  · funext i
    by_cases hi : i = j
    · simpa [hi] using hj.2
    · exact (hh i hi).2

private theorem erasePair_sum {d r l : ℕ} (j : Fin l) :
    (∑ p ∈ validSplit d r l, ∏ i : Fin l, pairWeight (erasePair j p i)) ≤ (2 : ℝ)^l := by
  classical
  let s := Finset.range (d+1) ×ˢ Finset.range (d+1)
  have hmaps : (validSplit d r l).image (erasePair j) ⊆ Fintype.piFinset (fun _ : Fin l => s) := by
    intro f hf
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hf
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i = j
    · simp [erasePair, hi, s]
    · simpa only [erasePair, if_neg hi, s, Finset.mem_product] using
        And.intro (Fintype.mem_piFinset.mp hp'.1 i) (Fintype.mem_piFinset.mp hp'.2 i)
  calc
    _ = ∑ f ∈ (validSplit d r l).image (erasePair j), ∏ i : Fin l, pairWeight (f i) :=
      (Finset.sum_image (f := fun f => ∏ i : Fin l, pairWeight (f i))
        fun _ hp _ hq he => erasePair_inj j hp hq he).symm
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin l => s), ∏ i : Fin l, pairWeight (f i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hmaps fun f _ _ =>
        Finset.prod_nonneg fun i _ => pairWeight_nonneg (f i)
    _ = (∑ p ∈ s, pairWeight p)^l := by
      rw [Finset.sum_prod_piFinset]
      simp
    _ ≤ _ := by
      gcongr
      · exact Finset.sum_nonneg fun p _ => pairWeight_nonneg p
      · exact pairWeight_sum d

private theorem kernel_bound (d r l : ℕ) (hl : 1 ≤ l) :
    (∑ p ∈ validSplit d r l, ∏ i : Fin l, (p.2 i : ℝ) / ((p.1 i : ℝ) + 1)^4) ≤
      ((d : ℝ) * ((2 : ℝ) * l)^4 / ((d : ℝ) + 1)^4) * l * (2 : ℝ)^l := by
  classical
  let A : ℝ := (d : ℝ) * ((2 : ℝ) * l)^4 / ((d : ℝ) + 1)^4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ∑ p ∈ validSplit d r l, ∑ j : Fin l, A * ∏ i : Fin l, pairWeight (erasePair j p i) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin l)) p.1
        ⟨⟨0, hl⟩, Finset.mem_univ _⟩
      have hj' := (split_data hp).1 j
      have hd' := split_degree hp j
      have hs : d - 2 ≤ l * p.1 j := by
        rw [← (split_data hp).2.1]
        simpa [Finset.sum_const, Nat.nsmul_eq_mul] using
          (Finset.sum_le_sum fun i hi => hj i hi)
      have hbig : d + 1 ≤ 2 * l * (p.1 j + 1) := by
        calc
          _ ≤ 2 * (d - 2 + l) := by omega
          _ ≤ 2 * (l * p.1 j + l) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hs _)
          _ = _ := by ring
      have hbig' : (d : ℝ) + 1 ≤ (2 * l : ℝ) * ((p.1 j : ℝ) + 1) := by
        exact_mod_cast hbig
      have hdj : (p.2 j : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show p.2 j ≤ d by omega)
      have hpivot : (p.2 j : ℝ) / ((p.1 j : ℝ) + 1)^4 ≤ A := by
        unfold A
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        calc
          _ ≤ (d : ℝ) * ((2 * l : ℝ) * ((p.1 j : ℝ) + 1))^4 := by gcongr
          _ = _ := by ring
      apply le_trans ?_ (Finset.single_le_sum (fun k _ =>
        mul_nonneg hA (Finset.prod_nonneg fun i _ => pairWeight_nonneg _)) (Finset.mem_univ j))
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      simp only [erasePair, if_pos, pairWeight_zero, mul_one]
      rw [mul_comm A]
      refine mul_le_mul ?_ hpivot (by positivity)
        (Finset.prod_nonneg fun i _ => pairWeight_nonneg _)
      refine Finset.prod_le_prod (fun i _ => by positivity) fun i hi => ?_
      simpa only [if_neg (Finset.mem_erase.mp hi).1] using pairWeight_ge ((split_data hp).1 i).2
    _ = ∑ j : Fin l, A * ∑ p ∈ validSplit d r l, ∏ i : Fin l, pairWeight (erasePair j p i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ _j : Fin l, A * (2 : ℝ)^l :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (erasePair_sum j) hA
    _ = _ := by simp [A]; ring

private noncomputable def fac (n : ℕ) : ℝ := n.factorial

private theorem fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  positivity

private theorem fac_step {n : ℕ} (h : 1 ≤ n) : fac n = (n : ℝ) * fac (n-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp [fac, Nat.factorial_succ]

private noncomputable def major (C : ℝ) (d r : ℕ) : ℝ :=
  C^d * (4 : ℝ)^r / (1024 * ((d : ℝ) + 1)^4) * fac (d+r-1)

private theorem major_nonneg {C : ℝ} (hC : 0 ≤ C) (d r : ℕ) : 0 ≤ major C d r := by
  unfold major fac
  positivity

private theorem add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem linear_bound {N : ℕ → ℕ → ℝ} {C : ℝ} {d r : ℕ}
    (hC : 0 ≤ C) (hr : 1 ≤ r) (hd : r ≤ d)
    (ih : N d (r-1) ≤ major C d (r-1)) :
    (2 * (d-r+1 : ℕ) : ℝ) * N d (r-1) ≤ major C d r / 2 := by
  have hc : ((d-r+1 : ℕ) : ℝ) ≤ ((d+r-1 : ℕ) : ℝ) := by exact_mod_cast (show d-r+1 ≤ d+r-1 by omega)
  have he : (4 : ℝ)^r = 4^(r-1) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel hr]
    rw [pow_succ]
  calc
    _ ≤ (2 * (d-r+1 : ℕ) : ℝ) * major C d (r-1) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    _ ≤ (2 * (d+r-1 : ℕ) : ℝ) * major C d (r-1) :=
      mul_le_mul_of_nonneg_right (by gcongr) (major_nonneg hC _ _)
    _ = _ := by
      unfold major
      rw [he, fac_step (show 1 ≤ d+r-1 by omega), show d+(r-1)-1 = d+r-1-1 by omega]
      ring

private theorem level_bound {N : ℕ → ℕ → ℝ} {C : ℝ} {d r l : ℕ}
    (hn : ∀ a c, 0 ≤ N a c) (hC : 256 ≤ C) (hd : 2 ≤ d) (hr : 1 ≤ r) (hl : 1 ≤ l)
    (ih : ∀ p ∈ validSplit d r l, ∀ i, N (p.1 i) (p.2 i) ≤ major C (p.1 i) (p.2 i)) :
    (∑ p ∈ validSplit d r l,
      (1 / (symOrder d l p.1 p.2 : ℝ)) *
      (fac (d+r-2) / fac (l+2)) *
      ∏ i : Fin l, ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) / fac (p.1 i+p.2 i-1))) ≤
        (major C d r / 2) * (1/2 : ℝ)^l := by
  have hC0 : 0 ≤ C := by linarith
  let U := (1/512 : ℝ)^l * (C^(d-2) * (4 : ℝ)^(r+l))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hf (n : ℕ) : 1 ≤ fac n := by
    unfold fac
    exact_mod_cast (Nat.factorial_pos n)
  have hs (p : (Fin l → ℕ) × (Fin l → ℕ)) : (1 : ℝ) ≤ symOrder d l p.1 p.2 := by
    have hh : 0 < symOrder d l p.1 p.2 := by
      unfold symOrder
      exact Finset.prod_pos fun _ _ => Nat.factorial_pos _
    exact_mod_cast hh
  have hf' : 0 ≤ fac (d+r-2) * U := mul_nonneg (fac_pos _).le hU
  have hlpoly : ((2 : ℝ) * l)^4 * l ≤ (16 : ℝ) * (32 : ℝ)^l := by
    have hl' : (l : ℝ) ≤ (2 : ℝ)^l := by linarith [add_one_le_two_pow l]
    calc
      _ = 16 * (l : ℝ)^5 := by ring
      _ ≤ 16 * ((2 : ℝ)^l)^5 := by gcongr
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hpows : (1/512 : ℝ)^l * (4 : ℝ)^l * (2 : ℝ)^l * (32 : ℝ)^l = (1/2 : ℝ)^l := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    norm_num
  have hsmall : (16 : ℝ) * C^(d-2) ≤ C^d / 2048 := by
    have hdrop : C^(d-2) * (256 : ℝ)^2 ≤ C^d := by
      calc
        _ ≤ C^(d-2) * C^2 := by gcongr
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hd]
    norm_num at hdrop
    linarith [pow_nonneg hC0 (d-2)]
  calc
    _ ≤ ∑ p ∈ validSplit d r l, (fac (d+r-2) * U) *
        ∏ i : Fin l, (p.2 i : ℝ) / ((p.1 i : ℝ) + 1)^4 := by
      apply Finset.sum_le_sum
      intro p hp
      let F (i : Fin l) := (2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) / fac (p.1 i+p.2 i-1)
      let A (i : Fin l) := (1/512 : ℝ) * (C^(p.1 i) * (4 : ℝ)^(p.2 i))
      let B (i : Fin l) := (p.2 i : ℝ) / ((p.1 i : ℝ) + 1)^4
      have hF (i : Fin l) : 0 ≤ F i :=
        div_nonneg (mul_nonneg (by positivity) (hn _ _)) (fac_pos _).le
      have hAB (i : Fin l) : F i ≤ A i * B i := by
        calc
          _ ≤ (2 * (p.2 i : ℝ)) * major C (p.1 i) (p.2 i) / fac (p.1 i+p.2 i-1) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ih p hp i) (by positivity)) (fac_pos _).le
          _ = _ := by
            dsimp [major, A, B]
            rw [mul_div_assoc _ _ (fac _), mul_div_cancel_right₀ _ (fac_pos _).ne']
            field_simp
            ring
      have hprodA : (∏ i : Fin l, A i) = U := by
        simp only [A, U, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.prod_pow_eq_pow_sum, (split_data hp).2.1, (split_data hp).2.2]
      have hcoef₁ : 1 / (symOrder d l p.1 p.2 : ℝ) ≤ 1 :=
        (div_le_iff₀ (by linarith [hs p])).2 (by simpa using hs p)
      have hcoef₂ : fac (d+r-2) / fac (l+2) ≤ fac (d+r-2) :=
        (div_le_iff₀ (fac_pos _)).2 (le_mul_of_one_le_right (fac_pos _).le (hf _))
      change (1 / (symOrder d l p.1 p.2 : ℝ)) * (fac (d+r-2) / fac (l+2)) *
        (∏ i, F i) ≤ (fac (d+r-2) * U) * ∏ i, B i
      calc
        _ ≤ fac (d+r-2) * ∏ i, (A i * B i) := by
          refine mul_le_mul ?_ (Finset.prod_le_prod (fun i _ => hF i) fun i _ => hAB i)
            (Finset.prod_nonneg fun i _ => hF i) (fac_pos _).le
          calc
            _ ≤ 1 * fac (d+r-2) := mul_le_mul hcoef₁ hcoef₂
              (div_nonneg (fac_pos _).le (fac_pos _).le) zero_le_one
            _ = _ := one_mul _
        _ = _ := by rw [Finset.prod_mul_distrib, hprodA]; ring
    _ = (fac (d+r-2) * U) *
        ∑ p ∈ validSplit d r l, ∏ i : Fin l, (p.2 i : ℝ) / ((p.1 i : ℝ) + 1)^4 := by
      rw [Finset.mul_sum]
    _ ≤ (fac (d+r-2) * U) *
        (((d : ℝ) * ((2 : ℝ) * l)^4 / ((d : ℝ) + 1)^4) * l * (2 : ℝ)^l) :=
      mul_le_mul_of_nonneg_left (kernel_bound d r l hl) hf'
    _ = (fac (d+r-2) * U) *
        ((d : ℝ) / ((d : ℝ) + 1)^4 * (((2 : ℝ) * l)^4 * l) * (2 : ℝ)^l) := by ring
    _ ≤ (fac (d+r-2) * U) *
        ((d : ℝ) / ((d : ℝ) + 1)^4 * (16 * (32 : ℝ)^l) * (2 : ℝ)^l) := by gcongr
    _ = (16 * C^(d-2) * (4 : ℝ)^r / ((d : ℝ) + 1)^4 *
          ((d : ℝ) * fac (d+r-2))) * (1/2 : ℝ)^l := by
      unfold U
      rw [pow_add (4 : ℝ) r l]
      calc
        _ = (16 * C^(d-2) * (4 : ℝ)^r / ((d : ℝ) + 1)^4 *
              ((d : ℝ) * fac (d+r-2))) *
            ((1/512 : ℝ)^l * (4 : ℝ)^l * (2 : ℝ)^l * (32 : ℝ)^l) := by ring
        _ = _ := by rw [hpows]
    _ ≤ (16 * C^(d-2) * (4 : ℝ)^r / ((d : ℝ) + 1)^4 * fac (d+r-1)) * (1/2 : ℝ)^l := by
      rw [fac_step (show 1 ≤ d+r-1 by omega), show d+r-1-1 = d+r-2 by omega]
      gcongr <;> first | exact (fac_pos _).le | omega
    _ ≤ _ := by
      have he : major C d r / 2 =
          C^d / 2048 * (4 : ℝ)^r / ((d : ℝ) + 1)^4 * fac (d+r-1) := by
        unfold major
        field_simp
        ring
      rw [he]
      gcongr
      exact (fac_pos _).le

private theorem geom_bound (k : ℕ) :
    (∑ l ∈ Finset.Icc 1 k, (1/2 : ℝ)^l) ≤ 1 := by
  have hs : Finset.Icc 1 k ⊆ (Finset.range (k+1)).erase 0 := by
    intro l hl
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range] at *
    omega
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => (1/2 : ℝ)^l) hs
    (fun l _ _ => by positivity)
  have hg := Finset.sum_erase_add (s := Finset.range (k+1)) (fun l => (1/2 : ℝ)^l)
    (show 0 ∈ Finset.range (k+1) by simp)
  rw [geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1)] at hg
  simp only [pow_zero] at hg
  have he : ((1/2 : ℝ)^(k+1) - 1) / (1/2 - 1) = 2 - 2 * (1/2 : ℝ)^(k+1) := by ring
  rw [he] at hg
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (k+1)]

private theorem factorial_bound {N : ℕ → ℕ → ℝ} (hN : SatisfiesCHRecurrence N)
    (hB : ∃ M B : ℝ, 0 < M ∧ 0 < B ∧
      ∀ d, 1 ≤ d → N d 0 ≤ M * B^d * ((d-1).factorial : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ d r, 1 ≤ d → r ≤ d → N d r ≤ C^d * ((d+r-1).factorial : ℝ) := by
  obtain ⟨M, B, hM, hBpos, hb⟩ := hB
  let A := max 1 (1024 * M)
  let C := max 256 (16 * B * A)
  have hA : 1 ≤ A := le_max_left _ _
  have hC : 256 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := by linarith
  have hboundary (d : ℕ) (hd : 1 ≤ d) : N d 0 ≤ major C d 0 := by
    have ha : 1024*M ≤ A^d := (show 1024*M ≤ A from le_max_right 1 _).trans (by
      simpa using pow_le_pow_right₀ hA hd)
    have hdp : ((d : ℝ)+1)^4 ≤ (16 : ℝ)^d := by
      calc
        _ ≤ ((2 : ℝ)^d)^4 := by gcongr; exact add_one_le_two_pow d
        _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have hl : M * B^d ≤ C^d / (1024 * ((d : ℝ) + 1)^4) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ = (1024 * M) * B^d * ((d : ℝ) + 1)^4 := by ring
        _ ≤ A^d * B^d * (16 : ℝ)^d := by gcongr
        _ = (16 * B * A)^d := by rw [mul_pow, mul_pow]; ring
        _ ≤ C^d := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    exact (hb d hd).trans (by
      simpa [major, fac] using mul_le_mul_of_nonneg_right hl (fac_pos (d-1)).le)
  have hmajor : ∀ p : ℕ × ℕ, 1 ≤ p.1 → p.2 ≤ p.1 → N p.1 p.2 ≤ major C p.1 p.2 := by
    intro p
    induction p using rankWF.induction with
    | h p ih =>
      rcases p with ⟨d,r⟩
      intro hd hrd
      change 1 ≤ d at hd
      change r ≤ d at hrd
      change N d r ≤ major C d r
      by_cases hr : r = 0
      · subst r
        exact hboundary d hd
      have hr' : 1 ≤ r := by omega
      rw [hN.2 d r hd hr' hrd]
      unfold chRecurrenceRHS
      have hlin := linear_bound hC0 hr' hrd
        (ih (d,r-1) (by change d+(r-1) < d+r; omega) hd (by change r-1 ≤ d; omega))
      have hnon :
          (∑ l ∈ Finset.Icc 1 (min r (d-r-2)),
            ∑ p ∈ validSplit d r l,
              (1 / (symOrder d l p.1 p.2 : ℝ)) *
              (fac (d+r-2) / fac (l+2)) *
              ∏ i : Fin l, ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                fac (p.1 i+p.2 i-1))) ≤ major C d r / 2 := by
        calc
          _ ≤ ∑ l ∈ Finset.Icc 1 (min r (d-r-2)), (major C d r / 2) * (1/2 : ℝ)^l := by
            apply Finset.sum_le_sum
            intro l hl
            have hl' := Finset.mem_Icc.mp hl
            have hld := hl'.2.trans (min_le_right _ _)
            apply level_bound hN.1 hC (by omega) hr' hl'.1
            intro p hp i
            have hi := (split_data hp).1 i
            exact ih (p.1 i,p.2 i) (split_rank hp i) (by dsimp; omega) hi.2
          _ = (major C d r / 2) * (∑ l ∈ Finset.Icc 1 (min r (d-r-2)), (1/2 : ℝ)^l) := by
            rw [Finset.mul_sum]
          _ ≤ _ := by
            simpa using mul_le_mul_of_nonneg_left (geom_bound (min r (d-r-2)))
              (div_nonneg (major_nonneg hC0 d r) (by norm_num : (0 : ℝ) ≤ 2))
      exact (add_le_add hlin hnon).trans_eq (add_halves _)
  refine ⟨4*C, by linarith, fun d r hd hr => (hmajor (d,r) hd hr).trans ?_⟩
  unfold major
  change _ ≤ (4*C)^d * fac (d+r-1)
  apply mul_le_mul_of_nonneg_right _ (fac_pos _).le
  calc
    _ ≤ C^d * (4 : ℝ)^r := by
      refine div_le_self (by positivity) ?_
      have hd' : (1 : ℝ) ≤ (d : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) d]
      have hpow : (1 : ℝ) ≤ ((d : ℝ)+1)^4 := one_le_pow₀ hd'
      linarith
    _ ≤ C^d * (4 : ℝ)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr) (pow_nonneg hC0 _)
    _ = _ := by rw [mul_pow, mul_comm]

private theorem log_bound {N : ℕ → ℕ → ℝ} {C : ℝ}
    (hn : ∀ d r, 0 ≤ N d r) (hC : 1 ≤ C)
    (h : ∀ d r, 1 ≤ d → r ≤ d → N d r ≤ C^d * ((d+r-1).factorial : ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d r, 1 ≤ d → r ≤ d →
      Real.log (N d r) ≤ 2 * (d : ℝ) * Real.log (d : ℝ) + K * (d : ℝ) := by
  let K := Real.log C + 2 * Real.log 2
  have hk : 0 ≤ K := add_nonneg (Real.log_nonneg hC)
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  refine ⟨K, hk, ?_⟩
  intro d r hd hr
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by positivity
  by_cases hz : N d r = 0
  · rw [hz, Real.log_zero]
    have hlog := Real.log_nonneg hd'
    positivity
  have hfac : ((d+r-1).factorial : ℝ) ≤ (2 * (d : ℝ))^(2*d) := by
    exact_mod_cast (Nat.factorial_le (show d+r-1 ≤ 2*d by omega)).trans (Nat.factorial_le_pow (2*d))
  have hCpos : 0 < C := by linarith
  have hnpos : 0 < N d r := lt_of_le_of_ne (hn _ _) (Ne.symm hz)
  calc
    _ ≤ Real.log (C^d * (2 * (d : ℝ))^(2*d)) :=
      Real.log_le_log hnpos ((h d r hd hr).trans
        (mul_le_mul_of_nonneg_left hfac (by positivity)))
    _ = _ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hdpos.ne']
      unfold K
      push_cast
      ring

private theorem eventual_bound {N : ℕ → ℕ → ℝ} {K : ℝ}
    (h : ∀ d r, 1 ≤ d → r ≤ d →
      Real.log (N d r) ≤ 2 * (d : ℝ) * Real.log (d : ℝ) + K * (d : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 2 ≤ D ∧
      ∀ d r, D ≤ d → r ≤ d →
        Real.log (N d r) / (2 * (d : ℝ) * Real.log (d : ℝ)) ≤ 1 + ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (K / (2*ε)))
  refine ⟨max 2 n, le_max_left _ _, ?_⟩
  intro d r hd hr
  have hd₂ : 2 ≤ d := (le_max_left _ _).trans hd
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hdpos : (0 : ℝ) < d := by positivity
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd'
  have hexp : Real.exp (K / (2*ε)) ≤ (d : ℝ) := hn.trans (by
    exact_mod_cast (le_max_right 2 n).trans hd)
  have hK : K ≤ Real.log (d : ℝ) * (2*ε) :=
    (div_le_iff₀ (by positivity)).1 ((Real.le_log_iff_exp_le hdpos).2 hexp)
  apply (div_le_iff₀ (by positivity)).2
  have hm := mul_le_mul_of_nonneg_right hK hdpos.le
  exact (h d r (by omega) hr).trans (by nlinarith only [hm])

end OMA.Mo233428

theorem OMA.solution : type_of% @OMA.S_mo_233428.main := by
  refine ⟨OMA.Mo233428.wellposed, ?_⟩
  intro N hN hB
  obtain ⟨C, hC, hc⟩ := OMA.Mo233428.factorial_bound hN hB
  obtain ⟨K, hK, hk⟩ := OMA.Mo233428.log_bound hN.1 hC hc
  exact ⟨⟨C, hC, hc⟩, ⟨K, hK, hk⟩, OMA.Mo233428.eventual_bound hk⟩
