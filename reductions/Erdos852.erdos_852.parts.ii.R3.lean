import FormalConjectures.ErdosProblems.«852»

/-!
# Erdős 852(ii) via positive counts of paths skipping primes

Author: Ethan
Credit: @Ethant35

Consider prime paths with H steps, advancing one or two prime indices
per step. Every path tested skips at least one prime. Only paths with
pairwise distinct distances are counted. For each additional skip give
the path a factor 2^(-H). Let W(r,H) be the sum of these weights for
starting indices below 2^(rH).

The remaining question is whether the series of W(r,H)/H² over H
converges for every positive integer r. The term at zero is zero.
Convergence gives a length H with W(r,H) < H in every sufficiently
large dyadic interval.
A run of length 2H supplies H different starts of unit-weight paths by
merging a largest gap with a neighbour. Conversely a path with few
skips contains a long consecutive run. This gives a two-sided test
for part (ii), without treating a conjectural upper bound as known.
-/

namespace OMA.R_Erdos852_erdos_852_parts_ii_R3

open Finset Filter Erdos852
open scoped Classical Topology

/-- A local operation turning consecutive gaps into a path with one skip. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (H : ℕ), 0 < H →
    (∀ i : ℕ, i ≤ H → 0 < f i) → Set.InjOn f (Set.Iic H) →
    ∃ j : ℕ, j < H ∧ Set.InjOn (fun i : ℕ =>
      if i < j then f i else if i = j then f j + f (j+1) else f (i+1)) (Set.Iio H)

/-- A convergent positive series counting paths with at least one skip. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → Summable (fun H : ℕ =>
    (∑ n ∈ range (2^(r*H)), ∑ D ∈ (range H).powerset,
      let b := fun i : ℕ => n + i + (D.filter (· < i)).card
      let g := fun i : ℕ => Nat.nth Nat.Prime (b (i+1)) - Nat.nth Nat.Prime (b i)
      if D.Nonempty ∧ Set.InjOn g (Set.Iio H)
      then (1/2 : ℝ)^(H*(D.card-1)) else 0) / (H : ℝ)^2)

section Paths

theorem merge_maximum : H1 := by
  intro f H hH hpos hinj
  obtain ⟨a, ha, hmax⟩ := (range (H+1)).exists_max_image f (by simp)
  have ha' := mem_range.mp ha
  let j := if a < H then a else H-1
  have hj : j < H := by dsimp [j]; split <;> omega
  have large (i : ℕ) (hi : i ≤ H) : f i < f j + f (j+1) := by
    have hm := hmax i (mem_range.mpr (by omega))
    have hp := hpos j hj.le
    have hq := hpos (j+1) hj
    rcases show a = j ∨ a = j+1 by dsimp [j]; split <;> omega with hj'|hj'
    · rw [hj'] at hm
      omega
    · rw [hj'] at hm
      omega
  refine ⟨j,hj,?_⟩
  intro x hx y hy h
  change x < H at hx
  change y < H at hy
  have same (u v : ℕ) (hu : u ≤ H) (hv : v ≤ H) (he : f u = f v) : u = v :=
    hinj hu hv he
  have h1 := large x hx.le
  have h2 := large (x+1) hx
  have h3 := large y hy.le
  have h4 := large (y+1) hy
  dsimp only at h
  split_ifs at h <;> first | omega | (have := same _ _ (by omega) (by omega) h; omega)

/-- Consecutive prime indices always have positive distance. -/
lemma gap_positive (n : ℕ) : 0 < primeGap n :=
  Nat.sub_pos_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n))

lemma pair_distance (n : ℕ) :
    Nat.nth Nat.Prime (n+2) - Nat.nth Nat.Prime n = primeGap n + primeGap (n+1) := by
  have ha := gap_positive n
  have hb := gap_positive (n+1)
  rw [show n + 2 = n + 1 + 1 by omega]
  unfold primeGap at *
  omega

lemma singleton_path (n j : ℕ) :
    let b := fun i : ℕ => n + i + (({j} : Finset ℕ).filter (· < i)).card
    (fun i : ℕ => Nat.nth Nat.Prime (b (i+1)) - Nat.nth Nat.Prime (b i)) =
      (fun i : ℕ => if i < j then primeGap (n+i)
        else if i = j then primeGap (n+j) + primeGap (n+(j+1))
        else primeGap (n+(i+1))) := by
  intro b
  have hb (k : ℕ) : b k = if j < k then n + k + 1 else n + k := by
    dsimp only [b]
    by_cases h : j < k <;> simp [Finset.filter_singleton, h]
  funext i
  rw [hb, hb]
  rcases lt_trichotomy i j with hl | he | hg
  · rw [if_pos hl, if_neg (show ¬ j < i+1 by omega), if_neg (by omega : ¬ j < i)]
    simp only [primeGap, Nat.add_assoc]
  · subst i
    rw [if_neg (by omega : ¬ j < j), if_pos (show j < j+1 by omega), if_pos rfl]
    rw [if_neg (lt_irrefl j), ← Nat.add_assoc n j 1]
    exact pair_distance (n+j)
  · rw [if_neg (by omega : ¬ i < j), if_neg (by omega : i ≠ j), if_pos hg,
      if_pos (by omega : j < i+1)]
    rw [← Nat.add_assoc n i 1]
    rfl

lemma unit_path (hmerge : H1) {n H : ℕ} (hh : 0 < H) (h : DistinctGapRun n (H+1)) :
    1 ≤ ∑ D ∈ (range H).powerset,
      let b := fun i : ℕ => n + i + (D.filter (· < i)).card
      let g := fun i : ℕ => Nat.nth Nat.Prime (b (i+1)) - Nat.nth Nat.Prime (b i)
      if D.Nonempty ∧ Set.InjOn g (Set.Iio H)
      then (1/2 : ℝ)^(H*(D.card-1)) else 0 := by
  have hinj : Set.InjOn (fun i : ℕ => primeGap (n+i)) (Set.Iic H) := by
    intro x hx y hy he
    have hx' : x ≤ H := hx
    have hy' : y ≤ H := hy
    exact Nat.add_left_cancel (h (show n+x ∈ Set.Ico n (n+(H+1)) from ⟨by omega,by omega⟩)
      (show n+y ∈ Set.Ico n (n+(H+1)) from ⟨by omega,by omega⟩) he)
  obtain ⟨j,hj,hgood⟩ := hmerge _ H hh (fun i _ => gap_positive (n+i)) hinj
  have hm : ({j} : Finset ℕ) ∈ (range H).powerset := by simpa using hj
  refine le_trans ?_ (Finset.single_le_sum (fun D _ => by dsimp only; split <;> positivity) hm)
  dsimp only
  rw [singleton_path n j, if_pos ⟨singleton_nonempty j, hgood⟩]
  simp

/-- Each of the first H shifts supplies a separate counted start. -/
theorem path_mass_lower (hmerge : H1) {r n H : ℕ} (hh : 0 < H)
    (hn : n + H ≤ 2^(r*H)) (h : DistinctGapRun n (2*H)) :
    (H : ℝ) ≤ ∑ a ∈ range (2^(r*H)), ∑ D ∈ (range H).powerset,
      let b := fun i : ℕ => a + i + (D.filter (· < i)).card
      let g := fun i : ℕ => Nat.nth Nat.Prime (b (i+1)) - Nat.nth Nat.Prime (b i)
      if D.Nonempty ∧ Set.InjOn g (Set.Iio H)
      then (1/2 : ℝ)^(H*(D.card-1)) else 0 := by
  have sub : Ico n (n+H) ⊆ range (2^(r*H)) :=
    fun _ ha => mem_range.mpr ((mem_Ico.mp ha).2.trans_le hn)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => sum_nonneg (fun _ _ => by dsimp only; split <;> positivity)))
  have hc : (H : ℝ) = ∑ _a ∈ Ico n (n+H), (1 : ℝ) := by simp
  rw [hc]
  apply sum_le_sum
  intro a ha
  obtain ⟨ha1,ha2⟩ := mem_Ico.mp ha
  apply unit_path hmerge hh
  apply Set.InjOn.mono _ h
  intro i hi
  simp only [Set.mem_Ico] at hi ⊢
  omega

/-- A convergent series with these denominators gives at least one good
length in every sufficiently large dyadic interval. -/
lemma good_scale (f : ℕ → ℝ) (hs : Summable (fun H => f H / (H : ℝ)^2)) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ H : ℕ, k ≤ H ∧ H < 2*k ∧ f H < H := by
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hs (1/2) (by norm_num)
  refine ⟨S.sup id + 1, ?_⟩
  intro k hk
  have hk0 : 0 < k := by omega
  have hd : Disjoint (Ico k (2*k)) S := by
    refine disjoint_left.mpr ?_
    intro i hi hsi
    have hi' := (mem_Ico.mp hi).1
    have hle : i ≤ S.sup id := Finset.le_sup (f := id) hsi
    omega
  by_contra! hbad
  have htail := hS (Ico k (2*k)) hd
  rw [Real.norm_eq_abs] at htail
  apply htail.not_ge
  refine le_trans ?_ (le_abs_self _)
  calc
    (1/2 : ℝ) = ∑ _H ∈ Ico k (2*k), 1 / (2*(k : ℝ)) := by
      rw [sum_const, Nat.card_Ico, show 2*k-k = k by omega, nsmul_eq_mul]
      have hk' : (k : ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := by
      refine sum_le_sum fun H hH => ?_
      obtain ⟨hl,hu⟩ := mem_Ico.mp hH
      have hp : 0 < H := by omega
      have hu' : (H : ℝ) ≤ 2*k := by exact_mod_cast hu.le
      have hp' : (0 : ℝ) < H := by positivity
      calc
        1 / (2*(k : ℝ)) ≤ 1 / H := one_div_le_one_div_of_le hp' hu'
        _ = (H : ℝ) / H^2 := by field_simp
        _ ≤ f H / (H : ℝ)^2 := div_le_div_of_nonneg_right (hbad H hl hu) (sq_nonneg _)

lemma scale_cutoff (hmerge : H1) (r : ℕ)
    (hscale : ∀ r : ℕ, 0 < r → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ H : ℕ, k ≤ H ∧ H < 2*k ∧
        (∑ n ∈ range (2^(r*H)), ∑ D ∈ (range H).powerset,
      let b := fun i : ℕ => n + i + (D.filter (· < i)).card
      let g := fun i : ℕ => Nat.nth Nat.Prime (b (i+1)) - Nat.nth Nat.Prime (b i)
      if D.Nonempty ∧ Set.InjOn g (Set.Iio H)
      then (1/2 : ℝ)^(H*(D.card-1)) else 0) < H) :
    ∃ K : ℕ, ∀ H : ℕ, K ≤ H → ∀ n : ℕ, n < 2^(r*H) → ¬ DistinctGapRun n H := by
  obtain ⟨K,hK⟩ := hscale (7*r+1) (by omega)
  refine ⟨4*K+4, ?_⟩
  intro H hH n hn hr
  let k := H/4
  have hk : K ≤ k := by dsimp [k]; omega
  obtain ⟨t,ht1,ht2,htmass⟩ := hK k hk
  have ht : 0 < t := by dsimp [k] at *; omega
  have hlo : 2*t ≤ H := by dsimp [k] at *; omega
  have hhi : H ≤ 7*t := by dsimp [k] at *; omega
  have hn' : n+t ≤ 2^((7*r+1)*t) := by
    have hbase : n ≤ 2^(7*r*t) := by
      refine hn.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
      rw [show 7*r*t = r*(7*t) by ring]
      exact Nat.mul_le_mul_left r hhi
    rw [add_mul, one_mul, pow_add]
    have hpos : 0 < 2^(7*r*t) := by positivity
    calc
      _ ≤ 2^(7*r*t) + 2^(7*r*t)*t :=
        Nat.add_le_add hbase (Nat.le_mul_of_pos_left t hpos)
      _ = 2^(7*r*t)*(t+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  have hshort : DistinctGapRun n (2*t) := by
    apply Set.InjOn.mono _ hr
    intro i hi
    simp only [Set.mem_Ico] at hi ⊢
    omega
  exact htmass.not_ge (path_mass_lower hmerge ht hn' hshort)

lemma exponential_cutoff (hmerge : H1) (hw : H2) (r : ℕ) :
    ∃ K : ℕ, ∀ H : ℕ, K ≤ H → ∀ n : ℕ, n < 2^(r*H) → ¬ DistinctGapRun n H := by
  exact scale_cutoff hmerge r (fun j hj => good_scale _ (hw j hj))

/-- Convert exponential starting-index cutoffs to the real-variable
little-o formulation, and conversely. -/
lemma exponential_iff :
    (∀ r : ℕ, ∃ K : ℕ, ∀ H : ℕ, K ≤ H → ∀ n : ℕ, n < 2^(r*H) → ¬ DistinctGapRun n H) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) < x →
      ∀ H : ℕ, DistinctGapRun n H → (H : ℝ) ≤ ε * Real.log x) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hd ε he
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / (ε * Real.log 2))
    obtain ⟨K,hK⟩ := hd r
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((K : ℝ) / ε))] with x hx hx'
    intro n hn H hh
    by_contra! h
    have hk : K ≤ H := by
      have hl : (K : ℝ) ≤ Real.log x * ε := (div_le_iff₀ he).mp hx'
      rw [mul_comm] at hl
      exact_mod_cast hl.trans h.le
    refine hK H hk n ?_ hh
    have hlog : Real.log x < Real.log ((2 : ℝ)^(r*H)) := by
      rw [Real.log_pow, Nat.cast_mul]
      apply lt_of_mul_lt_mul_left _ he.le
      have hmul := (div_lt_iff₀ (by positivity : 0 < ε * Real.log 2)).mp hr
      have ht := mul_le_mul_of_nonneg_right hmul.le (show (0 : ℝ) ≤ H by positivity)
      exact h.trans_le (by nlinarith)
    have hx2 := (Real.log_lt_log_iff (by linarith) (by positivity)).mp hlog
    exact_mod_cast hn.trans hx2
  · intro h r
    let c := (r+2 : ℝ) * Real.log 2
    have hc : 0 < c := by dsimp [c]; positivity
    obtain ⟨X,hX⟩ := eventually_atTop.mp (h (1/c) (by positivity))
    obtain ⟨K,hK⟩ := exists_nat_gt X
    refine ⟨K+1, ?_⟩
    intro H hH n hn hrun
    have hp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hx : X ≤ (2 : ℝ)^((r+1)*H) := by
      refine hK.le.trans ?_
      have hl : K ≤ 2^((r+1)*H) := by
        have := Nat.lt_two_pow_self (n := (r+1)*H)
        have hle : H ≤ (r+1)*H := Nat.le_mul_of_pos_left H (by omega)
        omega
      exact_mod_cast hl
    have hnu : (n : ℝ) < (2 : ℝ)^((r+1)*H) := by
      exact_mod_cast hn.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.mul_le_mul_right H (Nat.le_succ r)))
    have hf := hX _ hx n hnu H hrun
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, one_div, le_inv_mul_iff₀ hc] at hf
    dsimp [c] at hf
    nlinarith [mul_pos hp h2]

/-- Among k disjoint blocks of length t at least one is untouched if
fewer than k steps are marked. -/
lemma empty_chunk (D : Finset ℕ) {k t : ℕ} (ht : 0 < t) (hk : D.card < k) :
    ∃ j : ℕ, j < k ∧ ∀ i : ℕ, i < t → j*t+i ∉ D := by
  by_contra! h
  have sub : range k ⊆ D.image (· / t) := by
    intro j hj
    obtain ⟨i,hi,hd⟩ := h j (mem_range.mp hj)
    refine mem_image.mpr ⟨_, hd, ?_⟩
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul ht, Nat.succ_mul]
      omega
    exact (Nat.le_div_iff_mul_le ht).mpr (Nat.le_add_right _ _)
  have he := (card_le_card sub).trans card_image_le
  rw [card_range] at he
  exact hk.not_ge he

/-- A path on which the jumps are all distinct yields an ordinary run
on any block without skips. -/
lemma consecutive_chunk (D : Finset ℕ) {n a t H : ℕ}
    (hspan : a+t ≤ H) (hclean : ∀ i : ℕ, i < t → a+i ∉ D) :
    let b := fun i : ℕ => n + i + (D.filter (· < i)).card
    let g := fun i : ℕ => Nat.nth Nat.Prime (b (i+1)) - Nat.nth Nat.Prime (b i)
    Set.InjOn g (Set.Iio H) → DistinctGapRun (b a) t := by
  intro b g hg
  have hi (i : ℕ) (hit : i ≤ t) : b (a+i) = b a+i := by
    have hE : D.filter (· < a+i) = D.filter (· < a) := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hx,hx'⟩
        refine ⟨hx, ?_⟩
        by_contra! hxa
        have := hclean (x-a) (by omega)
        rw [Nat.add_sub_of_le hxa] at this
        exact this hx
      · exact fun ⟨hx,hx'⟩ => ⟨hx,by omega⟩
    dsimp only [b]
    rw [hE]
    omega
  have hgap (i : ℕ) (hit : i < t) : g (a+i) = primeGap (b a+i) := by
    dsimp only [g, primeGap]
    rw [Nat.add_assoc a i 1, hi (i+1) hit, hi i hit.le, Nat.add_assoc (b a) i 1]
  intro x hx y hy he
  simp only [Set.mem_Ico] at hx hy
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hy.1
  have hit : i < t := by omega
  have hjt : j < t := by omega
  rw [← hgap i hit, ← hgap j hjt] at he
  have hij := hg (show a+i ∈ Set.Iio H from by change a+i < H; omega)
    (show a+j ∈ Set.Iio H from by change a+j < H; omega) he
  omega

lemma start_bound {r n H a k t : ℕ} (hr : 0 < r) (hh : 0 < H)
    (hk : 0 < k) (ht : 0 < t) (ht' : t = H/k)
    (hn : n < 2^(r*H)) (ha : a ≤ 2*H) :
    n + a < 2^(((r+2)*(2*k))*t) := by
  have hlo : H < 2^(r*H) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_mul_of_pos_left H hr))
  have hup : H ≤ 2*k*t := by
    have hdiv := Nat.lt_mul_div_succ H hk
    rw [← ht'] at hdiv
    exact hdiv.le.trans (by nlinarith)
  calc
    _ < 2^(r*H) * 2^2 := by omega
    _ = 2^(r*H+2) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [mul_assoc, add_mul]
      have := Nat.mul_le_mul_left r hup
      omega

/-- If the little-o bound holds, the weighted counts decay faster than
every fixed geometric rate. -/
theorem path_mass_upper
    (hd : ∀ r : ℕ, ∃ K : ℕ, ∀ H : ℕ, K ≤ H → ∀ n : ℕ, n < 2^(r*H) → ¬ DistinctGapRun n H)
    (r L : ℕ) (hr : 0 < r) :
    ∃ J : ℕ, ∀ H : ℕ, J ≤ H →
    (∑ n ∈ range (2^(r*H)), ∑ D ∈ (range H).powerset,
      let b := fun i : ℕ => n + i + (D.filter (· < i)).card
      let g := fun i : ℕ => Nat.nth Nat.Prime (b (i+1)) - Nat.nth Nat.Prime (b i)
      if D.Nonempty ∧ Set.InjOn g (Set.Iio H)
      then (1/2 : ℝ)^(H*(D.card-1)) else 0) ≤ (1/2 : ℝ)^(L*H) := by
  let k := r+L+2
  have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨K,hK⟩ := hd ((r+2)*(2*k))
  refine ⟨(K+1)*k, ?_⟩
  intro H hH
  let t := H/k
  have htk : K+1 ≤ t := (Nat.le_div_iff_mul_le hk).mpr hH
  have ht : 0 < t := by omega
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hmul : k*t ≤ H := by rw [mul_comm]; exact Nat.div_mul_le_self H k
  let c := (1/2 : ℝ)^(H*(r+L+1))
  calc
    _ ≤ ∑ _n ∈ range (2^(r*H)), ∑ _D ∈ (range H).powerset, c := by
      refine sum_le_sum fun n hn => sum_le_sum fun D hD => ?_
      dsimp only
      split_ifs with hg
      · apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        apply Nat.mul_le_mul_left H
        by_contra! hsmall
        have hdlt : D.card < k := by dsimp [k]; omega
        obtain ⟨j,hj,hclean⟩ := empty_chunk D ht hdlt
        have hspan : j*t+t ≤ H := by
          rw [← Nat.succ_mul]
          exact (Nat.mul_le_mul_right _ hj).trans hmul
        have hrun := consecutive_chunk D (n := n) hspan hclean hg.2
        have hsize : (D.filter (· < j*t)).card ≤ H := by
          exact (card_filter_le _ _).trans ((card_le_card (mem_powerset.mp hD)).trans_eq (card_range H))
        have hstart : n + j*t + (D.filter (· < j*t)).card < 2^(((r+2)*(2*k))*t) := by
          rw [Nat.add_assoc]
          exact start_bound hr hh hk ht rfl (mem_range.mp hn) (by omega)
        exact hK t (by omega) _ hstart hrun
      · dsimp [c]
        positivity
    _ = _ := by
      dsimp only [c]
      simp only [sum_const, card_range, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← pow_add,
        show H*(r+L+1) = (r*H+H) + L*H by ring, pow_add (1/2 : ℝ), ← mul_assoc,
        ← mul_pow, show (2 : ℝ)*(1/2) = 1 by norm_num, one_pow, one_mul]

lemma geometric_mass (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ∃ J : ℕ, ∀ H : ℕ, J ≤ H → f H ≤ (1/2 : ℝ)^(1*H)) :
    Summable (fun H => f H / (H : ℝ)^2) := by
  obtain ⟨J,hJ⟩ := h
  apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (J+1)] with H hH
  have hp : 1 ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hf H) (sq_nonneg _))]
  refine (div_le_self (hf H) (one_le_pow₀ hp)).trans ?_
  simpa only [one_mul] using hJ H (by omega)

/-- The summability criterion is both necessary and sufficient. -/
theorem series_iff : H2 ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) < x →
      ∀ H : ℕ, DistinctGapRun n H → (H : ℝ) ≤ ε * Real.log x) := by
  constructor
  · exact fun hw => exponential_iff.mp (exponential_cutoff merge_maximum hw)
  intro h r hr
  apply geometric_mass _ _ (path_mass_upper (exponential_iff.mpr h) r 1 hr)
  intro H
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by dsimp only; split <;> positivity

/-- A lower bound at even a single exponential rate along a subsequence
would force much larger values on whole dyadic intervals, possibly at a
different cutoff. Either condition refutes the little-o statement. -/
theorem mass_dichotomy :
    let W := fun r H : ℕ =>
      (∑ n ∈ range (2^(r*H)), ∑ D ∈ (range H).powerset,
      let b := fun i : ℕ => n + i + (D.filter (· < i)).card
      let g := fun i : ℕ => Nat.nth Nat.Prime (b (i+1)) - Nat.nth Nat.Prime (b i)
      if D.Nonempty ∧ Set.InjOn g (Set.Iio H)
      then (1/2 : ℝ)^(H*(D.card-1)) else 0)
    ((∃ r L : ℕ, 0 < r ∧ ∀ K : ℕ, ∃ H : ℕ, K ≤ H ∧ (1/2 : ℝ)^(L*H) < W r H) ↔
      (¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) < x →
        ∀ H : ℕ, DistinctGapRun n H → (H : ℝ) ≤ ε * Real.log x))) ∧
    ((¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) < x →
        ∀ H : ℕ, DistinctGapRun n H → (H : ℝ) ≤ ε * Real.log x)) ↔
      ∃ r : ℕ, 0 < r ∧ ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ H : ℕ, k ≤ H → H < 2*k → (H : ℝ) ≤ W r H) := by
  intro W
  constructor
  · constructor
    · rintro ⟨r,L,hr,hf⟩ h
      obtain ⟨J,hJ⟩ := path_mass_upper (exponential_iff.mpr h) r L hr
      obtain ⟨H,hH,hl⟩ := hf J
      exact hl.not_ge (hJ H hH)
    · intro hn
      by_contra! hb
      apply hn
      apply series_iff.mp
      intro r hr
      apply geometric_mass (W r) _ (hb r 1 hr)
      intro H
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by dsimp only; split <;> positivity
  · constructor
    · intro hn
      by_contra! hb
      exact hn (exponential_iff.mp (fun r => scale_cutoff merge_maximum r hb))
    · rintro ⟨r,hr,hf⟩ h
      obtain ⟨J,hJ⟩ := path_mass_upper (exponential_iff.mpr h) r 0 hr
      obtain ⟨k,hk,hl⟩ := hf (J+2)
      have hle := (hl k le_rfl (by omega)).trans (hJ k (by omega))
      rw [zero_mul, pow_zero] at hle
      exact (show (1 : ℝ) < k by exact_mod_cast (show 1 < k by omega)).not_ge hle

end Paths

theorem main : H1 → H2 → type_of% @Erdos852.erdos_852.parts.ii := by
  intro hmerge hw
  exact exponential_iff.mp (exponential_cutoff hmerge hw)

end OMA.R_Erdos852_erdos_852_parts_ii_R3
