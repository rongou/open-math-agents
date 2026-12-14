import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R2_H1_R1

/-!
# Proof of Erdos396.erdos_396.R4.H2.R3.H2.R2.H1.R1.H2

We combine two elementary density-zero bounds on `m < X + N`:
1. For any fixed prime `p` and `K ≥ 1`, the set of `m < M` with
   `m.centralBinom.factorization p < m.factorization p` has density at most `1 / K` for all
   sufficiently large `M` (splitting at `p ^ r ∣ m` vs. fewer than `r` high base-`p` digits
   via Legendre's formula and disjoint digit blocks).
2. For primes `p > P₀`, the set of `0 < m < M` divisible by `p ^ 2` has size at most
   `M / P₀ + Nat.sqrt M` via the telescoping bound `∑_{p > P₀} 1 / p ^ 2 ≤ 1 / P₀`.
Pulling back along `a ↦ a + i + 1` for each `i < N` and summing gives `D * B.card ≤ X`.
-/

open Finset
open scoped Classical

lemma card_range_modEq_le (N q r : ℕ) :
    ((Finset.range N).filter (fun x => x % q = r)).card ≤ N / q + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · aesop
  · let f : ℕ → ℕ := fun x => x / q
    have hinj : Set.InjOn f (((Finset.range N).filter (fun x => x % q = r)) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      dsimp only [f] at hab
      rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hab, ha', hb']
    have hsub : ((Finset.range N).filter (fun x => x % q = r)).image f ⊆ Finset.range (N / q + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxN : x < N := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hxN)))
    calc ((Finset.range N).filter (fun x => x % q = r)).card
        = (((Finset.range N).filter (fun x => x % q = r)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N / q + 1)).card := Finset.card_le_card hsub
      _ = N / q + 1 := Finset.card_range _

lemma card_high_digits_le_centralBinom_val (p x R : ℕ) (hp : p.Prime) :
    ((Finset.range R).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card ≤
      x.centralBinom.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_eq : x.centralBinom * (x.factorial * x.factorial) = (2 * x).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show x ≤ 2 * x by omega)
    rw [show 2 * x - x = x by omega] at h
    simpa [Nat.centralBinom, mul_assoc] using h
  have hval_eq : padicValNat p (2 * x).factorial =
      x.centralBinom.factorization p + 2 * padicValNat p x.factorial := by
    have hcb0 : x.centralBinom ≠ 0 := Nat.centralBinom_ne_zero x
    have hf0 : x.factorial ≠ 0 := Nat.factorial_ne_zero x
    rw [← hcb_eq, padicValNat.mul hcb0 (mul_ne_zero hf0 hf0), padicValNat.mul hf0 hf0,
      Nat.factorization_def _ hp]
    ring
  let b : ℕ := max (Nat.log p (2 * x) + 1) (R + 1)
  have h2x_lt : Nat.log p (2 * x) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hx_lt : Nat.log p x < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) h2x_lt
  have hleg2x : padicValNat p (2 * x).factorial = ∑ j ∈ Finset.Ico 1 b, (2 * x) / p ^ j :=
    padicValNat_factorial h2x_lt
  have hlegx : padicValNat p x.factorial = ∑ j ∈ Finset.Ico 1 b, x / p ^ j :=
    padicValNat_factorial hx_lt
  have hdiff_sum : x.centralBinom.factorization p =
      ∑ j ∈ Finset.Ico 1 b, ((2 * x) / p ^ j - 2 * (x / p ^ j)) := by
    have hle : ∀ j ∈ Finset.Ico 1 b, 2 * (x / p ^ j) ≤ (2 * x) / p ^ j := by
      intro j _
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos j)]
      have := Nat.div_mul_le_self x (p ^ j)
      grind
    have hadd : (∑ j ∈ Finset.Ico 1 b, ((2 * x) / p ^ j - 2 * (x / p ^ j))) +
        ∑ j ∈ Finset.Ico 1 b, 2 * (x / p ^ j) = ∑ j ∈ Finset.Ico 1 b, (2 * x) / p ^ j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hle j hj)
    rw [← Finset.mul_sum, ← hlegx, ← hleg2x] at hadd
    omega
  rw [hdiff_sum]
  let S := (Finset.range R).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))
  have hS_img : S.image (· + 1) ⊆ Finset.Ico 1 b := by grind
  have hterm_ge1 : ∀ s ∈ S, 1 ≤ (2 * x) / p ^ (s + 1) - 2 * (x / p ^ (s + 1)) := by
    intro s hs
    have hdig : p ≤ 2 * ((x / p ^ s) % p) := (Finset.mem_filter.mp hs).2
    have hdiv_step : x / p ^ s = p * (x / p ^ (s + 1)) + (x / p ^ s) % p := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod (x / p ^ s) p).symm
    have hmul_ps : p ^ s * (x / p ^ s) ≤ x := Nat.mul_div_le x (p ^ s)
    have h2x_ge : p ^ (s + 1) * (2 * (x / p ^ (s + 1)) + 1) ≤ 2 * x := by
      calc p ^ (s + 1) * (2 * (x / p ^ (s + 1)) + 1)
          = p ^ s * (2 * (p * (x / p ^ (s + 1))) + p) := by rw [pow_succ]; ring
        _ ≤ p ^ s * (2 * (p * (x / p ^ (s + 1)) + (x / p ^ s) % p)) := by
            apply Nat.mul_le_mul_left
            omega
        _ = 2 * (p ^ s * (x / p ^ s)) := by grind
        _ ≤ 2 * x := Nat.mul_le_mul_left 2 hmul_ps
    have hge : 2 * (x / p ^ (s + 1)) + 1 ≤ (2 * x) / p ^ (s + 1) :=
      (Nat.le_div_iff_mul_le (pow_pos hp.pos (s + 1))).mpr (by rw [mul_comm]; exact h2x_ge)
    omega
  calc S.card = (S.image (· + 1)).card :=
        (Finset.card_image_of_injective S Nat.succ_injective).symm
    _ = ∑ _j ∈ S.image (· + 1), 1 := by simp
    _ ≤ ∑ j ∈ S.image (· + 1), ((2 * x) / p ^ j - 2 * (x / p ^ j)) := by
        apply Finset.sum_le_sum
        grind
    _ ≤ ∑ j ∈ Finset.Ico 1 b, ((2 * x) / p ^ j - 2 * (x / p ^ j)) :=
        Finset.sum_le_sum_of_subset hS_img

lemma low_digits_card_le (p D : ℕ) (hp : 2 ≤ p) :
    ((Finset.range (p ^ D)).filter (fun y => ∀ t < D, 2 * ((y / p ^ t) % p) < p)).card ≤
      ((p + 1) / 2) ^ D := by
  induction D with
  | zero =>
    have hsub : (Finset.range (p ^ 0)).filter (fun y => ∀ t < 0, 2 * ((y / p ^ t) % p) < p) ⊆ {0} := by simp
    refine (Finset.card_le_card (t := {0}) ?_).trans (by simp)
    convert hsub
  | succ D ih =>
    let S1 := (Finset.range (p ^ (D + 1))).filter (fun y => ∀ t < D + 1, 2 * ((y / p ^ t) % p) < p)
    let S0 := (Finset.range (p ^ D)).filter (fun y => ∀ t < D, 2 * ((y / p ^ t) % p) < p)
    let f : ℕ → ℕ × ℕ := fun y => (y / p ^ D, y % p ^ D)
    have hinj : Set.InjOn f (S1 : Set ℕ) := by
      intro a _ b _ hab
      dsimp only [f] at hab
      have h1 : a / p ^ D = b / p ^ D := congrArg Prod.fst hab
      have h2 : a % p ^ D = b % p ^ D := congrArg Prod.snd hab
      rw [← Nat.div_add_mod a (p ^ D), ← Nat.div_add_mod b (p ^ D), h1, h2]
    have hmaps : S1.image f ⊆ Finset.range ((p + 1) / 2) ×ˢ S0 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      simp only [S1, Finset.mem_filter] at hy
      rcases hy with ⟨hylt, hydig⟩
      have hylt' : y < p ^ (D + 1) := Finset.mem_range.mp hylt
      have htop_lt : y / p ^ D < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) D)]
        grind
      have htop_dig := hydig D (Nat.lt_succ_self D)
      rw [Nat.mod_eq_of_lt htop_lt] at htop_dig
      dsimp only [f]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [S0, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt y (pow_pos (by omega) D)), ?_⟩
      intro t ht
      have hpow : p ^ D = p ^ t * (p * p ^ (D - 1 - t)) := by
        have h : D = t + (1 + (D - 1 - t)) := by omega
        grind
      have hdiv : y / p ^ t = p * (p ^ (D - 1 - t) * (y / p ^ D)) + (y % p ^ D) / p ^ t := by
        have h1 : y = p ^ t * (p * (p ^ (D - 1 - t) * (y / p ^ D))) + y % p ^ D := by
          calc y = p ^ D * (y / p ^ D) + y % p ^ D := (Nat.div_add_mod y _).symm
            _ = p ^ t * (p * (p ^ (D - 1 - t) * (y / p ^ D))) + y % p ^ D := by rw [hpow]; ring
        conv_lhs => rw [h1]
        rw [Nat.mul_add_div (pow_pos (by omega) t)]
      have hmod_eq : ((y % p ^ D) / p ^ t) % p = (y / p ^ t) % p := by aesop
      grind
    calc S1.card = (S1.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((p + 1) / 2) ×ˢ S0).card := Finset.card_le_card hmaps
      _ = ((p + 1) / 2) * S0.card := by simp
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ D := Nat.mul_le_mul_left _ ih
      _ = ((p + 1) / 2) ^ (D + 1) := by rw [pow_succ']

lemma single_prime_val_density (p K : ℕ) (hp : p.Prime) (hK : 1 ≤ K) :
    ∃ A : ℕ, ∀ M > A,
      K * ((Finset.range M).filter (fun m =>
        m.centralBinom.factorization p < m.factorization p)).card ≤ M := by
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  let r : ℕ := 4 * K
  have hpr_ge : 4 * K ≤ p ^ r := by
    calc 4 * K = r := rfl
      _ ≤ 2 ^ r := le_of_lt Nat.lt_two_pow_self
      _ ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (4 * (K : ℝ) * ((r + 1 : ℕ) : ℝ)) by positivity)
    (show (2 / 3 : ℝ) < 1 by norm_num)
  have hD_bound : 4 * (K : ℝ) * ((r + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ D ≤ 1 := by
    have h1 := (lt_div_iff₀' (show (0 : ℝ) < 4 * (K : ℝ) * ((r + 1 : ℕ) : ℝ) by positivity)).mp hD
    grind
  let A_const : ℕ := 4 * K * (1 + r * p ^ (r * D))
  refine ⟨A_const, fun M hM => ?_⟩
  let Bad := (Finset.range M).filter (fun m => m.centralBinom.factorization p < m.factorization p)
  let BadHi := (Finset.range M).filter (fun m => p ^ r ∣ m)
  let BadBlock : ℕ → Finset ℕ := fun b =>
    (Finset.range M).filter (fun m => ∀ t < D, 2 * ((m / p ^ (b * D + t)) % p) < p)
  let BadLo := (Finset.range r).biUnion BadBlock
  have hBad_sub : Bad ⊆ BadHi ∪ BadLo := by
    intro m hm
    simp only [Bad, Finset.mem_filter] at hm
    rcases hm with ⟨hmM, hlt⟩
    have hm_ne0 : m ≠ 0 := by aesop
    by_cases hval : r ≤ m.factorization p
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hmM, (hp.pow_dvd_iff_le_factorization hm_ne0).mpr hval⟩
    · apply Finset.mem_union_right
      have hcb_lt : m.centralBinom.factorization p < r := by omega
      have htot_lt : ((Finset.range (r * D)).filter (fun s => p ≤ 2 * ((m / p ^ s) % p))).card < r :=
        lt_of_le_of_lt (card_high_digits_le_centralBinom_val p m (r * D) hp) hcb_lt
      have hex_b : ∃ b ∈ Finset.range r, ∀ t < D, 2 * ((m / p ^ (b * D + t)) % p) < p := by
        by_contra hnone
        push Not at hnone
        have hpick : ∀ b ∈ Finset.range r, ∃ t < D, p ≤ 2 * ((m / p ^ (b * D + t)) % p) := by omega
        choose t ht_lt ht_ge using hpick
        let g : {b // b ∈ Finset.range r} → ℕ := fun b => b.1 * D + t b.1 b.2
        have hinj : Set.InjOn g ((Finset.range r).attach : Set {b // b ∈ Finset.range r}) := by
          intro a _ b' _ hab
          dsimp only [g] at hab
          have hta : t a.1 a.2 < D := ht_lt a.1 a.2
          have htb : t b'.1 b'.2 < D := ht_lt b'.1 b'.2
          have heq_b : a.1 = b'.1 := by nlinarith
          grind
        have hmaps : (Finset.range r).attach.image g ⊆
            (Finset.range (r * D)).filter (fun s => p ≤ 2 * ((m / p ^ s) % p)) := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨⟨b, hb⟩, _, rfl⟩
          have hbr : b < r := Finset.mem_range.mp hb
          have htb : t b hb < D := ht_lt b hb
          have hslt : b * D + t b hb < r * D := by nlinarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hslt, ht_ge b hb⟩
        have hr_le : r ≤ ((Finset.range (r * D)).filter (fun s => p ≤ 2 * ((m / p ^ s) % p))).card := by
          calc r = (Finset.range r).attach.card := by simp
            _ = ((Finset.range r).attach.image g).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((Finset.range (r * D)).filter (fun s => p ≤ 2 * ((m / p ^ s) % p))).card :=
                Finset.card_le_card hmaps
        omega
      obtain ⟨b, hb, hbdig⟩ := hex_b
      refine Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩
      simp only [BadBlock, Finset.mem_filter]
      exact ⟨hmM, hbdig⟩
  have hBadHi : BadHi.card ≤ M / p ^ r + 1 := by
    have hsub : BadHi ⊆ (Finset.range M).filter (fun m => m % p ^ r = 0) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmM, hdvd⟩
      exact Finset.mem_filter.mpr ⟨hmM, Nat.mod_eq_zero_of_dvd hdvd⟩
    exact (Finset.card_le_card hsub).trans (card_range_modEq_le M (p ^ r) 0)
  have hBadBlock : ∀ b ∈ Finset.range r,
      ((BadBlock b).card : ℝ) ≤ (M : ℝ) * (2 / 3 : ℝ) ^ D + (p ^ (r * D) : ℕ) := by
    intro b hb
    have hbr : b < r := Finset.mem_range.mp hb
    let q : ℕ := p ^ ((b + 1) * D)
    have hq_pos : 0 < q := pow_pos hp.pos _
    let G : Finset ℕ := (Finset.range q).filter (fun y => ∀ t < D, 2 * ((y / p ^ (b * D + t)) % p) < p)
    have hG_card : G.card ≤ p ^ (b * D) * ((p + 1) / 2) ^ D := by
      let f : ℕ → ℕ × ℕ := fun y => (y % p ^ (b * D), y / p ^ (b * D))
      let S_hi := (Finset.range (p ^ D)).filter (fun z => ∀ t < D, 2 * ((z / p ^ t) % p) < p)
      have hinj : Set.InjOn f (G : Set ℕ) := by
        intro a _ c _ hac
        dsimp only [f] at hac
        have h1 : a % p ^ (b * D) = c % p ^ (b * D) := congrArg Prod.fst hac
        have h2 : a / p ^ (b * D) = c / p ^ (b * D) := congrArg Prod.snd hac
        rw [← Nat.div_add_mod a (p ^ (b * D)), ← Nat.div_add_mod c (p ^ (b * D)), h1, h2]
      have hmaps : G.image f ⊆ Finset.range (p ^ (b * D)) ×ˢ S_hi := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        simp only [G, Finset.mem_filter] at hy
        rcases hy with ⟨hylt, hydig⟩
        have hylt' : y < p ^ ((b + 1) * D) := Finset.mem_range.mp hylt
        have hdiv_lt : y / p ^ (b * D) < p ^ D := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
          have heq : p ^ D * p ^ (b * D) = p ^ ((b + 1) * D) := by ring
          omega
        dsimp only [f]
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y (pow_pos hp.pos _)), ?_⟩
        simp only [S_hi, Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr hdiv_lt, ?_⟩
        intro t ht
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        grind
      calc G.card = (G.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ (b * D)) ×ˢ S_hi).card := Finset.card_le_card hmaps
        _ = p ^ (b * D) * S_hi.card := by simp
        _ ≤ p ^ (b * D) * ((p + 1) / 2) ^ D := Nat.mul_le_mul_left _ (low_digits_card_le p D hp.two_le)
    have hsub : BadBlock b ⊆ G.biUnion fun y => (Finset.range M).filter (fun x => x % q = y) := by
      intro x hx
      simp only [BadBlock, Finset.mem_filter] at hx
      rcases hx with ⟨hxM, hxdig⟩
      refine Finset.mem_biUnion.mpr ⟨x % q, ?_, Finset.mem_filter.mpr ⟨hxM, rfl⟩⟩
      simp only [G, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt x hq_pos), ?_⟩
      intro t ht
      have hpow : q = p ^ (b * D + t) * (p * p ^ ((b + 1) * D - 1 - (b * D + t))) := by
        dsimp only [q]
        rw [← pow_succ', ← pow_add]
        grind
      have hdiv : x / p ^ (b * D + t) =
          p * (p ^ ((b + 1) * D - 1 - (b * D + t)) * (x / q)) + (x % q) / p ^ (b * D + t) := by
        have h1 : x = p ^ (b * D + t) * (p * (p ^ ((b + 1) * D - 1 - (b * D + t)) * (x / q))) + x % q := by
          calc x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
            _ = p ^ (b * D + t) * (p * (p ^ ((b + 1) * D - 1 - (b * D + t)) * (x / q))) + x % q := by grind
        conv_lhs => rw [h1]
        rw [Nat.mul_add_div (pow_pos hp.pos _)]
      rw [show ((x % q) / p ^ (b * D + t)) % p = (x / p ^ (b * D + t)) % p by rw [hdiv, Nat.mul_add_mod]]
      grind
    have hcard_nat : (BadBlock b).card ≤ p ^ (b * D) * ((p + 1) / 2) ^ D * (M / q + 1) := by
      calc (BadBlock b).card ≤ (G.biUnion fun y => (Finset.range M).filter (fun x => x % q = y)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ y ∈ G, ((Finset.range M).filter (fun x => x % q = y)).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ G, (M / q + 1) := Finset.sum_le_sum fun y _ => card_range_modEq_le M q y
        _ = G.card * (M / q + 1) := by simp
        _ ≤ p ^ (b * D) * ((p + 1) / 2) ^ D * (M / q + 1) := Nat.mul_le_mul_right _ hG_card
    have hdiv_real : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / ((p : ℝ) ^ (b * D) * (p : ℝ) ^ D) := by
      have hq_eq : (q : ℝ) = (p : ℝ) ^ (b * D) * (p : ℝ) ^ D := by
        dsimp only [q]
        rw [show (b + 1) * D = b * D + D by ring, pow_add]
        simp
      rw [← hq_eq, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self M q
    have hratio : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 := hp.two_le
      have hnat : ((p + 1) / 2) * 3 ≤ 2 * p := by omega
      exact_mod_cast hnat
    have hG_le_top : p ^ (b * D) * ((p + 1) / 2) ^ D ≤ p ^ (r * D) := by
      have hhalf : (p + 1) / 2 ≤ p := by omega
      calc p ^ (b * D) * ((p + 1) / 2) ^ D ≤ p ^ (b * D) * p ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhalf D)
        _ = p ^ ((b + 1) * D) := by rw [← pow_add]; congr 1; ring
        _ ≤ p ^ (r * D) := Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right D (by omega))
    calc ((BadBlock b).card : ℝ)
        ≤ ((p : ℝ) ^ (b * D) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ D) * (((M / q : ℕ) : ℝ) + 1) := by
          exact_mod_cast hcard_nat
      _ ≤ ((p : ℝ) ^ (b * D) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ D) *
            ((M : ℝ) / ((p : ℝ) ^ (b * D) * (p : ℝ) ^ D) + 1) := by gcongr
      _ = (M : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ D +
            (p : ℝ) ^ (b * D) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ D := by
          rw [div_pow]
          field_simp
      _ ≤ (M : ℝ) * (2 / 3 : ℝ) ^ D + ((p ^ (r * D) : ℕ) : ℝ) := by
          have h1 : ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ D ≤ (2 / 3 : ℝ) ^ D :=
            pow_le_pow_left₀ (by positivity) hratio D
          have h2 : (M : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ D ≤ (M : ℝ) * (2 / 3 : ℝ) ^ D :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : (p : ℝ) ^ (b * D) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ D ≤ ((p ^ (r * D) : ℕ) : ℝ) := by
            exact_mod_cast hG_le_top
          grind
  have hBad_real : (K : ℝ) * (Bad.card : ℝ) ≤ (M : ℝ) := by
    have hcard_le : (Bad.card : ℝ) ≤ (BadHi.card : ℝ) + (BadLo.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
    have hBadLo_real : (BadLo.card : ℝ) ≤ (r : ℝ) * ((M : ℝ) * (2 / 3 : ℝ) ^ D + ((p ^ (r * D) : ℕ) : ℝ)) := by
      have h1 : (BadLo.card : ℝ) ≤ ∑ b ∈ Finset.range r, ((BadBlock b).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (BadLo.card : ℝ)
          ≤ ∑ b ∈ Finset.range r, ((BadBlock b).card : ℝ) := h1
        _ ≤ ∑ _b ∈ Finset.range r, ((M : ℝ) * (2 / 3 : ℝ) ^ D + ((p ^ (r * D) : ℕ) : ℝ)) :=
            Finset.sum_le_sum hBadBlock
        _ = (r : ℝ) * ((M : ℝ) * (2 / 3 : ℝ) ^ D + ((p ^ (r * D) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hBadHi_real : (K : ℝ) * (BadHi.card : ℝ) ≤ (M : ℝ) / 4 + (K : ℝ) := by
      have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := by simp_all
      have hdiv : ((M / p ^ r : ℕ) : ℝ) ≤ (M : ℝ) / (p ^ r : ℕ) := by
        rw [le_div_iff₀ hpr_pos]
        exact_mod_cast Nat.div_mul_le_self M (p ^ r)
      have h1 : (K : ℝ) * (BadHi.card : ℝ) ≤ (K : ℝ) * (((M / p ^ r : ℕ) : ℝ) + 1) := by
        have := Nat.mul_le_mul_left K hBadHi
        exact_mod_cast this
      have h2 : (K : ℝ) * ((M : ℝ) / (p ^ r : ℕ)) ≤ (M : ℝ) / 4 := by
        have hpr_real : 4 * (K : ℝ) ≤ ((p ^ r : ℕ) : ℝ) := by exact_mod_cast hpr_ge
        rw [show (K : ℝ) * ((M : ℝ) / (p ^ r : ℕ)) = ((K : ℝ) * (M : ℝ)) / (p ^ r : ℕ) by ring]
        rw [div_le_div_iff₀ hpr_pos (by norm_num)]
        nlinarith
      calc (K : ℝ) * (BadHi.card : ℝ)
          ≤ (K : ℝ) * ((M : ℝ) / (p ^ r : ℕ) + 1) := by nlinarith
        _ = (K : ℝ) * ((M : ℝ) / (p ^ r : ℕ)) + (K : ℝ) := by ring
        _ ≤ (M : ℝ) / 4 + (K : ℝ) := by linarith
    have hLo_part1 : (K : ℝ) * ((r : ℝ) * ((M : ℝ) * (2 / 3 : ℝ) ^ D)) ≤ (M : ℝ) / 4 := by
      have hrle : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by simp
      have hmul : 4 * (K : ℝ) * (r : ℝ) * (2 / 3 : ℝ) ^ D ≤ 1 := by
        calc 4 * (K : ℝ) * (r : ℝ) * (2 / 3 : ℝ) ^ D
            ≤ 4 * (K : ℝ) * ((r + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ D := by gcongr
          _ ≤ 1 := hD_bound
      nlinarith
    have hconst : (K : ℝ) + (K : ℝ) * ((r : ℝ) * ((p ^ (r * D) : ℕ) : ℝ)) ≤ (M : ℝ) / 4 := by
      have hA_le : (A_const : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hM
      grind
    nlinarith
  exact_mod_cast hBad_real

lemma sum_inv_sq_le (B N : ℕ) (hB : 0 < B) :
    ∑ p ∈ Finset.Icc (B + 1) N, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / (B : ℚ) := by
  have hsum_eq : ∀ m : ℕ, B ≤ m →
      ∑ p ∈ Finset.Icc (B + 1) m, ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) =
        1 / (B : ℚ) - 1 / (m : ℚ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hmB : B = m + 1
      · aesop
      · have hsp : Finset.Icc (B + 1) (m + 1) = insert (m + 1) (Finset.Icc (B + 1) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]
        ring
  have htel : ∑ p ∈ Finset.Icc (B + 1) N, ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) ≤
      1 / (B : ℚ) := by
    by_cases hBN : B ≤ N
    · rw [hsum_eq N hBN]
      have : (0 : ℚ) ≤ 1 / (N : ℚ) := by positivity
      linarith
    · simp only [Finset.Icc_eq_empty (by omega : ¬ B + 1 ≤ N), Finset.sum_empty]
      positivity
  calc ∑ p ∈ Finset.Icc (B + 1) N, (1 : ℚ) / (p : ℚ) ^ 2
      ≤ ∑ p ∈ Finset.Icc (B + 1) N, ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 ≤ p := by grind
        have hp_pos : (0 : ℚ) < (p : ℚ) := by positivity
        have hp1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
          have : 0 < p - 1 := by omega
          positivity
        have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
        rw [div_sub_div _ _ hp1_pos.ne' hp_pos.ne', hcast]
        have hnum : (1 : ℚ) * (p : ℚ) - ((p : ℚ) - 1) * 1 = 1 := by ring
        have hden_pos : (0 : ℚ) < ((p : ℚ) - 1) * (p : ℚ) := by simp_all
        rw [hnum, div_le_div_iff₀ (by positivity) hden_pos]
        grind
    _ ≤ 1 / (B : ℚ) := htel

lemma large_prime_sq_card_le (P0 M : ℕ) (hP0 : 0 < P0) :
    ((Finset.Icc 1 M).filter (fun m => ∃ p : ℕ, p.Prime ∧ P0 < p ∧ p ^ 2 ∣ m)).card ≤
      M / P0 + Nat.sqrt M := by
  let S := (Finset.Icc 1 M).filter (fun m => ∃ p : ℕ, p.Prime ∧ P0 < p ∧ p ^ 2 ∣ m)
  let Q := Finset.Icc (P0 + 1) (Nat.sqrt M)
  have hsub : S ⊆ Q.biUnion fun p => (Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m) := by
    intro m hm
    simp only [S, Finset.mem_filter] at hm
    rcases hm with ⟨hmI, p, hp, hpP0, hdvd⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hmI).2
    have hp2_le : p ^ 2 ≤ M := le_trans (Nat.le_of_dvd (by omega) hdvd) hmM
    have hp_sq : p ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa [pow_two] using hp2_le)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨by omega, hp_sq⟩,
      Finset.mem_filter.mpr ⟨hmI, hdvd⟩⟩
  have hmult_le : ∀ p ∈ Q, ((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m)).card ≤ M / p ^ 2 := by
    intro p hpQ
    have hp_pos : 0 < p := by grind
    let f : ℕ → ℕ := fun m => m / p ^ 2
    have hinj : Set.InjOn f (((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m)) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      dsimp only [f] at hab
      rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', hab]
    have hmaps : ((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m)).image f ⊆ Finset.Icc 1 (M / p ^ 2) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
      rcases Finset.mem_filter.mp hm with ⟨hmI, hdvd⟩
      have hmM : m ≤ M := (Finset.mem_Icc.mp hmI).2
      have hpos_q : 1 ≤ m / p ^ 2 := by
        have hmul := Nat.mul_div_cancel' hdvd
        grind
      exact Finset.mem_Icc.mpr ⟨hpos_q, Nat.div_le_div_right hmM⟩
    calc ((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m)).card
        = (((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (M / p ^ 2)).card := Finset.card_le_card hmaps
      _ = M / p ^ 2 := by simp
  have hsum_div : ∑ p ∈ Q, M / p ^ 2 ≤ M / P0 := by
    have hQ : ((∑ p ∈ Q, (M / p ^ 2) : ℕ) : ℚ) ≤ (M : ℚ) / (P0 : ℚ) := by
      calc ((∑ p ∈ Q, (M / p ^ 2) : ℕ) : ℚ)
          = ∑ p ∈ Q, ((M / p ^ 2 : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ ∑ p ∈ Q, (M : ℚ) / (p : ℚ) ^ 2 := by
            apply Finset.sum_le_sum
            intro p hp
            have hp_pos : 0 < p := by grind
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self M (p ^ 2)
        _ = (M : ℚ) * ∑ p ∈ Q, (1 : ℚ) / (p : ℚ) ^ 2 := by grind [Finset.mul_sum, Finset.sum_congr]
        _ ≤ (M : ℚ) * (1 / (P0 : ℚ)) := by
            gcongr
            exact sum_inv_sq_le P0 (Nat.sqrt M) hP0
        _ = (M : ℚ) / (P0 : ℚ) := by ring
    have hP0Q : (0 : ℚ) < (P0 : ℚ) := by exact_mod_cast hP0
    rw [le_div_iff₀ hP0Q] at hQ
    have hnat : (∑ p ∈ Q, M / p ^ 2) * P0 ≤ M := by exact_mod_cast hQ
    exact (Nat.le_div_iff_mul_le hP0).mpr hnat
  calc S.card ≤ (Q.biUnion fun p => (Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Q, ((Finset.Icc 1 M).filter (fun m => p ^ 2 ∣ m)).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Q, (M / p ^ 2) := Finset.sum_le_sum hmult_le
    _ ≤ M / P0 := hsum_div
    _ ≤ M / P0 + Nat.sqrt M := Nat.le_add_right _ _

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R2_H1_R1.H2 := by
  intro N D
  by_cases hND : N = 0 ∨ D = 0
  · rcases hND with rfl | rfl
    · exact ⟨0, fun X _ => ⟨∅, by simp, fun a _ _ i hi => by omega⟩⟩
    · exact ⟨0, fun X _ => ⟨Finset.range X, by simp, fun a ha hnot => (hnot (Finset.mem_range.mpr ha)).elim⟩⟩
  have hN_pos : 1 ≤ N := by omega
  have hD_pos : 1 ≤ D := by omega
  let P0 : ℕ := 8 * D * N
  have hP0_pos : 0 < P0 := by positivity
  let P : Finset ℕ := (Finset.Icc 1 P0).filter Nat.Prime
  have hP_card : P.card ≤ P0 := by
    calc P.card ≤ (Finset.Icc 1 P0).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = P0 := by simp
  let K : ℕ := 4 * D * N * (P0 + 1)
  have hK_pos : 1 ≤ K := show 0 < K by positivity
  have hex : ∀ p ∈ P, ∃ A : ℕ, ∀ M > A,
      K * ((Finset.range M).filter (fun m => m.centralBinom.factorization p < m.factorization p)).card ≤ M := by
    intro p hp
    exact single_prime_val_density p K (Finset.mem_filter.mp hp).2 hK_pos
  choose Ap hAp using hex
  let Amax : ℕ := P.attach.sup (fun p => Ap p.1 p.2)
  let L : ℕ := max (max Amax N) ((8 * D * N) ^ 2 + 1)
  refine ⟨L, fun X hX => ?_⟩
  let M : ℕ := X + N + 1
  have hM_le_2X : M ≤ 2 * X + 1 := by omega
  have hM_gt_A : ∀ p (hp : p ∈ P), Ap p hp < M := by
    intro p hp
    have h1 : Ap p hp ≤ Amax :=
      Finset.le_sup (f := fun q : {q // q ∈ P} => Ap q.1 q.2) (Finset.mem_attach P ⟨p, hp⟩)
    omega
  let BadM_small : Finset ℕ := P.biUnion fun p =>
    (Finset.range M).filter (fun m => m.centralBinom.factorization p < m.factorization p)
  let BadM_large : Finset ℕ :=
    (Finset.Icc 1 M).filter (fun m => ∃ p : ℕ, p.Prime ∧ P0 < p ∧ p ^ 2 ∣ m)
  let BadM : Finset ℕ := BadM_small ∪ BadM_large
  let B : Finset ℕ := (Finset.range N).biUnion fun i =>
    (Finset.range X).filter (fun a => a + i + 1 ∈ BadM)
  refine ⟨B, ?_, ?_⟩
  · -- Bound BadM_small.card
    have hSmall : (4 * D * N) * BadM_small.card ≤ M := by
      have h1 : K * BadM_small.card ≤ P.card * M := by
        calc K * BadM_small.card
            ≤ K * ∑ p ∈ P, ((Finset.range M).filter (fun m =>
                m.centralBinom.factorization p < m.factorization p)).card :=
              Nat.mul_le_mul_left K Finset.card_biUnion_le
          _ = ∑ p ∈ P, K * ((Finset.range M).filter (fun m =>
                m.centralBinom.factorization p < m.factorization p)).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _p ∈ P, M := Finset.sum_le_sum fun p hp => hAp p hp M (hM_gt_A p hp)
          _ = P.card * M := by simp
      have h2 : P.card * M ≤ (P0 + 1) * M := Nat.mul_le_mul_right M (by omega)
      have h3 : (P0 + 1) * ((4 * D * N) * BadM_small.card) ≤ (P0 + 1) * M := by grind
      nlinarith
    -- Bound BadM_large.card
    have hLarge : BadM_large.card ≤ M / P0 + Nat.sqrt M := large_prime_sq_card_le P0 M hP0_pos
    have hLarge_mul : (4 * D * N) * BadM_large.card ≤ M := by
      have h1 : (8 * D * N) * (M / P0) ≤ M := by simp [P0, Nat.mul_div_le]
      have hsq_le : (8 * D * N) * Nat.sqrt M ≤ M := by
        have hM_big : (8 * D * N) ^ 2 ≤ M := by omega
        have h1' : (8 * D * N) * Nat.sqrt M ≤ Nat.sqrt M * Nat.sqrt M := by
          have : 8 * D * N ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa [pow_two] using hM_big)
          nlinarith
        exact h1'.trans (Nat.sqrt_le M)
      have hmul := Nat.mul_le_mul_left (8 * D * N) hLarge
      grind
    -- Bound B.card ≤ N * BadM.card
    have hB_le : B.card ≤ N * BadM.card := by
      calc B.card ≤ ∑ i ∈ Finset.range N, ((Finset.range X).filter (fun a => a + i + 1 ∈ BadM)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.range N, BadM.card := by
            apply Finset.sum_le_sum
            intro i _
            have hinj : Function.Injective (fun a : ℕ => a + i + 1) := fun a b h => by grind
            have hmaps : ((Finset.range X).filter (fun a => a + i + 1 ∈ BadM)).image (fun a => a + i + 1) ⊆ BadM := by grind
            calc ((Finset.range X).filter (fun a => a + i + 1 ∈ BadM)).card
                = (((Finset.range X).filter (fun a => a + i + 1 ∈ BadM)).image (fun a => a + i + 1)).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ BadM.card := Finset.card_le_card hmaps
        _ = N * BadM.card := by simp
    have hBadM_le : BadM.card ≤ BadM_small.card + BadM_large.card := Finset.card_union_le _ _
    have h4D : 4 * D * B.card ≤ 2 * M := by
      calc 4 * D * B.card ≤ 4 * D * (N * BadM.card) := Nat.mul_le_mul_left _ hB_le
        _ = (4 * D * N) * BadM.card := by ring
        _ ≤ (4 * D * N) * (BadM_small.card + BadM_large.card) := Nat.mul_le_mul_left _ hBadM_le
        _ = (4 * D * N) * BadM_small.card + (4 * D * N) * BadM_large.card := by ring
        _ ≤ M + M := Nat.add_le_add hSmall hLarge_mul
        _ = 2 * M := by ring
    have h4D' : 4 * (D * B.card) ≤ 4 * X + 2 := by grind
    omega
  · intro a haX haB i hiN p hp hge2
    by_contra hlt
    push Not at hlt
    apply haB
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hiN, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haX, ?_⟩⟩
    by_cases hpP0 : p ≤ P0
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpP0⟩, hp⟩, ?_⟩
      simp only [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), hlt⟩
    · apply Finset.mem_union_right
      simp only [BadM_large, Finset.mem_filter]
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, p, hp, by omega, ?_⟩
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr hge2
