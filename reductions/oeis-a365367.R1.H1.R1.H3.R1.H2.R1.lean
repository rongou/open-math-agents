import OMAReductions.R_oeis_a365367_R1_H1_R1_H3_R1

-- Reduction oeis-a365367.R1.H1.R1.H3.R1.H2.R1 of step oeis-a365367.R1.H1.R1.H3.R1.H2
-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a365367_R1_H1_R1_H3_R1_H2_R1

open OMA.S_oeis_a365367 OMA.R_oeis_a365367_R1

/- Apply a fresh six-column sieve at depth 13. In the surviving
orbits the rounding correction in 3*x' = 5*x ± 1 has either sign.
Changing coordinates to y = 2*x - 1 gives 3*y' = 5*y + d with
d in {0,4}. Equal blocks of length t at i < j force 3^t to divide the positive
gap y j - y i. Combining this with growth bounds the length of every
repetition, excluding in particular all eventually periodic tails.
The sieve and coordinate change follow my first block in PR 268857.
Rounding lemmas adapted from the parent by @mushfique-dgist,
translation argument from A087707 R1 by @PieLord757. -/

private lemma round_g (y : ℕ) : round ((5 / 3 : ℚ) * (y : ℚ)) = (((fun k : ℕ => (5 * k + 1) / 3) y : ℕ) : ℤ) := by
  have h1 : 6 * (fun k : ℕ => (5 * k + 1) / 3) y ≤ 10 * y + 3 := by dsimp only; omega
  have h2 : 10 * y + 3 < 6 * (fun k : ℕ => (5 * k + 1) / 3) y + 6 := by dsimp only; omega
  have h1' : (6 : ℚ) * (((fun k : ℕ => (5 * k + 1) / 3) y : ℕ) : ℚ) ≤ 10 * (y : ℚ) + 3 := by exact_mod_cast h1
  have h2' : (10 : ℚ) * (y : ℚ) + 3 < 6 * (((fun k : ℕ => (5 * k + 1) / 3) y : ℕ) : ℚ) + 6 := by exact_mod_cast h2
  rw [round_eq, Int.floor_eq_iff, Int.cast_natCast]
  constructor <;> linarith

private lemma iter_step (n : ℕ) : ∀ m : ℕ,
    f^[m + 1] (n : ℚ) = 5 / 3 * (((fun k : ℕ => (5 * k + 1) / 3)^[m] n : ℕ) : ℚ)
  | 0 => by simpa using f_natCast n
  | m + 1 => by
    rw [Function.iterate_succ_apply', iter_step n m, Function.iterate_succ_apply']
    simp only [f, round_g, Int.cast_natCast]

private lemma g_le (y : ℕ) : y ≤ (fun k : ℕ => (5 * k + 1) / 3) y := by dsimp only; omega

private lemma g_iter_le (n : ℕ) : ∀ j : ℕ, n ≤ (fun k : ℕ => (5 * k + 1) / 3)^[j] n
  | 0 => le_rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact (g_iter_le n j).trans (g_le _)

private lemma settle_of_dvd (n j : ℕ) (hn : 1 ≤ n) (hdiv : (fun k : ℕ => (5 * k + 1) / 3)^[j] n % 3 = 0) :
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hdiv
  have hge := g_iter_le n j
  rw [hu] at hge
  refine ⟨j + 1, ?_, ?_⟩
  · rw [iter_step, hu]
    have heq : (5 / 3 : ℚ) * ((3 * u : ℕ) : ℚ) = ((5 * u : ℕ) : ℚ) := by push_cast; ring
    rw [heq]
    exact Rat.den_natCast (5 * u)
  · rw [iter_step, hu]
    have heq : (5 / 3 : ℚ) * ((3 * u : ℕ) : ℚ) = ((5 * u : ℕ) : ℚ) := by push_cast; ring
    rw [heq]
    exact_mod_cast (show n < 5 * u by omega)

theorem iter_periodic (q r : ℕ) : ∀ j : ℕ, j ≤ 6 →
    (fun k : ℕ => (5 * k + 1) / 3)^[j] (729 * q + r) =
      5 ^ j * 3 ^ (6 - j) * q + (fun k : ℕ => (5 * k + 1) / 3)^[j] r := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have key1 : 5 ^ j * 3 ^ (6 - j) * q = 3 * (5 ^ j * 3 ^ (6 - (j + 1)) * q) := by
      have e : 6 - j = (6 - (j + 1)) + 1 := by omega
      rw [e, pow_succ]
      ring
    have key2 : 5 ^ (j + 1) * 3 ^ (6 - (j + 1)) * q = 5 * (5 ^ j * 3 ^ (6 - (j + 1)) * q) := by
      ring
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply', key1, key2]
    generalize 5 ^ j * 3 ^ (6 - (j + 1)) * q = A
    generalize (fun k : ℕ => (5 * k + 1) / 3)^[j] r = B
    omega

lemma sieve : ∀ r < 729, r ∈ ([13, 22, 37, 73, 91, 94, 103, 121, 172, 202, 235, 265, 316, 334, 343, 346, 364, 400, 415, 424, 442, 445, 481, 499, 523, 580, 586, 643, 667, 685, 721, 724] : List ℕ) ∨
    r ∈ ([5, 8, 44, 62, 86, 143, 149, 206, 230, 248, 284, 287, 305, 314, 329, 365, 383, 386, 395, 413, 464, 494, 527, 557, 608, 626, 635, 638, 656, 692, 707, 716] : List ℕ) ∨
    ∃ j < 6, (fun k : ℕ => (5 * k + 1) / 3)^[j] r % 3 = 0 := by
  decide +kernel

lemma expansion (x d : ℕ → ℕ) (step : ∀ i, 3 * x (i+1) = 5 * x i + d i)
    (t : ℕ) : 5 ^ t * x 0 + (∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i)
      = 3 ^ t * x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have shift : (∑ i ∈ Finset.range t, 5 ^ (t + 1 - 1 - i) * 3 ^ i * d i) =
        5 * ∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [show t + 1 - 1 - i = t - 1 - i + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_range_succ, shift, show t + 1 - 1 - t = 0 by omega,
      pow_zero, pow_succ, pow_succ]
    nlinarith only [congrArg (fun v : ℕ => 5 * v) ih,
      congrArg (fun v : ℕ => 3 ^ t * v) (step t)]

lemma block_bound (y d : ℕ → ℕ) (hy : 0 < y 0) (hd : ∀ i, d i = 0 ∨ d i = 4)
    (step : ∀ i, 3 * y (i+1) = 5 * y i + d i)
    (i j t : ℕ) (ij : i < j) (agree : ∀ k < t, d (i+k) = d (j+k)) :
    3 ^ (t+j) ≤ 5 ^ j * (y 0 + 2) := by
  have positive (a : ℕ) : 0 < y a := by
    induction a with
    | zero => exact hy
    | succ a ih => have := step a; omega
  have inc : StrictMono y := strictMono_nat_of_lt_succ fun a => by
    have := step a
    have := positive a
    omega
  have grows (a : ℕ) : 3 ^ a * (y a + 2) ≤ 5 ^ a * (y 0 + 2) := by
    induction a with
    | zero => simp
    | succ a ih =>
      have one : 3 * (y (a+1) + 2) ≤ 5 * (y a + 2) := by
        have := hd a
        have := step a
        omega
      calc
        _ = 3 ^ a * (3 * (y (a+1) + 2)) := by rw [pow_succ, mul_assoc]
        _ ≤ 3 ^ a * (5 * (y a + 2)) := Nat.mul_le_mul_left _ one
        _ = 5 * (3 ^ a * (y a + 2)) := by ring
        _ ≤ 5 * (5 ^ a * (y 0 + 2)) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  have gap : 3 ^ t ∣ y j - y i := by
    induction t generalizing i j with
    | zero => simp
    | succ t ih =>
      have sub := ih (i+1) (j+1) (by omega) (fun k hk => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using agree (k+1) (by omega))
      have first : d i = d j := agree 0 (by omega)
      have eq : 5 * (y j - y i) = 3 * (y (j+1) - y (i+1)) := by
        have := step i
        have := step j
        omega
      apply ((show Nat.Coprime 3 5 by decide).pow_left (t+1)).dvd_of_dvd_mul_left
      rw [eq, pow_succ']
      exact Nat.mul_dvd_mul_left _ sub
  have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt (inc ij)) gap
  rw [pow_add, mul_comm]
  exact le_trans (Nat.mul_le_mul_left _ (show 3^t ≤ y j + 2 by omega)) (grows j)

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 1594323 ∈ ([
  423964,429067,429472,435547,438463,442594,445510,447211,453124,453610,462277,466651,469567,476938,477667,479854,
  486334,488116,494596,496783,497512,504883,507799,512173,520840,521326,527239,528940,531856,535987,538903,544978,
  545383,550486,555670,555832,560692,563932,566848,578431,579889,584749,586288,587989,590176,590905,597871,600787,
  602488,604027,608887,609535,614719,619741,626302,629218,637480,643393,643798,649225,654085,656920,659836,660808,
  661537,663724,667207,667936,670123,671824,676603,685351,688267,691264,694180,702442,711109,713134,719209,719857,
  722125,722773,724717,726256,727633,729172,730873,735652,739540,740755,745939,750313,753229,764812,769996,770158,
  775018,778258,780445,781174,783766,786682,792757,798589,799804,803449,804502,804988,816571,819487,823861,829045,
  834067,834148,837955,839494,840628,843544,844354,851077,851806,853993,862093,862498,863551,868411,875134,875620] : List ℕ) →
    let x := (fun k : ℕ => (5 * k + 1) / 3)^[13] n
    x % 729 ∈ ([13, 22, 37, 73, 91, 94, 103, 121, 172, 202, 235, 265, 316, 334, 343, 346, 364, 400, 415, 424, 442, 445, 481, 499, 523, 580, 586, 643, 667, 685, 721, 724] : List ℕ) →
    ∀ d : ℕ → ℕ, (∀ i, d i = 0 ∨ d i = 4) →
      (∀ i j t : ℕ, i < j → (∀ k < t, d (i+k) = d (j+k)) →
        3 ^ (t+j) ≤ 5 ^ j * (2 * x + 1)) →
      ∃ t : ℕ, ¬ 3 ^ t ∣ 5 ^ t * (2 * x - 1) +
        ∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 1594323 ∈ ([
  423964,429067,429472,435547,438463,442594,445510,447211,453124,453610,462277,466651,469567,476938,477667,479854,
  486334,488116,494596,496783,497512,504883,507799,512173,520840,521326,527239,528940,531856,535987,538903,544978,
  545383,550486,555670,555832,560692,563932,566848,578431,579889,584749,586288,587989,590176,590905,597871,600787,
  602488,604027,608887,609535,614719,619741,626302,629218,637480,643393,643798,649225,654085,656920,659836,660808,
  661537,663724,667207,667936,670123,671824,676603,685351,688267,691264,694180,702442,711109,713134,719209,719857,
  722125,722773,724717,726256,727633,729172,730873,735652,739540,740755,745939,750313,753229,764812,769996,770158,
  775018,778258,780445,781174,783766,786682,792757,798589,799804,803449,804502,804988,816571,819487,823861,829045,
  834067,834148,837955,839494,840628,843544,844354,851077,851806,853993,862093,862498,863551,868411,875134,875620] : List ℕ) →
    let x := (fun k : ℕ => (5 * k + 1) / 3)^[13] n
    x % 729 ∈ ([5, 8, 44, 62, 86, 143, 149, 206, 230, 248, 284, 287, 305, 314, 329, 365, 383, 386, 395, 413, 464, 494, 527, 557, 608, 626, 635, 638, 656, 692, 707, 716] : List ℕ) →
    ∀ d : ℕ → ℕ, (∀ i, d i = 0 ∨ d i = 4) →
      (∀ i j t : ℕ, i < j → (∀ k < t, d (i+k) = d (j+k)) →
        3 ^ (t+j) ≤ 5 ^ j * (2 * x + 1)) →
      ∃ t : ℕ, ¬ 3 ^ t ∣ 5 ^ t * (2 * x - 1) +
        ∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i

theorem main : H1 → H2 → OMA.R_oeis_a365367_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 n hn hr
  let g := (fun k : ℕ => (5 * k + 1) / 3)
  by_contra bad
  have avoid (j : ℕ) : g^[j] n % 3 ≠ 0 := fun h => bad (settle_of_dvd n j hn h)
  let x : ℕ → ℕ := fun i => g^[13+i] n
  let y : ℕ → ℕ := fun i => 2 * x i - 1
  let d : ℕ → ℕ := fun i => if x i % 3 = 1 then 4 else 0
  have digits (i : ℕ) : d i = 0 ∨ d i = 4 := by unfold d; split <;> simp
  have step (i : ℕ) : 3 * y (i+1) = 5 * y i + d i := by
    have pos : n ≤ x i := g_iter_le n (13+i)
    have nz : x i % 3 ≠ 0 := avoid (13+i)
    have he : x (i+1) = g (x i) := Function.iterate_succ_apply' g (13+i) n
    dsimp only [y, d]
    rw [he]
    dsimp only [g]
    split <;> omega
  have pos0 : n ≤ x 0 := g_iter_le n (13+0)
  have y0 : 0 < y 0 := by dsimp only [y]; omega
  have bound := block_bound y d y0 digits step
  rw [show y 0 + 2 = 2 * x 0 + 1 by dsimp only [y]; omega] at bound
  have allDvd (t : ℕ) : 3 ^ t ∣ 5 ^ t * y 0 +
      ∑ i ∈ Finset.range t, 5 ^ (t - 1 - i) * 3 ^ i * d i :=
    ⟨y t, expansion y d step t⟩
  rcases sieve (x 0 % 729) (Nat.mod_lt _ (by decide)) with ha | hb | ⟨j, hj, hdiv⟩
  · obtain ⟨t, ht⟩ := h1 n hn hr ha d digits bound
    exact ht (allDvd t)
  · obtain ⟨t, ht⟩ := h2 n hn hr hb d digits bound
    exact ht (allDvd t)
  · have hp := iter_periodic (x 0 / 729) (x 0 % 729) j (by omega)
    rw [Nat.div_add_mod] at hp
    apply avoid (j + 13)
    rw [Function.iterate_add_apply]
    change (fun k : ℕ => (5 * k + 1) / 3)^[j] (x 0) % 3 = 0
    rw [hp]
    have hpow : 3 ∣ 3 ^ (6 - j) := dvd_pow_self 3 (by omega)
    exact Nat.mod_eq_zero_of_dvd (dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpow _) _)
      (Nat.dvd_of_mod_eq_zero hdiv))

end OMA.R_oeis_a365367_R1_H1_R1_H3_R1_H2_R1
