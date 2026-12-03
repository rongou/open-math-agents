import OMAStatements.S_oeis_a329456
import Mathlib

/-!
# A329456: unconditional existence of a lexicographically least valid sequence

Source: https://oeis.org/A329456 (M. F. Hasler and Eric Angelini).
Each window of our increasing witness has exactly the four edges of a path.
The even lags are composite by parity. A single Dirichlet progression
gives an adjacent prime sum while making the lag-three sum composite.
Select the least next value among extendible prefixes to obtain the unique
lexicographic minimum. Its surjectivity is the only remaining hypothesis.
-/

namespace OMA.R_oeis_a329456_R1

open OMA.S_oeis_a329456

private theorem extension {u w : ℕ} (huw : u < w) :
    ∃ x : ℕ, w < x ∧ (w+x).Prime ∧ ¬ (u+x).Prime := by
  let d := w-u
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (d+1)
  have hd : 0 < d := Nat.sub_pos_of_lt huw
  have hnq : ¬ q ∣ d := fun h => (show ¬ q ≤ d by omega) (Nat.le_of_dvd hd h)
  have hc : d.Coprime q := (hqp.coprime_iff_not_dvd.mpr hnq).symm
  obtain ⟨p, hp, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (q+2*w) hqp.ne_zero hc
  refine ⟨p-w, by omega, by rwa [Nat.add_sub_of_le (by omega : w ≤ p)], ?_⟩
  intro hbad
  have hdvd : q ∣ p-d := (Nat.modEq_iff_dvd' (by omega : d ≤ p)).mp hmod.symm
  have heq : u+(p-w) = p-d := by dsimp [d]; omega
  rw [heq] at hbad
  rcases (Nat.dvd_prime hbad).mp hdvd with h | h <;> omega

private noncomputable def chooseNext (u w : ℕ) : ℕ :=
  if h : u < w then (extension h).choose else w+1

private theorem next_properties {u w : ℕ} (h : u < w) :
    w < chooseNext u w ∧ (w + chooseNext u w).Prime ∧ ¬ (u + chooseNext u w).Prime := by
  unfold chooseNext
  rw [dif_pos h]
  exact (extension h).choose_spec

private noncomputable def path : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 7
  | n+3 => chooseNext (path n) (path (n+2))

private theorem increasing_step : ∀ n : ℕ, path n < path (n+1)
  | 0 => by norm_num [path]
  | 1 => by norm_num [path]
  | n+2 => by
    rw [path]
    exact (next_properties ((increasing_step n).trans (increasing_step (n+1)))).1

private theorem path_mono : StrictMono path := strictMono_nat_of_lt_succ increasing_step

private theorem path_lower (n : ℕ) : 3 ≤ path n :=
  path_mono.monotone (Nat.zero_le n)

private theorem adjacent_prime : ∀ n : ℕ, (path n + path (n+1)).Prime
  | 0 => by norm_num [path]
  | 1 => by norm_num [path]
  | n+2 => by
    rw [path]
    exact (next_properties (path_mono (by omega : n < n+2))).2.1

private theorem lag_three (n : ℕ) : ¬ (path n + path (n+3)).Prime := by
  rw [path]
  exact (next_properties (path_mono (by omega : n < n+2))).2.2

private theorem odd_adjacent (n : ℕ) : (path n + path (n+1)) % 2 = 1 := by
  rcases (adjacent_prime n).eq_two_or_odd with h | h
  · have := path_lower n
    omega
  · exact h

private theorem lag_two (n : ℕ) : ¬ (path n + path (n+2)).Prime := by
  have h := odd_adjacent n
  have h' := odd_adjacent (n+1)
  simp [Nat.add_assoc] at h'
  have hl := path_lower n
  intro hp
  rcases hp.eq_two_or_odd with he | he <;> omega

private theorem lag_four (n : ℕ) : ¬ (path n + path (n+4)).Prime := by
  have h0 := odd_adjacent n
  have h1 := odd_adjacent (n+1)
  have h2 := odd_adjacent (n+2)
  have h3 := odd_adjacent (n+3)
  simp [Nat.add_assoc] at h1 h2 h3
  have hl := path_lower n
  intro hp
  rcases hp.eq_two_or_odd with he | he <;> omega

private theorem path_valid : Valid path := by
  refine ⟨path_mono.injective, fun n => ?_⟩
  have heq : (Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun ij => ij.1 < ij.2 ∧ Nat.Prime (path (n+ij.1.val) + path (n+ij.2.val))) =
      Finset.univ.filter (fun ij : Fin 5 × Fin 5 => ij.1.val+1=ij.2.val) := by
    ext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [show n+0=n by omega, adjacent_prime, lag_two, lag_three, lag_four,
        show n+2=(n+1)+1 by omega, show n+3=(n+2)+1 by omega, show n+4=(n+3)+1 by omega]
  unfold primeSumCount
  rw [heq]
  decide


noncomputable section

private abbrev ValidSeq := {a : ℕ → ℕ // Valid a}

/-- The next values of genuine infinite extensions of a specified prefix. -/
private def admissible (f : ValidSeq) (n m : ℕ) : Prop :=
  ∃ g : ValidSeq, (∀ i < n, g.val i = f.val i) ∧ g.val n = m

private theorem available (f : ValidSeq) (n : ℕ) : ∃ m, admissible f n m :=
  ⟨f.val n, f, fun _ _ => rfl, rfl⟩

open Classical in
private def leastStep (f : ValidSeq) (n : ℕ) : ValidSeq :=
  (Nat.find_spec (available f n)).choose

open Classical in
private theorem leastStep_agrees (f : ValidSeq) (n : ℕ) :
    (∀ i < n, (leastStep f n).val i = f.val i) ∧
      (leastStep f n).val n = Nat.find (available f n) :=
  (Nat.find_spec (available f n)).choose_spec

open Classical in
private theorem leastStep_le (f g : ValidSeq) (n : ℕ)
    (h : ∀ i < n, g.val i = f.val i) : (leastStep f n).val n ≤ g.val n := by
  rw [(leastStep_agrees f n).2]
  exact Nat.find_min' (available f n) ⟨g, h, rfl⟩

private def stages : ℕ → ValidSeq
  | 0 => ⟨path, path_valid⟩
  | n+1 => leastStep (stages n) n

/-- The least viable choice at each prefix, hence the least infinite sequence. -/
private def canonical (n : ℕ) : ℕ := (stages (n+1)).val n

private theorem stability (i d : ℕ) :
    (stages (i + 1 + d)).val i = canonical i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, stages]
    exact ((leastStep_agrees _ _).1 i (by omega)).trans ih

private theorem agree_stage (i n : ℕ) (h : i < n) :
    (stages n).val i = canonical i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
  exact stability i d

private theorem canonical_valid : Valid canonical := by
  constructor
  · intro i j heq
    let N := max i j + 1
    exact (stages N).property.1
      ((agree_stage i N (by omega)).trans (heq.trans (agree_stage j N (by omega)).symm))
  · intro n
    have h (i : Fin 5) : (stages (n+5)).val (n + i.val) = canonical (n + i.val) :=
      agree_stage _ _ (by omega)
    have hp := (stages (n+5)).property.2 n
    simpa only [primeSumCount, h] using hp

private theorem canonical_least (b : ℕ → ℕ) (hb : Valid b) :
    canonical = b ∨ LexLess canonical b := by
  classical
  by_cases heq : canonical = b
  · exact Or.inl heq
  right
  have hex : ∃ n, canonical n ≠ b n := by
    by_contra! hn
    exact heq (funext hn)
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  have hbefore (j : ℕ) (hj : j < n) : canonical j = b j :=
    not_not.mp (Nat.find_min hex hj)
  refine ⟨n, lt_of_le_of_ne ?_ hn, hbefore⟩
  exact leastStep_le (stages n) ⟨b,hb⟩ n (fun j hj =>
    (hbefore j hj).symm.trans (agree_stage j n hj).symm)

private theorem not_lexLess_reverse {a b : ℕ → ℕ}
    (hab : LexLess a b) : ¬ LexLess b a := by
  rintro ⟨j, hj, hbeforej⟩
  obtain ⟨i, hi, hbeforei⟩ := hab
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hbeforej i h] at hi
    exact lt_irrefl _ hi
  · omega
  · rw [hbeforei j h] at hj
    exact lt_irrefl _ hj

private theorem canonical_unique {b : ℕ → ℕ} (hb : Valid b)
    (least : ∀ c : ℕ → ℕ, Valid c → b = c ∨ LexLess b c) : canonical = b := by
  rcases canonical_least b hb with h | h
  · exact h
  rcases least canonical canonical_valid with heq | hrev
  · exact heq.symm
  · exact (not_lexLess_reverse h hrev).elim

/-- Every even value occurs in the lexicographic minimum. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Valid a →
    (∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) →
    ∀ k : ℕ, ∃ n : ℕ, a n = 2*k

/-- Every odd value occurs in the same sequence. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Valid a →
    (∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) →
    ∀ k : ℕ, ∃ n : ℕ, a n = 2*k+1

theorem existence : ∃ a : ℕ → ℕ, Valid a ∧ (∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) :=
  ⟨canonical, canonical_valid, canonical_least⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329456.main := by
  intro he ho
  refine ⟨canonical, canonical_valid, canonical_least, ?_⟩
  intro m
  by_cases h : m % 2 = 0
  · have h' : m = 2 * (m/2) := by omega
    rw [h']
    exact he _ canonical_valid canonical_least _
  · have h' : m = 2 * (m/2) + 1 := by omega
    rw [h']
    exact ho _ canonical_valid canonical_least _

/-- Both residual claims follow from the registered conjecture. -/
theorem converse : (type_of% @OMA.S_oeis_a329456.main) → H1 ∧ H2 := by
  rintro ⟨a, ha, hleast, hsurj⟩
  have hca := canonical_unique ha hleast
  constructor
  · intro b hb hleastb k
    rw [← (canonical_unique hb hleastb), hca]
    exact hsurj (2*k)
  · intro b hb hleastb k
    rw [← (canonical_unique hb hleastb), hca]
    exact hsurj (2*k+1)

end
end OMA.R_oeis_a329456_R1
