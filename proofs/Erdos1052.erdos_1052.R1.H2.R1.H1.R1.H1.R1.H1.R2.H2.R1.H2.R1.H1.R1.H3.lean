import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-! Adapted from the merged Apache-2.0 source
   proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.lean. -/

namespace OMA.GapWithoutEleven3
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1
  (label_facts ledger_tail mersenne_tail)

def cost (p r : ℕ) := (p + 1).factorization r
def free (X : Finset ℕ) := X.filter fun r => ∀ p ∈ X, ¬ r ∣ p + 1
def leaves (T : Finset ℕ) := T.filter fun p => ∀ r ∈ T, ¬ r ∣ p + 1
def pure (p : ℕ) : Prop := ∃ i : ℕ, p + 1 = 2 ^ i
def abundance (X : Finset ℕ) : ℚ := ∏ p ∈ X, ((p : ℚ) + 1) / p
def ternary (X : Finset ℕ) := ∑ p ∈ X, cost p 3
def tailCap (m c : ℕ) : ℚ := (((m : ℚ) + 1) / (m - 1)) ^ c * (((m : ℚ) + 1) / (m - 3))
def D : ℕ := 2 ^ 80

def strictGap (s t : ℕ) (T : Finset ℕ) : Prop :=
  ((D + 1 : ℕ) : ℚ) * s * abundance T < (D : ℚ) * t

private theorem resource_bound {P X : Finset ℕ} (hX : X ⊆ P)
    (budget : (∑ p ∈ P, cost p 3) ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0) :
    ((leaves (P \ X)).filter fun p => ¬ pure p).card + (∑ p ∈ X, cost p 3)
      ≤ (free X).card + 4 := by
  classical
  let T := P \ X
  let L := (leaves T).filter fun p => ¬ pure p
  let Dset := L.filter fun p => 3 ∣ p + 1
  let O := L.filter fun p => ¬ 3 ∣ p + 1
  have hTL {p : ℕ} (hp : p ∈ L) : p ∈ T := (mem_filter.mp (mem_filter.mp hp).1).1
  have hOP {p : ℕ} (hp : p ∈ O) : p ∈ P := (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1
  have unused (p : ℕ) (hp : p ∈ O) : ∃ r ∈ free X, r.Prime ∧ 3 < r ∧ r ∣ p + 1 := by
    obtain ⟨hL, h3⟩ := mem_filter.mp hp
    obtain ⟨hleaf, hn⟩ := mem_filter.mp hL
    obtain ⟨hT, nt⟩ := mem_filter.mp hleaf
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with yes | ⟨r, rp, rd, ro⟩
    · exact (hn yes).elim
    have r2 : r ≠ 2 := by rintro rfl; exact absurd ro (by decide)
    have r3 : r ≠ 3 := by rintro rfl; exact h3 rd
    have large : 3 < r := by have := rp.two_le; omega
    obtain ⟨inside, uniq⟩ := label_facts labels rp large
    have rP := inside p (hOP hp) rd
    have rX : r ∈ X := by
      by_contra hn
      exact nt r (mem_sdiff.mpr ⟨rP, hn⟩) rd
    refine ⟨r, mem_filter.mpr ⟨rX, ?_⟩, rp, large, rd⟩
    intro q hq qd
    exact (mem_sdiff.mp hT).2 (uniq q (hX hq) p (hOP hp) qd rd ▸ hq)
  let f (p : ℕ) := if hp : p ∈ O then (unused p hp).choose else 0
  have spec (p : ℕ) (hp : p ∈ O) : f p ∈ free X ∧ (f p).Prime ∧ 3 < f p ∧ f p ∣ p + 1 := by
    simpa only [f, dif_pos hp] using (unused p hp).choose_spec
  have hO : O.card ≤ (free X).card := by
    apply Finset.card_le_card_of_injOn f (fun p hp => (spec p hp).1)
    intro p hp q hq eq
    obtain ⟨_, pr, gt, dv⟩ := spec p hp
    exact (label_facts labels pr gt).2 p (hOP hp) q (hOP hq) dv (eq ▸ (spec q hq).2.2.2)
  have hD : Dset.card ≤ ∑ p ∈ Dset, cost p 3 := by
    calc
      Dset.card = ∑ _p ∈ Dset, 1 := by simp
      _ ≤ _ := sum_le_sum fun p hp =>
        Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
  have dis : Disjoint Dset X :=
    disjoint_left.mpr fun p hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).2
  have sub : Dset ∪ X ⊆ P :=
    union_subset (fun _ hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1) hX
  have hs := (sum_le_sum_of_subset_of_nonneg (f := fun p => cost p 3) sub
    (fun _ _ _ => Nat.zero_le _)).trans budget
  rw [sum_union dis] at hs
  have hc : Dset.card + O.card = L.card := card_filter_add_card_filter_not ..
  change L.card + _ ≤ _
  omega

private theorem coarse_tail {P X : Finset ℕ} (hX : X ⊆ P) (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0)
    {m : ℕ} (hm : 5 ≤ m) (hlo : ∀ p ∈ P \ X, m ≤ p) :
    abundance (P \ X) ≤ tailCap m ((free X).card + (4 - ternary X)) := by
  classical
  let T := P \ X
  let L := leaves T
  let M := L.filter pure
  let Dset := L.filter fun p => ¬ pure p
  let C := fun p : ℕ => ((p : ℚ) + 1) / (p - 1)
  have hLT : L ⊆ T := filter_subset _ _
  have hTL : T ⊆ P := sdiff_subset
  have hpath : abundance T ≤ ∏ p ∈ L, C p := ledger_tail hTL hp labels
  have hM := mersenne_tail M m hm (fun p hp => hlo p (hLT (mem_filter.mp hp).1))
    (fun _ hp => (mem_filter.mp hp).2)
  have m5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
  have hle {p : ℕ} (hp : p ∈ L) : C p ≤ C m := by
    have hmp : (m : ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
    dsimp [C]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have cp {p : ℕ} (hp : p ∈ L) : 0 ≤ C p := by
    have hmp : (m : ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
    exact div_nonneg (by linarith) (by linarith)
  have one : 1 ≤ C m := by dsimp [C]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have count := resource_bound hX budget labels
  change Dset.card + ternary X ≤ (free X).card + 4 at count
  have bx := (sum_le_sum_of_subset_of_nonneg (f := fun p => cost p 3) hX
    (fun _ _ _ => Nat.zero_le _)).trans budget
  change ternary X ≤ 4 at bx
  have hD : (∏ p ∈ Dset, C p) ≤ (C m) ^ ((free X).card + (4 - ternary X)) := calc
    _ ≤ ∏ _p ∈ Dset, C m := prod_le_prod (fun p hp => cp (mem_filter.mp hp).1)
      (fun p hp => hle (mem_filter.mp hp).1)
    _ = (C m) ^ Dset.card := by simp
    _ ≤ _ := pow_le_pow_right₀ one (by omega)
  have split : (∏ p ∈ M, C p) * (∏ p ∈ Dset, C p) = ∏ p ∈ L, C p :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← split] at hpath
  calc
    _ ≤ _ := hpath
    _ = (∏ p ∈ Dset, C p) * (∏ p ∈ M, C p) := mul_comm _ _
    _ ≤ _ := mul_le_mul hD hM (prod_nonneg fun p hp => cp (mem_filter.mp hp).1)
      (pow_nonneg (by linarith : 0 ≤ C m) _)

theorem abundance_split {p : ℕ} {T : Finset ℕ} (hp : p ∈ T) :
    abundance T = (((p : ℚ) + 1) / p) * abundance (T.erase p) :=
  (Finset.mul_prod_erase _ _ hp).symm

private theorem abundance_ge_one {T : Finset ℕ} (hp : ∀ p ∈ T, 0 < p) : 1 ≤ abundance T := by
  apply Finset.one_le_prod
  intro p h
  have h' : (0 : ℚ) < p := by exact_mod_cast hp p h
  exact (le_div_iff₀ h').mpr (by linarith)

private theorem quotient_lower {T : Finset ℕ} {p s t : ℕ} (hp : p ∈ T)
    (pos : ∀ q ∈ T, 0 < q) (hs : 0 < s) (sub : (s : ℚ) * abundance T < t) :
    s / (t - s) + 1 ≤ p := by
  have ap := abundance_ge_one pos
  have sp : (s : ℚ) ≤ s * abundance T := by
    simpa using mul_le_mul_of_nonneg_left ap (show (0 : ℚ) ≤ s by positivity)
  have st : s < t := by exact_mod_cast sp.trans_lt sub
  have ppos : (0 : ℚ) < p := by exact_mod_cast pos p hp
  have tail := abundance_ge_one (T := T.erase p) (fun q hq => pos q (mem_of_mem_erase hq))
  rw [abundance_split hp] at sub
  have fac : (0 : ℚ) ≤ ((p : ℚ) + 1) / p := by positivity
  have lb := mul_le_mul_of_nonneg_left
    (show ((p : ℚ) + 1) / p ≤ ((p : ℚ) + 1) / p * abundance (T.erase p) by
      simpa using mul_le_mul_of_nonneg_left tail fac) (show (0 : ℚ) ≤ s by positivity)
  have sineq := lb.trans_lt sub
  rw [← mul_div_assoc, div_lt_iff₀ ppos] at sineq
  have num : (s : ℚ) < (t - s : ℕ) * (p : ℚ) := by rw [Nat.cast_sub st.le]; nlinarith
  have hn : s < p * (t - s) := by rw [mul_comm]; exact_mod_cast num
  exact (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt st)).mpr hn

private theorem coarse_cut {P X : Finset ℕ} (hX : X ⊆ P) (hpr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0)
    {s t m c : ℕ} (cm : c = (free X).card + (4 - ternary X)) (hm : 5 ≤ m)
    (hlo : ∀ q ∈ P \ X, m ≤ q)
    (cap : (D + 1) * s * (m + 1) ^ (c + 1) < D * t * (m - 1) ^ c * (m - 3)) :
    strictGap s t (P \ X) := by
  have m5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
  have cv : (((D : ℚ) + 1) * s * ((m : ℚ) + 1) ^ (c + 1)) <
      (D : ℚ) * t * ((m : ℚ) - 1) ^ c * ((m : ℚ) - 3) := by
    have m1 : 1 ≤ m := by omega
    have m3 : 3 ≤ m := by omega
    exact_mod_cast cap
  have den1 : (0 : ℚ) < ((m : ℚ) - 1) ^ c := pow_pos (by linarith) _
  have den2 : (0 : ℚ) < ((m : ℚ) - 3) := by linarith
  have cmp : ((D : ℚ) + 1) * s * tailCap m c < (D : ℚ) * t := by
    rw [tailCap, div_pow, div_mul_div_comm, ← mul_div_assoc, div_lt_iff₀ (mul_pos den1 den2)]
    rw [pow_succ] at cv
    linarith only [show (((D : ℚ) + 1) * s) * (((m : ℚ) + 1) ^ c * ((m : ℚ) + 1)) <
      (D : ℚ) * t * (((m : ℚ) - 1) ^ c * ((m : ℚ) - 3)) by linarith only [cv]]
  have ub := coarse_tail hX hpr budget labels hm hlo
  rw [← cm] at ub
  unfold strictGap
  push_cast
  exact (mul_le_mul_of_nonneg_left ub (by positivity)).trans_lt cmp

private theorem complete_step {P X : Finset ℕ} (hX : X ⊆ P) (hpr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0)
    {s t B minP c : ℕ} (hs : 0 < s) (cm : c = (free X).card + (4 - ternary X))
    (small : (D + 1) * s < D * t) (B5 : 5 ≤ B)
    (cap : (D + 1) * s * (B + 1) ^ (c + 1) < D * t * (B - 1) ^ c * (B - 3))
    (lb : ∀ p ∈ P \ X, minP ≤ p)
    (child : ∀ p ∈ P \ X, (∀ q ∈ P \ X, p ≤ q) → max minP (s / (t - s) + 1) ≤ p → p < B →
      ((s * (p + 1) : ℕ) : ℚ) * abundance (P \ insert p X) < (t * p : ℕ) →
      strictGap (s * (p + 1)) (t * p) (P \ insert p X))
    (sub : (s : ℚ) * abundance (P \ X) < t) : strictGap s t (P \ X) := by
  classical
  let T := P \ X
  have hTP : T ⊆ P := sdiff_subset
  rcases T.eq_empty_or_nonempty with empty | ne
  · change strictGap s t T
    simpa [strictGap, empty, abundance] using
      (show (((D + 1) * s : ℕ) : ℚ) < ((D * t : ℕ) : ℚ) by exact_mod_cast small)
  let p := T.min' ne
  have pm : p ∈ T := min'_mem _ _
  have least : ∀ q ∈ T, p ≤ q := fun q hq => min'_le _ _ hq
  by_cases b : B ≤ p
  · exact coarse_cut hX hpr budget labels cm B5 (fun q hq => b.trans (least q hq)) cap
  have npos (q) (hq : q ∈ T) : 0 < q := by have := (hpr q (hTP hq)).2; omega
  have pl := quotient_lower pm npos hs sub
  have pe : P \ insert p X = T.erase p := by ext z; simp [T, and_assoc, and_comm]
  have posp : (0 : ℚ) < p := by exact_mod_cast npos p pm
  have wt : (s : ℚ) * abundance T * (p : ℚ) =
      ((s * (p + 1) : ℕ) : ℚ) * abundance (P \ insert p X) := by
    rw [pe, abundance_split pm]
    push_cast
    field_simp
  have ch := child p pm least (max_le (lb p pm) pl) (lt_of_not_ge b) (by
    rw [← wt, Nat.cast_mul]
    exact mul_lt_mul_of_pos_right sub posp)
  unfold strictGap at ch ⊢
  change (((D + 1 : ℕ) : ℚ) * s * abundance T) < _
  apply (mul_lt_mul_iff_left₀ posp).mp
  rw [Nat.cast_mul t p] at ch
  linarith only [show (((D + 1 : ℕ) : ℚ)) * ((s : ℚ) * abundance T * (p : ℚ)) <
    (D : ℚ) * ((t : ℚ) * (p : ℚ)) by
    rw [wt]; simpa only [mul_assoc] using ch]

private theorem update_labels {labels : List ℕ} {p : ℕ} {X : Finset ℕ}
    (ld : labels.Nodup) (leq : labels.toFinset = free X) (pX : p ∉ X)
    (newFree : free (insert p X) = insert p ((free X).filter (fun r => ¬ r ∣ p + 1))) :
    let ls := p :: labels.filter (fun r => (p + 1) % r != 0)
    ls.Nodup ∧ ls.toFinset = free (insert p X) := by
  intro ls
  have pn : p ∉ labels := by
    intro hp
    have h : p ∈ labels.toFinset := List.mem_toFinset.mpr hp
    exact pX (mem_filter.mp (leq ▸ h)).1
  constructor
  · apply List.nodup_cons.mpr
    exact ⟨fun hm => pn (List.mem_filter.mp hm).1, ld.filter _⟩
  · rw [newFree, ← leq]
    ext r
    simp [ls, Nat.dvd_iff_mod_eq_zero]

private theorem budget_update {X : Finset ℕ} {p j : ℕ} (pX : p ∉ X) (hj : j = cost p 3) :
    4 - ternary X - j = 4 - ternary (insert p X) := by
  simp only [ternary, sum_insert pX, hj]
  omega

private theorem nextfactor {P X : Finset ℕ} {p : ℕ} (hx : X ⊆ P)
    (hpr : ∀ q ∈ P, q.Prime ∧ 3 < q) (budget : (∑ q ∈ P, cost q 3) ≤ 4)
    (labels : ∀ r, 3 < r → (∑ q ∈ P, cost q r) ≤ if r ∈ P then 1 else 0)
    (hp : p ∈ P \ X) (hmin : ∀ q ∈ P \ X, p ≤ q) :
    ∃ U ⊆ free X, ∃ i j : ℕ, U = (free X).filter (fun r => r ∣ p + 1) ∧ j = cost p 3 ∧
      0 < i ∧ j + (∑ q ∈ X, cost q 3) ≤ 4 ∧
      p + 1 = 2 ^ i * 3 ^ j * (∏ r ∈ U, r) := by
  classical
  let U := (p + 1).primeFactors.filter fun r => 3 < r
  obtain ⟨hpP, hpX⟩ := mem_sdiff.mp hp
  obtain ⟨pp, _⟩ := hpr p hpP
  have oddp := pp.odd_of_ne_two (by have := (hpr p hpP).2; omega)
  have two : 2 ∣ p + 1 := by obtain ⟨u, hu⟩ := oddp; omega
  have inside {r : ℕ} (hu : r ∈ U) : r ∈ free X ∧ cost p r = 1 := by
    obtain ⟨hr, r3⟩ := mem_filter.mp hu
    have prime := Nat.prime_of_mem_primeFactors hr
    have dv := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨forced, uniq⟩ := label_facts labels prime r3
    have rP := forced p hpP dv
    have dv₂ := (prime.odd_of_ne_two (by omega)).coprime_two_left.mul_dvd_of_dvd_of_dvd two dv
    have le := Nat.le_of_dvd (by omega : 0 < p + 1) dv₂
    have rX : r ∈ X := by
      by_contra hn
      have := hmin r (mem_sdiff.mpr ⟨rP, hn⟩)
      omega
    have u := labels r r3
    rw [if_pos rP] at u
    have l := single_le_sum (f := fun q => cost q r) (fun _ _ => Nat.zero_le _) hpP
    have pos : 0 < cost p r := prime.factorization_pos_of_dvd (by omega) dv
    refine ⟨mem_filter.mpr ⟨rX, ?_⟩, by omega⟩
    intro q hq hd
    exact hpX (uniq q (hx hq) p hpP hd dv ▸ hq)
  have identified : U = (free X).filter (fun r => r ∣ p + 1) := by
    ext r
    constructor
    · intro hr
      exact mem_filter.mpr ⟨(inside hr).1, Nat.dvd_of_mem_primeFactors (mem_filter.mp hr).1⟩
    · intro hr
      obtain ⟨hf, dv⟩ := mem_filter.mp hr
      obtain ⟨pr, gt⟩ := hpr r (hx (mem_filter.mp hf).1)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr, dv, by omega⟩, gt⟩
  refine ⟨U, fun _ hr => (inside hr).1, cost p 2, cost p 3, identified, rfl,
    Nat.prime_two.factorization_pos_of_dvd (by omega) two, ?_, ?_⟩
  · have sub : insert p X ⊆ P := insert_subset hpP hx
    have h := (sum_le_sum_of_subset_of_nonneg (f := fun q => cost q 3) sub
      (fun _ _ _ => Nat.zero_le _)).trans budget
    rwa [sum_insert hpX] at h
  · let S := insert 2 (insert 3 U)
    have cover : (p + 1).primeFactors ⊆ S := by
      intro r hr
      by_cases h : 3 < r
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hr, h⟩))
      · have low := (Nat.prime_of_mem_primeFactors hr).two_le
        rcases (by omega : r = 2 ∨ r = 3) with rfl | rfl <;> simp [S]
    have n3 : 3 ∉ U := fun h => (lt_irrefl 3) (mem_filter.mp h).2
    have n2 : 2 ∉ insert 3 U := by
      simp only [mem_insert, Nat.reduceEqDiff, false_or]
      exact fun h => (by have := (mem_filter.mp h).2; omega)
    calc
      p + 1 = ∏ r ∈ (p + 1).primeFactors, r ^ cost p r :=
        Nat.prod_primeFactors_pow_factorization (by omega)
      _ = ∏ r ∈ S, r ^ cost p r := by
        apply prod_subset cover
        intro r _ hr
        have hz : (p + 1).factorization r = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa using hr)
        simp [cost, hz]
      _ = _ := by
        unfold S
        rw [prod_insert n2, prod_insert n3, mul_assoc]
        have eq : (∏ r ∈ U, r ^ cost p r) = ∏ r ∈ U, r :=
          prod_congr rfl (fun r hr => by simp [(inside hr).2])
        rw [eq]

private theorem free_insert {X U : Finset ℕ} {p : ℕ} (hpp : p.Prime) (h3 : 3 < p)
    (hX : ∀ q ∈ X, q.Prime ∧ 3 < q ∧ q < p)
    (idU : U = (free X).filter fun r => r ∣ p + 1) :
    free (insert p X) = insert p (free X \ U) := by
  classical
  have no (q : ℕ) (hq : q ∈ insert p X) : ¬ p ∣ q + 1 := by
    rcases mem_insert.mp hq with rfl | hq
    · intro h
      exact hpp.not_dvd_one ((Nat.dvd_add_left (dvd_refl q)).mp (by simpa [add_comm] using h))
    · obtain ⟨pr, gt, lt⟩ := hX q hq
      obtain ⟨u, hu⟩ := hpp.odd_of_ne_two (by omega)
      obtain ⟨v, hv⟩ := pr.odd_of_ne_two (by omega)
      intro dvd
      have := Nat.le_of_dvd (by omega : 0 < q + 1) dvd
      omega
  ext r
  by_cases hr : r = p
  · subst r
    exact iff_of_true (mem_filter.mpr ⟨mem_insert_self .., no⟩) (mem_insert_self ..)
  · simp only [idU, free, mem_filter, forall_mem_insert]
    simp only [mem_insert, hr, false_or, mem_sdiff, mem_filter]
    tauto

def capOK (m s t c : ℕ) : Bool :=
  decide ((D + 1) * s * (m + 1) ^ (c + 1) < D * t * (m - 1) ^ c * (m - 3))

def supportProducts (B : ℕ) : List ℕ → ℕ → List ℕ
  | [], u => [u]
  | r :: rs, u =>
    supportProducts B rs u ++
      (if 2 * (u * r) ≤ B + 1 then supportProducts B rs (u * r) else [])

/-- Product of trial factors for the candidates in this branch. -/
def trialProduct : ℕ :=
  1837234202621477327573055481794435518875745895344829605453383379229576911875696270449515661546972013079827646820993447925389400314779062940888352204847372981541610

def trialFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 109, 113, 127, 131, 139, 149, 179, 181, 193, 223, 227, 229, 233, 263, 269, 271, 311, 331, 359, 367, 397, 409, 457, 467, 503, 593, 1051, 1129, 1171, 1303, 1381, 1483, 2111, 2609, 3389, 3659, 3917, 5821, 6529, 7247, 8089, 9241, 10103, 20047]

def testDivisor (p : ℕ) : ℕ :=
  (trialFactors.find? (fun r => p % r == 0)).getD 1

def possiblePrime (p : ℕ) : Bool :=
  let g := p.gcd trialProduct
  g == 1 || (g == p && (p.gcd (testDivisor p) == p || p.gcd (testDivisor p) == 1))

def powersFor (low B u : ℕ) : List ℕ :=
  let start := max 1 (low.log2 - u.log2)
  let stop := ((B + 1) / u).log2 + 1
  (List.range (stop - start)).map (fun k => 2 ^ (start + k) * u - 1)

def options (low B budget : ℕ) (labels : List ℕ) : List (ℕ × ℕ) :=
  (supportProducts B labels 1).flatMap fun v =>
    (List.range (budget + 1)).flatMap fun j =>
      ((powersFor low B (v * 3 ^ j)).filter fun p =>
        low ≤ p && p ≤ B && p != 23 && p != 137 && p != 547 && possiblePrime p).map fun p => (p, j)

def exactCut (s t c : ℕ) : ℕ :=
  (D * t * (2 * c + 3) + (D + 1) * s) / (D * t - (D + 1) * s) + 1

def linearReplay : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, s, t, minP, b, ls =>
    if t ≤ s then true else if D * t ≤ (D + 1) * s then false else
    let lo := max minP (s / (t - s) + 1)
    let B := exactCut s t (ls.length + b)
    if B ≤ lo then true else
    (options lo (B - 1) b ls).all fun pj =>
      linearReplay f (s * (pj.1 + 1)) (t * pj.1) (pj.1 + 1) (b - pj.2)
        (pj.1 :: ls.filter (fun r => (pj.1 + 1) % r != 0))

private theorem mem_supportProducts {B : ℕ} (labels : List ℕ) (test : ℕ → Bool)
    (pos : ∀ r ∈ labels, 0 < r) (u : ℕ)
    (leB : 2 * (u * (labels.filter test).prod) ≤ B + 1) :
    u * (labels.filter test).prod ∈ supportProducts B labels u := by
  induction labels generalizing u with
  | nil => simp [supportProducts]
  | cons r rs ih =>
    have prs : ∀ x ∈ rs, 0 < x := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    by_cases hr : test r = true
    · simp [hr, ← Nat.mul_assoc] at leB ⊢
      have pv : 0 < (rs.filter test).prod :=
        List.prod_pos (fun x hx => prs x (List.mem_filter.mp hx).1)
      have small := Nat.le_mul_of_pos_right (u * r) pv
      have full : 2 * ((u * r) * (rs.filter test).prod) ≤ B + 1 := by
        simpa only [Nat.mul_assoc] using leB
      have hbound : 2 * (u * r) ≤ B + 1 := (Nat.mul_le_mul_left 2 small).trans full
      exact List.mem_append_right _ (by simpa only [if_pos hbound] using ih prs (u * r) full)
    · simp [hr] at leB ⊢
      exact List.mem_append_left _ (ih prs u leB)

private theorem log2_mul_pow (u i : ℕ) (hu : 0 < u) :
    Nat.log 2 (2 ^ i * u) = Nat.log 2 u + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_right_comm (2 ^ i) 2 u,
      Nat.log_mul_base (by decide) (by positivity), ih]
    omega

private theorem mem_powersFor {p low B u i : ℕ} (hu : 0 < u) (hi : 1 ≤ i)
    (hp : p + 1 = 2 ^ i * u) (hlo : low ≤ p) (hhi : p ≤ B) :
    p ∈ powersFor low B u := by
  let start := max 1 (low.log2 - u.log2)
  have lowLog := Nat.log_mono_right (b := 2) (show low ≤ 2 ^ i * u by omega)
  rw [log2_mul_pow u i hu] at lowLog
  have hs : start ≤ i := by
    dsimp [start]
    simp only [Nat.log2_eq_log_two]
    omega
  have hdiv : 2 ^ i ≤ (B + 1) / u := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  have hstop := Nat.le_log_of_pow_le (by decide : 1 < 2) hdiv
  rw [← Nat.log2_eq_log_two] at hstop
  apply List.mem_map.mpr
  refine ⟨i - start, List.mem_range.mpr ?_, ?_⟩
  · change i - start < ((B + 1) / u).log2 + 1 - start
    omega
  · change 2 ^ (start + (i - start)) * u - 1 = p
    rw [Nat.add_sub_of_le hs, ← hp]
    omega

private theorem possiblePrime_of_prime {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  have h := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p trialProduct)
  have k := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (testDivisor p))
  simp only [possiblePrime, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  tauto

private theorem mem_options {p low B i j budget : ℕ} {labels : List ℕ}
    (test : ℕ → Bool) (pos : ∀ r ∈ labels, 0 < r) (hlo : low ≤ p) (hhi : p ≤ B)
    (hi : 1 ≤ i) (hj : j ≤ budget)
    (eq : p + 1 = 2 ^ i * ((labels.filter test).prod * 3 ^ j))
    (h23 : p ≠ 23) (h137 : p ≠ 137) (h547 : p ≠ 547) (pass : possiblePrime p = true) :
    (p, j) ∈ options low B budget labels := by
  let v := (labels.filter test).prod
  have hv : 0 < v := List.prod_pos (fun x hx => pos x (List.mem_filter.mp hx).1)
  have h3 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ≤ 2 ^ i := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    rw [hk, pow_add]
    have := Nat.one_le_pow k 2 (by decide)
    omega
  change p + 1 = 2 ^ i * (v * 3 ^ j) at eq
  have hv2 : 2 * v ≤ p + 1 := calc
    2 * v ≤ 2 ^ i * (v * 3 ^ j) := Nat.mul_le_mul h2 (Nat.le_mul_of_pos_right v h3)
    _ = p + 1 := eq.symm
  have hmem : v ∈ supportProducts B labels 1 := by
    simpa [v] using mem_supportProducts labels test pos 1
      (by simpa [v] using hv2.trans (Nat.succ_le_succ hhi))
  apply List.mem_flatMap.mpr
  refine ⟨v, hmem, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨p, List.mem_filter.mpr ⟨mem_powersFor (Nat.mul_pos hv (by positivity)) hi eq hlo hhi,
    by simp [hlo, hhi, h23, h137, h547, pass]⟩, rfl⟩

private theorem linear_power (x u : ℚ) (hu : 0 ≤ u) (hx : u ≤ x) (n : ℕ) :
    (x - n * u) * x ^ n ≤ x * (x - u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have x0 := hu.trans hx
    have non : 0 ≤ (n : ℚ) * u ^ 2 * x ^ n := by positivity
    have old := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx)
    nlinarith only [non, old]

private theorem linear_cap {m c s t : ℕ} (hm : 5 ≤ m)
    (h : (D + 1) * s * (m + 1) < D * t * (m - 2 * c - 3)) :
    (D + 1) * s * (m + 1) ^ (c + 1) < D * t * (m - 1) ^ c * (m - 3) := by
  have hz : 0 < m - 2 * c - 3 := by
    by_contra! h0; rw [show m - 2 * c - 3 = 0 by omega] at h; omega
  have hm' : 2 * c + 3 < m := by omega
  let x : ℚ := (m : ℚ) + 1
  let l : ℚ := (D + 1) * s
  let r : ℚ := (D : ℚ) * t
  have m5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
  have xpos : 0 < x := by dsimp [x]; linarith
  have cpos : 0 ≤ (c : ℚ) := by positivity
  have rpos : 0 ≤ r := by dsimp [r]; positivity
  have power := linear_power x 2 (by norm_num) (by dsimp [x]; linarith) c
  have prodle : (x - 2 * c - 4) * x ^ (c + 1) ≤ x * (x - 2) ^ c * (x - 4) := by
    have prod := mul_le_mul_of_nonneg_right power (show 0 ≤ x - 4 by dsimp [x]; linarith)
    have non : 0 ≤ 8 * (c : ℚ) * x ^ c := by positivity
    rw [pow_succ]
    nlinarith only [prod, non]
  have diff : (↑(m - 2 * c - 3) : ℚ) = x - 2 * c - 4 := by
    have hc : 2 * c ≤ m := by omega
    have h3 : 3 ≤ m - 2 * c := by omega
    push_cast [Nat.cast_sub h3, Nat.cast_sub hc]
    dsimp only [x]
    ring
  have lin : l * x < r * (x - 2 * c - 4) := by
    rw [← diff]
    dsimp [l, r, x]
    exact_mod_cast h
  have lhs := mul_lt_mul_of_pos_right lin (pow_pos xpos (c + 1))
  have rhs := mul_le_mul_of_nonneg_left prodle rpos
  have cut : l * x ^ (c + 1) < r * (x - 2) ^ c * (x - 4) := by
    apply (mul_lt_mul_iff_left₀ xpos).mp
    nlinarith only [lhs, rhs]
  have hx2 : x - 2 = (m : ℚ) - 1 := by dsimp [x]; ring
  have hx4 : x - 4 = (m : ℚ) - 3 := by dsimp [x]; ring
  rw [hx2, hx4] at cut
  dsimp only [l, r, x] at cut
  have m1 : 1 ≤ m := by omega
  have m3 : 3 ≤ m := by omega
  exact_mod_cast cut

private theorem exactCut_cap {s t c m : ℕ} (hm : 5 ≤ m)
    (gap : (D + 1) * s < D * t) (hc : exactCut s t c ≤ m) : capOK m s t c = true := by
  let L := (D + 1) * s
  let R := D * t
  have g : L < R := gap
  have q : (R * (2 * c + 3) + L) / (R - L) < m := hc
  have lt := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt g)).mp q
  have exactR : (R - L) + L = R := by omega
  have mR : m * R = m * (R - L) + m * L := by rw [← Nat.mul_add, exactR]
  have mlarge : 2 * c + 3 < m := by
    by_contra! le
    have b := Nat.mul_le_mul_left R le
    nlinarith only [b, lt, mR]
  have diff : (m - 2 * c - 3) + (2 * c + 3) = m := by omega
  have rsum := congrArg (fun x : ℕ => R * x) diff
  rw [Nat.mul_add] at rsum
  have lin : L * (m + 1) < R * (m - 2 * c - 3) := by nlinarith only [rsum, lt, mR]
  exact decide_eq_true (linear_cap hm lin)

theorem linear_replay_sound
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3 < p) (tern : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0)
    (no23 : 23 ∉ P) (no137 : 137 ∉ P) (no547 : 547 ∉ P)
    (fuel : ℕ) (s t minP b : ℕ) (ls : List ℕ) (X : Finset ℕ)
    (hx : X ⊆ P) (hpref : ∀ r ∈ X, r < minP) (hres : ∀ r ∈ P \ X, minP ≤ r)
    (min5 : 5 ≤ minP) (hs : 0 < s) (hb : b = 4 - ternary X)
    (hls : ls.toFinset = free X) (nodup : ls.Nodup)
    (run : linearReplay fuel s t minP b ls = true)
    (sub : (s : ℚ) * abundance (P \ X) < t) : strictGap s t (P \ X) := by
  induction fuel generalizing s t minP b ls X with
  | zero => simp [linearReplay] at run
  | succ fuel ih =>
    have one := abundance_ge_one (T := P \ X) (fun q hq => (hp q (mem_sdiff.mp hq).1).1.pos)
    have lowprod : (s : ℚ) ≤ (s : ℚ) * abundance (P \ X) := by
      simpa using mul_le_mul_of_nonneg_left one (by positivity : (0 : ℚ) ≤ s)
    have st : s < t := by exact_mod_cast lowprod.trans_lt sub
    simp only [linearReplay, if_neg (not_le_of_gt st)] at run
    split at run
    · contradiction
    next small =>
      let lo := max minP (s / (t - s) + 1)
      let c := ls.length + b
      have lo5 : 5 ≤ lo := min5.trans (le_max_left ..)
      have cval : c = (free X).card + (4 - ternary X) := by
        rw [← hls, List.toFinset_card_of_nodup nodup, ← hb]
      have close (B : ℕ) (B5 : 5 ≤ B) (cap : capOK B s t c = true)
          (rec : ∀ p ∈ P \ X, (∀ q ∈ P \ X, p ≤ q) → lo ≤ p → p < B →
            ((s * (p + 1) : ℕ) : ℚ) * abundance (P \ insert p X) < (t * p : ℕ) →
            strictGap (s * (p + 1)) (t * p) (P \ insert p X)) : strictGap s t (P \ X) :=
        complete_step hx hp tern labels hs cval (lt_of_not_ge small) B5
          (of_decide_eq_true cap) hres rec sub
      let B := exactCut s t c
      by_cases done : B ≤ lo
      · exact close lo lo5 (exactCut_cap lo5 (lt_of_not_ge small) done)
          (fun _ _ _ h₁ h₂ => False.elim (not_lt_of_ge h₁ h₂))
      · have B5 : 5 ≤ B := lo5.trans (le_of_not_ge done)
        have hr : ∀ pj ∈ options lo (B - 1) b ls,
            linearReplay fuel (s * (pj.1 + 1)) (t * pj.1) (pj.1 + 1) (b - pj.2)
              (pj.1 :: ls.filter (fun r => (pj.1 + 1) % r != 0)) = true := by
          change (if B ≤ lo then true else _) = true at run
          simpa only [if_neg done, List.all_eq_true] using run
        apply close B B5 (exactCut_cap B5 (lt_of_not_ge small) (le_refl B))
        intro p pm least lop pB tailSub
        obtain ⟨pP, pX⟩ := mem_sdiff.mp pm
        have pp := hp p pP
        obtain ⟨U, Usub, i, j, Uid, jid, ipos, jcap, fact⟩ := nextfactor hx hp tern labels pm least
        have poss : ∀ r ∈ ls, 0 < r := by
          intro r hm
          have hm' : r ∈ free X := hls ▸ List.mem_toFinset.mpr hm
          exact (hp r (hx (mem_filter.mp hm').1)).1.pos
        have jb : j ≤ b := by change j + ternary X ≤ 4 at jcap; omega
        have op : (p, j) ∈ options lo (B - 1) b ls := by
          let test := fun r => decide (r ∈ U)
          have eqset : (ls.filter test).toFinset = U := by
            ext r
            simp only [List.mem_toFinset, List.mem_filter, test, decide_eq_true_eq]
            exact ⟨And.right, fun hu => ⟨List.mem_toFinset.mp ((hls ▸ Usub) hu), hu⟩⟩
          have hmap := List.prod_toFinset (fun x : ℕ => x) (nodup.filter test)
          rw [eqset] at hmap
          have eqprod : (∏ r ∈ U, r) = (ls.filter test).prod := by simpa using hmap
          apply mem_options test poss lop (by omega) ipos jb _
            (fun h => no23 (h ▸ pP)) (fun h => no137 (h ▸ pP)) (fun h => no547 (h ▸ pP))
            (possiblePrime_of_prime pp.1)
          rw [← eqprod, fact]
          ring
        have fnew := free_insert pp.1 pp.2 (fun q hq =>
          ⟨(hp q (hx hq)).1, (hp q (hx hq)).2, (hpref q hq).trans_le (hres p pm)⟩) Uid
        have ds : free X \ U = (free X).filter fun r => ¬ r ∣ p + 1 := by
          ext r
          simp only [Uid, mem_sdiff, mem_filter]
          tauto
        rw [ds] at fnew
        obtain ⟨nd, lsnew⟩ := update_labels nodup hls pX fnew
        apply ih (s * (p + 1)) (t * p) (p + 1) (b - j) _ (insert p X)
          (insert_subset pP hx) _ _ (by omega) (by positivity) _ lsnew nd
          (hr (p, j) op) tailSub
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · omega
          · have := hpref q hq; have := hres p pm; omega
        · intro q hq
          obtain ⟨qp, qn⟩ := mem_sdiff.mp hq
          have qm : q ∈ P \ X := mem_sdiff.mpr ⟨qp, fun h => qn (mem_insert_of_mem h)⟩
          have qne : q ≠ p := fun h => qn (mem_insert.mpr (Or.inl h))
          have := least q qm
          omega
        · rw [hb]
          exact budget_update pX jid

private theorem checkChildren {fuel s t minP b : ℕ} {ls : List ℕ}
    (small : (D + 1) * s < D * t)
    (children : ∀ pj ∈ options (max minP (s / (t - s) + 1))
      (exactCut s t (ls.length + b) - 1) b ls,
      linearReplay fuel (s * (pj.1 + 1)) (t * pj.1) (pj.1 + 1) (b - pj.2)
        (pj.1 :: ls.filter (fun r => (pj.1 + 1) % r != 0)) = true) :
    linearReplay (fuel + 1) s t minP b ls = true := by
  rw [linearReplay]
  split
  · rfl
  · rw [if_neg (not_le_of_gt small)]
    change (if exactCut s t (ls.length + b) ≤ max minP (s / (t - s) + 1) then true else _) = true
    split
    · rfl
    · exact List.all_eq_true.mpr children

private theorem branch17_31 : linearReplay 33 2359296 2774655 32 1 [31, 17, 13, 5] = true := by
  apply checkChildren (by decide)
  have options_eq : options 32 92 1 [31, 17, 13, 5] = [(47, 1), (79, 0), (59, 1), (67, 0), (61, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 32 92 1 [31, 17, 13, 5] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_8191 : linearReplay 24 2928214154176474518650880 2930674213894334350144455 8192 0 [8191, 127, 103, 73, 67, 61, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 8192 21442 0 [8191, 127, 103, 73, 67, 61, 47] = [(11467, 0), (9343, 0), (13723, 0), (9781, 0), (13183, 0), (15493, 0), (18541, 0), (16381, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 8192 21442 0 [8191, 127, 103, 73, 67, 61, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381_131071 : linearReplay 18 23598629250595530581006243359684583235930260766720 23598905816500372582567245267515291828581516620765 131072 0 [131071, 16381, 15607, 13183, 9343, 127, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 131072 1706565 0 [131071, 16381, 15607, 13183, 9343, 127, 67, 47] = [(524287, 0), (770047, 0), (272287, 0), (1599691, 0), (1251961, 0), (499423, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 131072 1706565 0 [131071, 16381, 15607, 13183, 9343, 127, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381_68071_499423_524287 : linearReplay 16 3209110621521719489661949563837550945691605914010386054512640 3209113024617074806193649462224345109790677433158229941171765 524288 0 [524287, 499423, 68071, 16381, 13183, 9343, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 1335408 24037344 0 [524287, 499423, 68071, 16381, 13183, 9343, 47] = [(1756483, 0), (2478403, 0), (3079627, 0), (2178271, 0), (8713087, 0), (12797347, 0), (16777183, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 1335408 24037344 0 [524287, 499423, 68071, 16381, 13183, 9343, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381_68071_499423 : linearReplay 17 6120892756503523806880854728388883487113200977345249280 6120909014751605144116961630222273506286971512088283595 499424 0 [499423, 68071, 16381, 13183, 9343, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 499424 6023682 0 [499423, 68071, 16381, 13183, 9343, 47] = [(524287, 0), (770047, 0), (1756483, 0), (2478403, 0), (3079627, 0), (2178271, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 499424 6023682 0 [499423, 68071, 16381, 13183, 9343, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381_68071_499423_524287
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381_68071 : linearReplay 18 12255904314777671491319709762424079513826329886720 12255961408969160699681355544743180643036006575765 68072 0 [68071, 16381, 15607, 13183, 9343, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 214662 3434593 0 [68071, 16381, 15607, 13183, 9343, 47] = [(524287, 0), (770047, 0), (1756483, 0), (2478403, 0), (499423, 0), (3079627, 0), (2178271, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 214662 3434593 0 [68071, 16381, 15607, 13183, 9343, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381_68071_499423
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381 : linearReplay 19 180043252949489826820421168210484186065141760 180046736627479553696601424170985891834055715 16382 0 [16381, 15607, 13183, 9343, 127, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 51682 930292 0 [16381, 15607, 13183, 9343, 127, 67, 47] = [(131071, 0), (524287, 0), (770047, 0), (68071, 0), (272287, 0), (499423, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 51682 930292 0 [16381, 15607, 13183, 9343, 127, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381_131071
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381_68071
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607 : linearReplay 20 10990309666065793359810839226619715911680 10991193249952967077504512799645070010015 15608 0 [15607, 13183, 9343, 8191, 127, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 15608 223906 0 [15607, 13183, 9343, 8191, 127, 67, 47] = [(131071, 0), (34303, 0), (50383, 0), (68071, 0), (16381, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 15608 223906 0 [15607, 13183, 9343, 8191, 127, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607_16381

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183 : linearReplay 21 704145929399397319311304409701416960 704247661302810730922311321820021145 13184 0 [13183, 9343, 8191, 1951, 127, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 13184 124605 0 [13183, 9343, 8191, 1951, 127, 67, 47] = [(34303, 0), (50383, 0), (68071, 0), (15607, 0), (16381, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 13184 124605 0 [13183, 9343, 8191, 1951, 127, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183_15607
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321_274423_524287 : linearReplay 15 92261753844018956927308065095608595613059448444939806351378350080 92262045549743072807018773720828712778894942694483978248242593515 524288 0 [524287, 274423, 52321, 16381, 15607, 9343, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 524288 5693122 0 [524287, 274423, 52321, 16381, 15607, 9343, 47] = [(770047, 0), (1756483, 0), (3079627, 0), (1674271, 0), (2195383, 0), (1048573, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 524288 5693122 0 [524287, 274423, 52321, 16381, 15607, 9343, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321_274423_499423_524287 : linearReplay 14 46077734151795323544463903102309227255456601980165617847230781110353920 46077787574589334650499737027977438222174048965307271868672060781041845 524288 0 [524287, 499423, 274423, 52321, 16381, 9343, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 862511 15525210 0 [524287, 499423, 274423, 52321, 16381, 9343, 47] = [(1756483, 0), (3079627, 0), (1674271, 0), (6697087, 0), (2195383, 0), (1048573, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 862511 15525210 0 [524287, 499423, 274423, 52321, 16381, 9343, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321_274423_499423 : linearReplay 15 87886303237524649704864317135446981917298511467295871443234979840 87886572763752171330778251278359826244354807510594906737477871435 499424 0 [499423, 274423, 52321, 16381, 9343, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 499424 5217246 0 [499423, 274423, 52321, 16381, 9343, 47] = [(524287, 0), (770047, 0), (1756483, 0), (3079627, 0), (1674271, 0), (2195383, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 499424 5217246 0 [499423, 274423, 52321, 16381, 9343, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321_274423_499423_524287
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321_274423 : linearReplay 16 175975330055272973875633363906113806940192124261741268828160 175976222087793656541205053188098718409754471681510276333845 274424 0 [274423, 52321, 16381, 15607, 9343, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 274424 3156408 0 [274423, 52321, 16381, 15607, 9343, 47] = [(524287, 0), (770047, 0), (1756483, 0), (499423, 0), (3079627, 0), (1674271, 0), (2195383, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 274424 3156408 0 [274423, 52321, 16381, 15607, 9343, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321_274423_524287
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321_274423_499423
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321 : linearReplay 17 641253425557797327768829854189552688322421232332963840 641259012866245382279200552388461311223018739979922515 52322 0 [52321, 34303, 16381, 15607, 9343, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 114770 1836329 0 [52321, 34303, 16381, 15607, 9343, 47] = [(131071, 0), (524287, 0), (770047, 0), (1756483, 0), (499423, 0), (274423, 0), (1674271, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 114770 1836329 0 [52321, 34303, 16381, 15607, 9343, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321_274423
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303 : linearReplay 18 12255904314777671491319709762424079513826329886720 12256245348258737070759361487518612244089729553715 34304 0 [34303, 26161, 16381, 15607, 9343, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 35938 575015 0 [34303, 26161, 16381, 15607, 9343, 47] = [(131071, 0), (524287, 0), (499423, 0), (52321, 0), (274423, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 35938 575015 0 [34303, 26161, 16381, 15607, 9343, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303_52321
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_50383 : linearReplay 18 18000859462329705002875823713560366785932422021120 18001527836670843653210183069284034652770103026115 50384 0 [50383, 26161, 16381, 15607, 9343] = true := by
  apply checkChildren (by decide)
  have options_eq : options 50384 377065 0 [50383, 26161, 16381, 15607, 9343] = [(131071, 0), (52321, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 50384 377065 0 [50383, 26161, 16381, 15607, 9343] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161 : linearReplay 19 357273330071643875096773255667679556723015680 357293687090305135724553580955561095067187405 26162 0 [26161, 16381, 15607, 9343, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 26162 280821 0 [26161, 16381, 15607, 9343, 67, 47] = [(131071, 0), (34303, 0), (50383, 0), (52321, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 26162 280821 0 [26161, 16381, 15607, 9343, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_34303
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161_50383
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381 : linearReplay 20 13656193336581449243053790064508812656640 13657493486116934969020816519076529760605 16382 0 [16381, 15607, 9343, 127, 103, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 16382 189081 0 [16381, 15607, 9343, 127, 103, 67, 47] = [(131071, 0), (34303, 0), (50383, 0), (55207, 0), (68071, 0), (26161, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 16382 189081 0 [16381, 15607, 9343, 127, 103, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381_26161

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607 : linearReplay 21 833609653069310782752642538426859520 833739911245768571456004915394452705 15608 0 [15607, 9343, 8191, 127, 103, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 15608 115211 0 [15607, 9343, 8191, 127, 103, 67, 47] = [(34303, 0), (50383, 0), (55207, 0), (68071, 0), (26161, 0), (16381, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 15608 115211 0 [15607, 9343, 8191, 127, 103, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607_16381

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343 : linearReplay 22 53409126926531956865238501949440 53420895190989208140962703619815 9344 0 [9343, 8191, 1951, 127, 103, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 9344 81708 0 [9343, 8191, 1951, 127, 103, 67, 47] = [(34303, 0), (50383, 0), (13183, 0), (55207, 0), (68071, 0), (26161, 0), (15607, 0), (16381, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 9344 81708 0 [9343, 8191, 1951, 127, 103, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_13183
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343_15607
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191_13183 : linearReplay 22 75358083197709473385199530147840 75377037493611337998748937367015 13184 0 [13183, 8191, 1951, 127, 73, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 13184 71581 0 [13183, 8191, 1951, 127, 73, 67, 47] = [(34303, 0), (50383, 0), (13723, 0), (68071, 0), (18541, 0), (15607, 0), (16381, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 13184 71581 0 [13183, 8191, 1951, 127, 73, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951_8191 : linearReplay 23 5715874028952478260406517760 5717745391307846317131831705 8192 0 [8191, 1951, 127, 103, 73, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 8192 54996 0 [8191, 1951, 127, 103, 73, 67, 47] = [(34303, 0), (50383, 0), (9343, 0), (13723, 0), (9781, 0), (13183, 0), (18541, 0), (26161, 0), (15607, 0), (16381, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 8192 54996 0 [8191, 1951, 127, 103, 73, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_9343
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191_13183
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_1951 : linearReplay 24 697738528924863068897280 698052178159912869873255 1952 0 [1951, 127, 103, 73, 67, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 2225 35608 0 [1951, 127, 103, 73, 67, 47] = [(8191, 0), (34303, 0), (9343, 0), (13723, 0), (9781, 0), (13183, 0), (18541, 0), (26161, 0), (15607, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 2225 35608 0 [1951, 127, 103, 73, 67, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch17_19_31_37_47_61_67_73_103_127_1951_8191
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_2143_8191 : linearReplay 23 6278091146554361367987486720 6280434840375558512359567065 8192 0 [8191, 2143, 127, 103, 73, 61, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 8192 48233 0 [8191, 2143, 127, 103, 73, 61, 47] = [(31231, 0), (11467, 0), (9343, 0), (13723, 0), (13183, 0), (15493, 0), (18541, 0), (26161, 0), (16381, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 8192 48233 0 [8191, 2143, 127, 103, 73, 61, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127_2143 : linearReplay 24 766368548163374190428160 766748240797895069266215 2144 0 [2143, 127, 103, 73, 61, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 2144 32309 0 [2143, 127, 103, 73, 61, 47] = [(8191, 0), (31231, 0), (11467, 0), (9343, 0), (13723, 0), (13183, 0), (15493, 0), (18541, 0), (26161, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 2144 32309 0 [2143, 127, 103, 73, 61, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch17_19_31_37_47_61_67_73_103_127_2143_8191
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103_127 : linearReplay 25 357448016867245424640 357791992906157288505 128 0 [127, 103, 73, 67, 61, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 1040 16641 0 [127, 103, 73, 67, 61, 47] = [(8191, 0), (1951, 0), (11467, 0), (2143, 0), (9343, 0), (13723, 0), (9781, 0), (13183, 0), (15493, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 1040 16641 0 [127, 103, 73, 67, 61, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch17_19_31_37_47_61_67_73_103_127_8191
  · exact branch17_19_31_37_47_61_67_73_103_127_1951
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103_127_2143
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73_103 : linearReplay 26 2792562631775354880 2817259786662655815 104 0 [103, 73, 67, 61, 47] = true := by
  apply checkChildren (by decide)
  have options_eq : options 114 1596 0 [103, 73, 67, 61, 47] = [(127, 0), (751, 0), (487, 0), (823, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 114 1596 0 [103, 73, 67, 61, 47] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact branch17_19_31_37_47_61_67_73_103_127
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67_73 : linearReplay 27 26851563767070720 27352036763715105 74 0 [73, 67, 61, 47, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 74 764 0 [73, 67, 61, 47, 13] = [(127, 0), (103, 0), (751, 0), (487, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 74 764 0 [73, 67, 61, 47, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73_103
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61_67 : linearReplay 28 362858969825280 374685435119385 68 0 [67, 61, 47, 37, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 68 442 0 [67, 61, 47, 37, 13] = [(127, 0), (103, 0), (73, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 68 442 0 [67, 61, 47, 37, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67_73

private theorem branch17_19_31_37_47_61_73 : linearReplay 28 394875937751040 408239354682315 74 0 [73, 61, 47, 17, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 74 426 0 [73, 61, 47, 17, 13] = [(127, 0), (103, 0), (271, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 74 426 0 [73, 61, 47, 17, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_47_61 : linearReplay 29 5336161320960 5592319927155 62 0 [61, 47, 37, 17, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 62 304 0 [61, 47, 37, 17, 13] = [(127, 0), (103, 0), (67, 0), (271, 0), (73, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 62 304 0 [61, 47, 37, 17, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61_67
  · decide +kernel
  · exact branch17_19_31_37_47_61_73

private theorem branch17_19_31_37_47 : linearReplay 30 86067118080 91677375855 48 0 [47, 37, 31, 17, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 48 227 0 [47, 37, 31, 17, 13] = [(127, 0), (103, 0), (67, 0), (61, 0), (73, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 48 227 0 [47, 37, 31, 17, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_47_61
  · decide +kernel

private theorem branch17_19_31_37_61_67 : linearReplay 29 7559561871360 7972030534455 68 1 [67, 61, 37, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 68 269 1 [67, 61, 37, 13] = [(127, 0), (191, 1), (103, 0), (73, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 68 269 1 [67, 61, 37, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37_61 : linearReplay 30 111170027520 118985530365 62 1 [61, 37, 17, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 62 212 1 [61, 37, 17, 13] = [(127, 0), (191, 1), (103, 0), (67, 0), (101, 1), (73, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 62 212 1 [61, 37, 17, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_61_67
  · decide +kernel
  · decide +kernel

private theorem branch17_19_31_37 : linearReplay 31 1793064960 1950582465 38 1 [37, 31, 17, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 38 172 1 [37, 31, 17, 13] = [(127, 0), (47, 1), (103, 0), (67, 0), (101, 1), (61, 0), (73, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 38 172 1 [37, 31, 17, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact branch17_19_31_37_47
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37_61
  · decide +kernel

private theorem branch17_19_31 : linearReplay 32 47185920 52718445 32 1 [31, 19, 17, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 32 132 1 [31, 19, 17, 13] = [(127, 0), (47, 1), (103, 0), (67, 0), (101, 1), (37, 0), (113, 1), (61, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 32 132 1 [31, 19, 17, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch17_19_31_37
  · decide +kernel
  · decide +kernel

private theorem branch17_19 : linearReplay 33 1474560 1700595 20 1 [19, 17, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 20 89 1 [19, 17, 13] = [(31, 0), (47, 1), (67, 0), (37, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 20 89 1 [19, 17, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact branch17_19_31
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch17 : linearReplay 34 73728 89505 18 1 [17, 13, 5] = true := by
  apply checkChildren (by decide)
  have options_eq : options 18 67 1 [17, 13, 5] = [(31, 0), (47, 1), (19, 0), (29, 1), (59, 1), (67, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 18 67 1 [17, 13, 5] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch17_31
  · decide +kernel
  · exact branch17_19
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch19_31_37 : linearReplay 32 99614720 114740145 38 3 [37, 31, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 38 120 3 [37, 31, 13] = [(47, 1), (71, 2), (53, 3), (107, 3), (103, 0), (61, 0), (73, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 38 120 3 [37, 31, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem branch19_31 : linearReplay 33 2621440 3101085 32 3 [31, 19, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 32 102 3 [31, 19, 13] = [(47, 1), (71, 2), (53, 3), (37, 0), (61, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 32 102 3 [31, 19, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact branch19_31_37
  · decide +kernel

private theorem branch19 : linearReplay 34 81920 100035 20 3 [19, 13] = true := by
  apply checkChildren (by decide)
  have options_eq : options 20 76 3 [19, 13] = [(31, 0), (47, 1), (71, 2), (53, 3), (37, 0)] := by decide +kernel
  intro pj hm
  change pj ∈ options 20 76 3 [19, 13] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact branch19_31
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem checked : linearReplay 35 4096 5265 17 3 [13, 5] = true := by
  apply checkChildren (by decide)
  have options_eq : options 17 62 3 [13, 5] = [(31, 0), (47, 1), (17, 2), (53, 3), (19, 0), (29, 1), (59, 1)] := by decide +kernel
  intro pj hm
  change pj ∈ options 17 62 3 [13, 5] at hm
  rw [options_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact branch17
  · decide +kernel
  · exact branch19
  · decide +kernel
  · decide +kernel

end OMA.GapWithoutEleven3

open Finset OMA.GapWithoutEleven3 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro P hP budget labels no23 no137 no547 has5 has7 no11 h13 sub
  have hp : ∀ p ∈ P, p.Prime ∧ 3 < p := fun p h => ⟨(hP p h).1, (hP p h).2.1⟩
  let X : Finset ℕ := {5, 7, 13}
  have hsub : X ⊆ P := by simpa [X, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro has5 (And.intro has7 h13)
  have hpref : ∀ r ∈ X, r < 17 := by simp [X]
  have hres : ∀ r ∈ P \ X, 17 ≤ r := by
    intro r hr
    obtain ⟨hrP, hrX⟩ := mem_sdiff.mp hr
    obtain ⟨rp, r3⟩ := hp r hrP
    have ne11 : r ≠ 11 := fun h => no11 (h ▸ hrP)
    
    simp [X] at hrX
    by_contra! hlt
    interval_cases r <;> contradiction
  have h6 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  have htern : 3 = 4 - ternary X := by
    norm_num [X, ternary, cost, h6, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 8),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 14)]
  have hfree : ([13, 5] : List ℕ).toFinset = free X := by
    norm_num [X, free, filter_insert, filter_singleton, Finset.pair_comm]
  have hsplit : abundance (P \ X) * abundance X = abundance P :=
    Finset.prod_sdiff hsub
  have hprod : abundance X = (672 / 455 : ℚ) := by
    norm_num [abundance, X]
  rw [hprod] at hsplit
  change (128 : ℚ) * abundance P < 243 at sub
  have sub' : ((4096 : ℕ) : ℚ) * abundance (P \ X) < (5265 : ℕ) := by
    push_cast
    linarith
  have gap := linear_replay_sound hp budget labels no23 no137 no547
    35 4096 5265 17 3 [13, 5] X hsub hpref hres (by decide) (by decide)
    htern hfree (by decide) checked sub'
  unfold strictGap D at gap
  change (2 ^ 80 + 1 : ℚ) * 128 * abundance P < 2 ^ 80 * 243
  push_cast at gap
  linarith
