import OMAStatements.S_oeis_a357741

/-!
# Semiprime indices at sparse checkpoints

Write R(x) for the semiprime rank. Monotonicity lets endpoint bounds for
R cover every integer in a gap. Sampling more densely near the four
quotient-seven hits reduces direct enumeration to two finite windows.
The prime-quotient argument is due to Daniel Zagaynov in reduction R1.
-/
namespace OMA.R_oeis_a357741_R2
open OMA.S_oeis_a357741

private theorem rank_mono : Monotone semiprimeIndex := by
  intro a b hab
  exact Set.ncard_le_ncard (by
    rintro x ⟨hx,hp⟩
    exact ⟨hx.trans hab,hp⟩ :
    {n : ℕ | n ≤ a ∧ IsSemiprime n} ⊆ {n : ℕ | n ≤ b ∧ IsSemiprime n})
    ((Set.finite_Iic b).subset fun _ h => h.1)

private theorem interpolate (f : ℕ → ℕ) (a b p q : ℕ) (hab : a < b)
    (inc : ∀ t, t < f t)
    (samples : ∀ i : ℕ, let l := f^[i] a; let r := min b (f l)
      l < b → p * semiprimeIndex r < l ∧ r < q * semiprimeIndex l)
    {x : ℕ} (hax : a ≤ x) (hxb : x ≤ b) :
    p * semiprimeIndex x < x ∧ x < q * semiprimeIndex x := by
  have grows (i : ℕ) : a+i ≤ f^[i] a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have := inc (f^[i] a)
      omega
  have coverage (i : ℕ) (h : x ≤ f^[i+1] a) :
      ∃ j, f^[j] a ≤ x ∧ x ≤ f^[j+1] a ∧ f^[j] a < b := by
    induction i with
    | zero => exact ⟨0,by simpa using hax,h,by simpa using hab⟩
    | succ i ih =>
      by_cases earlier : x ≤ f^[i+1] a
      · exact ih earlier
      · exact ⟨i+1,by omega,h,by omega⟩
  obtain ⟨j,hl,hr,hb⟩ := coverage x (by have := grows (x+1); omega)
  rw [Function.iterate_succ_apply'] at hr
  have ⟨lower,upper⟩ := samples j hb
  have hend := le_min hxb hr
  exact ⟨(Nat.mul_le_mul_left p (rank_mono hend)).trans_lt (lower.trans_le hl),
    hend.trans_lt (upper.trans_le (Nat.mul_le_mul_left q (rank_mono hl)))⟩

-- Prime-factor lemma from the accepted R1 reduction.
private theorem primes_of_factorization {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 < a) (hb : 1 < b) (h : a * b = p * q) : b.Prime := by
  have divides : p ∣ a * b := h ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp divides with ⟨t, ht⟩ | ⟨t, ht⟩
  · have htq : t * b = q := mul_left_cancel₀ hp.ne_zero (by simpa [ht, mul_assoc] using h)
    have bd : b ∣ q := ⟨t, by rw [← htq, mul_comm]⟩
    have beq := (hq.eq_one_or_self_of_dvd b bd).resolve_left (by omega)
    simpa only [beq] using hq
  · have hfac : p * (a * t) = p * q := by calc
      p * (a * t) = a * (p * t) := by ac_rfl
      _ = p * q := by simpa [ht] using h
    have htq := mul_left_cancel₀ hp.ne_zero hfac
    have aeq := (hq.eq_one_or_self_of_dvd a ⟨t, htq.symm⟩).resolve_left (by omega)
    have beq : b = p := mul_left_cancel₀ hq.ne_zero (by simpa [aeq, mul_comm] using h)
    simpa only [beq] using hp

private theorem quotient {x p q : ℕ} (hs : x ∈ S) (large : 100 < x)
    (hp : 2 ≤ p) (hq : q ≤ 11)
    (bounds : p * semiprimeIndex x < x ∧ x < q * semiprimeIndex x) :
    ∃ d, d.Prime ∧ p < d ∧ d < q ∧ x = semiprimeIndex x * d := by
  obtain ⟨⟨r,s,hr,hs',hprod⟩,d,hd⟩ := hs
  let a := semiprimeIndex x
  change x = a*d at hd
  change p*a < x ∧ x < q*a at bounds
  have ha : 1 < a := by
    have lt := bounds.2.trans_le (Nat.mul_le_mul_right a hq)
    omega
  have hpd : p < d := by
    by_contra! h
    have := Nat.mul_le_mul_right a h
    rw [Nat.mul_comm d a] at this
    omega
  have hdq : d < q := by
    by_contra! h
    have := Nat.mul_le_mul_right a h
    rw [Nat.mul_comm d a] at this
    omega
  exact ⟨d,primes_of_factorization hr hs' ha (by omega) (hd.symm.trans hprod),hpd,hdq,hd⟩

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 10^7 → x ∈ S →
    x ∈ ({4,6,9,21,33,129,159,3066835,3067195,3067255,3067615,3067745,3068045} : Finset ℕ)

def H2 : Prop :=
  5 * semiprimeIndex 44714948774 < 44666835097 ∧
  44714948774 < 11 * semiprimeIndex 44666835097 ∧
  ∀ q : ℕ, q.Prime → 44666835097 ≤ 7*q → 7*q ≤ 44714948774 →
    semiprimeIndex (7*q) = q →
    q ∈ ({6384425461,6384425521,6384425569,6384425647} : Finset ℕ)

def H3 : Prop :=
  let hop := fun x : ℕ => x + max 1 (min x (44690979000-x) / 128)
  ∀ i : ℕ, let x := hop^[i] (10^7); let y := min 44666835097 (hop x)
    x < 44666835097 → 5 * semiprimeIndex y < x ∧ y < 7 * semiprimeIndex x

def H4 : Prop :=
  let hop := fun x : ℕ => x + max 1 (min x (x-44690979000) / 128)
  ∀ i : ℕ, let x := hop^[i] 44714948774; let y := min (10^17) (hop x)
    x < 10^17 → 7 * semiprimeIndex y < x ∧ y < 11 * semiprimeIndex x

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a357741.main := by
  intro small central left right
  let terms : Finset ℕ := {4,6,9,21,33,129,159,3066835,3067195,3067255,3067615,3067745,
    3068045,44690978227,44690978647,44690978983,44690979529}
  have sub : {x : ℕ | x ∈ S ∧ x ≤ 10^17} ⊆ (terms : Set ℕ) := by
    rintro x ⟨hs,hmax⟩
    by_cases lower : x ≤ 10^7
    · have h := small x lower hs
      simp only [terms,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at *
      tauto
    by_cases before : x ≤ 44666835097
    · have bounds := interpolate (fun n : ℕ => n + max 1 (min n (44690979000-n) / 128)) (10^7) 44666835097 5 7 (by decide)
        (fun n => by omega) left (by omega : 10^7 ≤ x) before
      obtain ⟨d,hd,hl,hr,_⟩ := quotient hs (by omega) (by decide) (by decide) bounds
      interval_cases d <;> norm_num at hd
    by_cases after : 44714948774 ≤ x
    · have bounds := interpolate (fun n : ℕ => n + max 1 (min n (n-44690979000) / 128)) 44714948774 (10^17) 7 11 (by decide)
        (fun n => by omega) right after hmax
      obtain ⟨d,hd,hl,hr,_⟩ := quotient hs (by omega) (by decide) (by decide) bounds
      interval_cases d <;> norm_num at hd
    obtain ⟨a,b,hq⟩ := central
    have lo := (Nat.mul_le_mul_left 5 (rank_mono (by omega : x ≤ 44714948774))).trans_lt a
    have hi := b.trans_le (Nat.mul_le_mul_left 11 (rank_mono (by omega : 44666835097 ≤ x)))
    obtain ⟨d,hd,hl,hr,he⟩ := quotient hs (by omega) (by decide : 2 ≤ 5) (by decide : 11 ≤ 11)
      ⟨by omega,by omega⟩
    have seven : d = 7 := by interval_cases d <;> norm_num at *
    rw [seven,mul_comm] at he
    have hprime : (semiprimeIndex x).Prime := by
      obtain ⟨r,s,hr,hs',hprod⟩ := hs.1
      exact primes_of_factorization hr hs' (by decide : 1 < 7) (by omega) (he.symm.trans hprod)
    have h := hq (semiprimeIndex x) hprime (by omega) (by omega) (by rw [← he])
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    change x ∈ terms
    simp only [terms,Finset.mem_insert,Finset.mem_singleton]
    omega
  exact (Set.ncard_le_ncard sub terms.finite_toSet).trans (by rw [Set.ncard_coe_finset]; decide)

end OMA.R_oeis_a357741_R2
