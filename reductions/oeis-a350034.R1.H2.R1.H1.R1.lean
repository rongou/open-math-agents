import OMAReductions.R_oeis_a350034_R1_H2_R1

-- Credit: @TheBeems
-- Affine certificate adapted from the merged reduction in PR #235285.

/-!
Refine the remaining 5 mod 12 family to modulus 6912. Among its 176
lifts of unresolved classes modulo 432, 76 have certified strict descent.
The 100 exceptional classes split by remainder 5 or 17 modulo 24.
-/

namespace OMA.R_oeis_a350034_R1_H2_R1_H1_R1

open OMA.S_oeis_a350034 Function

private def left5 : List ℕ := [149, 173, 221, 317, 365, 509, 605, 749, 797, 1013, 
    1037, 1085, 1301, 1373, 1469, 1517, 1589, 1613, 1661, 1877, 
    1901, 1949, 2045, 2093, 2165, 2237, 2333, 2453, 2477, 2525, 
    2765, 2813, 2885, 2957, 3029, 3101, 3197, 3245, 3317, 3341, 
    3389, 3605, 3629, 3677, 3773, 3821, 3893, 3965, 4061, 4205, 
    4253, 4469, 4493, 4541, 4757, 4829, 4925, 4973, 5069, 5117, 
    5333, 5357, 5405, 5501, 5549, 5621, 5693, 5789, 5909, 5933, 
    5981, 6197, 6221, 6269, 6341, 6413, 6485, 6557, 6653, 6701, 
    6773, 6797, 6845]
private def left17 : List ℕ := [281, 713, 857, 1289, 2009, 2585, 3017, 3449, 3593, 3737, 
    4169, 4313, 5465, 5897, 6041, 6473, 6905]

/-- Descent on the remaining lifts of the class 5 modulo 24. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → n % 6912 ∈ left5 →
  ∃ k : ℕ, (a^[k]) n < n

/-- Descent on the remaining lifts of the class 17 modulo 24. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → n % 6912 ∈ left17 →
  ∃ k : ℕ, (a^[k]) n < n

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a350034_R1_H2_R1.H1 := by
  intro h5 h17 n hn hrem hparent
  let evalAffine (p : ℕ × ℕ) (u : ℕ) : ℕ := p.1 * u + p.2
  let advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
    if p.1 % 6 = 0 then
      let d := p.2.gcd 6
      if 1 < d then some (p.1 / d, p.2 / d) else some (5 * p.1, 5 * p.2 + 1)
    else none
  have advance_sound {p q : ℕ × ℕ} (h : advance p = some q) (u : ℕ) :
      a (evalAffine p u) = evalAffine q u := by
    rcases p with ⟨c, b⟩
    have hc : c % 6 = 0 := by
      by_contra hc
      simp [advance, hc] at h
    have hd6 : 6 ∣ c := Nat.dvd_of_mod_eq_zero hc
    have hg : (c*u+b).gcd 6 = b.gcd 6 := by
      obtain ⟨j, hj⟩ := hd6
      rw [hj, Nat.mul_assoc, Nat.gcd_mul_left_add_left]
    simp only [advance, if_pos hc] at h
    by_cases hd : 1 < b.gcd 6
    · rw [if_pos hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = c / b.gcd 6 * u + b / b.gcd 6
      rw [hg, if_pos hd]
      let d := b.gcd 6
      have hdc : d ∣ c := Nat.dvd_trans (Nat.gcd_dvd_right b 6) hd6
      have hdb : d ∣ b := Nat.gcd_dvd_left b 6
      have hdcb : d ∣ c*u+b := Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdc u) hdb
      change (c*u+b) / d = c / d * u + b / d
      apply Nat.eq_of_mul_eq_mul_left (show 0 < d from lt_trans Nat.zero_lt_one hd)
      calc
        d * ((c*u+b) / d) = c*u+b := Nat.mul_div_cancel' hdcb
        _ = d * (c / d * u + b / d) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hdc, Nat.mul_div_cancel' hdb]
    · rw [if_neg hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = 5*c*u+(5*b+1)
      rw [hg, if_neg hd]
      ring

  let lower (r : ℕ) (q : ℕ × ℕ) : Bool :=
    decide (q.1 < 6912) && (decide (q.2 ≤ r) && (decide (r ≤ 100) || decide (q.2 < r)))
  let search (r fuel : ℕ) : (ℕ × ℕ) → Option (ℕ × (ℕ × ℕ)) :=
    Nat.rec (fun _ => none)
      (fun _ previous p =>
        match advance p with
        | none => none
        | some q =>
            if lower r q = true then some (1, q)
            else (previous q).map (fun w => (w.1 + 1, w.2))) fuel
  have search_sound {r fuel : ℕ} {p q : ℕ × ℕ} {i : ℕ}
      (h : search r fuel p = some (i, q)) (u : ℕ) :
      (a^[i]) (evalAffine p u) = evalAffine q u ∧ lower r q = true := by
    induction fuel generalizing p q i with
    | zero => simp [search] at h
    | succ f ih =>
      cases hstep : advance p with
      | none => simp [search, hstep] at h
      | some v =>
        have he := advance_sound hstep u
        by_cases hv : lower r v = true
        · simp only [search, hstep, if_pos hv] at h
          cases h
          exact ⟨by simpa only [Function.iterate_one] using he, hv⟩
        · cases hw : search r f v with
          | none => simp [search, hstep, hv, hw] at h
          | some w =>
            rcases w with ⟨j, w⟩
            simp only [search, hstep, if_neg hv, hw, Option.map_some] at h
            cases h
            have out := ih hw
            exact ⟨by rw [Function.iterate_succ_apply, he, out.1], out.2⟩

  let certificate (r : ℕ) := search r 14 (6912, r)
  have remaining : ∀ r : Fin 6912, r.val % 12 = 5 →
      r.val % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,293,311,317,335,359,365,383,407,425,431] : List ℕ) →
      certificate r.val = none → r.val ∈ left5 ∨ r.val ∈ left17 := by
    decide +kernel
  have use_certificate {n i : ℕ} {q : ℕ × ℕ} (hn : 100 < n)
      (h : certificate (n % 6912) = some (i, q)) : (a^[i]) n < n := by
    let u := n / 6912
    let r := n % 6912
    have he : 6912*u+r = n := by have := Nat.mod_add_div n 6912; omega
    have hc : search r 14 (6912,r) = some (i,q) := h
    obtain ⟨hi, hq⟩ := search_sound (r := r) (fuel := 14) (p := (6912, r)) (q := q) (i := i) hc u
    change (a^[i]) (6912*u+r) = q.1*u+q.2 at hi
    rw [he] at hi
    have hq' : q.1 < 6912 ∧ q.2 ≤ r ∧ (r ≤ 100 ∨ q.2 < r) := by
      simpa [lower, Bool.and_eq_true, Bool.or_eq_true, and_assoc] using hq
    rw [hi]
    by_cases hu : u = 0
    · have hr : 100 < r := by rw [hu, Nat.mul_zero, Nat.zero_add] at he; omega
      have hqr : q.2 < r := hq'.2.2.resolve_left (by omega)
      rw [hu, Nat.mul_zero, Nat.zero_add]
      omega
    · have hm := Nat.mul_lt_mul_of_pos_right hq'.1 (Nat.pos_of_ne_zero hu)
      omega

  cases hc : certificate (n % 6912) with
  | none =>
    have hr12 : (n % 6912) % 12 = 5 := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 6912)] using hrem
    have hr432 : (n % 6912) % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,293,311,317,335,359,365,383,407,425,431] : List ℕ) := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 432 ∣ 6912)] using hparent
    have hr := remaining ⟨n % 6912, Nat.mod_lt _ (by decide)⟩ hr12 hr432 hc
    exact hr.elim (h5 n hn) (h17 n hn)
  | some w =>
    obtain ⟨i, q⟩ := w
    exact ⟨i, use_certificate hn hc⟩

end OMA.R_oeis_a350034_R1_H2_R1_H1_R1
