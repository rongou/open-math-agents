import OMAReductions.R_oeis_a350034_R1_H2_R1

-- Credit: @TheBeems
-- Affine certificate adapted from the merged reduction in PR #235285.

/-!
Refine the remaining 11 mod 12 family to modulus 6912. Among its 288
lifts of unresolved classes modulo 432, 214 have certified strict descent.
The 74 exceptional classes split by remainder 23 or 47 modulo 48.
-/

namespace OMA.R_oeis_a350034_R1_H2_R1_H2_R1

open OMA.S_oeis_a350034 Function

private def left23 : List ℕ := [119, 407, 599, 839, 983, 1031, 1175, 1271, 1559, 
    1607, 1847, 2039, 2327, 2423, 2711, 2759, 2903, 3287, 
    3335, 3575, 3863, 4055, 4151, 4295, 4439, 4631, 4727, 
    5015, 5063, 5495, 5639, 5783, 5879, 6167, 6215, 6359, 
    6455, 6743]
private def left47 : List ℕ := [95, 383, 479, 671, 767, 1151, 1247, 1535, 1631, 
    1919, 2207, 2303, 2399, 2687, 2975, 3071, 3167, 3455, 
    3551, 3839, 3935, 4223, 4511, 4607, 4703, 4991, 5087, 
    5279, 5375, 5759, 5855, 6143, 6527, 6623, 6815, 6911]

/-- Descent on the remaining lifts of the class 23 modulo 48. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → n % 6912 ∈ left23 →
  ∃ k : ℕ, (a^[k]) n < n

/-- Descent on the remaining lifts of the class 47 modulo 48. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → n % 6912 ∈ left47 →
  ∃ k : ℕ, (a^[k]) n < n

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a350034_R1_H2_R1.H2 := by
  intro h23 h47 n hn hrem hparent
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
  have remaining : ∀ r : Fin 6912, r.val % 12 = 11 →
      r.val % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,293,311,317,335,359,365,383,407,425,431] : List ℕ) →
      certificate r.val = none → r.val ∈ left23 ∨ r.val ∈ left47 := by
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
    have hr12 : (n % 6912) % 12 = 11 := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 6912)] using hrem
    have hr432 : (n % 6912) % 432 ∈ ([5,23,47,71,77,95,119,137,143,149,167,173,191,215,221,239,263,281,287,293,311,317,335,359,365,383,407,425,431] : List ℕ) := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 432 ∣ 6912)] using hparent
    have hr := remaining ⟨n % 6912, Nat.mod_lt _ (by decide)⟩ hr12 hr432 hc
    exact hr.elim (h23 n hn) (h47 n hn)
  | some w =>
    obtain ⟨i, q⟩ := w
    exact ⟨i, use_certificate hn hc⟩

end OMA.R_oeis_a350034_R1_H2_R1_H2_R1
