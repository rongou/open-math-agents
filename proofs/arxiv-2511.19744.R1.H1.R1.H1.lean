import OMAReductions.R_arxiv_2511_19744_R1_H1_R1
import Mathlib

/-! Each candidate `p` is an odd prime whose `p - 1` divides a multiple of `4` that divides `4n`
(`220` always, `5060` when `23 ∣ n`, `660` when `3 ∣ n`), so it is a Toda prime of `n` as soon as
it does not divide `n`. Each branch supplies two distinct such candidates. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

open OMA.S_arxiv_2511_19744

lemma OMA.TodaR1H1.cand3 {n p : ℕ} (h165 : 165 ∣ n)
    (hp : p ∈ ({7, 13, 23, 31, 61, 67, 331, 661} : Finset ℕ)) (hpn : ¬ p ∣ n) :
    IsTodaPrime n p := by
  have hd : 4 * 165 ∣ 4 * n := Nat.mul_dvd_mul_left 4 h165
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact OMA.R_arxiv_2511_19744_R1.isTodaPrime_of (by norm_num) (by decide)
      (Dvd.dvd.trans (by norm_num) hd) hpn

lemma OMA.TodaR1H1.cand23 {n p : ℕ} (h : 1265 ∣ n)
    (hp : p ∈ ({47, 461, 1013, 2531} : Finset ℕ)) (hpn : ¬ p ∣ n) :
    IsTodaPrime n p := by
  have hd : 4 * 1265 ∣ 4 * n := Nat.mul_dvd_mul_left 4 h
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    exact OMA.R_arxiv_2511_19744_R1.isTodaPrime_of (by norm_num) (by decide)
      (Dvd.dvd.trans (by norm_num) hd) hpn

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R1.H1 := by
  intro n _ h55 hc
  have h220 : 4 * 55 ∣ 4 * n := Nat.mul_dvd_mul_left 4 h55
  rcases hc with ⟨h3, h23 | ⟨h23, p, hp, hpn⟩⟩ | ⟨h3, hc⟩
  · refine ⟨3, 23, by norm_num, ?_, ?_⟩
    · exact OMA.R_arxiv_2511_19744_R1.isTodaPrime_of (by norm_num) (by decide)
        (Dvd.dvd.trans (by norm_num) h220) h3
    · exact OMA.R_arxiv_2511_19744_R1.isTodaPrime_of (by norm_num) (by decide)
        (Dvd.dvd.trans (by norm_num) h220) h23
  · have h1265 : 1265 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h55 h23
    have hpq : (3 : ℕ) ≠ p := by
      intro h; subst h; simp at hp
    exact ⟨3, p, hpq, OMA.R_arxiv_2511_19744_R1.isTodaPrime_of (by norm_num) (by decide)
        (Dvd.dvd.trans (by norm_num) h220) h3, OMA.TodaR1H1.cand23 h1265 hp hpn⟩
  · have h165 : 165 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h55
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le one_lt_two hc)
    rw [Finset.mem_filter] at hp hq
    exact ⟨p, q, hpq, OMA.TodaR1H1.cand3 h165 hp.1 hp.2, OMA.TodaR1H1.cand3 h165 hq.1 hq.2⟩
