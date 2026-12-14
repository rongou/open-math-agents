import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨q, hNq, hq, h3, hyp⟩ := h (N + 1)
  refine ⟨q, ⟨hq, fun n => ⟨fun hm => ?_, ?_⟩⟩, by omega⟩
  · unfold Erdos456.m at hm
    have hne : {k | 0 < k ∧ n ∣ k.totient}.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => by simp [e] at hm; omega
    obtain ⟨-, c, hc⟩ := hm ▸ Nat.sInf_mem hne
    rw [Nat.totient_prime hq] at hc
    by_contra hne'
    obtain ⟨r, hr, d, rfl⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by rintro rfl; omega)
    obtain ⟨k, hk0, hkq, hk⟩ := hyp r hr ⟨n * d, by rw [hc]; ring⟩
    rw [hc, show n * (r * d) = r * (n * d) by ring, Nat.mul_div_cancel_left _ hr.pos] at hk
    have := Nat.sInf_le (show k ∈ {k | 0 < k ∧ n ∣ k.totient} from ⟨hk0, (Dvd.intro d rfl).trans hk⟩)
    omega
  · rintro rfl
    have hm : q ∈ {k | 0 < k ∧ q - 1 ∣ k.totient} := ⟨by omega, by rw [Nat.totient_prime hq]⟩
    refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨q, hm⟩ fun k ⟨hk0, hk⟩ => not_lt.1 fun hlt => ?_)
    have := Nat.le_of_dvd (Nat.totient_pos.2 hk0) hk
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      simp at this
      omega
    · have := Nat.totient_lt k (by omega)
      omega
