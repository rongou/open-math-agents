import OMAReductions.R_OeisA237720_conjecture_3_R1_H2_R1

-- shorter proof: for each n the kernel tries primes s just above a Newton estimate of sqrt n and primes p
-- with s * s <= n + p < (s + 1) * (s + 1), so Nat.eq_sqrt pins Nat.sqrt (n + p) = s

namespace OMA.G2a237720
def noDiv (q : ℕ) (f d : ℕ) : Bool :=
  Nat.rec (fun d => Nat.blt q (Nat.mul d d)) (fun _ ih d => cond (Nat.blt q (Nat.mul d d)) true
    (!(Nat.beq (Nat.mod q d) 0) && ih (Nat.succ d))) f d

lemma noDiv_sound (q : ℕ) : ∀ f d, noDiv q f d = true → ∀ m, d ≤ m → m * m ≤ q → ¬ m ∣ q := by
  intro f
  induction f with
  | zero =>
    intro d h m hdm hm
    change Nat.blt q (Nat.mul d d) = true at h
    rw [Nat.blt_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    change q < d * d at h
    omega
  | succ f ih =>
    intro d h m hdm hm
    change cond (Nat.blt q (Nat.mul d d)) true (!(Nat.beq (Nat.mod q d) 0) && noDiv q f (Nat.succ d)) = true at h
    cases hb : Nat.blt q (Nat.mul d d)
    · rw [hb] at h
      simp only [cond_false, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases Nat.lt_or_eq_of_le hdm with hlt | rfl
      · exact ih (d + 1) h.2 m hlt hm
      · intro hd
        rw [show Nat.mod q d = 0 from Nat.mod_eq_zero_of_dvd hd] at h
        simp at h
    · rw [Nat.blt_eq] at hb
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      change q < d * d at hb
      omega

def isPrimeB (q : ℕ) : Bool := Nat.ble 2 q && noDiv q q 2

lemma pB {q : ℕ} (h : isPrimeB q = true) : q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h.1, fun m hm hms => noDiv_sound q q 2 h.2 m hm (Nat.le_sqrt.mp hms)⟩

def sq (r : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) id (fun _ ih s => ih (Nat.div (Nat.add s (Nat.div r s)) 2)) 8 101

def ok (n : ℕ) : Bool := (List.range' (sq n) 30).any fun s => isPrimeB s && (List.range' (s * s - n) (2 * s + 1)).any
  fun p => Nat.blt p n && isPrimeB p && Nat.ble (s * s) (n + p) && Nat.blt (n + p) ((s + 1) * (s + 1))
end OMA.G2a237720

open OMA.G2a237720 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA237720_conjecture_3_R1_H2_R1.H1 := by
  have h : (List.range' 1003 9000).all ok = true := by decide +kernel
  intro n _ h1 hN
  have h2 := List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [ok, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h2
  obtain ⟨s, -, hs, p, -, ⟨⟨hpn, hp⟩, h3⟩, h4⟩ := h2
  refine ⟨p, pB hp, hpn, ?_⟩
  rw [← Nat.eq_sqrt.mpr ⟨h3, h4⟩]
  exact pB hs

