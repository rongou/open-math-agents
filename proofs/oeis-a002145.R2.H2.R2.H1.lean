import OMAReductions.R_oeis_a002145_R2_H2_R2
import Mathlib

/-! Finite check for e below 2^18: for each e = 2 mod 4 with 66 <= e, one of sixty small
primes r = 1 mod 4 leaves a prime e - r. Primality is certified by a Bool trial-division
checker proved correct once; the kernel evaluates the checker on every e. -/

namespace OMA.A002145H1

/-- Trial division by d, d+2, d+4, ... while d*d <= n; false when fuel runs out. -/
noncomputable def nd (n : ℕ) (f : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false)
    (fun _ ih d => Nat.blt n (d*d) || (!(Nat.beq (n % d) 0) && ih (d+2))) f

theorem nd_succ (n f d : ℕ) :
    nd n (f+1) d = (Nat.blt n (d*d) || (!(Nat.beq (n % d) 0) && nd n f (d+2))) := rfl

noncomputable def isP (n : ℕ) : Bool := Nat.ble 3 n && Nat.beq (n % 2) 1 && nd n 260 3

theorem nd_sound (n : ℕ) (hn : n % 2 = 1) :
    ∀ f d, d % 2 = 1 → nd n f d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ h; exact absurd h (by simp [nd])
  | succ f ih =>
    intro d hd h m hm hmn hdiv
    rw [nd_succ] at h
    simp at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · have h1' := Nat.ne_of_beq_eq_false h1
      rcases Nat.lt_or_ge m (d+2) with hlt | hge
      · have hm' : m = d ∨ m = d + 1 := by omega
        rcases hm' with rfl | rfl
        · exact h1' (Nat.mod_eq_zero_of_dvd hdiv)
        · have h2d : 2 ∣ d + 1 := by omega
          have : 2 ∣ n := dvd_trans h2d hdiv
          omega
      · exact ih (d+2) (by omega) h2 m hge hmn hdiv

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨h3, hodd⟩, hnd⟩ := h
  by_contra hnp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have h2 : n.minFac ≠ 2 := by
    intro h2; rw [h2] at hdvd; omega
  have hge : 3 ≤ n.minFac := by have := hmp.two_le; omega
  exact nd_sound n hodd 260 3 rfl hnd n.minFac hge (by nlinarith) hdvd

/-- The factorial of 511, written out. -/
def F : ℕ := 679158162721211985016219905770625920310986456180373939520014615537423908606709481147111298894434033914906725216838661221279300199355603541531549049337769416716234109462336302462970506948237034038258363977060485205102500775107890088126098656378038715081462473522696873528419842162562552418127764020680024482968790598268496243866679650323673581738094319089505549970142184801621850269613925335550243686896669960050310521372524443424905331240253666014217878771621833189291208989056761537396764500221195542160060191115032457878894805142233039906616035852229028098305658113906197520326840951722709762850356529391517337501684277203399242002795461323116551959534848692859721733136495550057641120844505103747698321968549791225387464757972194717258638273203703524026896110956010053969587186130935220793485519208765935248804175472350417314243815598064836654257374509562152005711015737978789624066872412269799942023348685014525575986161712466095704571831831873308776159239106954990508225365573535248746772174568817163299338489597213440259556693245952000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem F_eq : F = Nat.factorial 511 := by decide +kernel

theorem gcd_sound (q : ℕ) (h2 : 2 ≤ q) (hq : q < 262144) (hg : Nat.gcd q F = 1) : q.Prime := by
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have h2m := hmp.two_le
  have hm : q.minFac ≤ 511 := by nlinarith
  have hF : q.minFac ∣ F := F_eq ▸ Nat.dvd_factorial (by omega) hm
  have hd : q.minFac ∣ Nat.gcd q F := Nat.dvd_gcd (Nat.minFac_dvd q) hF
  rw [hg] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-- Fast test: a gcd with 511! for large q, trial division for small q. -/
noncomputable def isQ (q : ℕ) : Bool :=
  (Nat.ble 2 q && Nat.blt q 262144 && Nat.beq (Nat.gcd q F) 1) || (Nat.blt q 1024 && isP q)

theorem isQ_sound (q : ℕ) (h : isQ q = true) : q.Prime := by
  simp only [isQ, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨h2, hq⟩, hg⟩ | ⟨-, hp⟩
  · exact gcd_sound q h2 hq hg
  · exact isP_sound q hp

def rs : List ℕ := [5, 13, 17, 37, 29, 61, 41, 53, 73, 97, 89, 109, 101, 157, 113, 181, 137, 193, 229, 149, 241, 173, 277, 197, 313, 233, 337, 349, 257, 269, 373, 281, 409, 397, 293, 421, 317, 433, 541, 353, 389, 401, 457, 449, 461, 613, 577, 601, 661, 757, 769, 829, 521, 617, 641, 653, 673, 733, 773, 853]

noncomputable def ok (e : ℕ) : Bool :=
  rs.any fun r => Nat.ble r e && Nat.beq (r % 4) 1 && isQ r && isQ (e - r)

theorem ok_sound (e : ℕ) (h : ok e = true) :
    ∃ r ≤ e, r.Prime ∧ r % 4 = 1 ∧ (e - r).Prime := by
  simp only [ok, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨r, -, ⟨⟨⟨hle, hmod⟩, hr⟩, her⟩⟩ := h
  exact ⟨r, hle, isQ_sound r hr, hmod, isQ_sound _ her⟩

/-- chk k a checks the 2^k values a, a+4, ..., by halving. -/
noncomputable def chk (k : ℕ) : ℕ → Bool :=
  Nat.rec (fun e => Nat.ble 262144 e || ok e)
    (fun k ih e => ih e && ih (e + 4 * 2^k)) k

theorem chk_sound : ∀ k a, chk k a = true →
    ∀ j < 2^k, 262144 ≤ a + 4*j ∨ ok (a + 4*j) = true := by
  intro k
  induction k with
  | zero =>
    intro a h j hj
    have : j = 0 := by simpa using hj
    subst this
    have h' : (Nat.ble 262144 a || ok a) = true := h
    simpa using h'
  | succ k ih =>
    intro a h j hj
    have h' : (chk k a && chk k (a + 4 * 2^k)) = true := h
    simp only [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge j (2^k) with hlt | hge
    · exact ih a h'.1 j hlt
    · have := ih (a + 4 * 2^k) h'.2 (j - 2^k) (by rw [pow_succ] at hj; omega)
      have e1 : a + 4 * 2 ^ k + 4 * (j - 2 ^ k) = a + 4 * j := by omega
      rwa [e1] at this

theorem b0 : chk 12 (66 + 16384 * 0) = true := by decide +kernel
theorem b1 : chk 12 (66 + 16384 * 1) = true := by decide +kernel
theorem b2 : chk 12 (66 + 16384 * 2) = true := by decide +kernel
theorem b3 : chk 12 (66 + 16384 * 3) = true := by decide +kernel
theorem b4 : chk 12 (66 + 16384 * 4) = true := by decide +kernel
theorem b5 : chk 12 (66 + 16384 * 5) = true := by decide +kernel
theorem b6 : chk 12 (66 + 16384 * 6) = true := by decide +kernel
theorem b7 : chk 12 (66 + 16384 * 7) = true := by decide +kernel
theorem b8 : chk 12 (66 + 16384 * 8) = true := by decide +kernel
theorem b9 : chk 12 (66 + 16384 * 9) = true := by decide +kernel
theorem b10 : chk 12 (66 + 16384 * 10) = true := by decide +kernel
theorem b11 : chk 12 (66 + 16384 * 11) = true := by decide +kernel
theorem b12 : chk 12 (66 + 16384 * 12) = true := by decide +kernel
theorem b13 : chk 12 (66 + 16384 * 13) = true := by decide +kernel
theorem b14 : chk 12 (66 + 16384 * 14) = true := by decide +kernel
theorem b15 : chk 12 (66 + 16384 * 15) = true := by decide +kernel

theorem blocks_ok : ∀ i, i < 16 → chk 12 (66 + 16384 * i) = true
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | 4, _ => b4
  | 5, _ => b5
  | 6, _ => b6
  | 7, _ => b7
  | 8, _ => b8
  | 9, _ => b9
  | 10, _ => b10
  | 11, _ => b11
  | 12, _ => b12
  | 13, _ => b13
  | 14, _ => b14
  | 15, _ => b15
  | _ + 16, h => absurd h (by omega)

end OMA.A002145H1

theorem OMA.solution : OMA.R_oeis_a002145_R2_H2_R2.H1 := by
  intro e h66 hlt hmod
  norm_num at hlt
  have hi : (e - 66) / 16384 < 16 := by omega
  have hj : (e - 66) % 16384 / 4 < 2^12 := by norm_num; omega
  have h := OMA.A002145H1.chk_sound 12 _ (OMA.A002145H1.blocks_ok _ hi) _ hj
  have he : 66 + 16384 * ((e - 66) / 16384) + 4 * ((e - 66) % 16384 / 4) = e := by omega
  rw [he] at h
  rcases h with h | h
  · omega
  · exact OMA.A002145H1.ok_sound e h
