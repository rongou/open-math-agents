import OMAReductions.R_oeis_a006370_R2

-- Reduction oeis-a006370.R2.H2.R1 of step oeis-a006370.R2.H2

/-!
# Mod-65536 Terras halving-ratio sieve for `oeis-a006370.R2.H2` (`74.19%` elimination)

Each of the four surviving classes `n % 32 ∈ {7, 15, 27, 31}` lifts to `2048` classes modulo
`2 ^ 16 = 65536` (`8192` lifts in total). A kernel-checked tail-recursive Terras scan
(`terrasCert 28 16 r 0 0`) certifies `6078` lifts (`74.19%`) reaching `3001 ^ o < 2 ^ e * 1000 ^ o`
within `e ≤ 16` even steps, leaving `2114` surviving lifts packed cleanly as `Nat.testBit`
bitmasks across `H1`..`H4` (`395 + 395 + 395 + 929 = 2114`, one mod-32 branch per hypothesis).
-/

namespace OMA.R_oeis_a006370_R2_H2_R1

open OMA.S_oeis_a006370
open OMA.R_oeis_a006370_R2

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 32 = 7 →
    Nat.testBit 0x800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c (n / 32 % 2048) = true → n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 32 = 15 →
    Nat.testBit 0x80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c0800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a (n / 32 % 2048) = true → n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H3 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 32 = 27 →
    Nat.testBit 0x81010180011011840101010500140081051001850184100485040181019001958191101001000085010101050015018005100095019000048500019105140195810111108190108501000105001400840501019501901084810401810100108505911111011010858100000501110180041001910110100481140115051401810190018081901104010001050015018501110190018410840104011104941185059100018190008481010101011501840511011101801080851001150514111485010081819001848100010401140085051101950084108481100185019011850501109101100185810101050114008105100191019410048510010501900195 (n / 32 % 2048) = true → n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H4 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 32 = 31 →
    Nat.testBit 0xa0a9f8bb8aa8ead8a0b9b879e8b9f29091b9a299aba8f21a8098fa81e8a8e258b2b9f0b9a188e292e898b8b8a9a0d2d191b93299a928f01a8888f891b8b8a249aab9babb8b88e091c8b9f079e8b89231a098a2998b38e2988898f809f2b8f219b2b9a8baeb80e292c8b930c9e9b8d2519088b0b9aa28e21a9898b891f0b8e05398b9babaaba0aa5b80b970d1c9b9e270b0889219aab8e29a8818ea9962a8f251b8b9f288e980e293a0987899a9b8d2f0b1a9b2b9aa18f0929898f899eaa89253a8b9b2b1c928ead98090f039a8b97230b098a2b9abb8e09a9898f289e2a8b25ba298f0b8c9a0ead8e8983819a099f29191a9a2b8aaa0d01a98987a81f838a253 (n / 32 % 2048) = true → n % 3 ≠ 2 →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

section

private lemma step_congr (K n r : ℕ) (hK : 0 < K) (h : n % 2 ^ K = r % 2 ^ K) :
    n % 2 = r % 2 ∧
    (n % 2 = 0 → collatzStep n % 2 ^ (K - 1) = collatzStep r % 2 ^ (K - 1)) ∧
    (n % 2 = 1 → collatzStep n % 2 ^ K = collatzStep r % 2 ^ K) := by
  have h2 : n % 2 = r % 2 := by
    have hd : 2 ∣ 2 ^ K := dvd_pow_self 2 (by omega)
    rw [← Nat.mod_mod_of_dvd n hd, h, Nat.mod_mod_of_dvd r hd]
  refine ⟨h2, ?_, ?_⟩
  · intro hn0
    have hr0 : r % 2 = 0 := by omega
    rw [collatzStep_even hn0, collatzStep_even hr0]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    simp only [Nat.succ_sub_one]
    rw [← Nat.mod_mul_right_div_self n 2 (2 ^ k), ← Nat.mod_mul_right_div_self r 2 (2 ^ k),
      ← pow_succ', h]
  · intro hn1
    have hr1 : r % 2 = 1 := by omega
    rw [collatzStep_odd hn1, collatzStep_odd hr1]
    change (3 * n + 1) % 2 ^ K = (3 * r + 1) % 2 ^ K
    exact Nat.ModEq.add_right 1 (Nat.ModEq.mul_left 3 h)

private def terrasCert : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, K, r, e, o =>
    if 3001 ^ o < 2 ^ e * 1000 ^ o then true
    else match K with
    | 0 => false
    | K' + 1 =>
      if r % 2 = 0 then terrasCert fuel K' ((r / 2) % 2 ^ K') (e + 1) o
      else terrasCert fuel (K' + 1) ((3 * r + 1) % 2 ^ (K' + 1)) e (o + 1)

private lemma terrasCert_sound (fuel K n r k : ℕ)
    (hmod : collatzStep^[k] n % 2 ^ K = r % 2 ^ K)
    (hcert : terrasCert fuel K r
      ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card = true) :
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o := by
  induction fuel generalizing K r k with
  | zero => simp [terrasCert] at hcert
  | succ fuel ih =>
    unfold terrasCert at hcert
    by_cases hwin :
        3001 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
        2 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
        1000 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    · exact ⟨k, hwin⟩
    · simp only [hwin, ↓reduceIte] at hcert
      cases K with
      | zero => simp at hcert
      | succ K' =>
        obtain ⟨hpar, hev_mod, hodd_mod⟩ := step_congr (K' + 1) (collatzStep^[k] n) r (by omega) hmod
        by_cases hr0 : r % 2 = 0
        · simp only [hr0, ↓reduceIte] at hcert
          have hn0 : collatzStep^[k] n % 2 = 0 := by omega
          have hmod' : collatzStep^[k + 1] n % 2 ^ K' = ((r / 2) % 2 ^ K') % 2 ^ K' := by
            rw [Function.iterate_succ_apply', Nat.mod_mod]
            simpa [collatzStep_even hr0] using hev_mod hn0
          have hni0 : k ∉ (Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0) := by simp
          have he_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
              ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card + 1 := by
            rw [Finset.range_add_one, Finset.filter_insert]
            simp [hn0, Finset.card_insert_of_notMem hni0]
          have ho_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card =
              ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card := by
            rw [Finset.range_add_one, Finset.filter_insert]
            simp [hn0]
          rw [← he_succ, ← ho_succ] at hcert
          exact ih K' ((r / 2) % 2 ^ K') (k + 1) hmod' hcert
        · simp only [hr0, ↓reduceIte] at hcert
          have hn1 : collatzStep^[k] n % 2 = 1 := by omega
          have hmod' : collatzStep^[k + 1] n % 2 ^ (K' + 1) = ((3 * r + 1) % 2 ^ (K' + 1)) % 2 ^ (K' + 1) := by
            rw [Function.iterate_succ_apply', Nat.mod_mod]
            simpa [collatzStep_odd (by omega : r % 2 = 1)] using hodd_mod hn1
          have hni1 : k ∉ (Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1) := by simp
          have he_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
              ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
            rw [Finset.range_add_one, Finset.filter_insert]
            simp [hn1]
          have ho_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card =
              ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card + 1 := by
            rw [Finset.range_add_one, Finset.filter_insert]
            simp [hn1, Finset.card_insert_of_notMem hni1]
          rw [← he_succ, ← ho_succ] at hcert
          exact ih (K' + 1) ((3 * r + 1) % 2 ^ (K' + 1)) (k + 1) hmod' hcert

private def checkRowAux (mask r32 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, q =>
    (mask.testBit q || terrasCert 28 16 (r32 + 32 * q) 0 0) &&
    checkRowAux mask r32 rem (q + 1)

private lemma checkRowAux_sound (mask r32 rem q : ℕ)
    (hchk : checkRowAux mask r32 rem q = true) :
    ∀ k, k < rem → mask.testBit (q + k) = true ∨ terrasCert 28 16 (r32 + 32 * (q + k)) 0 0 = true := by
  induction rem generalizing q with
  | zero => intro k hk; omega
  | succ rem ih =>
    simp only [checkRowAux, Bool.and_eq_true, Bool.or_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    intro k hk
    cases k with
    | zero => simpa using hhead
    | succ k =>
      have hres := ih (q + 1) htail k (by omega)
      simpa [show q + 1 + k = q + (k + 1) by omega] using hres

private lemma chk0 : checkRowAux 0x800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c 7 2048 0 = true := by decide +kernel
private lemma chk1 : checkRowAux 0x80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c0800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a 15 2048 0 = true := by decide +kernel
private lemma chk2 : checkRowAux 0x81010180011011840101010500140081051001850184100485040181019001958191101001000085010101050015018005100095019000048500019105140195810111108190108501000105001400840501019501901084810401810100108505911111011010858100000501110180041001910110100481140115051401810190018081901104010001050015018501110190018410840104011104941185059100018190008481010101011501840511011101801080851001150514111485010081819001848100010401140085051101950084108481100185019011850501109101100185810101050114008105100191019410048510010501900195 27 2048 0 = true := by decide +kernel
private lemma chk3 : checkRowAux 0xa0a9f8bb8aa8ead8a0b9b879e8b9f29091b9a299aba8f21a8098fa81e8a8e258b2b9f0b9a188e292e898b8b8a9a0d2d191b93299a928f01a8888f891b8b8a249aab9babb8b88e091c8b9f079e8b89231a098a2998b38e2988898f809f2b8f219b2b9a8baeb80e292c8b930c9e9b8d2519088b0b9aa28e21a9898b891f0b8e05398b9babaaba0aa5b80b970d1c9b9e270b0889219aab8e29a8818ea9962a8f251b8b9f288e980e293a0987899a9b8d2f0b1a9b2b9aa18f0929898f899eaa89253a8b9b2b1c928ead98090f039a8b97230b098a2b9abb8e09a9898f289e2a8b25ba298f0b8c9a0ead8e8983819a099f29191a9a2b8aaa0d01a98987a81f838a253 31 2048 0 = true := by decide +kernel

private lemma close_cert (n r32 : ℕ) (hr : n % 32 = r32)
    (hcert : terrasCert 28 16 (r32 + 32 * (n / 32 % 2048)) 0 0 = true) :
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o := by
  have hmod : collatzStep^[0] n % 2 ^ 16 = (r32 + 32 * (n / 32 % 2048)) % 2 ^ 16 := by
    have hr_eq : r32 + 32 * (n / 32 % 2048) = n % 65536 := by
      have h1 : n % 65536 % 32 = n % 32 := Nat.mod_mod_of_dvd n ⟨2048, by norm_num⟩
      have h2 : n % 65536 / 32 = n / 32 % 2048 := by
        rw [show (65536 : ℕ) = 32 * 2048 by norm_num]
        exact Nat.mod_mul_right_div_self n 32 2048
      rw [← hr, ← h1, ← h2, Nat.mod_add_div]
    rw [hr_eq, Function.iterate_zero_apply, show (2 : ℕ) ^ 16 = 65536 by norm_num, Nat.mod_mod]
  exact terrasCert_sound 28 16 n (r32 + 32 * (n / 32 % 2048)) 0 hmod (by simpa using hcert)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006370_R2.H2 := by
  intro h1 h2 h3 h4 n hn h32 hmod3
  have hq : n / 32 % 2048 < 2048 := Nat.mod_lt _ (by norm_num)
  rcases h32 with h32 | h32 | h32 | h32
  · rcases checkRowAux_sound 0x800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c 7 2048 0 chk0 (n / 32 % 2048) hq with hbit | hcert
    · rw [Nat.zero_add] at hbit; exact h1 n hn h32 hbit hmod3
    · rw [Nat.zero_add] at hcert; exact close_cert n 7 h32 hcert
  · rcases checkRowAux_sound 0x80c20288808880c008404288008a828a088a42808040c0c800c240800082008a0042828880ca80420842408800c280c808c282808848808800c2c0808082808a0040828800c880ca08024288008280c800cac08080c0008808c200808082800a0040828800c280c20802428200c080c800cac0c888080080004280808082800a80c00288004a80c80002428000c8828a00cac080888840c8084280800082800a0042028080ca80c80842408200c08080084282c8888880880842c0800002808880c0020800c880880802408a008a828a00c080c800c040c8088200800082800a80c2808880c800c2084200820088824a08c282c88000c0c8004240808080808a 15 2048 0 chk1 (n / 32 % 2048) hq with hbit | hcert
    · rw [Nat.zero_add] at hbit; exact h2 n hn h32 hbit hmod3
    · rw [Nat.zero_add] at hcert; exact close_cert n 15 h32 hcert
  · rcases checkRowAux_sound 0x81010180011011840101010500140081051001850184100485040181019001958191101001000085010101050015018005100095019000048500019105140195810111108190108501000105001400840501019501901084810401810100108505911111011010858100000501110180041001910110100481140115051401810190018081901104010001050015018501110190018410840104011104941185059100018190008481010101011501840511011101801080851001150514111485010081819001848100010401140085051101950084108481100185019011850501109101100185810101050114008105100191019410048510010501900195 27 2048 0 chk2 (n / 32 % 2048) hq with hbit | hcert
    · rw [Nat.zero_add] at hbit; exact h3 n hn h32 hbit hmod3
    · rw [Nat.zero_add] at hcert; exact close_cert n 27 h32 hcert
  · rcases checkRowAux_sound 0xa0a9f8bb8aa8ead8a0b9b879e8b9f29091b9a299aba8f21a8098fa81e8a8e258b2b9f0b9a188e292e898b8b8a9a0d2d191b93299a928f01a8888f891b8b8a249aab9babb8b88e091c8b9f079e8b89231a098a2998b38e2988898f809f2b8f219b2b9a8baeb80e292c8b930c9e9b8d2519088b0b9aa28e21a9898b891f0b8e05398b9babaaba0aa5b80b970d1c9b9e270b0889219aab8e29a8818ea9962a8f251b8b9f288e980e293a0987899a9b8d2f0b1a9b2b9aa18f0929898f899eaa89253a8b9b2b1c928ead98090f039a8b97230b098a2b9abb8e09a9898f289e2a8b25ba298f0b8c9a0ead8e8983819a099f29191a9a2b8aaa0d01a98987a81f838a253 31 2048 0 chk3 (n / 32 % 2048) hq with hbit | hcert
    · rw [Nat.zero_add] at hbit; exact h4 n hn h32 hbit hmod3
    · rw [Nat.zero_add] at hcert; exact close_cert n 31 h32 hcert

end

end OMA.R_oeis_a006370_R2_H2_R1
