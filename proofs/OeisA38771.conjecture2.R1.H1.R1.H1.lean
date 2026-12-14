import OMAReductions.R_OeisA38771_conjecture2_R1_H1_R1

/-!
# OeisA38771.conjecture2.R1.H1.R1.H1

For each `n ≤ 82` an explicit composite `c = d * e` (both factors primes `≥ p_n`, so `c < p_n ^ 3`)
makes `p_0 ⋯ p_(n-1) + c` prime. Each such prime, and every large prime used along the way, is
proved prime by Pocklington's criterion (proved below) with the modular powers evaluated by the
kernel; primes below `10 ^ 6` are proved by `norm_num`. `Nat.nth Nat.Prime j` for `j ≤ 82` is read
off a table of prime counts that the kernel checks against trial division. The certificates were
found with PARI/GP (`factor`) and are checked here from scratch.
-/

namespace PfA38771

open Finset

-- Small primes by trial division (used only below 432)

def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

/-- The first 83 primes. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431]

private def mkCT : ℕ → ℕ → ℕ → List ℕ
  | 0, _, c => [c]
  | k + 1, m, c => c :: mkCT k (m + 1) (c + cond (isPrimeB m) 1 0)

/-- `CT.getD m 0` is the number of primes below `m`, for `m ≤ 432`. -/
def CT : List ℕ := mkCT 432 0 0

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

-- Counting primes below 432 against the table CT

/-- Consecutive entries of a count table differ by the primality of their index. -/
def ctOK : List ℕ → ℕ → Bool
  | a :: b :: rest, m => Nat.beq b (a + cond (isPrimeB m) 1 0) && ctOK (b :: rest) (m + 1)
  | _, _ => true

theorem ctOK_spec : ∀ (l : List ℕ) (m i : ℕ), ctOK l m = true → i + 1 < l.length →
    l.getD (i + 1) 0 = l.getD i 0 + cond (isPrimeB (m + i)) 1 0
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, m, i, hc, hi => by
    simp only [ctOK, Bool.and_eq_true, Nat.beq_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := ctOK_spec (b :: rest) (m + 1) i hc.2 (by simp at hi ⊢; omega)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 433 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 432) : Nat.count Nat.Prime m = CT.getD m 0 := by
  obtain ⟨hc, hl, h0⟩ := ct_ok
  induction m with
  | zero => rw [Nat.count_zero]; exact h0.symm
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), ctOK_spec CT 0 m hc (by omega), zero_add]
    congr 1
    cases hb : isPrimeB m
    · have : ¬ m.Prime := fun hp => by rw [(isPrimeB_iff m).mpr hp] at hb; exact absurd hb (by decide)
      simp [this]
    · simp [(isPrimeB_iff m).mp hb]

noncomputable def pB : Bool :=
  (List.range 83).all (fun j =>
    isPrimeB (P.getD j 0) && Nat.beq (CT.getD (P.getD j 0) 0) j && Nat.ble (P.getD j 0) 432)

theorem pB_ok : pB = true := by decide +kernel

theorem nth_P (j : ℕ) (hj : j < 83) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := pB_ok
  simp only [pB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hc⟩, hle⟩ := h j hj
  have hc' : Nat.count Nat.Prime (P.getD j 0) = j := by rw [count_CT _ hle]; exact hc
  conv_lhs => rw [← hc']
  exact Nat.nth_count ((isPrimeB_iff _).mp hp)

/-- The primorial `p_0 ⋯ p_(n-1)`, computed from the table. -/
def Qf (n : ℕ) : ℕ := ∏ j ∈ range n, P.getD j 0

theorem prod_nth (n : ℕ) (hn : n ≤ 82) : ∏ j ∈ range n, Nat.nth Nat.Prime j = Qf n :=
  Finset.prod_congr rfl fun j hj => nth_P j (by simp at hj; omega)

/-- The same primorial as a running product over the list `P` (cheap for the kernel). -/
def Ql : List ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | [], _ + 1, acc => acc
  | p :: l, k + 1, acc => Ql l k (acc * p)

theorem Ql_eq (l : List ℕ) (k acc : ℕ) (hk : k ≤ l.length) :
    Ql l k acc = acc * ∏ j ∈ range k, l.getD j 0 := by
  induction l generalizing k acc with
  | nil =>
    cases k with
    | zero => simp [Ql]
    | succ k => simp at hk
  | cons p l ih =>
    cases k with
    | zero => simp [Ql]
    | succ k =>
      rw [Ql, ih k _ (by simp at hk; omega), Finset.prod_range_succ']
      simp [mul_comm, mul_left_comm, mul_assoc]

theorem Qf_eq (n : ℕ) (hn : n ≤ 83) : Qf n = Ql P n 1 := by
  rw [Ql_eq P n 1 (by rw [show P.length = 83 by rfl]; exact hn), one_mul, Qf]

-- Witnesses: c = Wc[n], with the factor Wd[n]

def Wc : List ℕ := [4, 9, 25, 49, 121, 221, 289, 551, 667, 899, 1147, 1591, 4469, 1849, 2773, 3551, 7729, 4819, 4757, 5041, 7519, 7663, 8549, 22339, 10379, 13231, 11227, 14659, 11881, 29041, 32639, 18209, 22331, 20989, 22499, 27331, 42547, 29503, 40247, 103973, 73211, 32761, 40301, 59251, 49447, 100097, 64777, 50621, 61517, 62059, 63143, 57599, 67721, 79567, 128243, 191201, 214393, 85907, 245699, 136847, 144047, 153239, 304237, 203083, 178723, 230459, 158549, 276677, 200219, 194393, 193091, 161191, 154507, 575539, 164107, 993119, 263353, 1069121, 954781, 957469, 455453, 542669, 277133]

def Wd : List ℕ := P

noncomputable def wB : Bool :=
  (List.range 83).all (fun n =>
    Nat.blt 1 (Wc.getD n 0) && Nat.ble 2 (Wd.getD n 0) && Nat.blt (Wd.getD n 0) (Wc.getD n 0) &&
      Nat.beq (Wc.getD n 0 % Wd.getD n 0) 0 && Nat.blt (Wc.getD n 0) (P.getD n 0 ^ 3))

theorem wB_ok : wB = true := by decide +kernel

-- Primality certificates

private def P997 : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

private theorem P997_ok :
    (List.range 1009).all (fun p => !isPrimeB p || Nat.beq (P997 % p) 0) = true := by
  decide +kernel

private def isPrimeSmall (n : ℕ) : Bool :=
  bif Nat.ble n 997 then isPrimeB n
  else Nat.blt n 1018081 && Nat.beq (Nat.gcd n P997) 1

private theorem isPrimeSmall_sound (n : ℕ) (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall at h
  cases hle : Nat.ble n 997
  · simp only [hle, cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    have hgt : 997 < n := by
      have : ¬ n ≤ 997 := fun h' => by rw [Nat.ble_eq.mpr h'] at hle; exact absurd hle (by decide)
      omega
    by_contra hnp
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hplt : n.minFac < 1009 := by nlinarith
    have hP := P997_ok
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hP
    rcases hP n.minFac hplt with hnp' | hdvd
    · rw [(isPrimeB_iff _).mpr hp] at hnp'; exact absurd hnp' (by decide)
    · have := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_of_mod_eq_zero hdvd)
      rw [h.2] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · simp only [hle, cond_true] at h
    exact (isPrimeB_iff n).mp h

private def rle : List ℕ → List (ℕ × ℕ)
  | [] => []
  | q :: rest =>
    match rle rest with
    | (p, e) :: tl => bif Nat.beq q p then (p, e + 1) :: tl else (q, 1) :: (p, e) :: tl
    | [] => [(q, 1)]

private theorem allPrime_of_all (fs : List (ℕ × ℕ)) (h : ∀ p ∈ fs, p.1.Prime) : AllPrime fs := by
  induction fs with
  | nil => trivial
  | cons p tl ih => exact ⟨h p (List.mem_cons_self ..), ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

private inductive Cert
  | s (q : ℕ)
  | l (R a : ℕ) (qs : List ℕ)
  | n (R a : ℕ) (qs : List ℕ) (c : Cert)
  | m (R a : ℕ) (qs : List ℕ) (cs : List Cert)

private noncomputable def checkNode (R a : ℕ) (qs cs : List ℕ) : Option ℕ :=
  let fs1 := rle qs
  let fs := fs1 ++ cs.map (·, 1)
  let N := fprod fs * R + 1
  bif fs1.all (fun p => isPrimeSmall p.1) && pockB N R a 576 fs then some N else none

private theorem checkNode_sound (R a : ℕ) (qs cs : List ℕ) (hcs : ∀ q ∈ cs, q.Prime)
    (N : ℕ) (h : checkNode R a qs cs = some N) : N.Prime := by
  unfold checkNode at h
  dsimp only at h
  cases hb : ((rle qs).all (fun p => isPrimeSmall p.1) &&
      pockB (fprod (rle qs ++ cs.map (·, 1)) * R + 1) R a 576 (rle qs ++ cs.map (·, 1)))
  · rw [hb, cond_false] at h; simp at h
  · rw [hb, cond_true] at h
    injection h with hN; subst hN
    simp only [Bool.and_eq_true, List.all_eq_true] at hb
    refine pock_of _ R a 576 _ (allPrime_of_all _ ?_) hb.2
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact isPrimeSmall_sound _ (hb.1 p h1)
    · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩
      exact hcs q hq

private noncomputable def evalCert : ℕ → Cert → Option ℕ
  | 0, _ => none
  | _ + 1, .s q => bif isPrimeSmall q then some q else none
  | _ + 1, .l R a qs => checkNode R a qs []
  | d + 1, .n R a qs c =>
    match evalCert d c with
    | some q => checkNode R a qs [q]
    | none => none
  | d + 1, .m R a qs cs =>
    let rec go : List Cert → Option (List ℕ)
      | [] => some []
      | c :: tl =>
        match evalCert d c, go tl with
        | some q, some qs' => some (q :: qs')
        | _, _ => none
    match go cs with
    | some qs' => checkNode R a qs qs'
    | none => none

private theorem evalCert_sound : ∀ d c N, evalCert d c = some N → N.Prime
  | 0, _, _, h => by simp [evalCert] at h
  | _ + 1, .s q, N, h => by
    unfold evalCert at h
    cases hb : isPrimeSmall q
    · rw [hb, cond_false] at h; simp at h
    · rw [hb, cond_true] at h; injection h with hN; subst hN
      exact isPrimeSmall_sound q hb
  | _ + 1, .l R a qs, N, h => checkNode_sound R a qs [] (fun _ h => by simp at h) N h
  | d + 1, .n R a qs c, N, h => by
    unfold evalCert at h
    cases hc : evalCert d c with
    | none => rw [hc] at h; simp at h
    | some q =>
      rw [hc] at h
      refine checkNode_sound R a qs [q] (fun p hp => ?_) N h
      simp only [List.mem_singleton] at hp; subst hp
      exact evalCert_sound d c p hc
  | d + 1, .m R a qs cs, N, h => by
    unfold evalCert at h
    have hgo : ∀ l qs', evalCert.go d l = some qs' → ∀ q ∈ qs', q.Prime := by
      intro l
      induction l with
      | nil =>
        intro qs' hg q hq
        simp only [evalCert.go] at hg; injection hg with hg; subst hg; simp at hq
      | cons c tl ih =>
        intro qs' hg
        simp only [evalCert.go] at hg
        cases hc : evalCert d c with
        | none => rw [hc] at hg; simp at hg
        | some q0 =>
          rw [hc] at hg
          cases ht : evalCert.go d tl with
          | none => rw [ht] at hg; simp at hg
          | some tl' =>
            rw [ht] at hg; injection hg with hg; subst hg
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact evalCert_sound d c q hc
            · exact ih tl' ht q hq'
    cases hg : evalCert.go d cs with
    | none => rw [hg] at h; simp at h
    | some qs' =>
      rw [hg] at h
      exact checkNode_sound R a qs qs' (hgo cs qs' hg) N h

-- The primes p_0 ⋯ p_(n-1) + c

private def certs0 : List Cert := [.s 5,
  .l 1 11 [2,2,3,808363],
  .l 15826543 2 [2,3,7,7,23,23,23,575647],
  .n 1 3 [2,2,2,2,2243,83093] (.l 188116822427 13 [2,2,2,3,3,7,7,7,7,11,37,131,4597]),
  .m 1 3 [2,2,2,2,5,7,11,29,445463] [.l 39119 5 [2,179,311,601],.n 1 3 [2,2,5,7,11,19,467,15259] (.n 1 2 [2] (.n 1 2 [2,2,87179] (.l 29059 2 [2,11,13,2089])))],
  .m 1 6 [2,2,2,5] [.n 1 3 [2,2,2,2] (.l 11913639737 2 [2,3,5,37,401,1559,27211,79907]),.n 1 2 [2,2,7] (.n 1 2 [2,3,5,793981] (.n 1 2 [2] (.m 1 2 [2,2,5,137] [.l 1 3 [2,3,177893],.n 1 3 [2,3,26627] (.n 1 5 [2,7,7,10039] (.l 2699 6 [2,5,5,5,5,7]))])))],
  .m 76234279338854146786438678236150641611 5 [2,7,13,12569] [.l 991181 3 [2,2,2,467,1907],.n 1 7 [2,7,173] (.n 1643538374267 6 [2,2,3,7,17,18919] (.l 1 3 [2,2,2,346397]))],
  .n 1 3 [2,3,569,1901,3919] (.m 1 5 [2,2,2,2,3,3] [.n 1 3 [2,3,7,47] (.l 1 5 [2,641,2503]),.n 1 6 [2,2,2,5] (.n 1 5 [2,3,11] (.l 211 7 [2,5,41,41])),.n 1 2 [2,3,41] (.n 62218753 3 [2,3,5,5,7] (.n 1 5 [2] (.l 1 2 [2,5,5,11,2311]))),.m 1 3 [2,3,659] [.l 5393 13 [2,3,3,3,3,53],.n 1 2 [2,3,7] (.l 1 3 [2,2,2,2,2,2,7,29,84389]),.m 1 2 [2,3,31,37] [.n 1 3 [2,2,2] (.l 997 2 [2,2,7,673]),.n 976960139 5 [2,2,2,3,3] (.n 1 10 [2,3,3,11] (.l 1 2 [2,2,277,3637]))]]]),
  .n 1 5 [2,2,3] (.m 11877003019996432469238036535264500573421 13 [2,3,5,7,7,23,37,215279] [.l 1 2 [2,2,5,31,2969],.l 652741 2 [2,2,37,73,947,1499],.n 1 5 [2,3,3,647] (.n 1 2 [2,2,3,5,43] (.n 1 10 [2,3,3] (.n 1 3 [2,2,5] (.l 347 3 [2,2,2,2,5,5,101])))),.n 15002130784083071 5 [2,3,13,17,19,421,5591] (.l 1103 2 [2,3,3,103])]),
  .m 1 5 [2,2,2,3,11,58897] [.l 1291 6 [2,2,3,383],.n 1 3 [2,3,3] (.n 1 3 [2,2,7,32993] (.n 1 2 [2,2,89] (.n 1 11 [2,5,88427] (.l 9463 3 [2,2,5,11,11,11])))),.n 2584486441093 2 [2,3,3,3,2203] (.l 1 10 [2,2,3,5,5,47,114613]),.m 1 7 [2,5,7,109,4229] [.l 314319419 3 [2,2,5,73,103,311,1607],.m 31617058259149957776910163 14 [2,2,3] [.l 4392523 6 [2,2,3,67,67,157],.n 1 5 [2] (.l 441169 5 [2,7,41,179,563])]]],
  .m 1 5 [2,31,467,2333] [.l 1 6 [2,3,3,7,37253],.n 1 7 [2] (.l 453641 2 [2,17,179,223]),.n 1 2 [2,349] (.n 1 3 [2,2,2,2,13147,394367] (.n 1 10 [2,19,127] (.n 1 7 [2,5] (.l 37 3 [2,3,3,3,7,17,17,17])))),.m 1 2 [2,2,43] [.n 1 2 [2] (.n 1 3 [2,2,2,2] (.l 1 6 [2,3,163,1279])),.n 1 2 [2,5,499] (.n 1 3 [2,3] (.l 1 2 [2,2,3,5,761153])),.m 1097687343536410666984519 5 [2,2,3,7,13,1657] [.l 1 2 [2,2,3,3,499151],.l 203977 14 [2,2,2,2,2,3,5,20173],.n 1 2 [2,2,3,3,13] (.n 1 6 [2,2,3,3,3,3] (.n 1 5 [2,11] (.n 1 5 [2,2,3,11] (.l 1 2 [2,5,613,122869])))),.n 1 2 [2,2,3,5,3259] (.m 1 2 [2,11] [.l 1499 2 [2,3,3,3,3,211],.l 8537 7 [2,2,2,3,61,367]])]]]]

private def certs1 : List Cert := [.s 11,
  .l 1 3 [2,2,2,281,99241],
  .n 1 14 [2,2,2,2,3,11] (.n 1 2 [2,3,3,5,13,523,1667] (.n 1 7 [2,2,2,3,5,19] (.l 1 2 [2,2,7,55921]))),
  .n 1433114034064457153 10 [2,2,3,5,5,7,167,373] (.n 1 2 [2,5] (.l 1543 2 [2,2,3,127,523])),
  .m 1 2 [2,3,11,53,1901,115123] [.l 114319 3 [2,3,3,5,7,509],.m 1 7 [2,2,2,3] [.l 1 3 [2,2,2,2,2,2,2,5,2833],.n 1 6 [2,2,3,151] (.n 1 3 [2,2,2,2,2,11,11,57697] (.n 1 2 [2,11,13] (.l 4057 7 [2,3,5,53,79])))]],
  .n 10553358368390816760405686288518309 2 [2,3,5,5,7,13] (.m 1 2 [2,2,5] [.l 197 6 [2,2,2,5,7,23],.l 1 2 [2,11,222511],.n 1 5 [2,13] (.n 1 5 [2,17] (.n 1 2 [2,3,11] (.l 952957 2 [2,2,11,13,13,29,139])))]),
  .m 1 11 [2,2,2,2,3,3,57329,144479] [.n 1 10 [2,3,23431] (.n 1 3 [2,2,7,13] (.l 2551 6 [2,3,19,53])),.n 1 5 [2,7,17,71,157] (.n 1 5 [2,7,751,16843,417491] (.n 1 2 [2,2,3,11,478801] (.n 1 7 [2,3,3,5,14107,47717,80953] (.n 131350567 2 [2,3,17] (.n 1 2 [2,2,3,3] (.n 1 2 [2] (.l 271 2 [2,2,7,199])))))))],
  .m 1 2 [2,2] [.n 1 6 [2,2,2,5,5,7] (.n 1 5 [2,43] (.l 1 2 [2,2,5,200087])),.n 1 2 [2,11] (.l 1873727 6 [2,3,19,41,881]),.n 1 3 [2,3,3] (.l 113113963 3 [2,2,2,2,2,2,5,7,23,433,769,2161]),.m 1 6 [2,2,3,117727] [.l 1 2 [2,173,7753],.m 1 5 [2,17,66499] [.n 1 6 [2,3,23,83] (.n 1 5 [2,2,2,2,3,3,499] (.l 1 3 [2,2,2,2,5,5,27031])),.n 1 5 [2,2,2,3,103,811,8543] (.n 1 3 [2,3,3,97] (.l 1063 2 [2,5,19,211,487]))]]],
  .m 1 2 [2,2,61,2521] [.l 1946173 5 [2,7,1087,3203],.m 53318030491730766874446129661600581001487 2 [2,2,1433] [.l 293 3 [2,3,3,3,5,5,5],.n 1 5 [2,2,2,3,3,3,3,109] (.l 1 2 [2,2,5,13,4457]),.l 614851 2 [2,2,173,312089],.n 1 7 [2] (.n 1 2 [2,30323] (.n 1 5 [2,3,3,43] (.l 1 3 [2,2,2,619,19031]))),.n 1 13 [2,2,2,2,3,7] (.n 1 3 [2,3,59,18913] (.l 463 14 [2,5,7,13,19]))]],
  .m 1 2 [2,2,3,3,1451] [.l 1 5 [2,269,9007],.n 1 3 [2,2,2,2,2,17] (.l 9973 10 [2,2,3,7,43,1433]),.l 17284849 7 [2,5,7,7,13,23,3119],.n 70239127381 21 [2,2,2,3,5,219277] (.l 997 2 [2,5,5,293]),.n 1 3 [2,3,3] (.m 1 2 [2,3,3,3,223,809,11273] [.l 71 2 [2,2,3,3,13,31],.n 1 2 [2,2,3] (.n 1 7 [2,2,2,2,5,23,617] (.l 1 2 [2,2,43,16963])),.m 190589446358568490133 5 [2,2,3] [.n 1 2 [2,2] (.n 1 5 [2,3] (.l 1933 6 [2,2,2,5,1171])),.l 1260059441 2 [2,101,439,178571]]])],
  .n 1 2 [2,7] (.m 44925522784531986838647515928554520518939077385872465749540079912086391 5 [2,83,12689] [.n 1 19 [2,2,2,2,3,3,5] (.l 1 2 [2,2,3,464809]),.n 1 3 [2,2,2,2,2,13] (.l 457889 2 [2,2,7,281,1033]),.n 1 11 [2,5,7,1721] (.n 1 2 [2,2,19] (.n 1 7 [2,2,3,3,13,13] (.l 4363 3 [2,3,929]))),.n 268329517 2 [2,3,5,5,541] (.l 547 7 [2,3,5,23,191]),.n 1 2 [2,11,4937] (.n 1 2 [2,28069] (.l 32658361 2 [2,2,997,502501]))])]

private def certs2 : List Cert := [.s 31,
  .l 21211 5 [2,2,2,3,71,179],
  .n 679061041 2 [2,29,41,157] (.n 1 2 [2,2,5] (.l 1 2 [2,139,83207])),
  .n 14710997695907737841 5 [2,2,2,3] (.n 1 3 [2,2,2,631] (.n 1 2 [2,2,5,277] (.n 1 2 [2,5,5] (.n 1 3 [2,2,5,5] (.l 251 15 [2,2,2,3,3,3,3,29]))))),
  .m 212841000531412330585721 2 [2,2,7,3307] [.l 1 2 [2,19,23,1237],.n 1 2 [2,17,73] (.l 181 6 [2,2,3,3,3,5,89]),.l 40867 2 [2,2,19,43,163]],
  .n 1 14 [2,5,13,31,98143] (.m 1 6 [2,3,5,7] [.n 1 2 [2,2,3,100379] (.n 1 2 [2,2,3,3,3,5,5,19,1783] (.l 1 3 [2,2,2,2,389,373157])),.n 1 2 [2,7,31,107,887,6271] (.m 1 7 [2,11] [.l 1 5 [2,2,2,3,13,111623],.l 7480513 2 [2,2,3,3,3,3,11,1193,40343]])]),
  .m 1 2 [2,2,131] [.l 1 2 [2,2,3,31,213799],.n 1 3 [2,2,2,2,5,41] (.l 73 23 [2,2,2,3,5,7,7,7]),.n 1 3 [2,3,31] (.n 1 3 [2,3,5,79,79,109] (.n 1 5 [2,43,1237] (.l 1693 2 [2,2,29,29]))),.m 234527463947558191987 11 [2,2,2,3,5,19] [.l 1 2 [2,2,5,23,2221],.m 1 2 [2,3] [.l 1 5 [2,2,2,2,3,7,14051],.l 111229 3 [2,3,3,3,3,72431]]]],
  .m 1 3 [2,2,2,2,2,2,383,3583] [.n 1 2 [2,5,29207] (.l 67399 2 [2,467,15493]),.n 1 2 [2,2,8693] (.l 978052601 2 [2,7,13,13,401,9803]),.m 1 5 [2,2,2,2,13,13,101,241,1511,14419,41387] [.n 1 5 [2] (.n 1 5 [2,7,7,13] (.l 1823 3 [2,2,2,283])),.l 704453221345253 3 [2,3,293,4733,64231,170299]]],
  .m 1 34 [2,13] [.n 1 3 [2,2,7,131] (.l 1 5 [2,853,21191]),.l 594023 13 [2,2,2,3,3,5,7,11,41,4507],.n 1 5 [2,59] (.n 1 2 [2,2,3,962413] (.l 1 6 [2,2,3,3,5,19,7993])),.l 273666251 3 [2,2,2,2,2,2,7,17,19,67,25657],.m 107642694132706103577826750641859 11 [2,2,2,3,3,5,5,1601,11549,333769] [.l 1 2 [2,2,7,11,177791],.l 25021 10 [2,3,5,13,17,67]]],
  .m 1 2 [2,2,3] [.l 317 2 [2,2,3,5,59],.l 1 3 [2,3,300977],.l 28657 2 [2,2,61,11971],.m 1 13 [2,2,3] [.n 1 2 [2,2] (.l 347 22 [2,2,2,3,331]),.l 2134609 3 [2,2,2,2,2,2,43,2551]],.m 1 3 [2,2,2,2,7,1129] [.l 13483 6 [2,2,3,3,17,67],.n 1 3 [2,3,3,7,7,31] (.m 1 3 [2,2,2,2,2,2,11,53,1597] [.n 1 3 [2,2,2,17,331] (.l 69947 5 [2,2,2,2,3,11,11,17]),.m 778456033419333606163471 3 [2,2,2] [.n 1 5 [2] (.n 1 2 [2,13] (.l 1 3 [2,2,2,2,2,112403])),.n 1 7 [2,3,5,1249] (.l 1 6 [2,3,563777]),.n 1 6 [2,3,103] (.l 1271507 2 [2,3,3,19,137,157,37201])]])]],
  .m 1 2 [2,79,1447,5273] [.n 1 3 [2,2,2,5,5,7,84653] (.l 25913 2 [2,2,3,5,11,1237]),.n 1 17 [2,2,3,3,3] (.n 1 3 [2,3,3,89759,101197] (.l 177967 2 [2,2,31,313,28537])),.m 1 3 [2,2,2,2] [.n 1 5 [2,43] (.l 1 6 [2,2,2,5,5,13,159191]),.n 1 5 [2,2,3,3,7] (.l 1489 2 [2,2,59,1163]),.l 352549 2 [2,2,5,83,521,192557],.m 1 2 [2,2,3,101,101] [.n 1 5 [2] (.n 1 2 [2,5,223] (.l 8923 3 [2,3,7,13,41])),.m 10367020585693186969076765609 6 [2,3,11] [.l 10937 13 [2,2,2,3,3,5,53],.n 1 7 [2,7,462571] (.n 1 2 [2,4363] (.n 1 5 [2,7,79] (.l 1 17 [2,5,5,13,128399])))]]]]]

private def certs3 : List Cert := [.s 79,
  .l 13763 11 [2,2,2,3,3,3,5,103,131],
  .n 1 15 [2,3,5,7,7,647,674957] (.l 736987 2 [2,2,3,5,5,13,4259]),
  .m 747259092137 2 [2,2,3,3,3,7,11321,47137] [.l 433 13 [2,2,2,2,2,2,3,23],.n 1 5 [2,2,2,2,2,3,7] (.l 1 13 [2,2,3,5,17,60703])],
  .m 784404162479790007 7 [2,2,3,5] [.l 1 7 [2,2,2,2,2,2,3,367,97397],.n 1 2 [2,2,7,71] (.l 2467 2 [2,5,859]),.l 87813217 29 [2,3,37,53,211,503]],
  .m 951878817078916317957794143 7 [2,2,2,2,2,3,3,5,79,3313,21179] [.n 1 2 [2,3,2857] (.l 1 2 [2,3,293,144539]),.n 1 2 [2,3,569] (.n 1 11 [2,13,13,283] (.n 1 2 [2,2,127,443] (.l 2269 2 [2,7,11,1213])))],
  .m 1 2 [2,2,31] [.n 25090471899037 3 [2,3,3,3,3,3,3,113,359] (.n 1 3 [2,2,2,2,7] (.l 1403 2 [2,2,3,3,5,7,17])),.m 24442043368767695249 2 [2,3,5,5,5,181] [.n 1 2 [2] (.n 1 3 [2,2,5] (.l 1 2 [2,2,89,3323])),.n 1 2 [2,2,13,13,79] (.l 6653 5 [2,2,2,2,3,739]),.l 2547647 3 [2,2,2,7,383,66377]]],
  .m 10109740454115959192543097003982285421867252477 2 [2,2,53] [.n 1 2 [2,3,3,1223] (.n 1 5 [2] (.l 1 14 [2,5,134191])),.n 1 11 [2,11,823] (.n 1 5 [2,3,11,733] (.l 499 7 [2,3,3,3,3,7,13])),.n 1 7 [2,3,3,4943] (.n 1 2 [2,37] (.l 22721 3 [2,2,2,17,17,601])),.l 1327793 17 [2,383,1129,7793,57793]],
  .m 1823238491699388946972851960452675200292472449 2 [2,263,23203,612263] [.l 1 2 [2,5,1613,119489],.l 77419 2 [2,2,23,44279],.n 1 2 [2,5,4079,14327] (.n 1 11 [2,2,2,3,5,7,1907] (.l 1 2 [2,2,7,7,52081])),.n 8012068143150587 5 [2,13,67,17389] (.l 1 2 [2,3,3,3,3,5,411937])],
  .m 1 2 [2,2,7,96671] [.n 1 2 [2,2,3] (.l 787 2 [2,3,3,103]),.l 1319 6 [2,3,43,109],.l 2087 2 [2,3,5,797],.m 624840428053782105189674042514678214963567474741 19 [2,5,41,271] [.l 1 17 [2,3,3,5,190759],.n 1 2 [2,2,2711] (.l 1 2 [2,2,7,107,3191]),.l 1952261 2 [2,2,3,3,7,17,487],.n 1 2 [2,7] (.n 1 7 [2] (.l 1029929 13 [2,41,67,3593])),.n 3509463509 6 [2,2,2,5,5,53719] (.l 1 6 [2,2,3,7,101,213887])]]]

private def certs4 : List Cert := [.s 331,
  .n 1 11 [2] (.n 1 11 [2,7,11,29,257] (.l 1 2 [2,3,7,19,4051])),
  .n 1478166793801 13 [2,2,3,3,7,43441] (.l 1733 17 [2,2,2,3,829]),
  .m 5578982989887893093 6 [2,3,5,5,11] [.l 281 5 [2,2,2,3,173],.n 1 2 [2,3,5,13,13,149] (.l 1427 5 [2,137,809])],
  .m 1 10 [2,2,2,3,3,3,7,107839] [.l 7313 2 [2,2,3,3,3,7,11],.m 50781046839781 5 [2,2,2,2,3,13,271,47917] [.l 499 3 [2,3,5,7,31,127],.l 4591 3 [2,3,3,11,13,47,241]]],
  .m 973190388620063198636902822067 2 [2,2,3,41,67,1583,10303,535861] [.n 1 2 [2,3,3,5] (.l 1 11 [2,2,2,3,3,3,7333]),.m 1 19 [2,2,2,2,2,3,3,13] [.l 71 3 [2,2,2,2,11,19,19],.l 138209 23 [2,2,2,2,3,7,11,577]]],
  .m 1 2 [2,5,5,5,467,6337] [.n 1 5 [2,2,2,3,1091] (.l 38197 5 [2,3,3,17,191]),.n 1 2 [2,2,3,13,61,186299] (.n 1 3 [2,3,13] (.l 1 11 [2,5,11,103,21767])),.m 2281712815949362231199 5 [2] [.l 38699 2 [2,2,97,131,3571],.n 1 2 [2,2] (.n 1 13 [2,3,7] (.n 70065799 5 [2,2,2,2,3] (.l 1 6 [2,2,3,3,5,7,31567])))]],
  .m 21293438235384743101826931932050075706666521223194248457 2 [2,2,7,863,2203,2221,18077] [.l 5507 11 [2,2,2,3,3,7,4441],.n 1 2 [2,2,3,3,3] (.l 14083 11 [2,3,3,3,13,83]),.n 4674776167 2 [2,3,3,3,5,15559] (.l 719 5 [2,97,181])],
  .m 99438577714463027928864656262825719412029 3 [2,2,2,135623] [.n 1 11 [2,2,3,7,7] (.l 181 3 [2,2,2,2,2,179]),.n 1 2 [2,2,5] (.n 1 17 [2,11] (.l 1303 2 [2,2,3,3,13,17])),.l 57675227 6 [2,2,3,3,3,5,5,5,19,311],.n 1 17 [2,5,1031] (.l 1744774453 2 [2,2,5,109,173,19891]),.m 1 11 [2,5,7,13,607,2591] [.l 1 2 [2,2,3,41,2549],.l 1130501 3 [2,2,2,281,383,6637]]],
  .m 1 2 [2,3,3,3] [.l 2713 5 [2,2,2,2,2,2,3,857],.n 1 2 [2,2,3,113] (.n 1 2 [2,2,5,5,211] (.n 1 2 [2,3,3,139] (.n 1 11 [2,71,3257] (.l 4759 2 [2,2,7,7,17,17])))),.m 776248932916460029718488279340486031881033508350077469 2 [2,8387] [.n 1 31 [2,2,2,2,2,2,2,2,2,3,13] (.l 1 2 [2,2,3,5,23537]),.l 166417 5 [2,3,7,7,1427],.n 1 7 [2,5,5,7,37,3089] (.l 4021 2 [2,2,3,383,1637]),.n 1 2 [2,3,307] (.n 1140976717 17 [2,2,2,2,3,3] (.l 11321 7 [2,2,2,2,2,2,2,3,3,5,5]))]]]

private def certs5 : List Cert := [.s 2531,
  .l 42397 2 [2,3,3,3,7,11,953,1811],
  .m 1 5 [2,2,3,3] [.l 1 3 [2,3,3,1499,362333],.n 1 3 [2,2,2,5,7,19,5807] (.n 1 3 [2,2,5,127] (.l 1 2 [2,467,1579]))],
  .m 123733112942113052153 3 [2,3,5,11,331] [.l 727 6 [2,3,5,11,11,19],.l 3373 3 [2,3,17,599,2003]],
  .m 1 7 [2,2,3,11,149] [.l 1 13 [2,103,7433],.m 1 11 [2,2,2,2,3,5,7,59] [.n 1 2 [2,11,19,2281] (.l 18947 2 [2,2,3,5,53,89,3571]),.n 547981316447 2 [2,2,1949] (.n 1 6 [2,3,3,3,3,7,17] (.l 2239 6 [2,2,2,2,2,2,5,11]))]],
  .n 24245591297825416821485195283749561 5 [2,17,23,601,143257] (.m 1 6 [2,2,3,7] [.n 1 7 [2,3,7,7] (.n 1 2 [2,2,3,127,347] (.l 1 2 [2,2,3,311659])),.n 1 11 [2,2,2,3,7] (.n 1 6 [2,2,3,3,5,17,47] (.n 1 2 [2,2] (.l 27397 2 [2,3,11,29,97])))]),
  .m 1 5 [2,2,2,2,2,2,2,2,2,3,89,149,683] [.n 1 7 [2,2,2,2,3,5,41] (.l 1 5 [2,2,2,3,7,12919]),.m 128156616922358380040666317406634887933 2 [2,3,3,3] [.n 1 5 [2,2,2,3,139] (.l 1249 6 [2,2,3,5,409]),.m 1 12 [2,3,3,1427] [.l 1 2 [2,2,37,11317],.n 1 11 [2,2,2,3,13,29] (.n 1 2 [2,5,5,19] (.l 1 7 [2,5,5,7,23,409099]))]]],
  .m 1 3 [2,2,2,17,109597] [.l 2767 10 [2,2,3,3,3,3,5,5],.n 1 2 [2,2,3,193,331] (.n 1 2 [2,2,3,17] (.l 1 2 [2,2,11,17,8719])),.n 1 2 [2,3,3] (.n 1 5 [2,2,2,3,3,7,7,7,39877] (.n 1 2 [2,2,137] (.l 1 6 [2,31,526739]))),.m 1 2 [2,2,3,3,116471] [.l 1291 3 [2,2,2,19,173],.n 1 3 [2,2,2,7,30983] (.l 1 2 [2,3,19,16729]),.n 42436685138859698983 2 [2,2,7,41,12983] (.n 1 3 [2,3,3,5,64063] (.l 1303 5 [2,13,1109]))]],
  .n 1 2 [2,11,11,47,2833] (.m 1 3 [2,3,3,5,7,59] [.l 7993 6 [2,3,1621],.n 1 2 [2,2,5,17] (.l 1 2 [2,3,53,298099]),.n 1 3 [2,3,3,11,3539] (.l 1 3 [2,2,2,2,2,36821]),.n 1 2 [2,2,3,5,31] (.l 16187 5 [2,2,2,3,7,13,59]),.m 1 7 [2,3,7,13,647] [.l 1 2 [2,2,5,5,13,1759],.n 1484457487 5 [2,2,2,2,31,53,371957] (.l 1 5 [2,2,3,421801]),.n 32027121639158831683 2 [2,2,3,167,1021,2687] (.n 1 3 [2,2,2,107,3833] (.l 1 2 [2,2,5,2069,54949]))]]),
  .m 1 2 [2,5,13,257,33479] [.n 1 3 [2,3,3,104393] (.l 1 13 [2,59,92761]),.n 1 2 [2,3] (.n 1 6 [2,3,13,19,1031] (.l 15329 2 [2,2,3,3,863])),.n 1 2 [2,2,179] (.m 1 2 [2,2] [.l 1 2 [2,3,149,1483],.n 1 6 [2,3,5,7] (.l 2767 6 [2,3,3,7,59,149])]),.m 1 2 [2,4517] [.l 11537 7 [2,3,3,3,5,5,11],.n 1 29 [2,5] (.n 1 2 [2,3,191,65809] (.n 1 2 [2,2,42061] (.l 967 6 [2,3,3,601]))),.n 1 3 [2,2,2,2,2,2] (.m 31296433043044952612882747983 17 [2,2,2,2,2,3,3,23,269] [.l 311 3 [2,2,2,7,307],.m 1 2 [2,3,23] [.l 4253 11 [2,2,2,3,5,653],.n 1 10 [2,2,2,2,3,3,3,3,7] (.l 1 5 [2,2,3,7,759623])]])]]]

private def certs6 : List Cert := [.s 30319,
  .n 1 2 [2,3,7,11,101] (.n 1 7 [2,3,5,7,19] (.n 1 5 [2,11] (.l 619 29 [2,2,2,3,5,43]))),
  .m 1 7 [2] [.l 2029 3 [2,3,3,47,193],.n 15784327249 2 [2,2,37] (.l 2027 2 [2,3,3,5,5,43,53])],
  .m 58705307824977984470647 2 [2,2,659,983] [.l 797 3 [2,3,7,19,107],.l 1 2 [2,3,3,5,571,59419]],
  .n 1 3 [2,2,2,2,2,2,2,2,2,55813,586577] (.m 5005381863299229278289431 5 [2,3,7] [.l 1 13 [2,2,2,3,5,7,5113],.l 428734349 7 [2,2,2,2,2,3,3,5,11,56101]]),
  .n 1 2 [2,3,1103] (.m 1 2 [2,2] [.n 1 3 [2,2,2,89,1801] (.n 1 15 [2,3,5,71] (.n 1 2 [2,5,5,16903] (.l 959 7 [2,5,5,5,5]))),.n 1 2 [2] (.m 1 2 [2,2,5,5,6389,111637] [.n 1 26 [2,5,17,17] (.l 1 3 [2,3,19,752819]),.n 525472537344151 3 [2,3,7,607,2579,82633] (.l 1 3 [2,2,2,131771])])]),
  .m 1 3 [2,2,2,37] [.l 15103741 10 [2,11,17,59,1249,134263],.n 8067992837 3 [2,2,2,2,2,2,2,126227] (.l 1 7 [2,7,678077]),.m 926074432315231748699 7 [2,2,5,23,23,397] [.l 1 3 [2,2,2,7,54371],.l 1 2 [2,5,3463,38959],.l 7699 2 [2,2,3,5,101,4211]]],
  .m 1 3 [2,3,7489,28703] [.l 761 2 [2,2,3,101,101],.n 1 17 [2,2,2,3,5] (.n 78062381 7 [2,2,2,2,3,3] (.n 1 5 [2,13] (.l 1 2 [2,2,716899]))),.m 1 2 [2,5,19,235927] [.n 1 5 [2,84347] (.n 1 6 [2,2,3,56747] (.n 1 3 [2,3] (.l 1 3 [2,3,3,59,34253]))),.n 1 2 [2,19,311957] (.n 1 3 [2,3,269,883,2251,4567] (.n 1 2 [2,3] (.n 1 2 [2,1061,44729] (.n 1 3 [2,2,2] (.n 873984990707 2 [2,2,5,5,11] (.n 1 5 [2,3] (.n 1 2 [2,2,3,167] (.l 1 6 [2,3,7,391739]))))))))]],
  .m 1 2 [2,2,5] [.n 1 6 [2,3,3,5,17] (.l 1 3 [2,3,886097]),.m 1 2 [2,19,83,4093] [.n 1 6 [2,2,3,3,5,59] (.n 1 2 [2,281] (.l 1 2 [2,2,3,7,17,260009])),.n 1 13 [2,449,1549] (.n 1 3 [2,3,3,3,4909] (.l 1 15 [2,2,3,3,7,11,14071])),.n 1 2 [2,7,7,7,114883] (.m 1 3 [2,2,5] [.n 1 7 [2,2,2,2,2,2,3,3] (.l 271 3 [2,2,2,11,79]),.n 1 11 [2,5,242911] (.l 5387 5 [2,2,2,3,439]),.m 122734212691540631 2 [2,3,3,1151,6983,576161] [.l 123923 2 [2,2,3,5,5,17,31],.l 80369 3 [2,3,3,23,23,109,991]]])]],
  .m 1 11 [2,3,3,5,159521,577867] [.n 1 2 [2,7,11,11,13,853] (.l 1 2 [2,29,47,140627]),.l 278596693 17 [2,5,379,1217,54449,325309],.m 1 2 [2,2,3,5] [.n 1 11 [2,2,2,3,5,4001] (.l 239 5 [2,2,2,3,47,61]),.m 1 11 [2,2,3,47] [.l 3851 2 [2,3,5,5,7,379],.m 1 2 [2,2,3,3,197] [.n 1 6 [2,3,5,17,673] (.l 25819 5 [2,2,3,37,21467]),.m 586567309894167897125177093 13 [2,2,2,3,89,265231] [.l 239 2 [2,2,3,3,199],.l 3079 3 [2,2,2,2,2,2,2,2,2,5,13],.n 1 5 [2,13] (.n 1 5 [2] (.l 1 2 [2,7,19,378137]))]]]]]]

private def certs7 : List Cert := [.s 511061,
  .l 674789 3 [2,2,2,2,5,79193,143831],
  .n 2034605176649 13 [2,2,2,3,17,73,106411] (.n 1 2 [2,19] (.n 1 2 [2,7,19] (.l 191 2 [2,2,31,173]))),
  .m 1 2 [2] [.l 24077447 2 [2,5,5,97,389,41879],.n 1 2 [2,3,19,211,383,27017] (.l 82040261 3 [2,2,2,7,59,1709,9151])],
  .m 1 2 [2,11,17,139,3023] [.n 1 2 [2,2] (.l 7349 2 [2,2,3,79,191]),.n 73850330355400784010253 5 [2,13,89,227,347,1439,2143] (.n 1 2 [2,163] (.l 1 23 [2,5,61,139459]))],
  .m 1 2 [2,5,1117,199109] [.l 1 2 [2,2,3,67,1399],.m 1 2 [2,2,7,17,173,2647,6389] [.l 1 2 [2,3,3,5,1103,188719],.n 1 2 [2,2,317,9973] (.m 1 2 [2,484607] [.l 1 3 [2,2,2,2,7,524521],.m 1 11 [2,5] [.l 80623 5 [2,2,2,2,2,3,11,19,23],.n 1 5 [2,3,19,6473] (.l 1 2 [2,3,3,3,5,7,67493])]])]],
  .m 1 19 [2,5,239,337901] [.l 5113 5 [2,3,19,83],.l 28409 5 [2,37,89,103,461],.n 1 2 [2,2,3,3,13,13,216919] (.n 1 10 [2,5] (.n 1 5 [2,2,3,3] (.l 12451 5 [2,2,2,2,3,11,13,19]))),.m 68288476604055740654205431 3 [2,2,2,2,2,7] [.l 1 11 [2,3,3,304259],.n 1 7 [2,3,7,1069,3881] (.n 1 2 [2,2] (.l 26731 6 [2,2,3,37,89]))]],
  .m 213719154486518462998477108195850456750611937335068936353 5 [2,2,2,3,11,17,181,3851,4861] [.l 1 6 [2,5,167,3467],.l 38234083 3 [2,3,29,32531,54139],.m 1 3 [2,3,3,3,3,3,11,53,79] [.l 353 5 [2,2,2,3,11,11],.n 1 7 [2,5,139,4217] (.l 2531 6 [2,2,2,5,11,19])]],
  .m 1 11 [2,2,2,3,5,5,199,461,2753,3121,14851,519797] [.n 1 5 [2] (.l 1 7 [2,5,5,7,89,300109]),.m 1 2 [2,2,3,3,3,7,719] [.n 1 7 [2,2,2,2,3] (.l 1 3 [2,2,2,2,2,2,2,11,5107]),.n 1 10 [2,2,3,71,8821] (.l 389 6 [2,2,3,19,239]),.n 1 6 [2,2,2,5,47] (.n 1 2 [2,2,155083] (.l 1 3 [2,3,5,409,435647])),.m 1 3 [2,2,2,37,6869,316753] [.l 2341 3 [2,2,2,2,37,337,607],.n 15825042291627271 11 [2,5,7,7,71,101,223,229,4759] (.l 1229 7 [2,3,3,7,19])]]],
  .m 1 3 [2,3,3,3,73,22031] [.n 1 6 [2,3,5,11] (.l 1 2 [2,42467,284059]),.n 1 3 [2,3,23] (.n 1 2 [2,113,1129] (.l 359 2 [2,2,3,3,3,3,7,19])),.l 1881431 6 [2,2,3,5,11,521,1019],.m 1 5 [2,564233] [.n 1 5 [2,3,11,41,103] (.l 1451 2 [2,2,569]),.l 2176873 2 [2,2,5,5,131,1709],.m 1 2 [2,2,7,131,167] [.l 3671 11 [2,2,2,2,3,5,23],.m 30774820376926441244744531137 10 [2,2,2,2,2,3,7,7,257] [.n 1 6 [2,3,3] (.l 40309 3 [2,3,5,5,17,89]),.n 1 13 [2,7,37,439,10267] (.n 1 2 [2,2,151,2039] (.l 571 6 [2,5,23,113]))]]]]]

private noncomputable def checkBucket (r : ℕ) (cs : List Cert) : Bool :=
  (List.range cs.length).all fun k =>
    let n := 8 * k + r
    match evalCert 12 (cs.getD k (.s 0)) with
    | some N => Nat.beq N (Ql P n 1 + Wc.getD n 0)
    | none => false

private theorem ok0 : checkBucket 0 certs0 = true := by decide +kernel
private theorem ok1 : checkBucket 1 certs1 = true := by decide +kernel
private theorem ok2 : checkBucket 2 certs2 = true := by decide +kernel
private theorem ok3 : checkBucket 3 certs3 = true := by decide +kernel
private theorem ok4 : checkBucket 4 certs4 = true := by decide +kernel
private theorem ok5 : checkBucket 5 certs5 = true := by decide +kernel
private theorem ok6 : checkBucket 6 certs6 = true := by decide +kernel
private theorem ok7 : checkBucket 7 certs7 = true := by decide +kernel

private theorem bucket_prime (r k : ℕ) (cs : List Cert) (hok : checkBucket r cs = true)
    (hk : k < cs.length) (hn : 8 * k + r ≤ 82) : (Qf (8 * k + r) + Wc.getD (8 * k + r) 0).Prime := by
  rw [Qf_eq _ (by omega)]
  unfold checkBucket at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have h := hok k hk
  cases he : evalCert 12 (cs.getD k (.s 0)) with
  | none => rw [he] at h; simp at h
  | some N =>
    rw [he] at h
    have hN : N = Ql P (8 * k + r) 1 + Wc.getD (8 * k + r) 0 := Nat.beq_eq.mp h
    rw [← hN]
    exact evalCert_sound 12 _ N he

theorem top (n : ℕ) (hn : n ≤ 82) : (Qf n + Wc.getD n 0).Prime := by
  have hdiv : 8 * (n / 8) + n % 8 = n := by omega
  rw [← hdiv]
  match hr : n % 8 with
  | 0 => exact bucket_prime 0 (n / 8) certs0 ok0 (by rw [show certs0.length = 11 by rfl]; omega) (by omega)
  | 1 => exact bucket_prime 1 (n / 8) certs1 ok1 (by rw [show certs1.length = 11 by rfl]; omega) (by omega)
  | 2 => exact bucket_prime 2 (n / 8) certs2 ok2 (by rw [show certs2.length = 11 by rfl]; omega) (by omega)
  | 3 => exact bucket_prime 3 (n / 8) certs3 ok3 (by rw [show certs3.length = 10 by rfl]; omega) (by omega)
  | 4 => exact bucket_prime 4 (n / 8) certs4 ok4 (by rw [show certs4.length = 10 by rfl]; omega) (by omega)
  | 5 => exact bucket_prime 5 (n / 8) certs5 ok5 (by rw [show certs5.length = 10 by rfl]; omega) (by omega)
  | 6 => exact bucket_prime 6 (n / 8) certs6 ok6 (by rw [show certs6.length = 10 by rfl]; omega) (by omega)
  | 7 => exact bucket_prime 7 (n / 8) certs7 ok7 (by rw [show certs7.length = 10 by rfl]; omega) (by omega)
  | r + 8 => omega

end PfA38771

theorem OMA.solution : OMA.R_OeisA38771_conjecture2_R1_H1_R1.H1 := by
  intro n hn
  have hw := PfA38771.wB_ok
  simp only [PfA38771.wB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, List.all_eq_true,
    List.mem_range] at hw
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw n (by omega)
  refine ⟨PfA38771.Wc.getD n 0, h1,
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h4) h2 h3, ?_, ?_⟩
  · rw [PfA38771.prod_nth n hn]
    exact PfA38771.top n hn
  · rw [PfA38771.nth_P n (by omega)]
    exact h5
