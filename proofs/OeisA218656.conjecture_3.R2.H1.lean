import OMAReductions.R_OeisA218656_conjecture_3_R2
import Mathlib.NumberTheory.LucasPrimality

/-!
The binary modular exponentiation and Lucas certificate lemmas are adapted from
the merged proofs/OeisA218656.conjecture_3.R1.H1.lean (Apache-2.0), which credits
@zarnab222-dev for the modular exponentiation lemma (commit ae59879b).
The use of primitive Nat operations in the kernel follows the PrimeCert approach of
Kenny Lau and Bhavik Mehta in the merged proofs/OeisA117545.conjecture.R1.H1.lean (Apache-2.0).
The witnesses and predecessor factorizations below certify the range through 100.
-/

namespace EighthPowerCertificates

noncomputable def powAux (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ acc => acc) fun _ step b e acc =>
    (e.beq 0).rec
      (step ((b.mul b).mod q) (e.div 2)
        (((e.mod 2).beq 1).rec acc ((acc.mul b).mod q))) acc

private theorem powAux_step (q f b e acc : ℕ) :
    powAux q (f+1) b e acc = if e = 0 then acc else
      powAux q f (b*b % q) (e/2) (if e % 2 = 1 then acc*b % q else acc) := by
  simp only [powAux, Bool.rec_eq, Nat.beq_eq]
  rfl

theorem powAux_spec (q : ℕ) :
    ∀ f b e acc, e < 2^f → powAux q f b e acc % q = acc * b^e % q := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [powAux]
  | succ f ih =>
    intro b e acc he
    rw [powAux_step]
    by_cases h0 : e = 0
    · simp [h0]
    · rw [if_neg h0, ih _ _ _ (by rw [pow_succ] at he; omega)]
      change _ ≡ _ [MOD q]
      have hb : (b*b % q)^(e/2) ≡ b^(2*(e/2)) [MOD q] := by
        rw [pow_mul, pow_two]
        exact (Nat.mod_modEq _ _).pow _
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        have he2 : e = 2*(e/2) + 1 := by omega
        calc acc*b % q * (b*b % q)^(e/2) ≡ acc*b * b^(2*(e/2)) [MOD q] :=
              (Nat.mod_modEq _ _).mul hb
          _ = acc * b^(2*(e/2)+1) := by rw [pow_succ', mul_assoc]
          _ = acc * b^e := by rw [← he2]
      · rw [if_neg h1]
        have he2 : e = 2*(e/2) := by omega
        calc acc * (b*b % q)^(e/2) ≡ acc * b^(2*(e/2)) [MOD q] := (Nat.ModEq.refl _).mul hb
          _ = acc * b^e := by rw [← he2]

noncomputable def powMod (a e q : ℕ) : ℕ := powAux q 64 a e 1 % q

theorem powMod_eq {a e q : ℕ} (he : e < 2^64) : powMod a e q = a^e % q := by
  rw [powMod, powAux_spec q 64 a e 1 he, one_mul]

theorem powMod_eq_one_iff {a e q : ℕ} (hq : 1 < q) (he : e < 2^64) :
    powMod a e q = 1 ↔ ((a : ℕ) : ZMod q)^e = 1 := by
  rw [powMod_eq he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hq]

private def AllPrime (ps : List ℕ) := ∀ p ∈ ps, Nat.Prime p

/-- The listed primes cover all divisors of q-1; the modular checks give an element of order q-1. -/
private theorem certificate (q g : ℕ) (ps : List ℕ) (hs : AllPrime ps)
    (h : 1 < q ∧ q < 2^64 ∧ ps.prod^64 % (q-1) = 0 ∧ powMod g (q-1) q = 1 ∧
      ps.all (fun p => decide (powMod g ((q-1)/p) q ≠ 1)) = true) : q.Prime := by
  obtain ⟨hq, hbound, cover, full, parts⟩ := h
  have hb : q - 1 < 2^64 := by omega
  apply lucas_primality q (g : ZMod q) ((powMod_eq_one_iff hq hb).mp full)
  intro p hp hd heq
  have hd' : p ∣ ps.prod := hp.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero cover))
  obtain ⟨r, hr, hpr⟩ := (Prime.dvd_prod_iff hp.prime).mp hd'
  have eq := (Nat.prime_dvd_prime_iff_eq hp (hs _ hr)).mp hpr
  subst r
  have hne := of_decide_eq_true ((List.all_eq_true.mp parts) p hr)
  exact hne ((powMod_eq_one_iff hq (lt_of_le_of_lt (Nat.div_le_self _ _) hb)).mpr heq)

private structure Entry where
  p : ℕ
  g : ℕ
  factors : List ℕ

private def checks (e : Entry) : Prop :=
  1 < e.p ∧ e.p < 2^64 ∧ e.factors.prod^64 % (e.p-1) = 0 ∧
    powMod e.g (e.p-1) e.p = 1 ∧
    e.factors.all (fun r => decide (powMod e.g ((e.p-1)/r) e.p ≠ 1)) = true

private noncomputable instance (e : Entry) : Decidable (checks e) := by unfold checks; infer_instance

private def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private theorem small_primes : AllPrime small := by
  have h : small.all (fun r => decide r.Prime) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)

private noncomputable def valid (known : List ℕ) : List Entry → Bool
  | [] => true
  | e :: es => (e.factors.all (fun r => small.contains r || known.contains r) && decide (checks e)) &&
      valid (e.p :: known) es

private theorem valid_primes (es : List Entry) (known : List ℕ) (hk : AllPrime known)
    (hv : valid known es = true) : AllPrime (es.map Entry.p ++ known) := by
  induction es generalizing known with
  | nil => exact hk
  | cons e es ih =>
    obtain ⟨⟨hf, hc⟩, ht⟩ := (Bool.and_eq_true_iff.mp hv).imp_left Bool.and_eq_true_iff.mp
    have hfac : AllPrime e.factors := by
      intro r hr
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hf r hr) with hs | hs
      · exact small_primes r (List.contains_iff_mem.mp hs)
      · exact hk r (List.contains_iff_mem.mp hs)
    have hp := certificate e.p e.g e.factors hfac (of_decide_eq_true hc)
    have hk' : AllPrime (e.p :: known) := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hk r hr
    have hall := ih (e.p :: known) hk' ht
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with h | h
      · exact h ▸ hp
      · exact hall r (List.mem_append_left _ h)
    · exact hk r hr

private def block1 : List Entry :=
  [⟨53, 2, [2, 13]⟩,
   ⟨59, 2, [2, 29]⟩,
   ⟨61, 2, [2, 3, 5]⟩,
   ⟨67, 2, [2, 3, 11]⟩,
   ⟨71, 7, [2, 5, 7]⟩,
   ⟨73, 5, [2, 3]⟩,
   ⟨79, 3, [2, 3, 13]⟩,
   ⟨83, 2, [2, 41]⟩,
   ⟨89, 3, [2, 11]⟩,
   ⟨97, 5, [2, 3]⟩,
   ⟨101, 2, [2, 5]⟩,
   ⟨103, 5, [2, 3, 17]⟩,
   ⟨107, 2, [2, 53]⟩,
   ⟨109, 6, [2, 3]⟩,
   ⟨113, 3, [2, 7]⟩,
   ⟨131, 2, [2, 5, 13]⟩,
   ⟨139, 2, [2, 3, 23]⟩,
   ⟨151, 6, [2, 3, 5]⟩,
   ⟨157, 5, [2, 3, 13]⟩,
   ⟨163, 2, [2, 3]⟩]

private def block2 : List Entry :=
  [⟨173, 2, [2, 43]⟩,
   ⟨179, 2, [2, 89]⟩,
   ⟨181, 2, [2, 3, 5]⟩,
   ⟨191, 19, [2, 5, 19]⟩,
   ⟨193, 5, [2, 3]⟩,
   ⟨197, 2, [2, 7]⟩,
   ⟨211, 2, [2, 3, 5, 7]⟩,
   ⟨223, 3, [2, 3, 37]⟩,
   ⟨227, 2, [2, 113]⟩,
   ⟨229, 6, [2, 3, 19]⟩,
   ⟨233, 3, [2, 29]⟩,
   ⟨239, 7, [2, 7, 17]⟩,
   ⟨241, 7, [2, 3, 5]⟩,
   ⟨251, 6, [2, 5]⟩,
   ⟨257, 3, [2]⟩,
   ⟨269, 2, [2, 67]⟩,
   ⟨271, 6, [2, 3, 5]⟩,
   ⟨277, 5, [2, 3, 23]⟩,
   ⟨293, 2, [2, 73]⟩,
   ⟨307, 5, [2, 3, 17]⟩]

private def block3 : List Entry :=
  [⟨311, 17, [2, 5, 31]⟩,
   ⟨313, 10, [2, 3, 13]⟩,
   ⟨317, 2, [2, 79]⟩,
   ⟨337, 10, [2, 3, 7]⟩,
   ⟨353, 3, [2, 11]⟩,
   ⟨367, 6, [2, 3, 61]⟩,
   ⟨379, 2, [2, 3, 7]⟩,
   ⟨383, 5, [2, 191]⟩,
   ⟨401, 3, [2, 5]⟩,
   ⟨409, 21, [2, 3, 17]⟩,
   ⟨433, 5, [2, 3]⟩,
   ⟨479, 13, [2, 239]⟩,
   ⟨491, 2, [2, 5, 7]⟩,
   ⟨503, 5, [2, 251]⟩,
   ⟨523, 2, [2, 3, 29]⟩,
   ⟨541, 2, [2, 3, 5]⟩,
   ⟨619, 2, [2, 3, 103]⟩,
   ⟨641, 3, [2, 5]⟩,
   ⟨653, 2, [2, 163]⟩,
   ⟨677, 2, [2, 13]⟩]

private def block4 : List Entry :=
  [⟨683, 5, [2, 11, 31]⟩,
   ⟨727, 5, [2, 3, 11]⟩,
   ⟨769, 11, [2, 3]⟩,
   ⟨809, 3, [2, 101]⟩,
   ⟨811, 3, [2, 3, 5]⟩,
   ⟨829, 2, [2, 3, 23]⟩,
   ⟨853, 2, [2, 3, 71]⟩,
   ⟨857, 3, [2, 107]⟩,
   ⟨919, 7, [2, 3, 17]⟩,
   ⟨937, 5, [2, 3, 13]⟩,
   ⟨983, 5, [2, 491]⟩,
   ⟨1031, 14, [2, 5, 103]⟩,
   ⟨1033, 5, [2, 3, 43]⟩,
   ⟨1049, 3, [2, 131]⟩,
   ⟨1063, 3, [2, 3, 59]⟩,
   ⟨1103, 5, [2, 19, 29]⟩,
   ⟨1249, 7, [2, 3, 13]⟩,
   ⟨1259, 2, [2, 17, 37]⟩,
   ⟨1289, 6, [2, 7, 23]⟩,
   ⟨1291, 2, [2, 3, 5, 43]⟩]

private def block5 : List Entry :=
  [⟨1409, 3, [2, 11]⟩,
   ⟨1429, 6, [2, 3, 7, 17]⟩,
   ⟨1447, 3, [2, 3, 241]⟩,
   ⟨1481, 3, [2, 5, 37]⟩,
   ⟨1483, 2, [2, 3, 13, 19]⟩,
   ⟨1511, 11, [2, 5, 151]⟩,
   ⟨1549, 2, [2, 3, 43]⟩,
   ⟨1559, 19, [2, 19, 41]⟩,
   ⟨1613, 3, [2, 13, 31]⟩,
   ⟨1637, 2, [2, 409]⟩,
   ⟨1657, 11, [2, 3, 23]⟩,
   ⟨1721, 3, [2, 5, 43]⟩,
   ⟨1877, 2, [2, 7, 67]⟩,
   ⟨1913, 3, [2, 239]⟩,
   ⟨1951, 3, [2, 3, 5, 13]⟩,
   ⟨2011, 3, [2, 3, 5, 67]⟩,
   ⟨2099, 2, [2, 1049]⟩,
   ⟨2141, 2, [2, 5, 107]⟩,
   ⟨2153, 3, [2, 269]⟩,
   ⟨2243, 2, [2, 19, 59]⟩]

private def block6 : List Entry :=
  [⟨2347, 3, [2, 3, 17, 23]⟩,
   ⟨2381, 3, [2, 5, 7, 17]⟩,
   ⟨2549, 2, [2, 7, 13]⟩,
   ⟨2617, 5, [2, 3, 109]⟩,
   ⟨2711, 7, [2, 5, 271]⟩,
   ⟨2753, 3, [2, 43]⟩,
   ⟨2917, 5, [2, 3]⟩,
   ⟨3187, 2, [2, 3, 59]⟩,
   ⟨3191, 11, [2, 5, 11, 29]⟩,
   ⟨3539, 2, [2, 29, 61]⟩,
   ⟨3919, 3, [2, 3, 653]⟩,
   ⟨4057, 5, [2, 3, 13]⟩,
   ⟨4549, 6, [2, 3, 379]⟩,
   ⟨4817, 3, [2, 7, 43]⟩,
   ⟨5171, 2, [2, 5, 11, 47]⟩,
   ⟨5227, 2, [2, 3, 13, 67]⟩,
   ⟨5449, 7, [2, 3, 227]⟩,
   ⟨5839, 6, [2, 3, 7, 139]⟩,
   ⟨6151, 3, [2, 3, 5, 41]⟩,
   ⟨7043, 2, [2, 7, 503]⟩]

private def block7 : List Entry :=
  [⟨7193, 3, [2, 29, 31]⟩,
   ⟨7487, 5, [2, 19, 197]⟩,
   ⟨7691, 2, [2, 5, 769]⟩,
   ⟨8191, 17, [2, 3, 5, 7, 13]⟩,
   ⟨8237, 2, [2, 29, 71]⟩,
   ⟨8461, 6, [2, 3, 5, 47]⟩,
   ⟨8969, 3, [2, 19, 59]⟩,
   ⟨9109, 10, [2, 3, 11, 23]⟩,
   ⟨9413, 3, [2, 13, 181]⟩,
   ⟨9419, 2, [2, 17, 277]⟩,
   ⟨9511, 3, [2, 3, 5, 317]⟩,
   ⟨9547, 2, [2, 3, 37, 43]⟩,
   ⟨9661, 2, [2, 3, 5, 7, 23]⟩,
   ⟨9859, 2, [2, 3, 31, 53]⟩,
   ⟨9967, 3, [2, 3, 11, 151]⟩,
   ⟨10313, 3, [2, 1289]⟩,
   ⟨11777, 3, [2, 23]⟩,
   ⟨12097, 5, [2, 3, 7]⟩,
   ⟨12637, 2, [2, 3, 13]⟩,
   ⟨13901, 2, [2, 5, 139]⟩]

private def block8 : List Entry :=
  [⟨14327, 5, [2, 13, 19, 29]⟩,
   ⟨14447, 5, [2, 31, 233]⟩,
   ⟨15809, 3, [2, 13, 19]⟩,
   ⟨18089, 3, [2, 7, 17, 19]⟩,
   ⟨18541, 6, [2, 3, 5, 103]⟩,
   ⟨18839, 7, [2, 9419]⟩,
   ⟨19121, 6, [2, 5, 239]⟩,
   ⟨19531, 13, [2, 3, 5, 7, 31]⟩,
   ⟨20983, 3, [2, 3, 13, 269]⟩,
   ⟨24847, 3, [2, 3, 41, 101]⟩,
   ⟨26597, 2, [2, 61, 109]⟩,
   ⟨26861, 2, [2, 5, 17, 79]⟩,
   ⟨26863, 5, [2, 3, 11, 37]⟩,
   ⟨30187, 5, [2, 3, 13, 43]⟩,
   ⟨30341, 2, [2, 5, 37, 41]⟩,
   ⟨31223, 5, [2, 67, 233]⟩,
   ⟨32089, 13, [2, 3, 7, 191]⟩,
   ⟨32423, 5, [2, 13, 29, 43]⟩,
   ⟨36857, 3, [2, 17, 271]⟩,
   ⟨38557, 2, [2, 3, 7, 17]⟩]

private def block9 : List Entry :=
  [⟨42821, 2, [2, 5, 2141]⟩,
   ⟨42961, 11, [2, 3, 5, 179]⟩,
   ⟨56443, 5, [2, 3, 23, 409]⟩,
   ⟨58997, 3, [2, 7, 43]⟩,
   ⟨65537, 3, [2]⟩,
   ⟨67169, 3, [2, 2099]⟩,
   ⟨76369, 11, [2, 3, 37, 43]⟩,
   ⟨76631, 7, [2, 5, 79, 97]⟩,
   ⟨85009, 13, [2, 3, 7, 11, 23]⟩,
   ⟨90203, 2, [2, 7, 17, 379]⟩,
   ⟨109897, 10, [2, 3, 19, 241]⟩,
   ⟨111317, 2, [2, 17, 1637]⟩,
   ⟨112603, 2, [2, 3, 7, 383]⟩,
   ⟨113147, 2, [2, 11, 37, 139]⟩,
   ⟨118273, 5, [2, 3, 7, 11]⟩,
   ⟨128461, 10, [2, 3, 5, 2141]⟩,
   ⟨152753, 3, [2, 9547]⟩,
   ⟨159721, 17, [2, 3, 5, 11]⟩,
   ⟨161087, 5, [2, 239, 337]⟩,
   ⟨167987, 2, [2, 7, 13, 71]⟩]

private def block10 : List Entry :=
  [⟨170413, 2, [2, 3, 11, 1291]⟩,
   ⟨181123, 3, [2, 3, 30187]⟩,
   ⟨183119, 17, [2, 13, 7043]⟩,
   ⟨183439, 3, [2, 3, 43, 79]⟩,
   ⟨189407, 5, [2, 7, 83, 163]⟩,
   ⟨242729, 3, [2, 30341]⟩,
   ⟨248789, 2, [2, 37, 41]⟩,
   ⟨271723, 3, [2, 3, 11, 23, 179]⟩,
   ⟨273271, 6, [2, 3, 5, 9109]⟩,
   ⟨335653, 2, [2, 3, 83, 337]⟩,
   ⟨366239, 11, [2, 183119]⟩,
   ⟨372881, 6, [2, 5, 59, 79]⟩,
   ⟨373649, 3, [2, 11, 193]⟩,
   ⟨444281, 3, [2, 5, 29, 383]⟩,
   ⟨444833, 3, [2, 13901]⟩,
   ⟨447859, 2, [2, 3, 139, 179]⟩,
   ⟨497579, 2, [2, 248789]⟩,
   ⟨507289, 7, [2, 3, 23, 919]⟩,
   ⟨524591, 7, [2, 5, 11, 19, 251]⟩,
   ⟨649991, 11, [2, 5, 11, 19, 311]⟩]

private def block11 : List Entry :=
  [⟨675481, 19, [2, 3, 5, 13, 433]⟩,
   ⟨685991, 11, [2, 5, 181, 379]⟩,
   ⟨697691, 10, [2, 5, 7, 9967]⟩,
   ⟨704719, 37, [2, 3, 7, 17, 47]⟩,
   ⟨705833, 3, [2, 83, 1063]⟩,
   ⟨777769, 7, [2, 3, 23, 1409]⟩,
   ⟨891563, 2, [2, 7, 43, 1481]⟩,
   ⟨918899, 2, [2, 101, 4549]⟩,
   ⟨978001, 7, [2, 3, 5, 163]⟩,
   ⟨1078559, 11, [2, 13, 3191]⟩,
   ⟨1193369, 3, [2, 11, 71, 191]⟩,
   ⟨1306477, 6, [2, 3, 12097]⟩,
   ⟨1336399, 3, [2, 3, 7, 47, 677]⟩,
   ⟨1378033, 5, [2, 3, 19, 1511]⟩,
   ⟨1438687, 3, [2, 3, 257, 311]⟩,
   ⟨1445981, 2, [2, 5, 197, 367]⟩,
   ⟨1762333, 2, [2, 3, 11, 13, 79]⟩,
   ⟨1997173, 6, [2, 3, 29, 1913]⟩,
   ⟨2070241, 22, [2, 3, 5, 19, 227]⟩,
   ⟨2127071, 11, [2, 5, 11, 61, 317]⟩]

private def block12 : List Entry :=
  [⟨2464751, 7, [2, 5, 9859]⟩,
   ⟨2506277, 2, [2, 17, 36857]⟩,
   ⟨2602007, 5, [2, 11, 118273]⟩,
   ⟨2633783, 5, [2, 53, 24847]⟩,
   ⟨2696131, 3, [2, 3, 5, 29, 1033]⟩,
   ⟨2752049, 3, [2, 13, 101, 131]⟩,
   ⟨3029339, 6, [2, 13, 37, 47, 67]⟩,
   ⟨3288359, 7, [2, 73, 101, 223]⟩,
   ⟨3300263, 7, [2, 7, 19, 653]⟩,
   ⟨3400361, 3, [2, 5, 85009]⟩,
   ⟨3657677, 2, [2, 11, 97, 857]⟩,
   ⟨4011797, 2, [2, 17, 58997]⟩,
   ⟨5431057, 5, [2, 3, 113147]⟩,
   ⟨7420739, 2, [2, 13, 17, 103, 163]⟩,
   ⟨7497821, 3, [2, 5, 11, 173, 197]⟩,
   ⟨15612043, 2, [2, 3, 2602007]⟩,
   ⟨17410693, 6, [2, 3, 13, 233, 479]⟩,
   ⟨17859557, 3, [2, 11, 13, 31223]⟩,
   ⟨18769661, 2, [2, 5, 7, 13, 10313]⟩,
   ⟨19561667, 2, [2, 89, 109897]⟩]

private def block13 : List Entry :=
  [⟨24644353, 5, [2, 3, 32089]⟩,
   ⟨25521497, 3, [2, 7, 11, 13, 3187]⟩,
   ⟨27151351, 3, [2, 3, 5, 31, 5839]⟩,
   ⟨50357563, 2, [2, 3, 19, 59, 7487]⟩,
   ⟨100006561, 11, [2, 3, 5, 37, 1877]⟩,
   ⟨114443171, 2, [2, 5, 23, 497579]⟩,
   ⟨139549849, 14, [2, 3, 31, 53, 3539]⟩,
   ⟨162837221, 2, [2, 5, 7, 13, 17, 19, 277]⟩,
   ⟨165601489, 23, [2, 3, 13, 17, 67, 233]⟩,
   ⟨231806381, 3, [2, 5, 13, 891563]⟩,
   ⟨269771129, 3, [2, 11, 59, 223, 233]⟩,
   ⟨289970017, 10, [2, 3, 7, 23, 73, 257]⟩,
   ⟨306664321, 11, [2, 3, 5, 159721]⟩,
   ⟨349687477, 7, [2, 3, 19, 170413]⟩,
   ⟨352926923, 2, [2, 67, 2633783]⟩,
   ⟨364330661, 2, [2, 5, 2153, 8461]⟩,
   ⟨435746497, 5, [2, 3, 53, 42821]⟩,
   ⟨476889587, 2, [2, 353, 675481]⟩,
   ⟨717184207, 6, [2, 3, 23, 71, 2711]⟩]

private def block14 : List Entry :=
  [⟨815730977, 3, [2, 229, 111317]⟩,
   ⟨832507937, 5, [2, 13, 59, 107, 317]⟩,
   ⟨1122143651, 2, [2, 5, 17, 79, 983]⟩,
   ⟨1475795617, 15, [2, 3, 29, 37, 14327]⟩,
   ⟨1476118249, 13, [2, 3, 11, 727, 7691]⟩,
   ⟨1551931013, 2, [2, 61, 83, 76631]⟩,
   ⟨2112660037, 5, [2, 3, 19561667]⟩,
   ⟨2579667841, 19, [2, 3, 5, 447859]⟩,
   ⟨3362616379, 21, [2, 3, 11, 251, 6151]⟩,
   ⟨3500439259, 2, [2, 3, 29, 2243, 8969]⟩,
   ⟨4893823061, 19, [2, 5, 7, 31, 161087]⟩,
   ⟨6452104913, 3, [2, 11, 1877, 19531]⟩,
   ⟨7621509937, 5, [2, 3, 313, 507289]⟩,
   ⟨8396779289, 3, [2, 19, 31, 67, 26597]⟩,
   ⟨11160813049, 19, [2, 3, 7, 11, 107, 56443]⟩,
   ⟨17995718017, 10, [2, 3, 17, 918899]⟩,
   ⟨25605764801, 3, [2, 5, 7, 11, 307, 677]⟩]

private def block15 : List Entry :=
  [⟨32575757441, 3, [2, 5, 23, 79, 109, 257]⟩,
   ⟨36211409309, 2, [2, 2753, 3288359]⟩,
   ⟨37839636577, 10, [2, 3, 7, 18769661]⟩,
   ⟨40876529797, 2, [2, 3, 43, 978001]⟩,
   ⟨54875880097, 5, [2, 3, 479, 1193369]⟩,
   ⟨103910985281, 3, [2, 5, 619, 524591]⟩,
   ⟨117051071617, 5, [2, 3, 293, 541, 641]⟩,
   ⟨152604667841, 3, [2, 5, 476889587]⟩,
   ⟨225810627617, 3, [2, 7, 409, 2464751]⟩,
   ⟨308029536481, 19, [2, 3, 5, 1721, 372881]⟩,
   ⟨377802004897, 5, [2, 3, 983, 444833]⟩,
   ⟨378016357217, 3, [2, 23, 19121, 26861]⟩,
   ⟨555122286497, 3, [2, 179, 5227, 18541]⟩,
   ⟨673083563041, 11, [2, 3, 5, 7, 109, 151, 4057]⟩,
   ⟨907766910977, 3, [2, 811, 273271]⟩,
   ⟨1047670156439, 7, [2, 31, 829, 1613, 12637]⟩]

private def block16 : List Entry :=
  [⟨1252099518401, 3, [2, 5, 433, 1249, 1447]⟩,
   ⟨2068223441377, 5, [2, 3, 37, 5171, 112603]⟩,
   ⟨2505920246017, 5, [2, 3, 11, 19, 15612043]⟩,
   ⟨6631910985281, 3, [2, 5, 7, 37, 79, 683, 1483]⟩,
   ⟨7025013405947, 2, [2, 97, 36211409309]⟩,
   ⟨8531863607989, 2, [2, 3, 7, 19, 37, 239, 67169]⟩,
   ⟨11692495244897, 3, [2, 937, 2153, 181123]⟩,
   ⟨22033148854337, 3, [2, 41, 8396779289]⟩,
   ⟨24467386661761, 11, [2, 3, 5, 7, 1259, 1445981]⟩,
   ⟨53466704288897, 3, [2, 17, 31, 2917, 271723]⟩,
   ⟨72308937096577, 7, [2, 3, 167987, 373649]⟩,
   ⟨80286886568257, 5, [2, 3, 223, 619, 3029339]⟩,
   ⟨96795622559297, 3, [2, 37, 40876529797]⟩]

private def block17 : List Entry :=
  [⟨111429257112001, 14, [2, 3, 5, 2381, 649991]⟩,
   ⟨131476769343937, 5, [2, 3, 1103, 4817, 42961]⟩,
   ⟨191762188870817, 3, [2, 1762333, 3400361]⟩,
   ⟨230221290411361, 11, [2, 3, 5, 151, 352926923]⟩,
   ⟨281481952468097, 3, [2, 17, 19, 9661, 704719]⟩,
   ⟨282881385328897, 5, [2, 3, 139, 173, 1951, 2617]⟩,
   ⟨415362124464641, 3, [2, 5, 211, 233, 3300263]⟩,
   ⟨457315827544001, 3, [2, 5, 17, 3362616379]⟩,
   ⟨465148164882497, 3, [2, 41, 7193, 24644353]⟩,
   ⟨480974526315137, 5, [2, 7, 17, 43, 293, 2506277]⟩,
   ⟨576497083563041, 3, [2, 5, 1336399, 2696131]⟩,
   ⟨646131333244097, 3, [2, 7, 2011, 717184207]⟩]

private def block18 : List Entry :=
  [⟨742470842819777, 5, [2, 7, 503, 1549, 2127071]⟩,
   ⟨773816612963777, 3, [2, 8191, 1476118249]⟩,
   ⟨808245885798977, 3, [2, 1657, 7621509937]⟩,
   ⟨899201715961217, 3, [2, 7025013405947]⟩,
   ⟨970961614082017, 10, [2, 3, 17, 23, 71, 364330661]⟩,
   ⟨2015867901928897, 5, [2, 3, 31, 809, 139549849]⟩,
   ⟨2252292232204577, 3, [2, 242729, 289970017]⟩,
   ⟨2362785671545601, 3, [2, 5, 7, 47, 1122143651]⟩,
   ⟨2709455471792417, 3, [2, 17, 183439, 27151351]⟩,
   ⟨2724909545357921, 3, [2, 5, 17, 23, 67, 83, 433, 18089]⟩,
   ⟨2887223180589697, 5, [2, 3, 13, 79, 9413, 777769]⟩,
   ⟨2992331858956481, 3, [2, 5, 101, 809, 114443171]⟩]

private def block19 : List Entry :=
  [⟨3139009708670177, 3, [2, 11, 523, 15809, 1078559]⟩,
   ⟨3599857727509217, 3, [2, 2347, 2753, 17410693]⟩,
   ⟨4296629411971777, 5, [2, 3, 11, 239, 1031, 2752049]⟩,
   ⟨4716573499776737, 3, [2, 13, 32423, 349687477]⟩,
   ⟨5159688515804897, 3, [2, 14447, 11160813049]⟩,
   ⟨5777942262621377, 3, [2, 73, 229, 3919, 1378033]⟩,
   ⟨8507647209380897, 3, [2, 641, 76369, 5431057]⟩,
   ⟨8736628334580737, 3, [2, 8531863607989]⟩,
   ⟨8820594635801441, 3, [2, 5, 17, 853, 5449, 697691]⟩,
   ⟨9445787049864097, 10, [2, 3, 23, 79, 109, 165601489]⟩,
   ⟨10759922457956897, 3, [2, 7, 2243, 30341, 705833]⟩]

private def block20 : List Entry :=
  [⟨13936588805702081, 3, [2, 5, 7, 19, 211, 1551931013]⟩,
   ⟨16818695296545601, 11, [2, 3, 5, 90203, 1438687]⟩,
   ⟨24759631977306977, 3, [2, 366239, 2112660037]⟩,
   ⟨24760484653985537, 3, [2, 19, 685991, 7420739]⟩,
   ⟨26276740572854657, 3, [2, 683, 11777, 25521497]⟩,
   ⟨26681159240638337, 3, [2, 7, 128461, 231806381]⟩,
   ⟨35153595258015841, 11, [2, 3, 5, 401, 677, 269771129]⟩,
   ⟨37588592026706177, 3, [2, 59]⟩,
   ⟨37588592842436897, 3, [2, 13, 1559, 14447, 4011797]⟩,
   ⟨38824328318253857, 5, [2, 7, 26863, 6452104913]⟩,
   ⟨40213879071634241, 3, [2, 5, 7, 2549, 20983, 335653]⟩]

private def block21 : List Entry :=
  [⟨46003189592103617, 3, [2, 191, 769, 4893823061]⟩,
   ⟨49722825658549697, 3, [2, 101, 152753, 50357563]⟩,
   ⟨76706329633572097, 10, [2, 3, 9511, 3500439259]⟩,
   ⟨86731989262911137, 3, [2, 181, 1997173, 7497821]⟩,
   ⟨92170395205042177, 15, [2, 3, 11]⟩,
   ⟨117225496664261537, 3, [2, 157, 1306477, 17859557]⟩,
   ⟨117352434164154881, 3, [2, 5, 197, 1429, 162837221]⟩,
   ⟨147578905600000001, 11, [2, 5, 7]⟩,
   ⟨195409854574518401, 3, [2, 5, 433, 38557, 3657677]⟩,
   ⟨270282137638758977, 3, [2, 29, 139, 1047670156439]⟩,
   ⟨270282823921036097, 3, [2, 17, 43, 18839, 306664321]⟩]

private def block22 : List Entry :=
  [⟨284936905588473857, 3, [2, 19]⟩,
   ⟨665417265283179841, 14, [2, 3, 5, 8237, 189407, 444281]⟩]

private def known0 := small

private theorem primes0 : AllPrime known0 := small_primes

private def known1 := block1.map Entry.p ++ known0

set_option maxRecDepth 16000 in
private theorem primes1 : AllPrime known1 :=
  valid_primes block1 known0 primes0 (by decide +kernel)

private def known2 := block2.map Entry.p ++ known1

set_option maxRecDepth 16000 in
private theorem primes2 : AllPrime known2 :=
  valid_primes block2 known1 primes1 (by decide +kernel)

private def known3 := block3.map Entry.p ++ known2

set_option maxRecDepth 16000 in
private theorem primes3 : AllPrime known3 :=
  valid_primes block3 known2 primes2 (by decide +kernel)

private def known4 := block4.map Entry.p ++ known3

set_option maxRecDepth 16000 in
private theorem primes4 : AllPrime known4 :=
  valid_primes block4 known3 primes3 (by decide +kernel)

private def known5 := block5.map Entry.p ++ known4

set_option maxRecDepth 16000 in
private theorem primes5 : AllPrime known5 :=
  valid_primes block5 known4 primes4 (by decide +kernel)

private def known6 := block6.map Entry.p ++ known5

set_option maxRecDepth 16000 in
private theorem primes6 : AllPrime known6 :=
  valid_primes block6 known5 primes5 (by decide +kernel)

private def known7 := block7.map Entry.p ++ known6

set_option maxRecDepth 16000 in
private theorem primes7 : AllPrime known7 :=
  valid_primes block7 known6 primes6 (by decide +kernel)

private def known8 := block8.map Entry.p ++ known7

set_option maxRecDepth 16000 in
private theorem primes8 : AllPrime known8 :=
  valid_primes block8 known7 primes7 (by decide +kernel)

private def known9 := block9.map Entry.p ++ known8

set_option maxRecDepth 16000 in
private theorem primes9 : AllPrime known9 :=
  valid_primes block9 known8 primes8 (by decide +kernel)

private def known10 := block10.map Entry.p ++ known9

set_option maxRecDepth 16000 in
private theorem primes10 : AllPrime known10 :=
  valid_primes block10 known9 primes9 (by decide +kernel)

private def known11 := block11.map Entry.p ++ known10

set_option maxRecDepth 16000 in
private theorem primes11 : AllPrime known11 :=
  valid_primes block11 known10 primes10 (by decide +kernel)

private def known12 := block12.map Entry.p ++ known11

set_option maxRecDepth 16000 in
private theorem primes12 : AllPrime known12 :=
  valid_primes block12 known11 primes11 (by decide +kernel)

private def known13 := block13.map Entry.p ++ known12

set_option maxRecDepth 16000 in
private theorem primes13 : AllPrime known13 :=
  valid_primes block13 known12 primes12 (by decide +kernel)

private def known14 := block14.map Entry.p ++ known13

set_option maxRecDepth 16000 in
private theorem primes14 : AllPrime known14 :=
  valid_primes block14 known13 primes13 (by decide +kernel)

private def known15 := block15.map Entry.p ++ known14

set_option maxRecDepth 16000 in
private theorem primes15 : AllPrime known15 :=
  valid_primes block15 known14 primes14 (by decide +kernel)

private def known16 := block16.map Entry.p ++ known15

set_option maxRecDepth 16000 in
private theorem primes16 : AllPrime known16 :=
  valid_primes block16 known15 primes15 (by decide +kernel)

private def known17 := block17.map Entry.p ++ known16

set_option maxRecDepth 16000 in
private theorem primes17 : AllPrime known17 :=
  valid_primes block17 known16 primes16 (by decide +kernel)

private def known18 := block18.map Entry.p ++ known17

set_option maxRecDepth 16000 in
private theorem primes18 : AllPrime known18 :=
  valid_primes block18 known17 primes17 (by decide +kernel)

private def known19 := block19.map Entry.p ++ known18

set_option maxRecDepth 16000 in
private theorem primes19 : AllPrime known19 :=
  valid_primes block19 known18 primes18 (by decide +kernel)

private def known20 := block20.map Entry.p ++ known19

set_option maxRecDepth 16000 in
private theorem primes20 : AllPrime known20 :=
  valid_primes block20 known19 primes19 (by decide +kernel)

private def known21 := block21.map Entry.p ++ known20

set_option maxRecDepth 16000 in
private theorem primes21 : AllPrime known21 :=
  valid_primes block21 known20 primes20 (by decide +kernel)

private def known22 := block22.map Entry.p ++ known21

set_option maxRecDepth 16000 in
private theorem primes22 : AllPrime known22 :=
  valid_primes block22 known21 primes21 (by decide +kernel)

private def witnesses : List ℕ :=
  [0, 1, 1, 0, 0, 5, 3, 2, 3, 7, 8, 8, 3, 7, 8, 3,
   8, 17, 17, 11, 17, 20, 19, 20, 19, 22, 22, 0, 25, 16, 27, 23,
   32, 10, 17, 17, 0, 0, 30, 23, 17, 22, 41, 4, 19, 17, 25, 41,
   33, 28, 16, 46, 0, 34, 41, 25, 53, 47, 19, 1, 56, 11, 37, 56,
   58, 13, 1, 44, 68, 20, 1, 31, 59, 65, 71, 68, 1, 66, 78, 68,
   62, 71, 34, 50, 56, 74, 52, 46, 32, 85, 83, 32, 34, 82, 89, 79,
   71, 77, 61, 30, 65]

private def part (n : ℕ) : ℕ := witnesses[n]?.getD 0

set_option maxRecDepth 16000 in
private theorem table : ∀ i : Fin 101,
    1 ≤ i.val → i.val ∉ ({3, 4, 27, 36, 37, 52} : Set ℕ) →
    1 ≤ part i.val ∧ part i.val ≤ i.val ∧
      known22.contains (part i.val ^ 8 + (2 * i.val + 1 - part i.val) ^ 8) = true := by
  decide +kernel

end EighthPowerCertificates

open EighthPowerCertificates

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R2.H1 := by
  intro n hn hu he
  obtain ⟨hx, hxn, hp⟩ := table ⟨n, by omega⟩ hn he
  exact ⟨part n, hx, hxn, primes22 _ (List.contains_iff_mem.mp hp)⟩
