import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @Cameron-Lyons
-- Adapts `Erdos1052W257No19.no19OfUnitaryPerfect` by @stubbi (adapting @aroth01 PR #42246), over reduction R1 by @GodParticle72774.

/-!
Bounds for the repeated-257 case with 5 present and 19 absent.
The prime-window and path arguments adapt @aroth01's proof architecture from PR #42246.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace Erdos1052W257No19

def B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
def T (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 3)

private theorem gap {q r k l j : ℕ} (hq : q + 1 = 2 ^ k * 257 ^ j)
    (hr : r + 1 = 2 ^ l * 257 ^ j) (hqr : q < r) : 2 * q + 1 ≤ r := by
  have hkl : k < l := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (257 ^ j) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    omega
  have h' := Nat.mul_le_mul_right (257 ^ j)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega))
  rw [pow_succ, Nat.mul_right_comm (2 ^ k) 2] at h'
  omega

theorem tail (L : Finset ℕ) (N : ℕ) (hN : 5 ≤ N)
    (hn : ∀ q ∈ L, N ≤ q)
    (hL : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ q + 1 = 2 ^ k * 257 ^ j) :
    ∏ q ∈ L, B q ≤ T N ^ 3 * (16974593 / 16974590) := by
  classical
  choose! K J hKJ using hL
  let S := L.filter (fun q => J q < 3)
  let A := L.filter (fun q => ¬ J q < 3)
  have hAS : (∏ q ∈ S, B q) * (∏ q ∈ A, B q) = ∏ q ∈ L, B q :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hA : ∏ q ∈ A, B q ≤ (16974593 / 16974590 : ℚ) := by
    have h := zleaf_bound (z := 257) (by decide) 3 (by decide) A fun q hq => by
      obtain ⟨hqL, hqJ⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, J q, (hKJ q hqL).1, by omega, (hKJ q hqL).2⟩
    norm_num [B] at h ⊢
    exact h
  have hnS : ∀ j (q : ℕ), q ∈ S.filter (fun q => J q = j) → q ∈ L :=
    fun _ _ hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hf (j : ℕ) : ∏ q ∈ S.filter (fun q => J q = j), B q ≤ T N := by
    let F := S.filter (fun q => J q = j)
    apply tail_bound F.card F N rfl (by omega) (fun q hq => hn q (hnS j q hq))
    intro q hq r hr hqr
    have heq := (Finset.mem_filter.mp hq).2
    have her := (Finset.mem_filter.mp hr).2
    have hq' := (hKJ q (hnS j q hq)).2
    have hr' := (hKJ r (hnS j r hr)).2
    rw [heq] at hq'
    rw [her] at hr'
    exact gap hq' hr' hqr
  have hS : ∏ q ∈ S, B q ≤ T N ^ 3 := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := Finset.range 3)
      (fun q hq => Finset.mem_range.mpr (Finset.mem_filter.mp hq).2)]
    calc
      _ ≤ ∏ _j ∈ Finset.range 3, T N := Finset.prod_le_prod
        (fun j _ => Finset.prod_nonneg fun q hq => B_nonneg (by have := hn _ (hnS _ _ hq); omega))
        (fun j _ => hf j)
      _ = _ := by simp
  rw [← hAS]
  exact mul_le_mul hS hA
    (Finset.prod_nonneg fun q hq => B_nonneg (by have := hn _ (Finset.mem_filter.mp hq).1; omega))
    (by
      have hNq : (5 : ℚ) ≤ N := by exact_mod_cast hN
      have hT : 0 ≤ T N := by
        unfold T
        exact div_nonneg (by linarith) (by linarith)
      positivity)

def W (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

def opens (X : List ℕ) : List ℕ := X.filter (fun c => !(X.any fun x => (x + 1) % c == 0))

private theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hn : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp [opens, hc, List.any_eq_false]
  exact fun x hx => fun hd => hn x hx (Nat.dvd_of_mod_eq_zero hd)

structure Ctx (P : Finset ℕ) (m e : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hm : 24 ≤ m
  he : 32 ≤ e
  E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
    2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p

private theorem zn {c : ℕ} (hc : c ≠ 257) : c ∉ ({257} : Finset ℕ) := by simpa using hc

private theorem Ctx.closed {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hc257 : c ≠ 257) (hp : p ∈ P) (hd : c ∣ p + 1) : c ∈ P :=
  (facts C.hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) C.E).1 c hc hc2 (zn hc257) p hp hd

private theorem Ctx.unique {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e) {c p r : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hc257 : c ≠ 257) (hp : p ∈ P) (hr : r ∈ P)
    (hd : c ∣ p + 1) (hdr : c ∣ r + 1) : p = r :=
  (facts C.hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) C.E).2.2.1 c hc hc2 (zn hc257) p hp r hr hd hdr

private theorem Ctx.square {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e) {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hc257 : c ≠ 257) (hp : p ∈ P) : ¬ c * c ∣ p + 1 :=
  (facts C.hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) C.E).2.2.2.2.2.1 c hc hc2 (zn hc257) p hp

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

private theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ}
    (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) : St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY,
    fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

private theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ}
    (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

def cands (X : List ℕ) (N : ℕ) : List ℕ :=
  (List.range 5).flatMap (fun j => (subProdsLe (N / 257 ^ j) (opens X)).map (fun d =>
      2 ^ (Nat.log2 (N / (257 ^ j * d)) + 1) * (257 ^ j * d) - 1))

private theorem cand_mem {m e : ℕ} {P : Finset ℕ} (C : Ctx P m e) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) (hpB : p + 1 ≤ 262144) : p ∈ cands X N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 257 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 257 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 257 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.closed hc hc2 hcz hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.unique hc hc2 hcz hp (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.square hc hc2 hcz hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 257 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra! hj
    have hbig : 257 ^ 5 ∣ p + 1 := (pow_dvd_pow 257 (show 5 ≤ j from hj)).trans hjdvd
    exact (by decide : ¬ 257 ^ 5 ≤ 262144) ((Nat.le_of_dvd (Nat.succ_pos p) hbig).trans hpB)
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 257 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (257 ^ j * d) := by rw [hiu, hjd]
  have hwN : 257 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (257 ^ j * d) ≤ 2 ^ i * (257 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 257 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 257 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (257 ^ j * d)) + 1) * (257 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  unfold cands
  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hjL, List.mem_map.mpr ⟨d, hmem, hv⟩⟩

def trialDivisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 23, 29, 31, 41, 47, 53, 61, 79, 181]

def composite (p : ℕ) : Bool :=
  trialDivisors.any (fun d => decide (2 ≤ d ∧ d < p) && (p % d == 0))

private theorem composite_false {p : ℕ} (hp : p.Prime) : composite p = false := by
  cases hc : composite p with
  | false => rfl
  | true =>
    obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd.2) with h | h
    · exact ((by decide : ¬ 2 ≤ 1) (h ▸ hd.1.1)).elim
    · exact (lt_irrefl p (h ▸ hd.1.2)).elim

def clear (X Y : List ℕ) (N M : ℕ) : Bool :=
  (cands X N).all (fun p => !(decide (p < M) && !(X.contains p) && !(Y.contains p) &&
    !composite p))

private theorem advance {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    {X Y : List ℕ} {N M : ℕ} (h : St P X Y N) (hM : M ≤ 2 * N - 1) (hB : M ≤ 262144)
    (hc : clear X Y N M = true) : St P X Y M := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpM => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  have hmem := cand_mem C h hp hpN (by omega) hpX (by omega)
  have hpY : p ∉ Y := fun hy => (h.2.2.1 p hy) hp
  have := (List.all_eq_true.mp hc) p hmem
  simp [hpM, hpX, hpY, composite_false (C.hP p hp).1] at this

private theorem balance_q {m e : ℕ} {P : Finset ℕ} (C : Ctx P m e) :
    W (2 ^ m) * W (257 ^ e) * ∏ p ∈ P, W p = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * (1 + (257 : ℚ) ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * (257 : ℚ) ^ e * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have ex : ∏ p ∈ P, W p = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    unfold W
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have h257 : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
  rw [ex]
  simp only [W, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  rw [pow_succ] at hcast
  linear_combination hcast

def prodW (X : List ℕ) : ℚ := (X.map W).prod

private theorem weights {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (h : St P X Y N) :
    (∏ p ∈ P, W p) = prodW X * ∏ p ∈ P.filter (fun p => p ∉ X), W p := by
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun hx => hx.2, fun hx => ⟨h.1 x hx, hx⟩⟩
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X), hfil, List.prod_toFinset _ h.2.1, prodW]

private theorem one_le_W (q : ℕ) : (1 : ℚ) ≤ W q := by
  unfold W
  linarith [show (0 : ℚ) ≤ 1 / q by positivity]

private theorem up_kill {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (hu : 2 ≤ prodW X) : False := by
  have hprod : 1 ≤ ∏ q ∈ P.filter (fun p => p ∉ X), W q := by
    have hprod' := Finset.prod_le_prod (s := P.filter (fun p => p ∉ X))
      (f := fun _ => (1 : ℚ)) (g := W) (fun _ _ => zero_le_one) (fun _ _ => one_le_W _)
    simpa using hprod'
  have hbase : (1 : ℚ) < W (2 ^ m) := by
    unfold W
    have h' : (0 : ℚ) < 1 / ((2 ^ m : ℕ) : ℚ) := by positivity
    linarith
  have hcoef : (1 : ℚ) < W (2 ^ m) * W (257 ^ e) := by
    exact lt_of_lt_of_le hbase (le_mul_of_one_le_right (by linarith) (one_le_W _))
  have hprod' : prodW X ≤ prodW X * ∏ p ∈ P.filter (fun p => p ∉ X), W p :=
    le_mul_of_one_le_right (by linarith) hprod
  have hb := balance_q C
  rw [weights h] at hb
  have hkey := mul_lt_mul_of_pos_right hcoef (lt_of_lt_of_le (by norm_num) (hu.trans hprod'))
  rw [one_mul, hb] at hkey
  exact (not_lt_of_ge (hu.trans hprod')) hkey


private theorem forest_bound {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (hN : 5 ≤ N) :
    ∏ q ∈ P.filter (fun p => p ∉ X), W q ≤ B N ^ (opens X).length * (T N ^ 3 * (16974593 / 16974590)) := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  classical
  obtain ⟨g, hg⟩ := exists_child ({257} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({257} : Finset ℕ) → c ≠ 257 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 257 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.closed hc hc2 (hnz hcN) hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g B (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.unique hc hc2 hcz (hQP q hq) (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.unique hc hc2 hcz hqP (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, B q ≤ B N := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ B q := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ B N := by
    unfold B
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.unique hc hc2 hcz (hRP q hqR) (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), B q ≤ B N ^ (opens X).length := by
    calc
      _ ≤ B N ^ (R.filter (fun q => g q ≠ 1)).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
      _ ≤ _ := pow_le_pow_right₀ hBN1 hcardA
  have hprodC : ∏ q ∈ R.filter (fun q => ¬ g q ≠ 1), B q ≤ T N ^ 3 * (16974593 / 16974590) := by
    apply tail _ N hN (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp hq).1))
    intro q hq
    have hqR := (Finset.mem_filter.mp hq).1
    have hqg : g q = 1 := not_not.mp (Finset.mem_filter.mp hq).2
    by_cases hNm : ∃ k, q + 1 = 2 ^ k
    · obtain ⟨k,hk⟩ := hNm
      have h' : k ≠ 0 := by
        rintro rfl
        simp at hk
        have := (C.hP q (hRP q hqR)).1.two_le
        omega
      exact ⟨k, 0, by omega, by simpa using hk⟩
    · obtain ⟨k,j,hk,_,heq⟩ := zleaf_form (by norm_num : Nat.Prime 257) (by decide)
        (C.hP q (hRP q hqR)).1 (C.hP q (hRP q hqR)).2 ((hg q).2.1 hqg) hNm
      exact ⟨k,j,hk,heq⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1) B
  have hR : ∏ q ∈ R, B q ≤ B N ^ (opens X).length * (T N ^ 3 * (16974593 / 16974590)) := by
    rw [← hsplit]
    exact mul_le_mul hprodA hprodC (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (pow_nonneg (zero_le_one.trans hBN1) _)
  exact hpath.trans hR

def lowR (X : List ℕ) (N : ℕ) : ℚ :=
  W (2 ^ 24) * W (257 ^ 32) * prodW X * (B N ^ (opens X).length * (T N ^ 3 * (16974593 / 16974590)))

private theorem low_kill {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (hN : 5 ≤ N) (hl : lowR X N < 2) : False := by
  have hPowW {z v u : ℕ} (hz : 1 ≤ z) (hvu : v ≤ u) : W (z ^ u) ≤ W (z ^ v) := by
    unfold W
    apply add_le_add_right
    apply one_div_le_one_div_of_le
    · exact_mod_cast (pow_pos (by omega : 0 < z) v)
    · exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < z) hvu
  have hA := hPowW (by decide : 1 ≤ 2) C.hm
  have hZ := hPowW (by decide : 1 ≤ 257) C.he
  have W0 (q : ℕ) : 0 ≤ W q := zero_le_one.trans (one_le_W q)
  have hX : 0 ≤ prodW X := List.prod_nonneg fun _ hq => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hq
    exact W0 q
  have hQ0 : 0 ≤ ∏ p ∈ P.filter (fun p => p ∉ X), W p := Finset.prod_nonneg fun p _ => W0 p
  have hb := balance_q C
  rw [weights h, ← mul_assoc] at hb
  have hleft := mul_le_mul (mul_le_mul hA hZ (W0 _) (W0 _)) (le_refl (prodW X)) hX
    (mul_nonneg (W0 _) (W0 _))
  have hright := forest_bound C h hN
  have h := mul_le_mul hleft hright hQ0 (mul_nonneg (mul_nonneg (W0 _) (W0 _)) hX)
  rw [hb] at h
  exact (not_lt_of_ge h) hl

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

private theorem prodW_eq : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    prodW X = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [prodW, succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := prodW_eq t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change W x * prodW t = _
    unfold succProd
    rw [ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    unfold W
    field_simp
    simp [succProd]

def lowNum (X : List ℕ) (N : ℕ) : ℕ :=
  (2 ^ 24 + 1) * (257 ^ 32 + 1) * succProd X * (N + 1) ^ ((opens X).length + 3) * 16974593

def lowDen (X : List ℕ) (N : ℕ) : ℕ :=
  2 ^ 24 * 257 ^ 32 * X.prod * (N - 1) ^ (opens X).length * (N - 3) ^ 3 * 16974590

private theorem lowR_lt {X : List ℕ} {N : ℕ} (hX : ∀ x ∈ X, 0 < x) (hN : 5 ≤ N)
    (h : lowNum X N < 2 * lowDen X N) : lowR X N < 2 := by
  have hP : 0 < X.prod := List.prod_pos hX
  have hPq : (0 : ℚ) < X.prod := by exact_mod_cast hP
  have hNq : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have cast1 : ((N-1 : ℕ) : ℚ) = (N : ℚ) - 1 := Nat.cast_sub (by omega)
  have cast3 : ((N-3 : ℕ) : ℚ) = (N : ℚ) - 3 := Nat.cast_sub (by omega)
  have hden : (0 : ℚ) < lowDen X N := by
    unfold lowDen
    push_cast
    rw [cast1,cast3]
    have : (0 : ℚ) < (N : ℚ) - 1 := by linarith
    have : (0 : ℚ) < (N : ℚ) - 3 := by linarith
    push_cast at hPq
    positivity
  have heq : lowR X N = (lowNum X N : ℚ) / (lowDen X N : ℚ) := by
    unfold lowR lowNum lowDen T B W
    rw [prodW_eq X hX]
    push_cast
    rw [cast1,cast3,pow_add,div_pow,div_pow]
    have h1 : (0 : ℚ) < (N : ℚ) - 1 := by linarith
    have h3 : (0 : ℚ) < (N : ℚ) - 3 := by linarith
    field_simp
    ring
  rw [heq, div_lt_iff₀ hden]
  exact_mod_cast h

private theorem upR_le {X : List ℕ} (hX : ∀ x ∈ X, 0 < x) (h : 2 * X.prod ≤ succProd X) :
    2 ≤ prodW X := by
  have hP : (0 : ℚ) < X.prod := by exact_mod_cast List.prod_pos hX
  rw [prodW_eq X hX, le_div_iff₀ hP]
  exact_mod_cast h

inductive Cert where
  | hole
  | low
  | up
  | advance (bound : ℕ) (child : Cert)
  | fork (prime : ℕ) (yes no : Cert)

def Cert.check (c : Cert) (holes : List (List ℕ × List ℕ × ℕ))
    (X Y : List ℕ) (N : ℕ) : Bool :=
  match c with
  | .hole => decide ((X,Y,N) ∈ holes)
  | .low => decide (5 ≤ N) && decide (lowNum X N < 2 * lowDen X N)
  | .up => decide (2 * X.prod ≤ succProd X)
  | .advance M child => decide (M ≤ 2 * N - 1) && decide (M ≤ 262144) && clear X Y N M && child.check holes X Y M
  | .fork q yes no => (q == N) && !(X.contains q) &&
    yes.check holes (q :: X) Y (q+1) && no.check holes X (q :: Y) (q+1)

private theorem fork_yes {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    (hp : N ∈ P) (hx : N ∉ X) : St P (N :: X) Y (N+1) := by
  have hh := incl h hp hx
  refine ⟨hh.1, hh.2.1, hh.2.2.1, fun p hp hpN => ?_⟩
  by_cases hx : p = N
  · simp [hx]
  · exact hh.2.2.2 p hp (by omega)

private theorem fork_no {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    (hp : N ∉ P) : St P X (N :: Y) (N+1) := by
  have hh := excl h hp
  refine ⟨hh.1, hh.2.1, hh.2.2.1, fun p hp' hpN => ?_⟩
  have hne : p ≠ N := fun h => hp (h ▸ hp')
  exact hh.2.2.2 p hp' (by omega)

private theorem Cert.sound {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (holes : List (List ℕ × List ℕ × ℕ)) (c : Cert) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    (hh : ∀ X Y N, (X,Y,N) ∈ holes → St P X Y N → False) (hc : c.check holes X Y N = true) :
    False := by
  have px {X Y : List ℕ} {N : ℕ} (h : St P X Y N) : ∀ x ∈ X, 0 < x :=
    fun x hx => (C.hP x (h.1 x hx)).1.pos
  induction c generalizing X Y N with
  | hole => exact hh X Y N (decide_eq_true_eq.mp hc) h
  | low =>
    simp [Cert.check] at hc
    exact low_kill C h hc.1 (lowR_lt (px h) hc.1 hc.2)
  | up =>
    simp [Cert.check] at hc
    exact up_kill C h (upR_le (px h) hc)
  | advance M child ih =>
    simp [Cert.check] at hc
    exact ih (Erdos1052W257No19.advance C h hc.1.1.1 hc.1.1.2 hc.1.2) hc.2
  | fork q yes no ihY ihN =>
    simp [Cert.check] at hc
    obtain ⟨⟨⟨rfl,hX⟩,hy⟩,hn⟩ := hc
    by_cases hq : q ∈ P
    · exact ihY (fork_yes h hq hX) hy
    · exact ihN (fork_no h hq) hn

set_option maxHeartbeats 2500000 in
private theorem rp0 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [8191, 4111, 1663, 631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 8221) : False := by
  refine Cert.sound C []
    (.fork 8221
    (.advance 16381
    (.fork 16381
    (.advance 16447
    (.fork 16447
    (.advance 32895
    (.advance 65789
    (.advance 131071
    (.fork 131071
    (.advance 262143 .low)
    (.advance 262143 .low)))))
    (.advance 32895
    (.advance 65789
    (.advance 131071 .low)))))
    (.advance 16447
    (.fork 16447
    (.advance 32895
    (.advance 65789
    (.advance 131071 .low)))
    (.advance 32895
    (.advance 65789
    (.advance 131071 .low)))))))
    (.advance 16381
    (.fork 16381
    (.advance 16447
    (.fork 16447
    (.advance 32887
    (.fork 32887
    (.advance 65775
    (.advance 131071 .low))
    (.advance 65775
    (.advance 131071 .low))))
    (.advance 32887
    (.fork 32887
    (.advance 65775
    (.advance 131071 .low))
    (.advance 65775 .low)))))
    (.advance 16447
    (.fork 16447
    (.advance 32887
    (.fork 32887
    (.advance 65775
    (.advance 131071 .low))
    (.advance 65775
    (.advance 131071 .low))))
    (.advance 32887
    (.fork 32887
    (.advance 65775 .low)
    (.advance 65775 .low)))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp1 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [8191, 4111, 1663, 631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 8192) : False := by
  refine Cert.sound C [([8191, 4111, 1663, 631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 8221)]
    (.advance 8221 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp0 C hh

set_option maxHeartbeats 2500000 in
private theorem rp2 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [4111, 1663, 631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 8191) : False := by
  refine Cert.sound C [([8191, 4111, 1663, 631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 8192)]
    (.fork 8191 .hole
    (.advance 8221
    (.fork 8221
    (.advance 16443
    (.advance 16447
    (.fork 16447
    (.advance 32895
    (.advance 65789 .low))
    (.advance 32895
    (.advance 65789 .low)))))
    (.advance 16443
    (.advance 16447
    (.fork 16447
    (.advance 32887
    (.fork 32887
    (.advance 65775 .low)
    (.advance 65775 .low)))
    (.advance 32887
    (.fork 32887
    (.advance 65775 .low)
    (.advance 65775 .low))))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp1 C hh

set_option maxHeartbeats 2500000 in
private theorem rp3 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [4111, 1663, 631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 4112) : False := by
  refine Cert.sound C [([4111, 1663, 631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 8191)]
    (.advance 8191 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp2 C hh

set_option maxHeartbeats 2500000 in
private theorem rp4 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [1663, 631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 4111) : False := by
  refine Cert.sound C [([4111, 1663, 631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 4112)]
    (.fork 4111 .hole
    (.advance 8191
    (.fork 8191
    (.advance 16381
    (.fork 16381
    (.advance 16447
    (.fork 16447
    (.advance 32895
    (.advance 65789 .low))
    (.advance 32895 .low)))
    (.advance 16447
    (.fork 16447
    (.advance 32895
    (.advance 65789 .low))
    (.advance 32895 .low)))))
    (.advance 16383
    (.advance 16447
    (.fork 16447
    (.advance 32895 .low)
    (.advance 32895 .low))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp3 C hh

set_option maxHeartbeats 2500000 in
private theorem rp5 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [1663, 631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 3327) : False := by
  refine Cert.sound C [([1663, 631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 4111)]
    (.advance 4111 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp4 C hh

set_option maxHeartbeats 2500000 in
private theorem rp6 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [1663, 631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 1664) : False := by
  refine Cert.sound C [([1663, 631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 3327)]
    (.advance 3327 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp5 C hh

set_option maxHeartbeats 2500000 in
private theorem rp7 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [4111, 631, 79, 13, 7, 3, 5] [1663, 157, 127, 103, 31, 19, 257] 8191) : False := by
  refine Cert.sound C []
    (.fork 8191
    (.advance 8221
    (.fork 8221
    (.advance 16381
    (.fork 16381
    (.advance 16447
    (.fork 16447
    (.advance 32895 .low)
    (.advance 32895 .low)))
    (.advance 16447
    (.fork 16447
    (.advance 32895 .low)
    (.advance 32895 .low)))))
    (.advance 16381
    (.fork 16381
    (.advance 16447
    (.fork 16447
    (.advance 32887 .low)
    (.advance 32887 .low)))
    (.advance 16447
    (.fork 16447
    (.advance 32887 .low)
    (.advance 32887 .low)))))))
    (.advance 8221
    (.fork 8221
    (.advance 16443
    (.advance 16447
    (.fork 16447
    (.advance 32895 .low)
    (.advance 32895 .low))))
    (.advance 16443 .low)))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp8 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [4111, 631, 79, 13, 7, 3, 5] [1663, 157, 127, 103, 31, 19, 257] 4112) : False := by
  refine Cert.sound C [([4111, 631, 79, 13, 7, 3, 5], [1663, 157, 127, 103, 31, 19, 257], 8191)]
    (.advance 8191 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp7 C hh

set_option maxHeartbeats 2500000 in
private theorem rp9 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [631, 79, 13, 7, 3, 5] [1663, 157, 127, 103, 31, 19, 257] 4111) : False := by
  refine Cert.sound C [([4111, 631, 79, 13, 7, 3, 5], [1663, 157, 127, 103, 31, 19, 257], 4112)]
    (.fork 4111 .hole
    (.advance 8191
    (.fork 8191
    (.advance 16381 .low)
    (.advance 16383 .low)))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp8 C hh

set_option maxHeartbeats 2500000 in
private theorem rp10 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [631, 79, 13, 7, 3, 5] [1663, 157, 127, 103, 31, 19, 257] 3327) : False := by
  refine Cert.sound C [([631, 79, 13, 7, 3, 5], [1663, 157, 127, 103, 31, 19, 257], 4111)]
    (.advance 4111 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp9 C hh

set_option maxHeartbeats 2500000 in
private theorem rp11 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [631, 79, 13, 7, 3, 5] [1663, 157, 127, 103, 31, 19, 257] 1664) : False := by
  refine Cert.sound C [([631, 79, 13, 7, 3, 5], [1663, 157, 127, 103, 31, 19, 257], 3327)]
    (.advance 3327 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp10 C hh

set_option maxHeartbeats 2500000 in
private theorem rp12 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 1663) : False := by
  refine Cert.sound C [([1663, 631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 1664), ([631, 79, 13, 7, 3, 5], [1663, 157, 127, 103, 31, 19, 257], 1664)]
    (.fork 1663 .hole .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · cases hm
    exact rp6 C hh
  · cases hm
    exact rp11 C hh

set_option maxHeartbeats 2500000 in
private theorem rp13 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 1263) : False := by
  refine Cert.sound C [([631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 1663)]
    (.advance 1663 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp12 C hh

set_option maxHeartbeats 2500000 in
private theorem rp14 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [631, 79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 632) : False := by
  refine Cert.sound C [([631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 1263)]
    (.advance 1263 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp13 C hh

set_option maxHeartbeats 2500000 in
private theorem rp15 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [631, 157, 127, 103, 31, 19, 257] 1663) : False := by
  refine Cert.sound C []
    (.fork 1663
    (.advance 3327
    (.advance 4111
    (.fork 4111
    (.advance 8191
    (.fork 8191
    (.advance 8221
    (.fork 8221
    (.advance 10111
    (.fork 10111
    (.advance 16381 .low)
    (.advance 16381 .low)))
    (.advance 10111
    (.fork 10111
    (.advance 16381 .low)
    (.advance 16381 .low)))))
    (.advance 8221
    (.fork 8221
    (.advance 10111 .low)
    (.advance 10111 .low)))))
    (.advance 8191 .low))))
    (.advance 2053
    (.fork 2053
    (.advance 4107
    (.advance 4111
    (.fork 4111
    (.advance 8191 .low)
    (.advance 8191 .low))))
    (.advance 4107
    (.advance 4111
    (.fork 4111
    (.advance 8191 .low)
    (.advance 8191 .low))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp16 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [631, 157, 127, 103, 31, 19, 257] 1263) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [631, 157, 127, 103, 31, 19, 257], 1663)]
    (.advance 1663 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp15 C hh

set_option maxHeartbeats 2500000 in
private theorem rp17 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [631, 157, 127, 103, 31, 19, 257] 632) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [631, 157, 127, 103, 31, 19, 257], 1263)]
    (.advance 1263 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp16 C hh

set_option maxHeartbeats 2500000 in
private theorem rp18 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 631) : False := by
  refine Cert.sound C [([631, 79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 632), ([79, 13, 7, 3, 5], [631, 157, 127, 103, 31, 19, 257], 632)]
    (.fork 631 .hole .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · cases hm
    exact rp14 C hh
  · cases hm
    exact rp17 C hh

set_option maxHeartbeats 2500000 in
private theorem rp19 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 629) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 631)]
    (.advance 631 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp18 C hh

set_option maxHeartbeats 2500000 in
private theorem rp20 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 315) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 629)]
    (.advance 629 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp19 C hh

set_option maxHeartbeats 2500000 in
private theorem rp21 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [157, 127, 103, 31, 19, 257] 158) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 315)]
    (.advance 315 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp20 C hh

set_option maxHeartbeats 2500000 in
private theorem rp22 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [127, 103, 31, 19, 257] 157) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [157, 127, 103, 31, 19, 257], 158)]
    (.fork 157 .up .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp21 C hh

set_option maxHeartbeats 2500000 in
private theorem rp23 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [127, 103, 31, 19, 257] 128) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [127, 103, 31, 19, 257], 157)]
    (.advance 157 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp22 C hh

set_option maxHeartbeats 2500000 in
private theorem rp24 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [103, 31, 19, 257] 127) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [127, 103, 31, 19, 257], 128)]
    (.fork 127 .up .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp23 C hh

set_option maxHeartbeats 2500000 in
private theorem rp25 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [103, 31, 19, 257] 104) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [103, 31, 19, 257], 127)]
    (.advance 127 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp24 C hh

set_option maxHeartbeats 2500000 in
private theorem rp26 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [31, 19, 257] 103) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [103, 31, 19, 257], 104)]
    (.fork 103 .up .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp25 C hh

set_option maxHeartbeats 2500000 in
private theorem rp27 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 13, 7, 3, 5] [31, 19, 257] 80) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [31, 19, 257], 103)]
    (.advance 103 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp26 C hh

set_option maxHeartbeats 2500000 in
private theorem rp28 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [103, 13, 7, 3, 5] [79, 31, 19, 257] 104) : False := by
  refine Cert.sound C []
    (.advance 127
    (.fork 127 .up
    (.advance 255
    (.advance 509
    (.advance 823
    (.fork 823
    (.advance 1279
    (.fork 1279
    (.advance 2557
    (.fork 2557
    (.advance 4111
    (.fork 4111
    (.advance 5113
    (.fork 5113
    (.advance 8191 .low)
    (.advance 8191 .low)))
    (.advance 5113 .low)))
    (.advance 4111
    (.fork 4111
    (.advance 8191 .low)
    (.advance 8191 .low)))))
    (.advance 2559
    (.advance 4111 .low))))
    (.advance 1279
    (.fork 1279
    (.advance 2557
    (.fork 2557
    (.advance 4111 .low)
    (.advance 4111 .low)))
    (.advance 2559
    (.advance 4111 .low)))))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp29 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [13, 7, 3, 5] [79, 31, 19, 257] 103) : False := by
  refine Cert.sound C [([103, 13, 7, 3, 5], [79, 31, 19, 257], 104)]
    (.fork 103 .hole
    (.advance 127
    (.fork 127
    (.advance 255
    (.advance 509
    (.advance 1017
    (.advance 1039
    (.fork 1039
    (.advance 2079
    (.advance 4111 .low))
    (.advance 1279
    (.fork 1279
    (.advance 1663
    (.fork 1663
    (.advance 2557
    (.fork 2557
    (.advance 4111 .low)
    (.advance 4111 .low)))
    (.advance 2557
    (.fork 2557
    (.advance 3301 .low)
    (.advance 3301 .low)))))
    (.advance 1663
    (.fork 1663
    (.advance 2539
    (.fork 2539 .low
    (.advance 4111 .low)))
    (.advance 2539 .low))))))))))
    (.advance 255
    (.advance 509
    (.advance 1017
    (.advance 1039 .low))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp28 C hh

set_option maxHeartbeats 2500000 in
private theorem rp30 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [13, 7, 3, 5] [79, 31, 19, 257] 80) : False := by
  refine Cert.sound C [([13, 7, 3, 5], [79, 31, 19, 257], 103)]
    (.advance 103 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp29 C hh

set_option maxHeartbeats 2500000 in
private theorem rp31 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [13, 7, 3, 5] [31, 19, 257] 79) : False := by
  refine Cert.sound C [([79, 13, 7, 3, 5], [31, 19, 257], 80), ([13, 7, 3, 5], [79, 31, 19, 257], 80)]
    (.fork 79 .hole .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · cases hm
    exact rp27 C hh
  · cases hm
    exact rp30 C hh

set_option maxHeartbeats 2500000 in
private theorem rp32 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [13, 7, 3, 5] [31, 19, 257] 63) : False := by
  refine Cert.sound C [([13, 7, 3, 5], [31, 19, 257], 79)]
    (.advance 79 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp31 C hh

set_option maxHeartbeats 2500000 in
private theorem rp33 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [13, 7, 3, 5] [31, 19, 257] 32) : False := by
  refine Cert.sound C [([13, 7, 3, 5], [31, 19, 257], 63)]
    (.advance 63 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp32 C hh

set_option maxHeartbeats 2500000 in
private theorem rp34 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [13, 7, 3, 5] [19, 257] 31) : False := by
  refine Cert.sound C [([13, 7, 3, 5], [31, 19, 257], 32)]
    (.fork 31 .up .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp33 C hh

set_option maxHeartbeats 2500000 in
private theorem rp35 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [13, 7, 3, 5] [19, 257] 27) : False := by
  refine Cert.sound C [([13, 7, 3, 5], [19, 257], 31)]
    (.advance 31 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp34 C hh

set_option maxHeartbeats 2500000 in
private theorem rp36 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [13, 7, 3, 5] [19, 257] 14) : False := by
  refine Cert.sound C [([13, 7, 3, 5], [19, 257], 27)]
    (.advance 27 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp35 C hh

set_option maxHeartbeats 2500000 in
private theorem rp37 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [313, 223, 157, 127, 79, 61, 31, 7, 3, 5] [13, 19, 257] 487) : False := by
  refine Cert.sound C []
    (.fork 487
    (.advance 975
    (.advance 1783
    (.fork 1783
    (.advance 2503
    (.fork 2503
    (.advance 4111
    (.fork 4111
    (.advance 8191 .low)
    (.advance 8191 .low)))
    (.advance 4111
    (.fork 4111
    (.advance 8191 .low)
    (.advance 8191 .low)))))
    (.advance 2503
    (.fork 2503
    (.advance 4111
    (.fork 4111
    (.advance 8191 .low)
    (.advance 8191 .low)))
    (.advance 4111 .low))))))
    (.advance 975
    (.advance 1783
    (.fork 1783
    (.advance 1951
    (.fork 1951
    (.advance 2503
    (.fork 2503
    (.advance 4111 .low)
    (.advance 4111 .low)))
    (.advance 2503
    (.fork 2503
    (.advance 4111 .low)
    (.advance 4111 .low)))))
    (.advance 1951
    (.fork 1951
    (.advance 2503
    (.fork 2503
    (.advance 4111 .low)
    (.advance 4111 .low)))
    (.advance 2503
    (.fork 2503
    (.advance 4111 .low)
    (.advance 4111 .low))))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp38 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [313, 223, 157, 127, 79, 61, 31, 7, 3, 5] [13, 19, 257] 314) : False := by
  refine Cert.sound C [([313, 223, 157, 127, 79, 61, 31, 7, 3, 5], [13, 19, 257], 487)]
    (.advance 487 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp37 C hh

set_option maxHeartbeats 2500000 in
private theorem rp39 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [223, 157, 127, 79, 61, 31, 7, 3, 5] [13, 19, 257] 313) : False := by
  refine Cert.sound C [([313, 223, 157, 127, 79, 61, 31, 7, 3, 5], [13, 19, 257], 314)]
    (.fork 313 .hole
    (.advance 487
    (.fork 487
    (.advance 975
    (.advance 1783
    (.fork 1783
    (.advance 3567 .low)
    (.advance 3567 .low))))
    (.advance 975
    (.advance 1783
    (.fork 1783
    (.advance 1951
    (.fork 1951
    (.advance 3903 .low)
    (.advance 3903 .low)))
    (.advance 1951 .low))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp38 C hh

set_option maxHeartbeats 2500000 in
private theorem rp40 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [223, 157, 127, 79, 61, 31, 7, 3, 5] [13, 19, 257] 224) : False := by
  refine Cert.sound C [([223, 157, 127, 79, 61, 31, 7, 3, 5], [13, 19, 257], 313)]
    (.advance 313 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp39 C hh

set_option maxHeartbeats 2500000 in
private theorem rp41 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [157, 127, 79, 61, 31, 7, 3, 5] [13, 19, 257] 223) : False := by
  refine Cert.sound C [([223, 157, 127, 79, 61, 31, 7, 3, 5], [13, 19, 257], 224)]
    (.fork 223 .hole
    (.advance 313
    (.fork 313
    (.advance 487
    (.fork 487
    (.advance 975
    (.advance 1777
    (.fork 1777
    (.advance 2503 .low)
    (.advance 2503 .low))))
    (.advance 853
    (.fork 853
    (.advance 1707
    (.advance 2503 .low))
    (.advance 1707
    (.advance 1777 .low))))))
    (.advance 487
    (.fork 487
    (.advance 975
    (.advance 1777 .low))
    (.advance 853
    (.fork 853
    (.advance 1707 .low)
    (.advance 1707 .low)))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp40 C hh

set_option maxHeartbeats 2500000 in
private theorem rp42 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [157, 127, 79, 61, 31, 7, 3, 5] [13, 19, 257] 158) : False := by
  refine Cert.sound C [([157, 127, 79, 61, 31, 7, 3, 5], [13, 19, 257], 223)]
    (.advance 223 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp41 C hh

set_option maxHeartbeats 2500000 in
private theorem rp43 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [127, 79, 61, 31, 7, 3, 5] [157, 13, 19, 257] 223) : False := by
  refine Cert.sound C []
    (.fork 223
    (.advance 447
    (.advance 487
    (.fork 487
    (.advance 631
    (.fork 631
    (.advance 1263
    (.advance 1783 .low))
    (.advance 1263
    (.advance 1783 .low))))
    (.advance 631
    (.fork 631
    (.advance 1263
    (.advance 1783 .low))
    (.advance 1263 .low))))))
    (.advance 447
    (.advance 487
    (.fork 487
    (.advance 631
    (.fork 631
    (.advance 1263 .low)
    (.advance 1263 .low)))
    (.advance 631
    (.fork 631
    (.advance 853
    (.fork 853
    (.advance 1707 .low)
    (.advance 1707 .low)))
    (.advance 853
    (.fork 853
    (.advance 1707 .low)
    (.advance 1707 .low))))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp44 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [127, 79, 61, 31, 7, 3, 5] [157, 13, 19, 257] 158) : False := by
  refine Cert.sound C [([127, 79, 61, 31, 7, 3, 5], [157, 13, 19, 257], 223)]
    (.advance 223 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp43 C hh

set_option maxHeartbeats 2500000 in
private theorem rp45 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [127, 79, 61, 31, 7, 3, 5] [13, 19, 257] 157) : False := by
  refine Cert.sound C [([157, 127, 79, 61, 31, 7, 3, 5], [13, 19, 257], 158), ([127, 79, 61, 31, 7, 3, 5], [157, 13, 19, 257], 158)]
    (.fork 157 .hole .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · cases hm
    exact rp42 C hh
  · cases hm
    exact rp44 C hh

set_option maxHeartbeats 2500000 in
private theorem rp46 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [127, 79, 61, 31, 7, 3, 5] [13, 19, 257] 128) : False := by
  refine Cert.sound C [([127, 79, 61, 31, 7, 3, 5], [13, 19, 257], 157)]
    (.advance 157 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp45 C hh

set_option maxHeartbeats 2500000 in
private theorem rp47 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 61, 31, 7, 3, 5] [127, 13, 19, 257] 157) : False := by
  refine Cert.sound C []
    (.fork 157
    (.advance 223
    (.fork 223
    (.advance 313
    (.fork 313
    (.advance 487
    (.fork 487
    (.advance 975
    (.advance 1783 .low))
    (.advance 975
    (.advance 1783 .low))))
    (.advance 487
    (.fork 487
    (.advance 975
    (.advance 1783 .low))
    (.advance 975
    (.advance 1783 .low))))))
    (.advance 313
    (.fork 313
    (.advance 487
    (.fork 487
    (.advance 975
    (.advance 1949 .low))
    (.advance 853
    (.fork 853
    (.advance 1707 .low)
    (.advance 1707 .low)))))
    (.advance 487
    (.fork 487
    (.advance 975 .low)
    (.advance 853 .low)))))))
    (.advance 223
    (.fork 223
    (.advance 447
    (.advance 487
    (.fork 487
    (.advance 631
    (.fork 631
    (.advance 1263 .low)
    (.advance 1263 .low)))
    (.advance 631
    (.fork 631
    (.advance 1263 .low)
    (.advance 1263 .low))))))
    (.advance 447
    (.advance 487
    (.fork 487
    (.advance 631
    (.fork 631
    (.advance 1263 .low)
    (.advance 1263 .low)))
    (.advance 631 .low))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp48 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 61, 31, 7, 3, 5] [127, 13, 19, 257] 128) : False := by
  refine Cert.sound C [([79, 61, 31, 7, 3, 5], [127, 13, 19, 257], 157)]
    (.advance 157 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp47 C hh

set_option maxHeartbeats 2500000 in
private theorem rp49 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 61, 31, 7, 3, 5] [13, 19, 257] 127) : False := by
  refine Cert.sound C [([127, 79, 61, 31, 7, 3, 5], [13, 19, 257], 128), ([79, 61, 31, 7, 3, 5], [127, 13, 19, 257], 128)]
    (.fork 127 .hole .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · cases hm
    exact rp46 C hh
  · cases hm
    exact rp48 C hh

set_option maxHeartbeats 2500000 in
private theorem rp50 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 61, 31, 7, 3, 5] [13, 19, 257] 80) : False := by
  refine Cert.sound C [([79, 61, 31, 7, 3, 5], [13, 19, 257], 127)]
    (.advance 127 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp49 C hh

set_option maxHeartbeats 2500000 in
private theorem rp51 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [61, 31, 7, 3, 5] [79, 13, 19, 257] 127) : False := by
  refine Cert.sound C []
    (.fork 127
    (.advance 139
    (.fork 139
    (.advance 277
    (.fork 277
    (.advance 487
    (.fork 487
    (.advance 975 .low)
    (.advance 975 .low)))
    (.advance 487
    (.fork 487
    (.advance 975 .low)
    (.advance 975 .low)))))
    (.advance 223
    (.fork 223
    (.advance 447
    (.advance 487
    (.fork 487
    (.advance 975 .low)
    (.advance 975 .low))))
    (.advance 447
    (.advance 487
    (.fork 487
    (.advance 975 .low)
    (.advance 853 .low))))))))
    (.advance 139
    (.fork 139
    (.advance 277
    (.fork 277
    (.advance 487
    (.fork 487
    (.advance 975 .low)
    (.advance 975 .low)))
    (.advance 487 .low)))
    (.advance 223
    (.fork 223
    (.advance 447
    (.advance 487 .low))
    (.advance 447 .low)))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp52 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [61, 31, 7, 3, 5] [79, 13, 19, 257] 80) : False := by
  refine Cert.sound C [([61, 31, 7, 3, 5], [79, 13, 19, 257], 127)]
    (.advance 127 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp51 C hh

set_option maxHeartbeats 2500000 in
private theorem rp53 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [61, 31, 7, 3, 5] [13, 19, 257] 79) : False := by
  refine Cert.sound C [([79, 61, 31, 7, 3, 5], [13, 19, 257], 80), ([61, 31, 7, 3, 5], [79, 13, 19, 257], 80)]
    (.fork 79 .hole .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · cases hm
    exact rp50 C hh
  · cases hm
    exact rp52 C hh

set_option maxHeartbeats 2500000 in
private theorem rp54 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [61, 31, 7, 3, 5] [13, 19, 257] 62) : False := by
  refine Cert.sound C [([61, 31, 7, 3, 5], [13, 19, 257], 79)]
    (.advance 79 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp53 C hh

set_option maxHeartbeats 2500000 in
private theorem rp55 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 31, 7, 3, 5] [61, 13, 19, 257] 127) : False := by
  refine Cert.sound C []
    (.fork 127
    (.advance 157
    (.fork 157
    (.advance 223
    (.fork 223
    (.advance 313
    (.fork 313
    (.advance 627
    (.advance 991 .low))
    (.advance 627
    (.advance 991 .low))))
    (.advance 313
    (.fork 313
    (.advance 433
    (.fork 433
    (.advance 867 .low)
    (.advance 867 .low)))
    (.advance 433
    (.fork 433
    (.advance 867 .low)
    (.advance 867 .low)))))))
    (.advance 223
    (.fork 223
    (.advance 447
    (.advance 631 .low))
    (.advance 433
    (.fork 433
    (.advance 631 .low)
    (.advance 631 .low)))))))
    (.advance 157
    (.fork 157
    (.advance 223
    (.fork 223
    (.advance 313
    (.fork 313
    (.advance 627 .low)
    (.advance 627 .low)))
    (.advance 313
    (.fork 313
    (.advance 433
    (.fork 433
    (.advance 867 .low)
    (.advance 867 .low)))
    (.advance 433
    (.fork 433
    (.advance 867 .low)
    (.advance 867 .low)))))))
    (.advance 223
    (.fork 223
    (.advance 447 .low)
    (.advance 433 .low)))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp56 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [79, 31, 7, 3, 5] [61, 13, 19, 257] 80) : False := by
  refine Cert.sound C [([79, 31, 7, 3, 5], [61, 13, 19, 257], 127)]
    (.advance 127 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp55 C hh

set_option maxHeartbeats 2500000 in
private theorem rp57 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [31, 7, 3, 5] [61, 13, 19, 257] 79) : False := by
  refine Cert.sound C [([79, 31, 7, 3, 5], [61, 13, 19, 257], 80)]
    (.fork 79 .hole
    (.advance 127
    (.fork 127
    (.advance 139
    (.fork 139
    (.advance 277
    (.fork 277
    (.advance 555 .low)
    (.advance 555 .low)))
    (.advance 223
    (.fork 223
    (.advance 447 .low)
    (.advance 433 .low)))))
    (.advance 139
    (.fork 139
    (.advance 277
    (.fork 277
    (.advance 555 .low)
    (.advance 555 .low)))
    (.advance 223
    (.fork 223
    (.advance 447 .low)
    (.advance 433 .low)))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp56 C hh

set_option maxHeartbeats 2500000 in
private theorem rp58 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [31, 7, 3, 5] [61, 13, 19, 257] 62) : False := by
  refine Cert.sound C [([31, 7, 3, 5], [61, 13, 19, 257], 79)]
    (.advance 79 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp57 C hh

set_option maxHeartbeats 2500000 in
private theorem rp59 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [31, 7, 3, 5] [13, 19, 257] 61) : False := by
  refine Cert.sound C [([61, 31, 7, 3, 5], [13, 19, 257], 62), ([31, 7, 3, 5], [61, 13, 19, 257], 62)]
    (.fork 61 .hole .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · cases hm
    exact rp54 C hh
  · cases hm
    exact rp58 C hh

set_option maxHeartbeats 2500000 in
private theorem rp60 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [31, 7, 3, 5] [13, 19, 257] 32) : False := by
  refine Cert.sound C [([31, 7, 3, 5], [13, 19, 257], 61)]
    (.advance 61 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp59 C hh

set_option maxHeartbeats 2500000 in
private theorem rp61 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [7, 3, 5] [31, 13, 19, 257] 79) : False := by
  refine Cert.sound C []
    (.fork 79
    (.advance 127
    (.fork 127
    (.advance 157
    (.fork 157
    (.advance 223
    (.fork 223
    (.advance 313 .low)
    (.advance 313 .low)))
    (.advance 223
    (.fork 223
    (.advance 447 .low)
    (.advance 447 .low)))))
    (.advance 157
    (.fork 157
    (.advance 223
    (.fork 223
    (.advance 313 .low)
    (.advance 313 .low)))
    (.advance 223 .low)))))
    (.advance 127
    (.fork 127
    (.advance 139
    (.fork 139
    (.advance 277 .low)
    (.advance 223 .low)))
    (.advance 139
    (.fork 139
    (.advance 277 .low)
    (.advance 223 .low)))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  exact List.not_mem_nil hm

set_option maxHeartbeats 2500000 in
private theorem rp62 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [7, 3, 5] [31, 13, 19, 257] 63) : False := by
  refine Cert.sound C [([7, 3, 5], [31, 13, 19, 257], 79)]
    (.advance 79 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp61 C hh

set_option maxHeartbeats 2500000 in
private theorem rp63 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [7, 3, 5] [31, 13, 19, 257] 32) : False := by
  refine Cert.sound C [([7, 3, 5], [31, 13, 19, 257], 63)]
    (.advance 63 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp62 C hh

set_option maxHeartbeats 2500000 in
private theorem rp64 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [7, 3, 5] [13, 19, 257] 31) : False := by
  refine Cert.sound C [([31, 7, 3, 5], [13, 19, 257], 32), ([7, 3, 5], [31, 13, 19, 257], 32)]
    (.fork 31 .hole .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · cases hm
    exact rp60 C hh
  · cases hm
    exact rp63 C hh

set_option maxHeartbeats 2500000 in
private theorem rp65 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [7, 3, 5] [13, 19, 257] 27) : False := by
  refine Cert.sound C [([7, 3, 5], [13, 19, 257], 31)]
    (.advance 31 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp64 C hh

set_option maxHeartbeats 2500000 in
private theorem rp66 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [7, 3, 5] [13, 19, 257] 14) : False := by
  refine Cert.sound C [([7, 3, 5], [13, 19, 257], 27)]
    (.advance 27 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp65 C hh

set_option maxHeartbeats 2500000 in
private theorem rp67 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [7, 3, 5] [19, 257] 13) : False := by
  refine Cert.sound C [([13, 7, 3, 5], [19, 257], 14), ([7, 3, 5], [13, 19, 257], 14)]
    (.fork 13 .hole .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · cases hm
    exact rp36 C hh
  · cases hm
    exact rp66 C hh

set_option maxHeartbeats 2500000 in
private theorem rp68 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [7, 3, 5] [19, 257] 8) : False := by
  refine Cert.sound C [([7, 3, 5], [19, 257], 13)]
    (.advance 13 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp67 C hh

set_option maxHeartbeats 2500000 in
private theorem rp69 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [3, 5] [19, 257] 7) : False := by
  refine Cert.sound C [([7, 3, 5], [19, 257], 8)]
    (.fork 7 .hole
    (.advance 15
    (.advance 29
    (.advance 31
    (.fork 31
    (.advance 61
    (.fork 61
    (.advance 79
    (.fork 79
    (.advance 127 .low)
    (.advance 127 .low)))
    (.advance 79
    (.fork 79
    (.advance 127 .low)
    (.advance 127 .low)))))
    (.advance 63
    (.advance 79 .low))))))) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp68 C hh

set_option maxHeartbeats 2500000 in
private theorem rp70 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [3, 5] [19, 257] 5) : False := by
  refine Cert.sound C [([3, 5], [19, 257], 7)]
    (.advance 7 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp69 C hh

set_option maxHeartbeats 2500000 in
private theorem rp71 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h : St P [3, 5] [19, 257] 3) : False := by
  refine Cert.sound C [([3, 5], [19, 257], 5)]
    (.advance 5 .hole) h ?_ (by decide +kernel)
  intro X Y N hm hh
  rw [List.mem_singleton] at hm
  cases hm
  exact rp70 C hh

theorem no19 {P : Finset ℕ} {m e : ℕ} (C : Ctx P m e)
    (h5 : 5 ∈ P) (h19 : 19 ∉ P) (h257 : 257 ∉ P) : False := by
  have h3 : 3 ∈ P := C.closed (by decide) (by decide) (by decide) h5 (by decide)
  apply rp71 C
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl
    exacts [h3, h5]
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl
    exacts [h19, h257]
  · intro p hp hlt
    exact ((C.hP p hp).2
      (le_antisymm (Nat.le_of_lt_succ hlt) (C.hP p hp).1.two_le)).elim

/-- If 257 is the unique repeated odd prime and 19 is absent, the indicated congruences
bound the exponent of 2. -/
theorem no19OfUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he : n.factorization 257 % 32 = 0) (hm : padicValNat 2 n % 16 = 8)
    (h5 : 5 ∣ n) (h19 : ¬ 19 ∣ n) : padicValNat 2 n ≤ 8 := by
  by_contra! hgt
  have hm24 : 24 ≤ padicValNat 2 n := by omega
  have hn0 := hn.2.ne'
  have h257prime : Nat.Prime 257 := by norm_num
  have he2 : 2 ≤ n.factorization 257 :=
    (h257prime.pow_dvd_iff_le_factorization hn0).mp ((hS 257).mpr rfl).2.2
  have he32 := Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 2) he2)
    (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨h257, hs⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have h257mem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h257prime, h257, hn0⟩
  obtain ⟨hp, hEq⟩ := kernel_balance_one hn h257mem (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have h5F := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5, hn0⟩
  have h5P : 5 ∈ P := by simp [P, h5F]
  have h19P : 19 ∉ P := fun h =>
    h19 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have hmF : 24 ≤ n.factorization 2 := by simpa [Nat.factorization_def n Nat.prime_two] using hm24
  have C : Ctx P (n.factorization 2) (n.factorization 257) := ⟨hp, hmF, he32, hEq⟩
  exact no19 C h5P h19P (by simp [P])

end Erdos1052W257No19


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  refine ⟨8, fun n hn hS he hm h5 h19 _ _ _ => ?_⟩
  exact Erdos1052W257No19.no19OfUnitaryPerfect hn hS he hm h5 h19
