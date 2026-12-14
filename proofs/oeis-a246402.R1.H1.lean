import OMAReductions.R_oeis_a246402_R1

private def smallPrime (bound : ℕ) (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ bound * bound) &&
  (List.range (bound + 1)).all (fun d => decide (d < 2 ∨ p ≤ d ∨ p % d ≠ 0))

private lemma smallPrime_sound {bound p : ℕ} (h : smallPrime bound p = true) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro d hd hsq hdiv
  have hrt : p.sqrt ≤ bound := by
    by_contra hgt
    have : (bound + 1) ^ 2 ≤ p := Nat.le_sqrt'.mp (by omega)
    nlinarith [h.1.2]
  have hchk := h.2 d (List.mem_range.mpr (by omega))
  have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hdlt : d < p := by
    have : d ^ 2 ≤ p := Nat.le_sqrt'.mp hsq
    nlinarith
  rcases hchk with h1 | h2 | h3 <;> omega

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (r, e) :: rest => r ^ e * prodPow rest

private lemma listPrimeFactor {q : ℕ} (hq : q.Prime) :
    ∀ fs : List (ℕ × ℕ), (∀ x ∈ fs, x.1.Prime) → q ∣ prodPow fs → ∃ x ∈ fs, q = x.1
  | [], _, hdvd => by
    simp only [prodPow] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | (r, e) :: rest, hall, hdvd => by
    simp only [prodPow] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hr : r.Prime := hall (r, e) List.mem_cons_self
      exact ⟨(r, e), List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨w, hw, heq⟩ := listPrimeFactor hq rest (fun x hx => hall x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨w, List.mem_cons_of_mem _ hw, heq⟩

private structure QExt (q : ℕ) (D : ZMod q) where
  re : ZMod q
  im : ZMod q

private lemma QExt.mk_eq {q : ℕ} {D : ZMod q} {x y : QExt q D}
    (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance {q : ℕ} {D : ZMod q} : Zero (QExt q D) := ⟨⟨0, 0⟩⟩
private instance {q : ℕ} {D : ZMod q} : One (QExt q D) := ⟨⟨1, 0⟩⟩
private instance {q : ℕ} {D : ZMod q} : Add (QExt q D) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance {q : ℕ} {D : ZMod q} : Neg (QExt q D) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance {q : ℕ} {D : ZMod q} : Sub (QExt q D) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance {q : ℕ} {D : ZMod q} : Mul (QExt q D) :=
  ⟨fun x y => ⟨x.re * y.re + D * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance {q : ℕ} {D : ZMod q} : NatCast (QExt q D) := ⟨fun n => ⟨(n : ZMod q), 0⟩⟩
private instance {q : ℕ} {D : ZMod q} : IntCast (QExt q D) := ⟨fun n => ⟨(n : ZMod q), 0⟩⟩

@[simp] private lemma QExt.zero_re {q : ℕ} {D : ZMod q} : (0 : QExt q D).re = 0 := rfl
@[simp] private lemma QExt.zero_im {q : ℕ} {D : ZMod q} : (0 : QExt q D).im = 0 := rfl
@[simp] private lemma QExt.one_re {q : ℕ} {D : ZMod q} : (1 : QExt q D).re = 1 := rfl
@[simp] private lemma QExt.one_im {q : ℕ} {D : ZMod q} : (1 : QExt q D).im = 0 := rfl
@[simp] private lemma QExt.add_re {q : ℕ} {D : ZMod q} (x y : QExt q D) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma QExt.add_im {q : ℕ} {D : ZMod q} (x y : QExt q D) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma QExt.neg_re {q : ℕ} {D : ZMod q} (x : QExt q D) : (-x).re = -x.re := rfl
@[simp] private lemma QExt.neg_im {q : ℕ} {D : ZMod q} (x : QExt q D) : (-x).im = -x.im := rfl
@[simp] private lemma QExt.sub_re {q : ℕ} {D : ZMod q} (x y : QExt q D) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma QExt.sub_im {q : ℕ} {D : ZMod q} (x y : QExt q D) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma QExt.mul_re {q : ℕ} {D : ZMod q} (x y : QExt q D) :
    (x * y).re = x.re * y.re + D * x.im * y.im := rfl
@[simp] private lemma QExt.mul_im {q : ℕ} {D : ZMod q} (x y : QExt q D) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] private lemma QExt.natCast_re {q : ℕ} {D : ZMod q} (n : ℕ) : ((n : QExt q D)).re = (n : ZMod q) := rfl
@[simp] private lemma QExt.natCast_im {q : ℕ} {D : ZMod q} (n : ℕ) : ((n : QExt q D)).im = 0 := rfl
@[simp] private lemma QExt.intCast_re {q : ℕ} {D : ZMod q} (n : ℤ) : ((n : QExt q D)).re = (n : ZMod q) := rfl
@[simp] private lemma QExt.intCast_im {q : ℕ} {D : ZMod q} (n : ℤ) : ((n : QExt q D)).im = 0 := rfl

private instance {q : ℕ} {D : ZMod q} : CommRing (QExt q D) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  zero_add := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  add_zero := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  add_comm := fun ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  neg_add_cancel := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  sub_eq_add_neg := fun ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  left_distrib := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  right_distrib := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  zero_mul := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  mul_zero := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  mul_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  one_mul := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  mul_one := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  mul_comm := fun ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  natCast_zero := QExt.mk_eq (by simp) (by simp)
  natCast_succ := fun n => QExt.mk_eq (by simp) (by simp)
  intCast_ofNat := fun n => QExt.mk_eq (by simp) (by simp)
  intCast_negSucc := fun n => QExt.mk_eq (by simp) (by simp)

private instance {q : ℕ} {D : ZMod q} : CharP (QExt q D) q where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : (n : ZMod q) = 0 := by simpa using congrArg QExt.re h
      exact (ZMod.natCast_eq_zero_iff n q).mp hre
    · intro h
      exact QExt.mk_eq (by simp [(ZMod.natCast_eq_zero_iff n q).mpr h]) (by simp)

private lemma qext_re_pow {q : ℕ} {D : ZMod q} (x : ZMod q) :
    ∀ n : ℕ, (⟨x, 0⟩ : QExt q D) ^ n = ⟨x ^ n, 0⟩
  | 0 => QExt.mk_eq (by simp) (by simp)
  | n + 1 => by
    rw [pow_succ, qext_re_pow x n, pow_succ]
    exact QExt.mk_eq (by simp) (by simp)

private lemma qext_im_pow_two_mul {q : ℕ} {D : ZMod q} :
    ∀ k : ℕ, (⟨0, 1⟩ : QExt q D) ^ (2 * k) = ⟨D ^ k, 0⟩
  | 0 => QExt.mk_eq (by simp) (by simp)
  | k + 1 => by
    have hsq : (⟨0, 1⟩ : QExt q D) ^ 2 = ⟨D, 0⟩ := by
      rw [sq]
      exact QExt.mk_eq (by simp) (by simp)
    rw [Nat.mul_succ, pow_add, qext_im_pow_two_mul k, hsq, pow_succ]
    exact QExt.mk_eq (by simp) (by simp)

private def qMulMod (D N : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * x.2 * y.2) % N, (x.1 * y.2 + x.2 * y.1) % N)

private def qPowBits (a D N e : ℕ) : ℕ × ℕ :=
  e.bits.foldr
    (fun b r =>
      let r2 := qMulMod D N r r
      if b then qMulMod D N r2 (a, 1) else r2)
    (1 % N, 0)

private def toQExt {q : ℕ} (D : ZMod q) (x : ℕ × ℕ) : QExt q D :=
  ⟨(x.1 : ZMod q), (x.2 : ZMod q)⟩

private lemma zmod_cast_mod {q N z : ℕ} (hqN : q ∣ N) : ((z % N : ℕ) : ZMod q) = (z : ZMod q) :=
  (ZMod.natCast_eq_natCast_iff (z % N) z q).mpr ((Nat.mod_modEq z N).of_dvd hqN)

private lemma toQExt_qMulMod {q D N : ℕ} (hqN : q ∣ N) (x y : ℕ × ℕ) :
    toQExt (D : ZMod q) (qMulMod D N x y) = toQExt (D : ZMod q) x * toQExt (D : ZMod q) y := by
  apply QExt.mk_eq
  · dsimp only [toQExt, qMulMod]
    rw [zmod_cast_mod hqN]
    push_cast; rfl
  · dsimp only [toQExt, qMulMod]
    rw [zmod_cast_mod hqN]
    push_cast; rfl

private lemma qPowBits_spec {q a D N : ℕ} (hqN : q ∣ N) (e : ℕ) :
    toQExt (D : ZMod q) (qPowBits a D N e) = (⟨(a : ZMod q), 1⟩ : QExt q (D : ZMod q)) ^ e := by
  unfold qPowBits
  induction e using Nat.binaryRec' with
  | zero =>
    have h0 : Nat.bits 0 = [] := by simp
    rw [h0, List.foldr_nil, pow_zero]
    apply QExt.mk_eq
    · simp [toQExt, zmod_cast_mod hqN]
    · simp [toQExt]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.foldr_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toQExt_qMulMod hqN, ih]
      simp only [Nat.bit_false, two_mul, pow_add]
    · simp only [↓reduceIte]
      rw [toQExt_qMulMod hqN, toQExt_qMulMod hqN, ih]
      have hbase : toQExt (D : ZMod q) (a, 1) = ⟨(a : ZMod q), 1⟩ := by
        apply QExt.mk_eq <;> simp [toQExt]
      rw [hbase]
      simp only [Nat.bit_true, two_mul, pow_succ, pow_add]

private def checkMorrison (bound N a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let D := a * a - 1
  3 ≤ N && N % 2 == 1 && 2 ≤ a &&
  Nat.gcd D N == 1 &&
  prodPow fs == N + 1 &&
  fs.all (fun x => smallPrime bound x.1) &&
  (let p1 := qPowBits a D N (N + 1); p1.1 == 1 && p1.2 == 0) &&
  fs.all (fun x =>
    let pr := qPowBits a D N ((N + 1) / x.1)
    Nat.gcd (pr.1 + N - 1) N == 1 || Nat.gcd pr.2 N == 1)

private lemma prime_of_checkMorrison {bound N a : ℕ} {fs : List (ℕ × ℕ)}
    (hc : checkMorrison bound N a fs = true) : N.Prime := by
  simp only [checkMorrison, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨hN3, hNodd⟩, ha2⟩, hgcdD⟩, hprod⟩, hfsPrime⟩, ⟨hp1_1, hp1_2⟩⟩, hsub⟩
  set D := a * a - 1
  set q := N.minFac
  have hqPrime : q.Prime := Nat.minFac_prime (by omega)
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hqOdd : q % 2 = 1 := by
    have hne2 : q ≠ 2 := by
      intro h2; rw [h2] at hqN; have : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hqN; omega
    have := hqPrime.eq_two_or_odd
    omega
  have : Fact q.Prime := ⟨hqPrime⟩
  have hD_cast : (D : ZMod q) = (a : ZMod q) ^ 2 - 1 := by
    have h1 : D + 1 = a * a := by
      dsimp only [D]
      have : 1 ≤ a * a := by nlinarith
      omega
    have h2 : ((D + 1 : ℕ) : ZMod q) = ((a * a : ℕ) : ZMod q) := by rw [h1]
    push_cast at h2
    linear_combination h2
  have hD_ne0 : (D : ZMod q) ≠ 0 := by
    intro h0
    have hqD : q ∣ D := (ZMod.natCast_eq_zero_iff D q).mp h0
    have hqg : q ∣ Nat.gcd D N := Nat.dvd_gcd hqD hqN
    rw [hgcdD] at hqg
    exact hqPrime.not_dvd_one hqg
  set α : QExt q (D : ZMod q) := ⟨(a : ZMod q), 1⟩
  set β : QExt q (D : ZMod q) := ⟨(a : ZMod q), -1⟩
  have hαβ : α * β = 1 := by
    apply QExt.mk_eq
    · change (a : ZMod q) * (a : ZMod q) + (D : ZMod q) * 1 * (-1) = 1
      rw [hD_cast]; ring
    · change (a : ZMod q) * (-1) + 1 * (a : ZMod q) = 0
      ring
  let u : (QExt q (D : ZMod q))ˣ := ⟨α, β, hαβ, by rw [mul_comm]; exact hαβ⟩
  have hα_frob : α ^ q = ⟨(a : ZMod q), (D : ZMod q) ^ ((q - 1) / 2)⟩ := by
    have hsplit : α = ⟨(a : ZMod q), 0⟩ + ⟨0, 1⟩ :=
      QExt.mk_eq (by change (a : ZMod q) = (a : ZMod q) + 0; ring) (by change (1 : ZMod q) = 0 + 1; ring)
    rw [hsplit, add_pow_char, qext_re_pow, ZMod.pow_card]
    have hqeq : q = 2 * ((q - 1) / 2) + 1 := by omega
    have hpowi : (⟨0, 1⟩ : QExt q (D : ZMod q)) ^ q = ⟨0, (D : ZMod q) ^ ((q - 1) / 2)⟩ := by
      rw [show (⟨0, 1⟩ : QExt q (D : ZMod q)) ^ q = (⟨0, 1⟩ : QExt q (D : ZMod q)) ^ (2 * ((q - 1) / 2) + 1) from congrArg (HPow.hPow _) hqeq]
      rw [pow_succ, qext_im_pow_two_mul]
      exact QExt.mk_eq
        (by change (D : ZMod q) ^ ((q - 1) / 2) * 0 + (D : ZMod q) * 0 * 1 = 0; ring)
        (by change (D : ZMod q) ^ ((q - 1) / 2) * 1 + 0 * 0 = (D : ZMod q) ^ ((q - 1) / 2); ring)
    rw [hpowi]
    exact QExt.mk_eq
      (by change (a : ZMod q) + 0 = (a : ZMod q); ring)
      (by change 0 + (D : ZMod q) ^ ((q - 1) / 2) = (D : ZMod q) ^ ((q - 1) / 2); ring)
  have hD_sq : ((D : ZMod q) ^ ((q - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2 : (q - 1) / 2 * 2 = q - 1 := by omega
    rw [h2]
    exact ZMod.pow_card_sub_one_eq_one hD_ne0
  have hu_pow_pm : u ^ (q - 1) = 1 ∨ u ^ (q + 1) = 1 := by
    rcases sq_eq_one_iff.mp hD_sq with hpos | hneg
    · left
      have hαq : α ^ q = α := by rw [hα_frob, hpos]
      have h1 : α ^ (q - 1) * α = α := by rw [← pow_succ, Nat.sub_add_cancel hqPrime.one_le, hαq]
      have h2 : α ^ (q - 1) = 1 := by
        calc α ^ (q - 1) = α ^ (q - 1) * (α * β) := by rw [hαβ, mul_one]
          _ = (α ^ (q - 1) * α) * β := by ring
          _ = α * β := by rw [h1]
          _ = 1 := hαβ
      exact Units.ext (by simpa [u] using h2)
    · right
      have hαq : α ^ q = β := by rw [hα_frob, hneg]
      have h2 : α ^ (q + 1) = 1 := by rw [pow_succ, hαq, mul_comm, hαβ]
      exact Units.ext (by simpa [u] using h2)
  have hu_Np1 : u ^ (N + 1) = 1 := by
    apply Units.ext
    change α ^ (N + 1) = 1
    rw [← qPowBits_spec hqN (N + 1)]
    apply QExt.mk_eq
    · change ((qPowBits a D N (N + 1)).1 : ZMod q) = 1; rw [hp1_1]; simp
    · change ((qPowBits a D N (N + 1)).2 : ZMod q) = 0; rw [hp1_2]; simp
  set d := orderOf u
  have hd_dvd : d ∣ N + 1 := orderOf_dvd_of_pow_eq_one hu_Np1
  have hd_eq : d = N + 1 := by
    by_contra hne
    obtain ⟨t, ht⟩ := hd_dvd
    have ht1 : 1 < t := by
      rcases t with _ | _ | t'
      · simp at ht
      · simp at ht; exact absurd ht.symm hne
      · omega
    set r := t.minFac
    have hrPrime : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd_t : r ∣ t := Nat.minFac_dvd t
    have hr_dvd_Np1 : r ∣ N + 1 := dvd_trans hr_dvd_t ⟨d, by rw [ht, mul_comm]⟩
    have hallP : ∀ x ∈ fs, x.1.Prime := fun x hx => smallPrime_sound (hfsPrime x hx)
    obtain ⟨x, hx_mem, hrx⟩ := listPrimeFactor hrPrime fs hallP (by rwa [hprod])
    obtain ⟨s, hs⟩ := hr_dvd_t
    have hdiv_eq : (N + 1) / r = d * s := by
      have h1 : N + 1 = (d * s) * r := by rw [ht, hs]; ring
      rw [h1, Nat.mul_div_cancel _ hrPrime.pos]
    have hu_sub : u ^ ((N + 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp ⟨s, hdiv_eq⟩
    have hα_sub : toQExt (D : ZMod q) (qPowBits a D N ((N + 1) / r)) = 1 := by
      rw [qPowBits_spec hqN]
      simpa [u] using congrArg Units.val hu_sub
    have hre1 : ((qPowBits a D N ((N + 1) / r)).1 : ZMod q) = 1 := congrArg QExt.re hα_sub
    have him0 : ((qPowBits a D N ((N + 1) / r)).2 : ZMod q) = 0 := congrArg QExt.im hα_sub
    have hq_dvd_re : q ∣ (qPowBits a D N ((N + 1) / r)).1 + N - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hge1 : 1 ≤ (qPowBits a D N ((N + 1) / r)).1 + N := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, hre1, (ZMod.natCast_eq_zero_iff N q).mpr hqN]
      ring
    have hq_dvd_im : q ∣ (qPowBits a D N ((N + 1) / r)).2 := (ZMod.natCast_eq_zero_iff _ _).mp him0
    have hgc := hsub x hx_mem
    rw [← hrx] at hgc
    rcases hgc with hg1 | hg2
    · have hqg : q ∣ Nat.gcd ((qPowBits a D N ((N + 1) / r)).1 + N - 1) N := Nat.dvd_gcd hq_dvd_re hqN
      rw [hg1] at hqg
      exact hqPrime.not_dvd_one hqg
    · have hqg : q ∣ Nat.gcd (qPowBits a D N ((N + 1) / r)).2 N := Nat.dvd_gcd hq_dvd_im hqN
      rw [hg2] at hqg
      exact hqPrime.not_dvd_one hqg
  have hd_le : d ≤ q + 1 := by
    rcases hu_pow_pm with h1 | h2
    · have hle := Nat.le_of_dvd (by have := hqPrime.two_le; omega) (orderOf_dvd_of_pow_eq_one h1)
      omega
    · exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h2)
  have hNq : N ≤ q := by omega
  have hqleN : q ≤ N := Nat.le_of_dvd (by omega) hqN
  have hEq : N = q := by omega
  rwa [hEq]

private def checkItem (t : ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let n := t.1; let k := t.2.1; let a := t.2.2.1; let fs := t.2.2.2
  1 ≤ k && checkMorrison 20 (2 * (k * n) ^ n - 1) a fs

private def blk0 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (1, 2, 3, [(2, 2)]),
  (2, 1, 2, [(2, 3)]),
  (3, 1, 3, [(2, 1), (3, 3)]),
  (4, 2, 2, [(2, 13)]),
  (5, 2, 2, [(2, 6), (5, 5)])
]
private lemma blk0_ok : blk0.all checkItem = true := by decide +kernel

private def blk1 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (6, 6, 6, [(2, 13), (3, 12)]),
  (7, 3, 5, [(2, 1), (3, 7), (7, 7)]),
  (8, 6, 6, [(2, 33), (3, 8)]),
  (9, 3, 3, [(2, 1), (3, 27)]),
  (10, 2, 5, [(2, 21), (5, 10)])
]
private lemma blk1_ok : blk1.all checkItem = true := by decide +kernel

private def blk2 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (11, 5, 3, [(2, 1), (5, 11), (11, 11)]),
  (12, 18, 10, [(2, 37), (3, 36)]),
  (13, 22, 2, [(2, 14), (11, 13), (13, 13)]),
  (14, 11, 2, [(2, 15), (7, 14), (11, 14)]),
  (15, 5, 4, [(2, 1), (3, 15), (5, 30)])
]
private lemma blk2_ok : blk2.all checkItem = true := by decide +kernel

private def blk3 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (16, 15, 52, [(2, 65), (3, 16), (5, 16)]),
  (17, 30, 6, [(2, 18), (3, 17), (5, 17), (17, 17)]),
  (18, 2, 10, [(2, 37), (3, 36)]),
  (19, 34, 2, [(2, 20), (17, 19), (19, 19)]),
  (20, 4, 2, [(2, 81), (5, 20)])
]
private lemma blk3_ok : blk3.all checkItem = true := by decide +kernel

private def blk4 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (21, 52, 4, [(2, 43), (3, 21), (7, 21), (13, 21)]),
  (22, 9, 12, [(2, 23), (3, 44), (11, 22)]),
  (23, 27, 2, [(2, 1), (3, 69), (23, 23)]),
  (24, 6, 10, [(2, 97), (3, 48)]),
  (25, 30, 6, [(2, 26), (3, 25), (5, 75)])
]
private lemma blk4_ok : blk4.all checkItem = true := by decide +kernel

private def blk5 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (26, 21, 30, [(2, 27), (3, 26), (7, 26), (13, 26)]),
  (27, 14, 4, [(2, 28), (3, 81), (7, 27)]),
  (28, 4, 2, [(2, 113), (7, 28)]),
  (29, 14, 2, [(2, 30), (7, 29), (29, 29)]),
  (30, 18, 10, [(2, 61), (3, 90), (5, 30)])
]
private lemma blk5_ok : blk5.all checkItem = true := by decide +kernel

private def blk6 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (31, 18, 10, [(2, 32), (3, 62), (31, 31)]),
  (32, 68, 2, [(2, 225), (17, 32)]),
  (33, 60, 6, [(2, 67), (3, 66), (5, 33), (11, 33)]),
  (34, 107, 2, [(2, 35), (17, 34), (107, 34)]),
  (35, 81, 3, [(2, 1), (3, 140), (5, 35), (7, 35)])
]
private lemma blk6_ok : blk6.all checkItem = true := by decide +kernel

private def blk7 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (36, 95, 6, [(2, 73), (3, 72), (5, 36), (19, 36)]),
  (37, 193, 10, [(2, 1), (37, 37), (193, 37)]),
  (38, 16, 2, [(2, 191), (19, 38)]),
  (39, 111, 5, [(2, 1), (3, 78), (13, 39), (37, 39)]),
  (40, 98, 2, [(2, 161), (5, 40), (7, 80)])
]
private lemma blk7_ok : blk7.all checkItem = true := by decide +kernel

private def blk8 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (41, 2, 2, [(2, 42), (41, 41)]),
  (42, 22, 22, [(2, 85), (3, 42), (7, 42), (11, 42)]),
  (43, 97, 3, [(2, 1), (43, 43), (97, 43)]),
  (44, 23, 2, [(2, 89), (11, 44), (23, 44)]),
  (45, 9, 5, [(2, 1), (3, 180), (5, 45)])
]
private lemma blk8_ok : blk8.all checkItem = true := by decide +kernel

private def blk9 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (46, 47, 2, [(2, 47), (23, 46), (47, 46)]),
  (47, 24, 10, [(2, 142), (3, 47), (47, 47)]),
  (48, 38, 6, [(2, 241), (3, 48), (19, 48)]),
  (49, 166, 2, [(2, 50), (7, 98), (83, 49)]),
  (50, 81, 10, [(2, 51), (3, 200), (5, 100)])
]
private lemma blk9_ok : blk9.all checkItem = true := by decide +kernel

private def allCerts : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) :=
  ([blk0, blk1, blk2, blk3, blk4, blk5, blk6, blk7, blk8, blk9]).flatten

private lemma allCerts_ok : allCerts.all checkItem = true := by
  rw [allCerts, List.all_flatten]
  simp only [List.all_cons, List.all_nil, Bool.and_true, blk0_ok, blk1_ok, blk2_ok, blk3_ok, blk4_ok, blk5_ok, blk6_ok, blk7_ok, blk8_ok, blk9_ok]

private lemma cover_ok : (List.range 50).all (fun i => allCerts.any (fun t => t.1 == i + 1)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a246402_R1.H1 := by
  intro n h1 h2
  have hcov := List.all_eq_true.mp cover_ok (n - 1) (List.mem_range.mpr (by omega))
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨t, ht, htn⟩ := hcov
  have hne : t.1 = n := by omega
  have hck := List.all_eq_true.mp allCerts_ok t ht
  simp only [checkItem, Bool.and_eq_true, decide_eq_true_eq] at hck
  rw [hne] at hck
  exact ⟨t.2.1, hck.1, prime_of_checkMorrison hck.2⟩
