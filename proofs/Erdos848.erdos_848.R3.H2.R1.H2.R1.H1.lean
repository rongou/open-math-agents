import OMAReductions.R_Erdos848_erdos_848_R3_H2_R1_H2_R1

/-
Step Erdos848.erdos_848.R3.H2.R1.H2.R1.H1 (Erdos Problem 848, cases I.b and II on [1792580, 6156319]).

Credit: this file is a port of the Lean development MacchaCat/erdos848
(https://github.com/MacchaCat/erdos848, commit 99b8d9bf40fdd090a2a117328c5707ca21ec748e, Apache-2.0):
the interval checker of its section 10 (ErdosComp/Check2.lean), the soundness proof of that checker
(Erdos848/Check2*.lean, Cases2.lean and what they use), and its certificate data. Changes made here:
only the declarations needed for cases I.b and II are kept, comments are removed, the certificate is
restricted to structures with least value at most 6200000, the 124 certificate intervals covering
[1792580, 6156319] are merged into 7 for case I.b and 8 for case II (the bound of the last interval
of each group has enough slack for the whole group), the Lemma E2 table is cut down to the 87 entries
those intervals use, and the prime table holds only the 251 points they look up (checked by the kernel with chainOK).
-/

namespace OMA.E848c

section
namespace M848
def c7 (N : ℕ) : ℕ := (N + 18) / 25
lemma mod_mul_add_one (a b m : ℕ) : (a * b + 1) % m = ((a % m) * (b % m) + 1) % m := by
  rw [Nat.add_mod, Nat.mul_mod]; conv_rhs => rw [Nat.add_mod]
end M848
end

section
namespace M848
open Finset
def IsStar (a : ℕ) : Prop := a % 25 ≠ 7 ∧ a % 25 ≠ 18
instance : DecidablePred IsStar := fun _ => inferInstanceAs (Decidable (_ ∧ _))
def badCount (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (b : ℕ) : ℕ :=
  ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a * b + 1))).card
def Witness (N b : ℕ) : Prop := 1 ≤ b ∧ b ≤ N ∧ ¬ Squarefree (b * b + 1)
variable {N : ℕ} {A : Finset ℕ}
end M848
end

section
namespace M848
open Finset
lemma card_mod_eq_le (N Q r : ℕ) :
    ((Icc 1 N).filter (fun a => a % Q = r)).card ≤ N / Q + 1 := by
  calc ((Icc 1 N).filter (fun a => a % Q = r)).card
      ≤ (range (N / Q + 1)).card := by
        apply card_le_card_of_injOn (fun a => a / Q)
        · intro a ha
          simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha
          simp only [coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.2)
        · intro a ha a' ha' h
          simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha ha'
          simp only at h
          rw [← Nat.div_add_mod a Q, ← Nat.div_add_mod a' Q, h, ha.2, ha'.2]
    _ = N / Q + 1 := card_range _
lemma exists_prime_sq_dvd {n : ℕ} (h : ¬ Squarefree n) : ∃ p, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, hp, hd⟩
lemma not_sq_dvd_of_dvd {p a b : ℕ} (hp : p.Prime) (hpb : p ∣ b) : ¬ p * p ∣ a * b + 1 := by
  intro h
  have h1 : p ∣ a * b + 1 := dvd_trans (Dvd.intro p rfl) h
  have h2 : p ∣ a * b := dvd_mul_of_dvd_right hpb a
  have : p ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)
lemma prime_sq_dvd_mul_add_one_iff {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
    ∃ c < p * p, ∀ a, p * p ∣ a * b + 1 ↔ a % (p * p) = c := by
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hcop : Nat.Coprime b (p * p) :=
    Nat.Coprime.mul_right ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb)))
      ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb)))
  set u := ((ZMod.unitOfCoprime b hcop)⁻¹ : (ZMod (p * p))ˣ)
  set c := ((-(u : ZMod (p * p))).val) with hc
  have : NeZero (p * p) := ⟨hpp.ne'⟩
  refine ⟨c, ZMod.val_lt _, fun a => ?_⟩
  have hb : ((b : ZMod (p * p)) * (u : ZMod (p * p))) = 1 := by
    have := Units.mul_inv (ZMod.unitOfCoprime b hcop)
    simp [u, ZMod.coe_unitOfCoprime] at this ⊢
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h' : ((a : ZMod (p * p)) * b + 1) = 0 := by exact_mod_cast h
    have : (a : ZMod (p * p)) = -(u : ZMod (p * p)) := by
      have := congrArg (· * (u : ZMod (p * p))) h'
      simp only [add_mul, zero_mul, one_mul, mul_assoc, hb, mul_one] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hc, ← this, ZMod.val_natCast]
  · intro h
    have : (a : ZMod (p * p)) = -(u : ZMod (p * p)) := by
      rw [← ZMod.natCast_mod a (p * p), h, hc, ZMod.natCast_zmod_val]
    push_cast
    rw [this, neg_mul, mul_comm (u : ZMod (p * p)) (b : ZMod (p * p)), hb, neg_add_cancel]
end M848
end

section
namespace M848
open Finset
lemma card_mod_eq_ge (N Q r : ℕ) (hQ : 0 < Q) (hr : r < Q) :
    N / Q ≤ ((Icc 1 N).filter (fun a => a % Q = r)).card := by
  let f : ℕ → ℕ := fun i => if r = 0 then (i + 1) * Q else i * Q + r
  calc N / Q = (range (N / Q)).card := (card_range _).symm
    _ ≤ ((Icc 1 N).filter (fun a => a % Q = r)).card := by
      apply card_le_card_of_injOn f
      · intro i hi
        simp only [coe_range, Set.mem_Iio] at hi
        have hiQ : (i + 1) * Q ≤ N := by
          have := (Nat.lt_div_iff_mul_lt hQ).mp hi
          calc (i + 1) * Q ≤ N / Q * Q := Nat.mul_le_mul_right Q hi
            _ ≤ N := Nat.div_mul_le_self N Q
        simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc, f]
        split_ifs with h0
        · refine ⟨⟨by nlinarith, hiQ⟩, ?_⟩
          rw [h0]; exact Nat.mul_mod_left _ _
        · refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · intro i _ j _ hij
        simp only [f] at hij
        split_ifs at hij with h0
        · exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hQ hij)
        · have : i * Q = j * Q := by omega
          exact Nat.eq_of_mul_eq_mul_right hQ this
lemma card_mod_eq_real (N Q r : ℕ) (hQ : 0 < Q) (hr : r < Q) :
    |(((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) - (N : ℝ) / Q| ≤ 1 := by
  have h1 := card_mod_eq_le N Q r
  have h2 := card_mod_eq_ge N Q r hQ hr
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e1 : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / Q := Nat.cast_div_le
  have e2 : (N : ℝ) / Q < ((N / Q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hQ']
    have := Nat.lt_div_mul_add hQ (a := N)
    exact_mod_cast (by nlinarith [Nat.div_add_mod N Q, Nat.mod_lt N hQ] : N < (N / Q + 1) * Q)
  rw [abs_le]
  constructor
  · have : ((N / Q : ℕ) : ℝ) ≤ (((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) := by exact_mod_cast h2
    linarith
  · have : (((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
lemma card_mod_mem_real (N Q : ℕ) (hQ : 0 < Q) (D : Finset ℕ) (hD : ∀ r ∈ D, r < Q) :
    |(((Icc 1 N).filter (fun a => a % Q ∈ D)).card : ℝ) - D.card * ((N : ℝ) / Q)| ≤ D.card := by
  have hsplit : ((Icc 1 N).filter (fun a => a % Q ∈ D)).card =
      ∑ r ∈ D, ((Icc 1 N).filter (fun a => a % Q = r)).card := by
    rw [← card_biUnion]
    · congr 1; ext a; simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨ha, hD'⟩; exact ⟨a % Q, hD', ha, rfl⟩
      · rintro ⟨r, hr, ha, rfl⟩; exact ⟨ha, hr⟩
    · intro r _ s _ hrs
      rw [Function.onFun, disjoint_left]
      intro a ha hb
      simp only [mem_filter] at ha hb
      exact hrs (ha.2.symm.trans hb.2)
  rw [hsplit]
  push_cast
  calc |∑ r ∈ D, ((((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ)) - D.card * ((N : ℝ) / Q)|
      = |∑ r ∈ D, ((((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) - (N : ℝ) / Q)| := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ D, |((((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) - (N : ℝ) / Q)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ D, (1 : ℝ) := sum_le_sum (fun r hr => card_mod_eq_real N Q r hQ (hD r hr))
    _ = D.card := by simp
section CRT
variable (q t : ℕ) (m : ℕ → ℕ) (Rs : ℕ → Finset ℕ)
def bigMod (T : Finset ℕ) : ℕ := q * ∏ p ∈ T, m p
def resSet (T : Finset ℕ) : Finset ℕ :=
  (range (bigMod q m T)).filter (fun r => r % q = t ∧ ∀ p ∈ T, r % m p ∈ Rs p)
variable {q t m Rs}
lemma mod_bigMod_mod_q (T : Finset ℕ) (a : ℕ) : a % bigMod q m T % q = a % q :=
  Nat.mod_mod_of_dvd a (dvd_mul_right q _)
lemma mod_bigMod_mod_m {T : Finset ℕ} {p : ℕ} (hp : p ∈ T) (a : ℕ) :
    a % bigMod q m T % m p = a % m p :=
  Nat.mod_mod_of_dvd a (dvd_mul_of_dvd_right (dvd_prod_of_mem m hp) q)
lemma cond_iff_resSet (T : Finset ℕ) (hq : 0 < q) (hm : ∀ p ∈ T, 0 < m p) (a : ℕ) :
    (a % q = t ∧ ∀ p ∈ T, a % m p ∈ Rs p) ↔ a % bigMod q m T ∈ resSet q t m Rs T := by
  have hpos : 0 < bigMod q m T := Nat.mul_pos hq (prod_pos (fun p hp => hm p hp))
  simp only [resSet, mem_filter, mem_range, Nat.mod_lt _ hpos, true_and, mod_bigMod_mod_q]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun p hp => by rw [mod_bigMod_mod_m hp]; exact h2 p hp⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun p hp => by have := h2 p hp; rwa [mod_bigMod_mod_m hp] at this⟩
theorem card_resSet (T : Finset ℕ) (hq : 0 < q) (ht : t < q)
    (hm : ∀ p ∈ T, 0 < m p) (hR : ∀ p ∈ T, ∀ r ∈ Rs p, r < m p)
    (hcopq : ∀ p ∈ T, Nat.Coprime q (m p))
    (hcop : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → Nat.Coprime (m p) (m p')) :
    (resSet q t m Rs T).card = ∏ p ∈ T, (Rs p).card := by
  induction T using Finset.induction_on with
  | empty =>
    have : resSet q t m Rs ∅ = {t} := by
      ext r
      simp only [resSet, bigMod, prod_empty, mul_one, mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hr, h, -⟩; rwa [Nat.mod_eq_of_lt hr] at h
      · rintro rfl; exact ⟨ht, Nat.mod_eq_of_lt ht, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    rw [this]; simp
  | insert p T hpT ih =>
    have ih' := ih (fun p' hp' => hm p' (mem_insert_of_mem hp'))
      (fun p' hp' => hR p' (mem_insert_of_mem hp')) (fun p' hp' => hcopq p' (mem_insert_of_mem hp'))
      (fun a ha b hb hab => hcop a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab)
    rw [prod_insert hpT, ← ih']
    set Q' := bigMod q m T
    have hQ'pos : 0 < Q' := Nat.mul_pos hq (prod_pos (fun p' hp' => hm p' (mem_insert_of_mem hp')))
    have hmp : 0 < m p := hm p (mem_insert_self p T)
    have hcopQ : Nat.Coprime Q' (m p) := by
      apply Nat.coprime_mul_iff_left.mpr
      refine ⟨hcopq p (mem_insert_self p T), ?_⟩
      rw [Nat.coprime_prod_left_iff]
      intro p' hp'
      exact hcop p' (mem_insert_of_mem hp') p (mem_insert_self p T) (fun h => hpT (h ▸ hp'))
    have hbig : bigMod q m (insert p T) = Q' * m p := by
      simp only [bigMod, Q', prod_insert hpT]; ring
    rw [mul_comm, ← card_product]
    apply card_bij (fun r _ => (r % Q', r % m p))
    · intro r hr
      simp only [resSet, mem_filter, mem_range, hbig] at hr
      simp only [mem_product, resSet, mem_filter, mem_range]
      refine ⟨⟨Nat.mod_lt _ hQ'pos, ?_, ?_⟩, ?_⟩
      · rw [mod_bigMod_mod_q]; exact hr.2.1
      · intro p' hp'; rw [mod_bigMod_mod_m hp']; exact hr.2.2 p' (mem_insert_of_mem hp')
      · exact hr.2.2 p (mem_insert_self p T)
    · intro r hr r' hr' h
      simp only [Prod.mk.injEq] at h
      simp only [resSet, mem_filter, mem_range, hbig] at hr hr'
      have := (Nat.modEq_and_modEq_iff_modEq_mul hcopQ).mp ⟨h.1, h.2⟩
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hr'.1] at this
    · intro ⟨u, v⟩ huv
      simp only [mem_product, resSet, mem_filter, mem_range] at huv
      obtain ⟨⟨hu, hut, huT⟩, hv⟩ := huv
      have hvm : v < m p := hR p (mem_insert_self p T) v hv
      let k := Nat.chineseRemainder hcopQ u v
      refine ⟨k.1 % (Q' * m p), ?_, ?_⟩
      · simp only [resSet, mem_filter, mem_range, hbig]
        have hk1 : k.1 % (Q' * m p) % Q' = u := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right Q' (m p))]
          have := k.2.1; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hu]
        have hk2 : k.1 % (Q' * m p) % m p = v := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left (m p) Q')]
          have := k.2.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hvm]
        refine ⟨Nat.mod_lt _ (Nat.mul_pos hQ'pos hmp), ?_, ?_⟩
        · rw [← mod_bigMod_mod_q (m := m) T, hk1]; exact hut
        · intro p' hp'
          rcases mem_insert.mp hp' with rfl | hp''
          · rw [hk2]; exact hv
          · rw [← mod_bigMod_mod_m (q := q) hp'', hk1]; exact huT p' hp''
      · simp only [Prod.mk.injEq]
        constructor
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right Q' (m p))]
          have := k.2.1; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hu]
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left (m p) Q')]
          have := k.2.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hvm]
end CRT
end M848
end

section
namespace M848
open Finset
lemma alt_trunc_ge_one (k d : ℕ) (hk : 1 ≤ k) (hd : Odd d) :
    1 ≤ ∑ m ∈ range (k + 1),
      (k.choose m : ℤ) * (if 0 < m ∧ m ≤ d then (-1 : ℤ) ^ (m + 1) else 0) := by
  have hsplit : ∑ m ∈ range (k + 1),
      (k.choose m : ℤ) * (if 0 < m ∧ m ≤ d then (-1 : ℤ) ^ (m + 1) else 0) =
      1 - ∑ m ∈ (range (k + 1)).filter (· ≤ d), (-1 : ℤ) ^ m * k.choose m := by
    rw [sum_filter]
    have h0 : ∀ m ∈ range (k + 1),
        (k.choose m : ℤ) * (if 0 < m ∧ m ≤ d then (-1 : ℤ) ^ (m + 1) else 0) =
        -(if m ≤ d then (-1 : ℤ) ^ m * k.choose m else 0) + (if m = 0 then 1 else 0) := by
      intro m _
      by_cases hm : m = 0
      · subst hm; simp
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        by_cases hmd : m ≤ d
        · simp [hm, hmd, hmpos, pow_succ]; ring
        · simp [hm, hmd]
    rw [sum_congr rfl h0, sum_add_distrib, sum_neg_distrib, sum_ite_eq' (range (k + 1)) 0]
    simp
    ring
  rw [hsplit]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  by_cases hdk : n + 1 ≤ d
  ·
    have hf : (range (n + 1 + 1)).filter (· ≤ d) = range (n + 1 + 1) := by
      ext m; simp only [mem_filter, mem_range]; omega
    rw [hf, Int.alternating_sum_range_choose_of_ne (by omega)]
    norm_num
  · have hf : (range (n + 1 + 1)).filter (· ≤ d) = range (d + 1) := by
      ext m; simp only [mem_filter, mem_range]; omega
    rw [hf, Int.alternating_sum_range_choose_eq_choose, hd.neg_one_pow]
    have : (0 : ℤ) ≤ n.choose d := by positivity
    linarith
lemma trunc_sum_powerset {ι : Type*} (K : Finset ι) (d : ℕ) :
    ∑ T ∈ K.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d), (-1 : ℤ) ^ (T.card + 1) =
      ∑ m ∈ range (K.card + 1),
        (K.card.choose m : ℤ) * (if 0 < m ∧ m ≤ d then (-1 : ℤ) ^ (m + 1) else 0) := by
  rw [sum_filter]
  have : ∀ T ∈ K.powerset, (if T.Nonempty ∧ T.card ≤ d then (-1 : ℤ) ^ (T.card + 1) else 0) =
      (fun m => if 0 < m ∧ m ≤ d then (-1 : ℤ) ^ (m + 1) else 0) T.card := by
    intro T _
    simp only [card_pos]
  rw [sum_congr rfl this]
  exact (sum_powerset_apply_card
    (fun m => if 0 < m ∧ m ≤ d then (-1 : ℤ) ^ (m + 1) else 0)).trans (by simp only [nsmul_eq_mul])
theorem bonferroni_odd {ι α : Type*} [DecidableEq ι] [DecidableEq α] (P : Finset ι)
    (S : ι → Finset α) (d : ℕ) (hd : Odd d) :
    ((P.biUnion S).card : ℤ) ≤ ∑ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d),
      (-1 : ℤ) ^ (T.card + 1) * ((P.biUnion S).filter (fun x => ∀ i ∈ T, x ∈ S i)).card := by
  set U := P.biUnion S
  let K : α → Finset ι := fun x => P.filter (fun i => x ∈ S i)
  have hswap : ∑ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d),
      (-1 : ℤ) ^ (T.card + 1) * (U.filter (fun x => ∀ i ∈ T, x ∈ S i)).card =
      ∑ x ∈ U, ∑ T ∈ (K x).powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d),
        (-1 : ℤ) ^ (T.card + 1) := by
    have h1 : ∀ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d),
        (-1 : ℤ) ^ (T.card + 1) * (U.filter (fun x => ∀ i ∈ T, x ∈ S i)).card =
        ∑ x ∈ U, if (∀ i ∈ T, x ∈ S i) then (-1 : ℤ) ^ (T.card + 1) else 0 := by
      intro T _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext T
    simp only [mem_filter, mem_powerset, K]
    constructor
    · rintro ⟨⟨hTP, hne⟩, hx⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hTP hi, hx i hi⟩, hne⟩
    · rintro ⟨hTK, hne⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hTK hi)).1, hne⟩, fun i hi => (mem_filter.mp (hTK hi)).2⟩
  rw [hswap]
  have hcard : (U.card : ℤ) = ∑ x ∈ U, (1 : ℤ) := by simp
  rw [hcard]
  apply sum_le_sum
  intro x hx
  have hK : 1 ≤ (K x).card := by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hxi⟩⟩
  rw [trunc_sum_powerset]
  exact alt_trunc_ge_one _ d hK hd
noncomputable def altE (P : Finset ℕ) (v : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ T ∈ P.powerset.filter (fun T => T.card ≤ d), (-1 : ℝ) ^ T.card * ∏ p ∈ T, v p
lemma altE_empty (v : ℕ → ℝ) (d : ℕ) : altE ∅ v d = 1 := by
  unfold altE; rw [powerset_empty, filter_singleton, if_pos (by simp)]; simp
lemma altE_insert {a : ℕ} {P : Finset ℕ} (ha : a ∉ P) (v : ℕ → ℝ) (d : ℕ) :
    altE (insert a P) v d = altE P v d - (if d = 0 then 0 else v a * altE P v (d - 1)) := by
  unfold altE
  rw [sum_filter, sum_powerset_insert ha, ← sum_filter]
  congr 1
  have h1 : ∀ T ∈ P.powerset, (if (insert a T).card ≤ d then
      (-1 : ℝ) ^ (insert a T).card * ∏ p ∈ insert a T, v p else 0) =
      -(if d = 0 then 0 else v a * (if T.card ≤ d - 1 then (-1 : ℝ) ^ T.card * ∏ p ∈ T, v p else 0)) := by
    intro T hT
    have haT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
    rw [card_insert_of_notMem haT, prod_insert haT]
    by_cases hd : d = 0
    · simp [hd]
    · by_cases hc : T.card ≤ d - 1
      · rw [if_pos (by omega), if_neg hd, if_pos hc, pow_succ]; ring
      · rw [if_neg (by omega), if_neg hd, if_neg hc]; ring
  rw [sum_congr rfl h1, sum_neg_distrib]
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, if_false, ← mul_sum, sum_filter]
theorem altE_sandwich (v : ℕ → ℝ) : ∀ (P : Finset ℕ), (∀ p ∈ P, 0 ≤ v p ∧ v p ≤ 1) →
    ∀ d, (Even d → ∏ p ∈ P, (1 - v p) ≤ altE P v d) ∧ (Odd d → altE P v d ≤ ∏ p ∈ P, (1 - v p)) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ d
    simp only [altE_empty, prod_empty]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  | insert a P ha ih =>
    intro hv d
    have hvP : ∀ p ∈ P, 0 ≤ v p ∧ v p ≤ 1 := fun p hp => hv p (mem_insert_of_mem hp)
    have hva := hv a (mem_insert_self a P)
    have hpos : 0 ≤ ∏ p ∈ P, (1 - v p) :=
      prod_nonneg (fun p hp => by linarith [(hvP p hp).2])
    rw [altE_insert ha, prod_insert ha]
    rcases Nat.even_or_odd d with he | ho
    · refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_odd_iff_even.mpr he)⟩
      by_cases hd0 : d = 0
      · rw [if_pos hd0]
        have := (ih hvP d).1 he
        nlinarith [hva.1]
      · rw [if_neg hd0]
        have h1 := (ih hvP d).1 he
        have h2 := (ih hvP (d - 1)).2 (by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
        nlinarith [hva.1]
    · refine ⟨fun h => absurd ho (Nat.not_odd_iff_even.mpr h), fun _ => ?_⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact absurd ho (by decide)
      rw [if_neg hd0]
      have h1 := (ih hvP d).2 ho
      have h2 := (ih hvP (d - 1)).1 (by rcases ho with ⟨k, hk⟩; exact ⟨k, by omega⟩)
      nlinarith [hva.1]
lemma altE_congr {P : Finset ℕ} {v w : ℕ → ℝ} (h : ∀ p ∈ P, v p = w p) (d : ℕ) :
    altE P v d = altE P w d := by
  unfold altE
  apply sum_congr rfl
  intro T hT
  rw [prod_congr rfl (fun p hp => h p (mem_powerset.mp (mem_filter.mp hT).1 hp))]
lemma altE_odd_anti_one {P : Finset ℕ} {a : ℕ} (haP : a ∈ P) {v w : ℕ → ℝ}
    (hvw : ∀ p ∈ P, p ≠ a → v p = w p) (hva : v a ≤ w a)
    (hv : ∀ p ∈ P, 0 ≤ v p ∧ v p ≤ 1) {d : ℕ} (hd : Odd d) :
    altE P w d ≤ altE P v d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact absurd hd (by decide)
  set P' := P.erase a
  have hP : P = insert a P' := (insert_erase haP).symm
  have ha' : a ∉ P' := notMem_erase a P
  rw [hP, altE_insert ha', altE_insert ha', if_neg hd0, if_neg hd0]
  have hcong : ∀ e, altE P' v e = altE P' w e :=
    fun e => altE_congr (fun p hp => hvw p (mem_of_mem_erase hp) (ne_of_mem_erase hp)) e
  rw [← hcong d, ← hcong (d - 1)]
  have hv' : ∀ p ∈ P', 0 ≤ v p ∧ v p ≤ 1 := fun p hp => hv p (mem_of_mem_erase hp)
  have h2 := (altE_sandwich v P' hv' (d - 1)).1 (by rcases hd with ⟨k, hk⟩; exact ⟨k, by omega⟩)
  have hpos : 0 ≤ ∏ p ∈ P', (1 - v p) := prod_nonneg (fun p hp => by linarith [(hv' p hp).2])
  nlinarith
theorem altE_odd_anti {P : Finset ℕ} {v w : ℕ → ℝ} (hvw : ∀ p ∈ P, v p ≤ w p)
    (hv : ∀ p ∈ P, 0 ≤ v p ∧ v p ≤ 1) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) {d : ℕ} (hd : Odd d) :
    altE P w d ≤ altE P v d := by
  classical
  let mix : Finset ℕ → ℕ → ℝ := fun Q p => if p ∈ Q then w p else v p
  have key : ∀ Q : Finset ℕ, Q ⊆ P → altE P (mix Q) d ≤ altE P v d := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => intro _; exact le_of_eq (altE_congr (fun p _ => by simp [mix]) d)
    | insert b Q hb ih =>
      intro hQP
      have hbP : b ∈ P := hQP (mem_insert_self b Q)
      refine le_trans ?_ (ih (fun p hp => hQP (mem_insert_of_mem hp)))
      apply altE_odd_anti_one hbP
      · intro p _ hpb; simp [mix, hpb]
      · simp [mix, hb]; exact hvw b hbP
      · intro p hp; simp only [mix]; split_ifs
        · exact hw p hp
        · exact hv p hp
      · exact hd
  have := key P subset_rfl
  rw [altE_congr (v := mix P) (w := w) (fun p hp => by simp [mix, hp]) d] at this
  exact this
end M848
end

section
namespace M848
open Finset
def sqrtCount (b c : ℕ) : ℕ := ((range b).filter (fun x => x * x % b = c % b)).card
theorem sqrtCount_mul_le {b₁ b₂ : ℕ} (h : Nat.Coprime b₁ b₂) (c : ℕ) :
    sqrtCount (b₁ * b₂) c ≤ sqrtCount b₁ c * sqrtCount b₂ c := by
  unfold sqrtCount
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x % b₁, x % b₂))
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hx
    have hb₁ : 0 < b₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    have hb₂ : 0 < b₂ := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    have hmod := hx.2
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_range]
    refine ⟨⟨Nat.mod_lt _ hb₁, ?_⟩, ⟨Nat.mod_lt _ hb₂, ?_⟩⟩
    · have : x * x % b₁ = c % b₁ := by
        have := congrArg (· % b₁) hmod
        simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right b₁ b₂)] using this
      rw [← Nat.mul_mod]; exact this
    · have : x * x % b₂ = c % b₂ := by
        have := congrArg (· % b₂) hmod
        simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left b₂ b₁)] using this
      rw [← Nat.mul_mod]; exact this
  · intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 : x ≡ y [MOD b₁] := hxy.1
    have h2 : x ≡ y [MOD b₂] := hxy.2
    have h12 : x ≡ y [MOD b₁ * b₂] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    unfold Nat.ModEq at h12
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h12
theorem sqrtCount_oddPrimePow_le {p e c : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hpc : ¬ p ∣ c) :
    sqrtCount (p ^ e) c ≤ 2 := by
  unfold sqrtCount
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero]
    calc ((range 1).filter (fun x => x * x % 1 = c % 1)).card ≤ (range 1).card := card_filter_le _ _
      _ ≤ 2 := by simp
  set P := p ^ e with hP
  set S := (range P).filter (fun x => x * x % P = c % P)
  by_cases hS : S = ∅
  · rw [hS]; simp
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hS
  have hPpos : 0 < P := pow_pos hp.pos e
  have hpP : p ∣ P := dvd_pow_self p he.ne'
  have hnd : ∀ z, z * z % P = c % P → ¬ p ∣ z := by
    intro z hz hpz
    apply hpc
    have h2 : (z * z) % P % p = c % P % p := by rw [hz]
    rw [Nat.mod_mod_of_dvd _ hpP, Nat.mod_mod_of_dvd _ hpP] at h2
    exact Nat.dvd_of_mod_eq_zero (h2 ▸ Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpz z))
  simp only [S, mem_filter, mem_range] at hx₀
  have hx0 := hnd x₀ hx₀.2
  have key : ∀ y ∈ S, y = x₀ ∨ y = P - x₀ := by
    intro y hy
    simp only [S, mem_filter, mem_range] at hy
    have hmod : y * y ≡ x₀ * x₀ [MOD P] := by unfold Nat.ModEq; rw [hx₀.2, hy.2]
    have hdvd : (P : ℤ) ∣ ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) := by
      have := (Nat.modEq_iff_dvd.mp hmod)
      push_cast at this
      have e1 : ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) = (x₀ : ℤ) * x₀ - y * y := by ring
      rw [e1]; exact this
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnot : ¬ ((p : ℤ) ∣ (x₀ : ℤ) - y ∧ (p : ℤ) ∣ (x₀ : ℤ) + y) := by
      rintro ⟨h1, h2⟩
      have h3 : (p : ℤ) ∣ 2 * (x₀ : ℤ) := by
        have := dvd_add h1 h2; rw [show (x₀ : ℤ) - y + (x₀ + y) = 2 * x₀ by ring] at this; exact this
      rcases hpZ.dvd_or_dvd h3 with h4 | h4
      · have : p ∣ 2 := by exact_mod_cast h4
        exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      · exact hx0 (by exact_mod_cast h4)
    have hPZ : (P : ℤ) = (p : ℤ) ^ e := by rw [hP]; push_cast; ring
    by_cases hu : (p : ℤ) ∣ (x₀ : ℤ) - y
    ·
      have hv : ¬ (p : ℤ) ∣ (x₀ : ℤ) + y := fun hv => hnot ⟨hu, hv⟩
      have hcop : IsCoprime ((p : ℤ) ^ e) ((x₀ : ℤ) + y) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr hv)
      have : (P : ℤ) ∣ (x₀ : ℤ) - y := by
        rw [hPZ] at hdvd ⊢; exact hcop.dvd_of_dvd_mul_right hdvd
      left
      have hlt : |(x₀ : ℤ) - y| < (P : ℤ) := by
        rw [abs_lt]; constructor <;> push_cast <;> omega
      have := Int.eq_zero_of_abs_lt_dvd this hlt
      omega
    ·
      have hcop : IsCoprime ((p : ℤ) ^ e) ((x₀ : ℤ) - y) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr hu)
      have h1 : (P : ℤ) ∣ (x₀ : ℤ) + y := by
        rw [hPZ] at hdvd ⊢; exact hcop.dvd_of_dvd_mul_left hdvd
      have h2 : P ∣ x₀ + y := by exact_mod_cast h1
      right
      obtain ⟨k, hk⟩ := h2
      have hx0pos : 0 < x₀ := Nat.pos_of_ne_zero (fun h => hx0 (h ▸ dvd_zero p))
      rcases k with _ | _ | k
      · omega
      · omega
      · nlinarith
  calc S.card ≤ ({x₀, P - x₀} : Finset ℕ).card := by
        apply card_le_card; intro y hy
        rcases key y hy with h | h <;> simp [h]
    _ ≤ 2 := card_le_two
lemma two_pow_sq_eq {e : ℕ} (he : 3 ≤ e) {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : (2 : ℤ) ^ e ∣ (x - y) * (x + y)) :
    (2 : ℤ) ^ (e - 1) ∣ x - y ∨ (2 : ℤ) ^ (e - 1) ∣ x + y := by
  obtain ⟨u, hu⟩ : (2 : ℤ) ∣ x - y := Int.dvd_of_emod_eq_zero (by omega)
  obtain ⟨v, hv⟩ : (2 : ℤ) ∣ x + y := Int.dvd_of_emod_eq_zero (by omega)
  have hsum : u + v = x := by linarith
  have h4 : (2 : ℤ) ^ e = 2 * 2 * 2 ^ (e - 2) := by
    conv_lhs => rw [show e = (e - 2) + 2 from by omega]
    rw [pow_add]; ring
  have hdvd : (2 : ℤ) ^ (e - 2) ∣ u * v := by
    rw [hu, hv, h4] at h
    have : (2 * 2 * 2 ^ (e - 2) : ℤ) ∣ 2 * 2 * (u * v) := by
      rw [show (2 : ℤ) * u * (2 * v) = 2 * 2 * (u * v) by ring] at h; exact h
    exact (mul_dvd_mul_iff_left (by norm_num : (2 * 2 : ℤ) ≠ 0)).mp this
  have hodd2 : ∀ w : ℤ, w % 2 = 1 → IsCoprime ((2 : ℤ) ^ (e - 2)) w := by
    intro w hw
    apply IsCoprime.pow_left
    exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr (by omega)
  have hpow : (2 : ℤ) ^ (e - 1) = 2 * 2 ^ (e - 2) := by
    rw [← pow_succ']; congr 1; omega
  rcases Int.emod_two_eq_zero_or_one u with hu0 | hu1
  ·
    have hv1 : v % 2 = 1 := by omega
    have := (hodd2 v hv1).dvd_of_dvd_mul_right hdvd
    left; rw [hu, hpow]; exact mul_dvd_mul_left 2 this
  ·
    have := (hodd2 u hu1).dvd_of_dvd_mul_left hdvd
    right; rw [hv, hpow]; exact mul_dvd_mul_left 2 this
theorem sqrtCount_twoPow_le {e c : ℕ} (hc : c % 2 = 1) : sqrtCount (2 ^ e) c ≤ 4 := by
  unfold sqrtCount
  rcases Nat.lt_or_ge e 3 with he | he
  · calc ((range (2 ^ e)).filter (fun x => x * x % 2 ^ e = c % 2 ^ e)).card ≤ (range (2 ^ e)).card :=
          card_filter_le _ _
      _ = 2 ^ e := card_range _
      _ ≤ 4 := by interval_cases e <;> norm_num
  set P := 2 ^ e with hP
  set Q := 2 ^ (e - 1) with hQ
  have hPQ : P = 2 * Q := by rw [hP, hQ, ← pow_succ']; congr 1; omega
  have hQpos : 0 < Q := pow_pos (by norm_num) _
  set S := (range P).filter (fun x => x * x % P = c % P)
  by_cases hS : S = ∅
  · rw [hS]; simp
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hS
  have h2P : 2 ∣ P := by rw [hPQ]; exact dvd_mul_right 2 Q
  have hoddsol : ∀ z, z * z % P = c % P → z % 2 = 1 := by
    intro z hz
    have h2 : (z * z) % P % 2 = c % P % 2 := by rw [hz]
    rw [Nat.mod_mod_of_dvd _ h2P, Nat.mod_mod_of_dvd _ h2P, hc] at h2
    rcases Nat.mod_two_eq_zero_or_one z with h | h
    · rw [Nat.mul_mod, h] at h2; simp at h2
    · exact h
  simp only [S, mem_filter, mem_range] at hx₀
  have hx0o := hoddsol x₀ hx₀.2
  have key : ∀ y ∈ S, y % Q = x₀ % Q ∨ (y + x₀) % Q = 0 := by
    intro y hy
    simp only [S, mem_filter, mem_range] at hy
    have hyo := hoddsol y hy.2
    have hmod : y * y ≡ x₀ * x₀ [MOD P] := by unfold Nat.ModEq; rw [hx₀.2, hy.2]
    have hdvd : ((2 : ℤ) ^ e) ∣ ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) := by
      have := (Nat.modEq_iff_dvd.mp hmod)
      rw [hP] at this; push_cast at this
      have e1 : ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) = (x₀ : ℤ) * x₀ - y * y := by ring
      rw [e1]; exact this
    have hQZ : ((Q : ℕ) : ℤ) = (2 : ℤ) ^ (e - 1) := by rw [hQ]; push_cast; ring
    rcases two_pow_sq_eq he (by omega) (by omega) hdvd with h1 | h1
    · left
      have : ((Q : ℕ) : ℤ) ∣ (x₀ : ℤ) - y := by rw [hQZ]; exact h1
      exact (Nat.modEq_iff_dvd).mpr this
    · right
      have : ((Q : ℕ) : ℤ) ∣ (x₀ : ℤ) + y := by rw [hQZ]; exact h1
      have h2 : Q ∣ y + x₀ := by
        have : ((Q : ℕ) : ℤ) ∣ ((y + x₀ : ℕ) : ℤ) := by push_cast; rwa [add_comm]
        exact_mod_cast this
      exact Nat.mod_eq_zero_of_dvd h2
  set r₁ := x₀ % Q
  set r₂ := (Q - x₀ % Q) % Q
  calc S.card ≤ ({r₁, r₁ + Q, r₂, r₂ + Q} : Finset ℕ).card := by
        apply card_le_card
        intro y hy
        have hyP : y < P := by simp only [S, mem_filter, mem_range] at hy; exact hy.1
        have hr1 : r₁ < Q := Nat.mod_lt _ hQpos
        rcases key y hy with h | h
        ·
          have : y = r₁ ∨ y = r₁ + Q := by
            have := Nat.div_add_mod y Q
            have hq : y / Q < 2 := by rw [Nat.div_lt_iff_lt_mul hQpos]; omega
            interval_cases hyq : y / Q <;> omega
          rcases this with h' | h' <;> simp [h']
        ·
          have hy2 : y % Q = r₂ := by
            have ha : y % Q < Q := Nat.mod_lt _ hQpos
            have hb : x₀ % Q < Q := Nat.mod_lt _ hQpos
            rw [Nat.add_mod] at h
            have hdm := Nat.div_add_mod (y % Q + x₀ % Q) Q
            rw [h] at hdm
            have hq : (y % Q + x₀ % Q) / Q < 2 := by rw [Nat.div_lt_iff_lt_mul hQpos]; omega
            simp only [r₂]
            interval_cases hq' : (y % Q + x₀ % Q) / Q
            ·
              have h0 : x₀ % Q = 0 := by omega
              have h0' : y % Q = 0 := by omega
              rw [h0, h0', Nat.sub_zero, Nat.mod_self]
            ·
              rcases Nat.eq_zero_or_pos (x₀ % Q) with h0 | h0
              · rw [h0, Nat.sub_zero, Nat.mod_self]; omega
              · rw [Nat.mod_eq_of_lt (show Q - x₀ % Q < Q by omega)]; omega
          have : y = r₂ ∨ y = r₂ + Q := by
            have := Nat.div_add_mod y Q
            have hq : y / Q < 2 := by rw [Nat.div_lt_iff_lt_mul hQpos]; omega
            interval_cases hyq : y / Q <;> omega
          rcases this with h' | h' <;> simp [h']
    _ ≤ 4 := by
        calc ({r₁, r₁ + Q, r₂, r₂ + Q} : Finset ℕ).card
            ≤ ({r₁ + Q, r₂, r₂ + Q} : Finset ℕ).card + 1 := card_insert_le _ _
          _ ≤ (({r₂, r₂ + Q} : Finset ℕ).card + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ ≤ ((({r₂ + Q} : Finset ℕ).card + 1) + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ = 4 := by simp
lemma sqrtCount_two_le {c : ℕ} (hc : c % 2 = 1) : sqrtCount (2 ^ 1) c ≤ 1 := by
  unfold sqrtCount; rw [pow_one, hc]; decide
lemma sqrtCount_four_le {c : ℕ} (hc : c % 2 = 1) : sqrtCount (2 ^ 2) c ≤ 2 := by
  unfold sqrtCount
  have : c % 4 = 1 ∨ c % 4 = 3 := by omega
  norm_num
  rcases this with h | h <;> rw [h] <;> decide
def oddOmega (b : ℕ) : ℕ := (b.primeFactors.filter (· ≠ 2)).card
def twoFactor (b : ℕ) : ℕ := if 8 ∣ b then 4 else if 4 ∣ b then 2 else 1
def rhoBound (b : ℕ) : ℕ := twoFactor b * 2 ^ oddOmega b
lemma oddOmega_mul {a b : ℕ} (h : Nat.Coprime a b) : oddOmega (a * b) = oddOmega a + oddOmega b := by
  unfold oddOmega
  rw [Nat.Coprime.primeFactors_mul h, filter_union]
  exact card_union_of_disjoint (disjoint_filter_filter h.disjoint_primeFactors)
lemma twoFactor_mul {a b : ℕ} (h : Nat.Coprime a b) : twoFactor a * twoFactor b = twoFactor (a * b) := by
  have h2 : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨ha, hb⟩
    have := Nat.Coprime.coprime_dvd_left ha (Nat.Coprime.coprime_dvd_right hb h)
    norm_num at this
  have key : ∀ x y : ℕ, ¬ 2 ∣ x → twoFactor x * twoFactor y = twoFactor (x * y) := by
    intro x y hx
    have hx8 : ¬ 8 ∣ x := fun h8 => hx (dvd_trans (by norm_num) h8)
    have hx4 : ¬ 4 ∣ x := fun h4 => hx (dvd_trans (by norm_num) h4)
    have c8 : Nat.Coprime 8 x := Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hx)
    have c4 : Nat.Coprime 4 x := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hx)
    have e8 : 8 ∣ x * y ↔ 8 ∣ y := ⟨fun h => c8.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h x⟩
    have e4 : 4 ∣ x * y ↔ 4 ∣ y := ⟨fun h => c4.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h x⟩
    unfold twoFactor
    simp only [hx8, hx4, ite_false, one_mul, e8, e4]
  by_cases ha : 2 ∣ a
  · have hb : ¬ 2 ∣ b := fun hb => h2 ⟨ha, hb⟩
    rw [mul_comm, mul_comm a b]; exact key b a hb
  · exact key a b ha
lemma rhoBound_mul {a b : ℕ} (h : Nat.Coprime a b) : rhoBound a * rhoBound b = rhoBound (a * b) := by
  unfold rhoBound
  rw [oddOmega_mul h, pow_add, ← twoFactor_mul h]; ring
theorem sqrtCount_le_rhoBound : ∀ b c, Nat.Coprime c b → sqrtCount b c ≤ rhoBound b := by
  intro b
  induction b using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro c hc
    rcases eq_or_ne p 2 with rfl | hp2
    · have hodd : c % 2 = 1 := by
        have : Nat.Coprime c 2 := Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 hn.ne') hc
        rcases Nat.mod_two_eq_zero_or_one c with h | h
        · exact absurd (Nat.dvd_of_mod_eq_zero h) (by
            intro h2; have := Nat.Coprime.coprime_dvd_left h2 this; norm_num at this)
        · exact h
      have hω : oddOmega (2 ^ n) = 0 := by
        unfold oddOmega; rw [Nat.primeFactors_prime_pow hn.ne' Nat.prime_two]; simp
      unfold rhoBound; rw [hω, pow_zero, mul_one]
      rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h1 | h2 | h3
      · subst h1; calc sqrtCount (2 ^ 1) c ≤ 1 := sqrtCount_two_le hodd
          _ = twoFactor (2 ^ 1) := by decide
      · subst h2; calc sqrtCount (2 ^ 2) c ≤ 2 := sqrtCount_four_le hodd
          _ = twoFactor (2 ^ 2) := by decide
      · calc sqrtCount (2 ^ n) c ≤ 4 := sqrtCount_twoPow_le hodd
          _ = twoFactor (2 ^ n) := by
            unfold twoFactor
            have : 8 ∣ 2 ^ n := by
              have : (8 : ℕ) = 2 ^ 3 := by norm_num
              rw [this]; exact Nat.pow_dvd_pow 2 h3
            simp [this]
    · have hpc : ¬ p ∣ c := by
        intro h
        have : p ∣ Nat.gcd c (p ^ n) := Nat.dvd_gcd h (dvd_pow_self p hn.ne')
        rw [hc] at this
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      calc sqrtCount (p ^ n) c ≤ 2 := sqrtCount_oddPrimePow_le hp hp2 hpc
        _ = rhoBound (p ^ n) := by
          unfold rhoBound oddOmega
          rw [Nat.primeFactors_prime_pow hn.ne' hp]
          have h2 : ¬ 2 ∣ p ^ n := by
            intro h
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)
            exact hp2 this.symm
          have h8 : ¬ 8 ∣ p ^ n := fun h8 => h2 (dvd_trans (by norm_num) h8)
          have h4 : ¬ 4 ∣ p ^ n := fun h4 => h2 (dvd_trans (by norm_num) h4)
          simp [twoFactor, h8, h4, Finset.filter_singleton, hp2]
  | zero => intro c _; simp [sqrtCount]
  | one =>
    intro c _
    unfold sqrtCount rhoBound oddOmega twoFactor
    calc ((range 1).filter (fun x => x * x % 1 = c % 1)).card ≤ (range 1).card := card_filter_le _ _
      _ = 1 := by simp
      _ ≤ _ := by simp
  | coprime a b ha hb hab iha ihb =>
    intro c hc
    calc sqrtCount (a * b) c ≤ sqrtCount a c * sqrtCount b c := sqrtCount_mul_le hab c
      _ ≤ rhoBound a * rhoBound b := Nat.mul_le_mul
          (iha c (Nat.Coprime.coprime_mul_right_right hc)) (ihb c (Nat.Coprime.coprime_mul_left_right hc))
      _ = rhoBound (a * b) := rhoBound_mul hab
end M848
end

section
namespace M848
open Finset
set_option maxRecDepth 20000 in
set_option maxRecDepth 20000 in
def oddPF (b : ℕ) : Finset ℕ := b.primeFactors.filter (· ≠ 2)
lemma oddOmega_eq (b : ℕ) : oddOmega b = (oddPF b).card := rfl
lemma oddPF_prime {b p : ℕ} (hp : p ∈ oddPF b) : p.Prime ∧ p ≠ 2 := by
  unfold oddPF at hp
  rw [mem_filter, Nat.mem_primeFactors] at hp
  exact ⟨hp.1.1, hp.2⟩
lemma prod_oddPF_dvd (b : ℕ) : (∏ p ∈ oddPF b, p) ∣ b :=
  dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) (Nat.prod_primeFactors_dvd b)
lemma coprime_two_prod_oddPF (b : ℕ) (n : ℕ) : Nat.Coprime (2 ^ n) (∏ p ∈ oddPF b, p) := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  have := oddPF_prime hp
  exact (Nat.coprime_primes Nat.prime_two this.1).mpr (Ne.symm this.2)
end M848
end

section
namespace M848
open Finset Real
lemma sum_inv_sqrt_le (M : ℕ) : ∑ m ∈ Icc 1 M, (1 / √(m : ℝ)) ≤ 2 * √(M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hM : (0 : ℝ) ≤ M := by positivity
    have key : 1 / √((M + 1 : ℕ) : ℝ) ≤ 2 * √((M + 1 : ℕ) : ℝ) - 2 * √(M : ℝ) := by
      push_cast
      have h1 : 0 < √((M : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_iff₀ h1]
      have hsq : √(M : ℝ) * √((M : ℝ) + 1) ≤ (M : ℝ) + 1 / 2 := by
        rw [← Real.sqrt_mul hM]
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      have e1 : √((M : ℝ) + 1) * √((M : ℝ) + 1) = (M : ℝ) + 1 := Real.mul_self_sqrt (by linarith)
      nlinarith
    linarith
def exSet (N b Y : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun a => ∃ p ∈ Icc (Y + 1) (N * b + 1), p * p ∣ a * b + 1)
def rootSet (b m : ℕ) : Finset ℕ := (range b).filter (fun s => s * s * m % b = 1 % b)
lemma card_rootSet_le (b m : ℕ) : (rootSet b m).card ≤ rhoBound b := by
  by_cases hR : rootSet b m = ∅
  · rw [hR]; simp
  obtain ⟨s₀, hs₀⟩ := nonempty_iff_ne_empty.mpr hR
  simp only [rootSet, mem_filter, mem_range] at hs₀
  have hcop : Nat.Coprime (s₀ * s₀ * m) b := by
    have : s₀ * s₀ * m ≡ 1 [MOD b] := hs₀.2
    have h := Nat.ModEq.gcd_eq this
    rw [Nat.gcd_one_left] at h
    exact h
  have hm : Nat.Coprime m b := Nat.Coprime.coprime_mul_left hcop
  have hs : Nat.Coprime (s₀ * s₀) b := Nat.Coprime.coprime_mul_right hcop
  calc (rootSet b m).card ≤ sqrtCount b (s₀ * s₀) := by
        apply card_le_card
        intro x hx
        simp only [rootSet, mem_filter, mem_range] at hx
        simp only [mem_filter, mem_range]
        refine ⟨hx.1, ?_⟩
        have h1 : x * x * m ≡ s₀ * s₀ * m [MOD b] := by
          unfold Nat.ModEq; rw [hx.2, hs₀.2]
        have h2 : x * x ≡ s₀ * s₀ [MOD b] :=
          Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hm) h1
        exact h2
    _ ≤ rhoBound b := sqrtCount_le_rhoBound b _ hs
end M848
end

section
namespace M848
open Finset
theorem pell_growth {m x₁ y₁ x₂ y₂ : ℕ} (h₁ : x₁ ^ 2 + 1 = m * y₁ ^ 2)
    (h₂ : x₂ ^ 2 + 1 = m * y₂ ^ 2) (hlt : x₁ < x₂) : 3 * x₁ ≤ x₂ := by
  have H₁ : (x₁ : ℤ) ^ 2 + 1 = m * (y₁ : ℤ) ^ 2 := by exact_mod_cast h₁
  have H₂ : (x₂ : ℤ) ^ 2 + 1 = m * (y₂ : ℤ) ^ 2 := by exact_mod_cast h₂
  have hlt' : (x₁ : ℤ) < x₂ := by exact_mod_cast hlt
  have hx₁ : (0 : ℤ) ≤ x₁ := by positivity
  have hx₂ : (0 : ℤ) ≤ x₂ := by positivity
  have hy₁ : (0 : ℤ) ≤ y₁ := by positivity
  have hy₂ : (0 : ℤ) ≤ y₂ := by positivity
  have hm : (0 : ℤ) ≤ m := by positivity
  set a : ℤ := m * y₁ * y₂ - x₁ * x₂ with ha
  set c : ℤ := x₂ * y₁ - x₁ * y₂ with hc
  have hnorm : a ^ 2 - m * c ^ 2 = 1 := by
    rw [ha, hc]; linear_combination ((x₂ : ℤ) ^ 2 - m * (y₂ : ℤ) ^ 2) * H₁ - H₂
  have hx₂eq : (x₂ : ℤ) = a * x₁ + m * c * y₁ := by
    rw [ha, hc]; linear_combination (x₂ : ℤ) * H₁
  have hsq : ((x₁ : ℤ) * y₂) ^ 2 < ((x₂ : ℤ) * y₁) ^ 2 := by
    have hyy : (y₁ : ℤ) ^ 2 < (y₂ : ℤ) ^ 2 := by nlinarith
    have : ((x₂ : ℤ) * y₁) ^ 2 - ((x₁ : ℤ) * y₂) ^ 2 = (y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 := by
      linear_combination (y₁ : ℤ) ^ 2 * H₂ - (y₂ : ℤ) ^ 2 * H₁
    linarith
  have hc1 : 1 ≤ c := by
    have : (x₁ : ℤ) * y₂ < x₂ * y₁ :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    rw [hc]; linarith
  have ha1 : 1 ≤ a := by
    have hsq' : ((x₁ : ℤ) * x₂) ^ 2 < ((m : ℤ) * y₁ * y₂) ^ 2 := by
      have : ((m : ℤ) * y₁ * y₂) ^ 2 = ((x₁ : ℤ) ^ 2 + 1) * ((x₂ : ℤ) ^ 2 + 1) := by
        rw [H₁, H₂]; ring
      rw [this]; nlinarith [sq_nonneg ((x₁ : ℤ)), sq_nonneg ((x₂ : ℤ))]
    have : (x₁ : ℤ) * x₂ < m * y₁ * y₂ := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq'
    rw [ha]; linarith
  have hm1 : (1 : ℤ) ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp at h₁
    · exact_mod_cast hpos
  have ha2 : 2 ≤ a := by
    by_contra hlt2
    have : a = 1 := by omega
    rw [this] at hnorm
    nlinarith
  have hmy : (x₁ : ℤ) ≤ m * y₁ := by
    have : ((x₁ : ℤ)) ^ 2 < ((m : ℤ) * y₁) ^ 2 := by
      have : (m : ℤ) * y₁ ^ 2 ≤ (m * y₁) ^ 2 := by nlinarith
      nlinarith
    exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) this).le
  have : (3 : ℤ) * x₁ ≤ x₂ := by
    rw [hx₂eq]; nlinarith
  exact_mod_cast this
end M848
end

section
namespace M848
open Finset
def witRoots (b p : ℕ) : Finset ℕ := (range (p * p)).filter (fun r => p * p ∣ r * b + 1)
def sqRoots (p : ℕ) : Finset ℕ := (range (p * p)).filter (fun r => p * p ∣ r * r + 1)
lemma witRoots_sub (b p : ℕ) : witRoots b p ⊆ range (p * p) := filter_subset _ _
lemma sqRoots_sub (p : ℕ) : sqRoots p ⊆ range (p * p) := filter_subset _ _
lemma mod_mem_witRoots {b p : ℕ} (hp : 0 < p) (a : ℕ) :
    a % (p * p) ∈ witRoots b p ↔ p * p ∣ a * b + 1 := by
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have hmod : (a % (p * p)) * b + 1 ≡ a * b + 1 [MOD p * p] :=
    Nat.ModEq.add_right 1 (Nat.ModEq.mul_right b (Nat.mod_modEq a _))
  simp only [witRoots, mem_filter, mem_range, Nat.mod_lt a hpp, true_and]
  exact (Nat.ModEq.dvd_iff hmod dvd_rfl)
lemma mod_mem_sqRoots {p : ℕ} (hp : 0 < p) (a : ℕ) :
    a % (p * p) ∈ sqRoots p ↔ p * p ∣ a * a + 1 := by
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have hmod : (a % (p * p)) * (a % (p * p)) + 1 ≡ a * a + 1 [MOD p * p] :=
    Nat.ModEq.add_right 1 (Nat.ModEq.mul (Nat.mod_modEq a _) (Nat.mod_modEq a _))
  simp only [sqRoots, mem_filter, mem_range, Nat.mod_lt a hpp, true_and]
  exact (Nat.ModEq.dvd_iff hmod dvd_rfl)
lemma card_witRoots_le {b p : ℕ} (hp : p.Prime) : (witRoots b p).card ≤ 1 := by
  by_cases hpb : p ∣ b
  · have : witRoots b p = ∅ := by
      rw [witRoots, filter_eq_empty_iff]
      intro r _; exact not_sq_dvd_of_dvd hp hpb
    rw [this]; simp
  · obtain ⟨c, -, hc⟩ := prime_sq_dvd_mul_add_one_iff hp hpb
    rw [card_le_one]
    intro r hr r' hr'
    simp only [witRoots, mem_filter, mem_range] at hr hr'
    have h1 := (hc r).mp hr.2
    have h2 := (hc r').mp hr'.2
    rw [Nat.mod_eq_of_lt hr.1] at h1
    rw [Nat.mod_eq_of_lt hr'.1] at h2
    omega
lemma card_sqRoots_le {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : (sqRoots p).card ≤ 2 := by
  have hpp : 1 ≤ p * p := Nat.mul_pos hp.pos hp.pos
  have hpc : ¬ p ∣ p * p - 1 := by
    intro h
    have h1 : p ∣ p * p - (p * p - 1) := Nat.dvd_sub (dvd_mul_right p p) h
    rw [Nat.sub_sub_self hpp] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have := sqrtCount_oddPrimePow_le (e := 2) hp hodd hpc
  unfold sqrtCount at this
  rw [pow_two] at this
  refine le_trans (card_le_card ?_) this
  intro r hr
  simp only [sqRoots, mem_filter, mem_range] at hr ⊢
  refine ⟨hr.1, ?_⟩
  rw [Nat.mod_eq_of_lt (Nat.sub_lt hpp one_pos)]
  obtain ⟨k, hk⟩ := hr.2
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h
    · rw [h0] at hk; omega
    · exact h
  have : r * r = (p * p) * (k - 1) + (p * p - 1) := by
    have : p * p * k = p * p * (k - 1) + p * p := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hk1)]
    omega
  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hpp one_pos)]
def IsU1 (p : ℕ) : Prop := p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p
instance : DecidablePred IsU1 := fun _ => inferInstanceAs (Decidable (_ ∧ _))
lemma prime_mod_four_of_sq_dvd {p x : ℕ} (hp : p.Prime) (h : p * p ∣ x * x + 1) : p % 4 = 1 := by
  have hdvd : p ∣ x * x + 1 := dvd_trans (dvd_mul_right p p) h
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : x * x % 4 = 0 ∨ x * x % 4 = 1 := by
      rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk <;> ring_nf <;> omega
    omega
  have h3 : p % 4 ≠ 3 := by
    have := Fact.mk hp
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (x : ZMod p))
    have : ((x * x + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at this
    linear_combination this
  rcases Nat.Prime.eq_two_or_odd hp with h2 | h2
  · exact absurd h2 hp2
  · omega
lemma isU1_of_sq_dvd {p x : ℕ} (hp : p.Prime) (h : p * p ∣ x * x + 1)
    (hx : x % 25 ≠ 7 ∧ x % 25 ≠ 18) : IsU1 p := by
  have h4 := prime_mod_four_of_sq_dvd hp h
  refine ⟨hp, h4, ?_⟩
  by_contra hlt
  push Not at hlt
  have hp5 : p = 5 := by
    interval_cases p <;> first | rfl | omega | (exfalso; norm_num at hp)
  subst hp5
  have h25 : (x * x + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h)
  have hx25 : (x * x + 1) % 25 = ((x % 25) * (x % 25) + 1) % 25 := by
    rw [Nat.add_mod, Nat.mul_mod]; conv_rhs => rw [Nat.add_mod]
  have : x % 25 < 25 := Nat.mod_lt _ (by norm_num)
  rw [hx25] at h25
  interval_cases hr : x % 25 <;> omega
def smallP (z : ℕ) (Q : ℕ → Prop) [DecidablePred Q] : Finset ℕ :=
  (range (z + 1)).filter (fun p => p.Prime ∧ Q p)
def midP (z w : ℕ) (Q : ℕ → Prop) [DecidablePred Q] : Finset ℕ :=
  (Ioc z w).filter (fun p => p.Prime ∧ Q p)
lemma coprime_sq_of_primes {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (h : p ≠ p') :
    Nat.Coprime (p * p) (p' * p') := by
  have := (Nat.coprime_primes hp hp').mpr h
  have h2 : Nat.Coprime (p * p) p' := Nat.coprime_mul_iff_left.mpr ⟨this, this⟩
  exact Nat.Coprime.mul_right h2 h2
def midSet (N b pc Y : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun a => ∃ p ≤ Y, p.Prime ∧ pc < p ∧ a % (p * p) ∈ witRoots b p)
lemma isU1_odd {p : ℕ} (h : IsU1 p) : p ≠ 2 := by have := h.2.1; omega
end M848
end

section
namespace M848
open Finset
lemma crt_class {m n a c : ℕ} (h : Nat.Coprime m n) (ha : a < m) (hc : c < n) :
    ∃ t < m * n, ∀ x, x % (m * n) = t ↔ x % m = a ∧ x % n = c := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h a c
  have hmn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  refine ⟨k % (m * n), Nat.mod_lt _ hmn, fun x => ?_⟩
  have e : x % (m * n) = k % (m * n) ↔ x ≡ k [MOD m] ∧ x ≡ k [MOD n] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h).symm
  rw [e]
  unfold Nat.ModEq at hk1 hk2 ⊢
  rw [hk1, hk2, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
lemma card_three_le {A X B C : Finset ℕ} (hX : X ⊆ A) (hB : B ⊆ A) (hC : C ⊆ A)
    (hXB : Disjoint X B) (hXC : Disjoint X C) (hBC : Disjoint B C) :
    X.card + B.card + C.card ≤ A.card := by
  rw [← card_union_of_disjoint hXB, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hXC, hBC⟩)]
  exact card_le_card (union_subset (union_subset hX hB) hC)
lemma sq_dvd_of_roots {p b c : ℕ} (h1 : p * p ∣ c * b + 1) (h2 : p * p ∣ c * c + 1) :
    p * p ∣ b * b + 1 := by
  have e1 := (ZMod.natCast_eq_zero_iff _ (p * p)).mpr h1
  have e2 := (ZMod.natCast_eq_zero_iff _ (p * p)).mpr h2
  apply (ZMod.natCast_eq_zero_iff _ (p * p)).mp
  push_cast at e1 e2 ⊢
  linear_combination ((b : ZMod (p * p)) * b) * e2 - ((c : ZMod (p * p)) * b - 1) * e1
lemma prod_one_sub_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 - 2 / ((p : ℝ) * p)) ≤ 1 := by
  apply Finset.prod_le_one
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  · intro p _; have : 0 ≤ 2 / ((p : ℝ) * p) := by positivity
    linarith
lemma coprime_25_sq {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) : Nat.Coprime 25 (p * p) :=
  coprime_sq_of_primes Nat.prime_five hp (Ne.symm h5)
def T25 : Finset ℕ := (range 25).filter (fun t => t ≠ 7 ∧ t ≠ 18)
lemma isU1_infinite : (Set.ofPred IsU1).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp, hap, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 4) (a + 13) (by norm_num)
  refine ⟨p, ?_, by omega⟩
  show IsU1 p
  unfold Nat.ModEq at hmod
  exact ⟨hp, by simpa using hmod, by omega⟩
noncomputable def u1 (j : ℕ) : ℕ := Nat.nth IsU1 j
lemma u1_isU1 (j : ℕ) : IsU1 (u1 j) := Nat.nth_mem_of_infinite isU1_infinite j
lemma u1_le_of_count {a k : ℕ} (ha : IsU1 a) (hk : k ≤ Nat.count IsU1 a) : u1 k ≤ a := by
  unfold u1
  calc Nat.nth IsU1 k ≤ Nat.nth IsU1 (Nat.count IsU1 a) := Nat.nth_monotone isU1_infinite hk
    _ = a := Nat.nth_count ha
theorem prefix_dom (g : ℕ → ℝ) (hg : ∀ p p', IsU1 p → IsU1 p' → p ≤ p' → g p' ≤ g p) :
    ∀ S : Finset ℕ, (∀ p ∈ S, IsU1 p) →
      ∑ p ∈ S, g p ≤ ∑ j ∈ range S.card, g (u1 j) ∧
        ∏ j ∈ range S.card, u1 j ≤ ∏ p ∈ S, p := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro hS
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ha : IsU1 a := hS a (mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih (fun p hp => hS p (mem_insert_of_mem hp))
    have hcount : s.card ≤ Nat.count IsU1 a := by
      rw [Nat.count_eq_card_filter_range]
      apply card_le_card
      intro x hx
      simp only [mem_filter, mem_range]
      exact ⟨hlt x hx, hS x (mem_insert_of_mem hx)⟩
    have hua := u1_le_of_count ha hcount
    rw [card_insert_of_notMem has, sum_insert has, prod_insert has, sum_range_succ,
      prod_range_succ]
    refine ⟨?_, ?_⟩
    · have := hg (u1 s.card) a (u1_isU1 _) ha hua
      linarith
    · calc (∏ j ∈ range s.card, u1 j) * u1 s.card ≤ (∏ p ∈ s, p) * a :=
            Nat.mul_le_mul ih2 hua
        _ = a * ∏ p ∈ s, p := mul_comm _ _
lemma prod_sq_dvd {n : ℕ} : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p * p ∣ n) →
    (∏ p ∈ S, p) * (∏ p ∈ S, p) ∣ n := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a s has ih =>
    intro hP hd
    rw [prod_insert has]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes (hP a (mem_insert_self a s)) (hP q (mem_insert_of_mem hq))).mpr
        (fun h => has (h ▸ hq)))
    have hcop2 : Nat.Coprime (a * a) ((∏ p ∈ s, p) * (∏ p ∈ s, p)) :=
      Nat.Coprime.mul_right (Nat.coprime_mul_iff_left.mpr ⟨hcop, hcop⟩)
        (Nat.coprime_mul_iff_left.mpr ⟨hcop, hcop⟩)
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 (hd a (mem_insert_self a s))
      (ih (fun p hp => hP p (mem_insert_of_mem hp)) (fun p hp => hd p (mem_insert_of_mem hp)))
    calc a * (∏ p ∈ s, p) * (a * ∏ p ∈ s, p) = a * a * ((∏ p ∈ s, p) * (∏ p ∈ s, p)) := by ring
      _ ∣ n := this
lemma smallP_odd_eq (z₂ : ℕ) (h5 : 5 ≤ z₂) :
    smallP z₂ (· ≠ 2) = insert 5 (smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5)) := by
  ext p
  simp only [smallP, mem_insert, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : p = 5
    · left; exact h
    · right; exact ⟨h1, h2, h3, h⟩
  · rintro (rfl | ⟨h1, h2, h3, -⟩)
    · exact ⟨by omega, Nat.prime_five, by norm_num⟩
    · exact ⟨h1, h2, h3⟩
end M848
end

section
namespace M848
open Finset
def GoodDom (D : Finset ℕ) (L μ : ℝ) (Qok : ℕ → Prop) : Prop :=
  ∀ Q r, 0 < Q → Qok Q → r < Q → |((D.filter (fun a => a % Q = r)).card : ℝ) - L / Q| ≤ μ
lemma GoodDom.mem_real {D : Finset ℕ} {L μ : ℝ} {Qok : ℕ → Prop} (hD : GoodDom D L μ Qok)
    {Q : ℕ} (hQ : 0 < Q) (hok : Qok Q) (E : Finset ℕ) (hE : ∀ r ∈ E, r < Q) :
    |((D.filter (fun a => a % Q ∈ E)).card : ℝ) - E.card * (L / Q)| ≤ E.card * μ := by
  have hsplit : (D.filter (fun a => a % Q ∈ E)).card =
      ∑ r ∈ E, (D.filter (fun a => a % Q = r)).card := by
    rw [← card_biUnion]
    · congr 1; ext a; simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨ha, hE'⟩; exact ⟨a % Q, hE', ha, rfl⟩
      · rintro ⟨r, hr, ha, rfl⟩; exact ⟨ha, hr⟩
    · intro r _ s _ hrs
      rw [Function.onFun, disjoint_left]
      intro a ha hb
      simp only [mem_filter] at ha hb
      exact hrs (ha.2.symm.trans hb.2)
  rw [hsplit]
  push_cast
  calc |∑ r ∈ E, (((D.filter (fun a => a % Q = r)).card : ℝ)) - E.card * (L / Q)|
      = |∑ r ∈ E, (((D.filter (fun a => a % Q = r)).card : ℝ) - L / Q)| := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ E, |(((D.filter (fun a => a % Q = r)).card : ℝ) - L / Q)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ E, μ := sum_le_sum (fun r hr => hD Q r hQ hok (hE r hr))
    _ = E.card * μ := by simp
lemma add_mod_eq_iff {b c Q r : ℕ} (hQ : 0 < Q) (hr : r < Q) :
    (b + c) % Q = r ↔ b % Q = (r + Q - c % Q) % Q := by
  have hu := Nat.mod_lt b hQ
  have hw := Nat.mod_lt c hQ
  rw [Nat.add_mod]
  set u := b % Q
  set w := c % Q
  have e1 : (u + w) % Q = if u + w < Q then u + w else u + w - Q := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : (r + Q - w) % Q = if r + Q - w < Q then r + Q - w else r - w := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [e1, e2]
  split_ifs <;> omega
theorem goodDom_Icc (m N : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N + 1) :
    GoodDom (Icc m N) ((N + 1 - m : ℕ) : ℝ) 1 (fun _ => True) := by
  intro Q r hQ _ hr
  set L := N + 1 - m
  set c := m - 1
  set r' := (r + Q - c % Q) % Q
  have hr' : r' < Q := Nat.mod_lt _ hQ
  have hcard : ((Icc m N).filter (fun a => a % Q = r)).card =
      ((Icc 1 L).filter (fun b => b % Q = r')).card := by
    apply card_nbij' (fun a => a - c) (fun b => b + c)
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have : a - c + c = a := by omega
      rw [← (add_mod_eq_iff hQ hr), this]; exact ha.2
    · intro b hb
      simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at hb ⊢
      exact ⟨⟨by omega, by omega⟩, (add_mod_eq_iff hQ hr).mpr hb.2⟩
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha
      simp only; omega
    · intro b _; simp only; omega
  rw [hcard]
  exact card_mod_eq_real L Q r' hQ hr'
noncomputable def truncErr (P : Finset ℕ) (x : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d), ∏ p ∈ T, x p
lemma trunc_main_eq (P : Finset ℕ) (v : ℕ → ℝ) (d : ℕ) :
    ∑ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d), (-1 : ℝ) ^ (T.card + 1) * ∏ p ∈ T, v p =
      1 - altE P v d := by
  unfold altE
  have hsplit := sum_filter_add_sum_filter_not (P.powerset.filter (fun T => T.card ≤ d))
    (fun T => T.Nonempty) (fun T => (-1 : ℝ) ^ T.card * ∏ p ∈ T, v p)
  have hempty : (P.powerset.filter (fun T => T.card ≤ d)).filter (fun T => ¬ T.Nonempty) = {∅} := by
    ext T; simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    constructor
    · rintro ⟨-, rfl⟩; rfl
    · rintro rfl; exact ⟨⟨empty_subset _, by simp⟩, rfl⟩
  rw [hempty, sum_singleton, card_empty, pow_zero, prod_empty, mul_one, filter_filter] at hsplit
  have hset : (P.powerset.filter (fun T => T.card ≤ d ∧ T.Nonempty)) =
      P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d) := by
    apply filter_congr; intro T _; exact and_comm
  rw [hset] at hsplit
  rw [← hsplit]
  have : ∀ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d),
      (-1 : ℝ) ^ (T.card + 1) * ∏ p ∈ T, v p = -((-1 : ℝ) ^ T.card * ∏ p ∈ T, v p) := by
    intro T _; ring
  rw [sum_congr rfl this, sum_neg_distrib]; ring
theorem dom_bonf_le {D : Finset ℕ} {L μ : ℝ} {Qok : ℕ → Prop} (hD : GoodDom D L μ Qok)
    (q t : ℕ) (m : ℕ → ℕ) (Rs : ℕ → Finset ℕ) (P : Finset ℕ) (d : ℕ) (hd : Odd d)
    (hq : 0 < q) (ht : t < q)
    (hm : ∀ p ∈ P, 0 < m p) (hR : ∀ p ∈ P, ∀ r ∈ Rs p, r < m p)
    (hcopq : ∀ p ∈ P, Nat.Coprime q (m p))
    (hcop : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Nat.Coprime (m p) (m p'))
    (hok : ∀ T ⊆ P, Qok (bigMod q m T)) :
    ((D.filter (fun a => a % q = t ∧ ∃ p ∈ P, a % m p ∈ Rs p)).card : ℝ) ≤
      L / q * (1 - altE P (fun p => ((Rs p).card : ℝ) / m p) d) +
        μ * truncErr P (fun p => ((Rs p).card : ℝ)) d := by
  classical
  let S : ℕ → Finset ℕ := fun p => D.filter (fun a => a % q = t ∧ a % m p ∈ Rs p)
  have hunion : D.filter (fun a => a % q = t ∧ ∃ p ∈ P, a % m p ∈ Rs p) = P.biUnion S := by
    ext a; simp only [mem_filter, mem_biUnion, S]
    constructor
    · rintro ⟨ha, h1, p, hp, h2⟩; exact ⟨p, hp, ha, h1, h2⟩
    · rintro ⟨p, hp, ha, h1, h2⟩; exact ⟨ha, h1, p, hp, h2⟩
  have hB := bonferroni_odd P S d hd
  rw [← hunion] at hB
  set U := D.filter (fun a => a % q = t ∧ ∃ p ∈ P, a % m p ∈ Rs p)
  have hinter : ∀ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d),
      U.filter (fun x => ∀ i ∈ T, x ∈ S i) =
        D.filter (fun a => a % bigMod q m T ∈ resSet q t m Rs T) := by
    intro T hT
    simp only [mem_filter, mem_powerset] at hT
    obtain ⟨hTP, ⟨p0, hp0⟩, -⟩ := hT
    ext a
    simp only [U, S, mem_filter]
    rw [← cond_iff_resSet T hq (fun p hp => hm p (hTP hp))]
    constructor
    · rintro ⟨⟨ha, h1, -⟩, h⟩; exact ⟨ha, h1, fun p hp => (h p hp).2.2⟩
    · rintro ⟨ha, h1, h2⟩
      exact ⟨⟨ha, h1, p0, hTP hp0, h2 p0 hp0⟩, fun p hp => ⟨ha, h1, h2 p hp⟩⟩
  have hterm : ∀ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d),
      (-1 : ℝ) ^ (T.card + 1) * ((U.filter (fun x => ∀ i ∈ T, x ∈ S i)).card : ℝ) ≤
        (-1 : ℝ) ^ (T.card + 1) * (L / q * ∏ p ∈ T, ((Rs p).card : ℝ) / m p) +
          μ * ∏ p ∈ T, ((Rs p).card : ℝ) := by
    intro T hT
    have hTP := (mem_powerset.mp (mem_filter.mp hT).1)
    rw [hinter T hT]
    have hpos : 0 < bigMod q m T := Nat.mul_pos hq (prod_pos (fun p hp => hm p (hTP hp)))
    have hE : ∀ r ∈ resSet q t m Rs T, r < bigMod q m T := by
      intro r hr; simp only [resSet, mem_filter, mem_range] at hr; exact hr.1
    have hc := hD.mem_real hpos (hok T hTP) (resSet q t m Rs T) hE
    have hcard := card_resSet T hq ht (fun p hp => hm p (hTP hp)) (fun p hp => hR p (hTP hp))
      (fun p hp => hcopq p (hTP hp)) (fun p hp p' hp' => hcop p (hTP hp) p' (hTP hp'))
    rw [hcard] at hc
    have hbigR : ((bigMod q m T : ℕ) : ℝ) = (q : ℝ) * ∏ p ∈ T, (m p : ℝ) := by
      simp only [bigMod, Nat.cast_mul, Nat.cast_prod]
    have hmain : ((∏ p ∈ T, (Rs p).card : ℕ) : ℝ) * (L / ((bigMod q m T : ℕ) : ℝ)) =
        L / q * ∏ p ∈ T, ((Rs p).card : ℝ) / m p := by
      rw [hbigR, prod_div_distrib]; push_cast; ring
    rw [hmain] at hc
    push_cast at hc
    set X := ((D.filter (fun a => a % bigMod q m T ∈ resSet q t m Rs T)).card : ℝ)
    set M := L / q * ∏ p ∈ T, ((Rs p).card : ℝ) / m p
    set E := ∏ p ∈ T, ((Rs p).card : ℝ)
    have hsign : (-1 : ℝ) ^ (T.card + 1) * (X - M) ≤ |X - M| := by
      rcases neg_one_pow_eq_or ℝ (T.card + 1) with h | h <;> rw [h]
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    have : (-1 : ℝ) ^ (T.card + 1) * X = (-1 : ℝ) ^ (T.card + 1) * M + (-1 : ℝ) ^ (T.card + 1) * (X - M) := by
      ring
    rw [this]
    have hE' : E * μ = μ * E := mul_comm _ _
    linarith
  have hBR : (U.card : ℝ) ≤ ∑ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d),
      (-1 : ℝ) ^ (T.card + 1) * ((U.filter (fun x => ∀ i ∈ T, x ∈ S i)).card : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (rfl : ((U.card : ℤ)) = U.card)
    exact_mod_cast hB
  refine hBR.trans ((sum_le_sum hterm).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, truncErr]
  congr 1
  have h1 : ∀ T ∈ P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d),
      (-1 : ℝ) ^ (T.card + 1) * (L / q * ∏ p ∈ T, ((Rs p).card : ℝ) / m p) =
        L / q * ((-1 : ℝ) ^ (T.card + 1) * ∏ p ∈ T, ((Rs p).card : ℝ) / m p) := by
    intro T _; ring
  rw [sum_congr rfl h1, ← mul_sum, trunc_main_eq]
lemma truncErr_mono (P : Finset ℕ) {x y : ℕ → ℝ} (h0 : ∀ p ∈ P, 0 ≤ x p) (hxy : ∀ p ∈ P, x p ≤ y p)
    (d : ℕ) : truncErr P x d ≤ truncErr P y d := by
  unfold truncErr
  apply sum_le_sum
  intro T hT
  have hTP := mem_powerset.mp (mem_filter.mp hT).1
  exact Finset.prod_le_prod (fun p hp => h0 p (hTP hp)) (fun p hp => hxy p (hTP hp))
lemma truncErr_nonneg (P : Finset ℕ) {x : ℕ → ℝ} (h0 : ∀ p ∈ P, 0 ≤ x p) (d : ℕ) :
    0 ≤ truncErr P x d := by
  unfold truncErr
  apply sum_nonneg
  intro T hT
  have hTP := mem_powerset.mp (mem_filter.mp hT).1
  exact prod_nonneg (fun p hp => h0 p (hTP hp))
lemma dom_single_le {D : Finset ℕ} {L μ : ℝ} {Qok : ℕ → Prop} (hD : GoodDom D L μ Qok)
    (q t p : ℕ) (R : Finset ℕ) (hq : 0 < q) (ht : t < q) (hp : 0 < p) (hR : R ⊆ range (p * p))
    (hcop : Nat.Coprime q p) (hok : Qok q) (hok' : Qok (q * (p * p))) :
    ((D.filter (fun a => a % q = t ∧ a % (p * p) ∈ R)).card : ℝ) ≤
      R.card * (L / q / (p * p)) + μ * R.card := by
  have h := dom_bonf_le hD q t (fun p => p * p) (fun _ => R) {p} 1 odd_one hq ht
    (by simp [hp.ne']) (fun p' hp' r hr => by
      rw [mem_singleton] at hp'; subst hp'; exact mem_range.mp (hR hr))
    (fun p' hp' => by rw [mem_singleton] at hp'; subst hp'; exact Nat.Coprime.mul_right hcop hcop)
    (fun p₁ h₁ p₂ h₂ hne => by rw [mem_singleton] at h₁ h₂; exact absurd (h₁.trans h₂.symm) hne)
    (fun T hT => by
      rcases subset_singleton_iff.mp hT with rfl | rfl
      · simpa [bigMod] using hok
      · simpa [bigMod] using hok')
  have hset : D.filter (fun a => a % q = t ∧ ∃ p' ∈ ({p} : Finset ℕ), a % (p' * p') ∈ R) =
      D.filter (fun a => a % q = t ∧ a % (p * p) ∈ R) := by
    apply filter_congr; intro a _; simp
  rw [hset] at h
  have hA : altE {p} (fun p' => (R.card : ℝ) / ((p' * p' : ℕ) : ℝ)) 1 =
      1 - (R.card : ℝ) / ((p * p : ℕ) : ℝ) := by
    rw [show ({p} : Finset ℕ) = insert p ∅ from rfl, altE_insert (notMem_empty p), altE_empty,
      altE_empty]; simp
  have hE : truncErr {p} (fun _ => (R.card : ℝ)) 1 = R.card := by
    unfold truncErr
    have hset : ({p} : Finset ℕ).powerset.filter (fun T => T.Nonempty ∧ T.card ≤ 1) = {{p}} := by
      ext T; simp only [mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨hT, hne, -⟩; exact (subset_singleton_iff.mp hT).resolve_left hne.ne_empty
      · rintro rfl; simp
    rw [hset]; simp
  rw [hA, hE] at h
  push_cast at h
  have : L / q * (1 - (1 - (R.card : ℝ) / (p * p))) = R.card * (L / q / (p * p)) := by ring
  linarith
theorem domSieve_le {D : Finset ℕ} {L μ : ℝ} {Qok : ℕ → Prop} (hD : GoodDom D L μ Qok)
    (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (q t z w c d : ℕ) (hd : Odd d) (Rs : ℕ → Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hq : 0 < q) (ht : t < q) (hc : c ≤ 4)
    (hRs : ∀ p, Rs p ⊆ range (p * p)) (hRc : ∀ p, p.Prime → Q p → (Rs p).card ≤ c)
    (hcop : ∀ p, p.Prime → Q p → Nat.Coprime q p)
    (hok : ∀ T ⊆ smallP z Q, Qok (bigMod q (fun p => p * p) T))
    (hokq : Qok q) (hokm : ∀ p ∈ midP z w Q, Qok (q * (p * p))) :
    ((D.filter (fun a => a % q = t ∧ ∃ p ≤ w, p.Prime ∧ Q p ∧ a % (p * p) ∈ Rs p)).card : ℝ) ≤
      L / q * (1 - altE (smallP z Q) (fun p => (c : ℝ) / (p * p)) d) +
        μ * truncErr (smallP z Q) (fun _ => (c : ℝ)) d +
        ∑ p ∈ midP z w Q, ((c : ℝ) * (L / q / (p * p)) + μ * c) := by
  classical
  set A := D.filter (fun a => a % q = t ∧ ∃ p ∈ smallP z Q, a % (p * p) ∈ Rs p)
  set B : ℕ → Finset ℕ := fun p => D.filter (fun a => a % q = t ∧ a % (p * p) ∈ Rs p)
  have hsub : D.filter (fun a => a % q = t ∧ ∃ p ≤ w, p.Prime ∧ Q p ∧ a % (p * p) ∈ Rs p) ⊆
      A ∪ (midP z w Q).biUnion B := by
    intro a ha
    simp only [mem_filter] at ha
    obtain ⟨ha1, hat, p, hpw, hp, hQ, hR⟩ := ha
    by_cases hpz : p ≤ z
    · apply mem_union_left
      simp only [A, mem_filter, smallP, mem_range]
      exact ⟨ha1, hat, p, ⟨by omega, hp, hQ⟩, hR⟩
    · apply mem_union_right
      simp only [mem_biUnion, B, mem_filter, midP, mem_Ioc]
      exact ⟨p, ⟨⟨by omega, hpw⟩, hp, hQ⟩, ha1, hat, hR⟩
  have hcard : ((D.filter (fun a => a % q = t ∧
      ∃ p ≤ w, p.Prime ∧ Q p ∧ a % (p * p) ∈ Rs p)).card : ℝ) ≤
      (A.card : ℝ) + ∑ p ∈ midP z w Q, ((B p).card : ℝ) := by
    have h1 := (card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := card_biUnion_le (s := midP z w Q) (t := B)
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  have hsmallP : ∀ p ∈ smallP z Q, p.Prime ∧ Q p := fun p hp => (mem_filter.mp hp).2
  have hA := dom_bonf_le hD q t (fun p => p * p) Rs (smallP z Q) d hd hq ht
    (fun p hp => Nat.mul_pos (hsmallP p hp).1.pos (hsmallP p hp).1.pos)
    (fun p _ r hr => mem_range.mp (hRs p hr))
    (fun p hp => Nat.Coprime.mul_right (hcop p (hsmallP p hp).1 (hsmallP p hp).2)
      (hcop p (hsmallP p hp).1 (hsmallP p hp).2))
    (fun p hp p' hp' hne => coprime_sq_of_primes (hsmallP p hp).1 (hsmallP p' hp').1 hne) hok
  have hv : ∀ p ∈ smallP z Q, (0 : ℝ) ≤ ((Rs p).card : ℝ) / ((p * p : ℕ) : ℝ) ∧
      ((Rs p).card : ℝ) / ((p * p : ℕ) : ℝ) ≤ (c : ℝ) / (p * p) := by
    intro p hp
    have hpp : (0 : ℝ) < p * p := by have := (hsmallP p hp).1.pos; positivity
    have hRp : ((Rs p).card : ℝ) ≤ c := by exact_mod_cast hRc p (hsmallP p hp).1 (hsmallP p hp).2
    push_cast
    exact ⟨by positivity, div_le_div_of_nonneg_right hRp hpp.le⟩
  have hw1 : ∀ p ∈ smallP z Q, (0 : ℝ) ≤ (c : ℝ) / (p * p) ∧ (c : ℝ) / (p * p) ≤ 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hsmallP p hp).1.two_le
    have : (c : ℝ) ≤ 4 := by exact_mod_cast hc
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; nlinarith
  have hanti := altE_odd_anti (P := smallP z Q) (v := fun p => ((Rs p).card : ℝ) / ((p * p : ℕ) : ℝ))
    (w := fun p => (c : ℝ) / (p * p)) (fun p hp => (hv p hp).2)
    (fun p hp => ⟨(hv p hp).1, (hv p hp).2.trans (hw1 p hp).2⟩) hw1 hd
  have herr := truncErr_mono (smallP z Q) (x := fun p => ((Rs p).card : ℝ)) (y := fun _ => (c : ℝ))
    (fun p _ => by positivity)
    (fun p hp => by exact_mod_cast hRc p (hsmallP p hp).1 (hsmallP p hp).2) d
  have hLq : 0 ≤ L / q := by positivity
  have hA' : (A.card : ℝ) ≤ L / q * (1 - altE (smallP z Q) (fun p => (c : ℝ) / (p * p)) d) +
      μ * truncErr (smallP z Q) (fun _ => (c : ℝ)) d := by
    have e1 : L / q * (1 - altE (smallP z Q) (fun p => ((Rs p).card : ℝ) / ((p * p : ℕ) : ℝ)) d) ≤
        L / q * (1 - altE (smallP z Q) (fun p => (c : ℝ) / (p * p)) d) :=
      mul_le_mul_of_nonneg_left (by linarith) hLq
    have e2 : μ * truncErr (smallP z Q) (fun p => ((Rs p).card : ℝ)) d ≤
        μ * truncErr (smallP z Q) (fun _ => (c : ℝ)) d := mul_le_mul_of_nonneg_left herr hμ
    have : (A.card : ℝ) ≤ L / q * (1 - altE (smallP z Q)
        (fun p => ((Rs p).card : ℝ) / ((p * p : ℕ) : ℝ)) d) +
        μ * truncErr (smallP z Q) (fun p => ((Rs p).card : ℝ)) d := hA
    linarith
  have hB : ∀ p ∈ midP z w Q, ((B p).card : ℝ) ≤ (c : ℝ) * (L / q / (p * p)) + μ * c := by
    intro p hp
    have hpQ := (mem_filter.mp hp).2
    have h := dom_single_le hD q t p (Rs p) hq ht hpQ.1.pos (hRs p) (hcop p hpQ.1 hpQ.2) hokq
      (hokm p hp)
    have hRp : ((Rs p).card : ℝ) ≤ c := by exact_mod_cast hRc p hpQ.1 hpQ.2
    have : (0 : ℝ) ≤ L / q / (p * p) := by positivity
    calc ((B p).card : ℝ) ≤ ((Rs p).card : ℝ) * (L / q / (p * p)) + μ * (Rs p).card := h
      _ ≤ _ := by gcongr
  have := sum_le_sum hB
  linarith
lemma odd_crt {Q : ℕ} (hQ : Odd Q) (e r : ℕ) (he : e < 2) (hr : r < Q) :
    ∃ s < 2 * Q, ∀ a, a % (2 * Q) = s ↔ a % 2 = e ∧ a % Q = r :=
  crt_class (Nat.coprime_two_left.mpr hQ) he hr
theorem goodDom_split (N b : ℕ) (hb : 1 ≤ b) (hbN : b ≤ N + 1) :
    GoodDom ((Icc 1 N).filter (fun a => a % 2 = 1 ∨ b ≤ a)) (((2 * N + 1 - b : ℕ) : ℝ) / 2) 2 Odd := by
  intro Q r hQ hQo hr
  obtain ⟨s1, hs1, hs1'⟩ := odd_crt hQo 1 r (by norm_num) hr
  obtain ⟨s0, hs0, hs0'⟩ := odd_crt hQo 0 r (by norm_num) hr
  have h2Q : 0 < 2 * Q := by omega
  have hsplit : ((Icc 1 N).filter (fun a => a % 2 = 1 ∨ b ≤ a)).filter (fun a => a % Q = r) =
      (Icc 1 N).filter (fun a => a % (2 * Q) = s1) ∪ (Icc b N).filter (fun a => a % (2 * Q) = s0) := by
    ext a
    simp only [mem_filter, mem_union, mem_Icc, hs1', hs0']
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · right; exact ⟨⟨by omega, h2⟩, h, h4⟩
      · left; exact ⟨⟨h1, h2⟩, h, h4⟩
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
      · exact ⟨⟨⟨h1, h2⟩, Or.inl h3⟩, h4⟩
      · exact ⟨⟨⟨by omega, h2⟩, Or.inr h1⟩, h4⟩
  have hdisj : Disjoint ((Icc 1 N).filter (fun a => a % (2 * Q) = s1))
      ((Icc b N).filter (fun a => a % (2 * Q) = s0)) := by
    rw [disjoint_left]; intro a ha hb'
    simp only [mem_filter, hs1', hs0'] at ha hb'
    omega
  rw [hsplit, card_union_of_disjoint hdisj]
  have e1 := card_mod_eq_real N (2 * Q) s1 h2Q hs1
  have e2 := goodDom_Icc b N hb hbN (2 * Q) s0 h2Q trivial hs0
  push_cast at e1 e2 ⊢
  have hL : (((2 * N + 1 - b : ℕ) : ℝ) / 2) / Q = (N : ℝ) / (2 * Q) + ((N + 1 - b : ℕ) : ℝ) / (2 * Q) := by
    have : ((2 * N + 1 - b : ℕ) : ℝ) = (N : ℝ) + ((N + 1 - b : ℕ) : ℝ) := by
      rw [show 2 * N + 1 - b = N + (N + 1 - b) by omega]; push_cast; ring
    rw [this]; field_simp
  rw [hL]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
end M848
end

section
namespace M848
open Finset
theorem pell_growth2 {m x₁ y₁ x₂ y₂ : ℕ} (h₁ : x₁ ^ 2 + 1 = m * y₁ ^ 2)
    (h₂ : x₂ ^ 2 + 1 = m * y₂ ^ 2) (hlt : x₁ < x₂) : 4 * m * x₁ ^ 2 ≤ x₂ ^ 2 := by
  have H₁ : (x₁ : ℤ) ^ 2 + 1 = m * (y₁ : ℤ) ^ 2 := by exact_mod_cast h₁
  have H₂ : (x₂ : ℤ) ^ 2 + 1 = m * (y₂ : ℤ) ^ 2 := by exact_mod_cast h₂
  have hlt' : (x₁ : ℤ) < x₂ := by exact_mod_cast hlt
  have hx₁ : (0 : ℤ) ≤ x₁ := by positivity
  have hy₁ : (0 : ℤ) ≤ y₁ := by positivity
  have hy₂ : (0 : ℤ) ≤ y₂ := by positivity
  have hm : (0 : ℤ) ≤ m := by positivity
  set a : ℤ := m * y₁ * y₂ - x₁ * x₂ with ha
  set c : ℤ := x₂ * y₁ - x₁ * y₂ with hc
  have hnorm : a ^ 2 - m * c ^ 2 = 1 := by
    rw [ha, hc]; linear_combination ((x₂ : ℤ) ^ 2 - m * (y₂ : ℤ) ^ 2) * H₁ - H₂
  have hx₂eq : (x₂ : ℤ) = a * x₁ + m * c * y₁ := by
    rw [ha, hc]; linear_combination (x₂ : ℤ) * H₁
  have hm0 : (0 : ℤ) < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at h₁
    · exact_mod_cast h0
  have hyy : (y₁ : ℤ) ^ 2 < (y₂ : ℤ) ^ 2 := by
    have : (m : ℤ) * y₁ ^ 2 < m * y₂ ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_left this hm0.le
  have hsq : ((x₁ : ℤ) * y₂) ^ 2 < ((x₂ : ℤ) * y₁) ^ 2 := by
    have : ((x₂ : ℤ) * y₁) ^ 2 - ((x₁ : ℤ) * y₂) ^ 2 = (y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 := by
      linear_combination (y₁ : ℤ) ^ 2 * H₂ - (y₂ : ℤ) ^ 2 * H₁
    linarith
  have hc1 : 1 ≤ c := by
    have hpos : (x₁ : ℤ) * y₂ < x₂ * y₁ :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    rw [hc]; linarith
  have ha2 : a ^ 2 = 1 + m * c ^ 2 := by linarith
  have hay : (x₁ : ℤ) ^ 2 < (a * y₁) ^ 2 := by
    have : (a * y₁) ^ 2 = (1 + m * c ^ 2) * y₁ ^ 2 := by rw [mul_pow, ha2]
    rw [this]
    have hc2 : (1 : ℤ) ≤ c ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 hm) (sq_nonneg (y₁ : ℤ))]
  have ha1 : 0 < a := by
    have hsq2 : ((m : ℤ) * y₁ * y₂) ^ 2 = ((x₁ : ℤ) ^ 2 + 1) * ((x₂ : ℤ) ^ 2 + 1) := by
      linear_combination (-(m : ℤ) * y₂ ^ 2) * H₁ - ((x₁ : ℤ) ^ 2 + 1) * H₂
    have hlt2 : ((x₁ : ℤ) * x₂) ^ 2 < ((m : ℤ) * y₁ * y₂) ^ 2 := by rw [hsq2]; nlinarith
    have h0 : (0 : ℤ) ≤ (m : ℤ) * y₁ * y₂ := by positivity
    have := lt_of_pow_lt_pow_left₀ 2 h0 hlt2
    rw [ha]; linarith
  have hx2 : (x₂ : ℤ) ^ 2 ≥ 4 * m * x₁ ^ 2 := by
    have hA : (0 : ℤ) ≤ a * x₁ := by positivity
    have hB : (0 : ℤ) ≤ m * c * y₁ := by positivity
    have hamgm : 4 * (a * x₁) * (m * c * y₁) ≤ (x₂ : ℤ) ^ 2 := by
      have hid : (a * x₁ + m * c * y₁) ^ 2 - 4 * (a * x₁) * (m * c * y₁) = (a * x₁ - m * c * y₁) ^ 2 := by
        ring
      rw [hx₂eq]; linarith [sq_nonneg (a * x₁ - m * c * y₁)]
    have hay0 : (0 : ℤ) ≤ a * y₁ := by positivity
    have hayx : (x₁ : ℤ) ≤ a * y₁ := (lt_of_pow_lt_pow_left₀ 2 hay0 hay).le
    have e1 : (x₁ : ℤ) * x₁ ≤ x₁ * (a * y₁) := mul_le_mul_of_nonneg_left hayx hx₁
    have e2 : (x₁ : ℤ) * (a * y₁) ≤ x₁ * (a * y₁) * c :=
      le_mul_of_one_le_right (mul_nonneg hx₁ hay0) hc1
    have e3 : 4 * (a * x₁) * (m * c * y₁) = 4 * m * (x₁ * (a * y₁) * c) := by ring
    have : 4 * (m : ℤ) * x₁ ^ 2 ≤ 4 * m * (x₁ * (a * y₁) * c) := by
      have h4m : (0 : ℤ) ≤ 4 * m := by positivity
      rw [sq]; exact mul_le_mul_of_nonneg_left (e1.trans e2) h4m
    linarith
  exact_mod_cast hx2
def chainCnt (G X₂ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, T => if T < X₂ then 0 else 1 + chainCnt G X₂ f (T / G)
theorem card_chain_le (G X₂ : ℕ) (hG : 2 ≤ G) (hX : 1 ≤ X₂) :
    ∀ f T (S : Finset ℕ), T < f → (∀ x ∈ S, X₂ ≤ x ^ 2 ∧ x ^ 2 ≤ T) →
      (∀ x ∈ S, ∀ x' ∈ S, x < x' → G * x ^ 2 ≤ x' ^ 2) → S.card ≤ chainCnt G X₂ f T := by
  intro f
  induction f with
  | zero => intro T S hT; omega
  | succ f ih =>
    intro T S hT hS hgr
    unfold chainCnt
    split_ifs with hTX
    ·
      apply Nat.le_of_eq
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx; have := hS x hx; omega
    ·
      set S' := S.filter (fun x => x ^ 2 ≤ T / G)
      have hone : (S.filter (fun x => T / G < x ^ 2)).card ≤ 1 := by
        rw [card_le_one]
        intro x hx x' hx'
        rw [mem_filter] at hx hx'
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have h1 := hgr x hx.1 x' hx'.1 hlt
          have h2 := (hS x' hx'.1).2
          have : T < G * x ^ 2 := by
            have := Nat.lt_mul_of_div_lt hx.2 (by omega : 0 < G); linarith
          omega
        · have h1 := hgr x' hx'.1 x hx.1 hlt
          have h2 := (hS x hx.1).2
          have : T < G * x' ^ 2 := by
            have := Nat.lt_mul_of_div_lt hx'.2 (by omega : 0 < G); linarith
          omega
      have hS'b : S'.card ≤ chainCnt G X₂ f (T / G) := by
        apply ih (T / G) S'
        · have : T / G < T ∨ T = 0 := by
            rcases Nat.eq_zero_or_pos T with h | h
            · right; exact h
            · left; exact Nat.div_lt_self h (by omega)
          omega
        · intro x hx; rw [mem_filter] at hx; exact ⟨(hS x hx.1).1, hx.2⟩
        · intro x hx x' hx' hlt
          exact hgr x (mem_filter.mp hx).1 x' (mem_filter.mp hx').1 hlt
      have hsplit := card_filter_add_card_filter_not (s := S) (fun x => x ^ 2 ≤ T / G)
      have hneg : (S.filter (fun x => ¬ x ^ 2 ≤ T / G)).card ≤ 1 := by
        have : S.filter (fun x => ¬ x ^ 2 ≤ T / G) = S.filter (fun x => T / G < x ^ 2) := by
          apply filter_congr; intro x _; omega
        rw [this]; exact hone
      calc S.card = S'.card + (S.filter (fun x => ¬ x ^ 2 ≤ T / G)).card := hsplit.symm
        _ ≤ chainCnt G X₂ f (T / G) + 1 := Nat.add_le_add hS'b hneg
        _ = 1 + chainCnt G X₂ f (T / G) := by ring
def admB (m : ℕ) : Bool :=
  (m % 8 == 1 || m % 8 == 2 || m % 8 == 5) && m % 3 != 0 && m % 7 != 0 && m % 11 != 0 &&
    m % 19 != 0 && m % 23 != 0
lemma sq_add_one_mod_k (n k : ℕ) (hk : 0 < k) : (n ^ 2 + 1) % k = ((n % k) ^ 2 + 1) % k := by
  rw [Nat.add_mod, Nat.pow_mod]; conv_rhs => rw [Nat.add_mod]
lemma sq_add_one_mod (n : ℕ) : (n ^ 2 + 1) % 4 ≠ 0 ∧ (n ^ 2 + 1) % 3 ≠ 0 ∧ (n ^ 2 + 1) % 7 ≠ 0 ∧
    (n ^ 2 + 1) % 11 ≠ 0 ∧ (n ^ 2 + 1) % 19 ≠ 0 ∧ (n ^ 2 + 1) % 23 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sq_add_one_mod_k n 4 (by norm_num)]
    have := Nat.mod_lt n (show 0 < 4 by norm_num); interval_cases (n % 4) <;> decide
  · rw [sq_add_one_mod_k n 3 (by norm_num)]
    have := Nat.mod_lt n (show 0 < 3 by norm_num); interval_cases (n % 3) <;> decide
  · rw [sq_add_one_mod_k n 7 (by norm_num)]
    have := Nat.mod_lt n (show 0 < 7 by norm_num); interval_cases (n % 7) <;> decide
  · rw [sq_add_one_mod_k n 11 (by norm_num)]
    have := Nat.mod_lt n (show 0 < 11 by norm_num); interval_cases (n % 11) <;> decide
  · rw [sq_add_one_mod_k n 19 (by norm_num)]
    have := Nat.mod_lt n (show 0 < 19 by norm_num); interval_cases (n % 19) <;> decide
  · rw [sq_add_one_mod_k n 23 (by norm_num)]
    have := Nat.mod_lt n (show 0 < 23 by norm_num); interval_cases (n % 23) <;> decide
lemma admB_of_eq {n p m : ℕ} (h : n ^ 2 + 1 = m * p ^ 2) : admB m = true := by
  obtain ⟨h4, h3, h7, h11, h19, h23⟩ := sq_add_one_mod n
  have hp : p % 2 = 1 := by
    by_contra hp
    have : p % 2 = 0 := by omega
    have h4' : 4 ∣ n ^ 2 + 1 := by
      rw [h]; obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero this
      exact ⟨m * k ^ 2, by rw [hk]; ring⟩
    exact h4 (Nat.mod_eq_zero_of_dvd h4')
  have hp8 : p ^ 2 % 8 = 1 := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rw [Nat.pow_mod]; rcases this with h | h | h | h <;> rw [h] <;> norm_num
  have hn8 : (n ^ 2 + 1) % 8 = 1 ∨ (n ^ 2 + 1) % 8 = 2 ∨ (n ^ 2 + 1) % 8 = 5 := by
    have hk : (n ^ 2 + 1) % 8 = ((n % 8) ^ 2 + 1) % 8 := by
      rw [Nat.add_mod, Nat.pow_mod]; conv_rhs => rw [Nat.add_mod]
    rw [hk]; have := Nat.mod_lt n (show 0 < 8 by norm_num)
    interval_cases (n % 8) <;> simp
  have hm8 : m % 8 = (n ^ 2 + 1) % 8 := by
    rw [h, Nat.mul_mod, hp8, mul_one, Nat.mod_mod]
  have hdiv : ∀ l, m % l = 0 → (n ^ 2 + 1) % l = 0 := by
    intro l hl; rw [h]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hl) _)
  unfold admB
  have e3 : m % 3 ≠ 0 := fun hz => h3 (hdiv 3 hz)
  have e7 : m % 7 ≠ 0 := fun hz => h7 (hdiv 7 hz)
  have e11 : m % 11 ≠ 0 := fun hz => h11 (hdiv 11 hz)
  have e19 : m % 19 ≠ 0 := fun hz => h19 (hdiv 19 hz)
  have e23 : m % 23 ≠ 0 := fun hz => h23 (hdiv 23 hz)
  rcases hn8 with h1 | h1 | h1 <;> rw [h1] at hm8 <;> simp [hm8, e3, e7, e11, e19, e23]
def pellTerm (N Y m : ℕ) : ℕ :=
  if admB m then chainCnt (max 9 (4 * m)) (m * (Y + 1) ^ 2 - 1) (N ^ 2 + 1) (N ^ 2) else 0
theorem pellWin_le (N Y : ℕ) (hY : 1 ≤ Y) :
    ((Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), p * p ∣ n ^ 2 + 1)).card ≤
      ∑ m ∈ Icc 1 ((N ^ 2 + 1) / (Y + 1) ^ 2), pellTerm N Y m := by
  classical
  set M := (N ^ 2 + 1) / (Y + 1) ^ 2
  let Sm : ℕ → Finset ℕ := fun m =>
    (Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), n ^ 2 + 1 = m * p ^ 2)
  have hcover : (Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), p * p ∣ n ^ 2 + 1) ⊆
      (Icc 1 M).biUnion Sm := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, p, ⟨hp1, hpN⟩, ⟨m, hm⟩⟩ := hn
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h
      · subst h0; simp at hm
      · exact h
    have hmM : m ≤ M := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have h1 : (Y + 1) ^ 2 ≤ p * p := by nlinarith
      have h2 : n ^ 2 + 1 ≤ N ^ 2 + 1 := by nlinarith
      calc m * (Y + 1) ^ 2 ≤ m * (p * p) := Nat.mul_le_mul_left _ h1
        _ = n ^ 2 + 1 := by rw [hm]; ring
        _ ≤ N ^ 2 + 1 := h2
    simp only [mem_biUnion, mem_Icc, Sm, mem_filter]
    exact ⟨m, ⟨hm1, hmM⟩, ⟨hn1, hnN⟩, p, ⟨hp1, hpN⟩, by rw [hm]; ring⟩
  refine (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro m hm
  rw [mem_Icc] at hm
  unfold pellTerm
  by_cases hadm : admB m = true
  · rw [if_pos hadm]
    apply card_chain_le (max 9 (4 * m)) (m * (Y + 1) ^ 2 - 1) (by omega)
    ·
      have h4 : 4 ≤ (Y + 1) ^ 2 := by nlinarith
      have : 4 ≤ m * (Y + 1) ^ 2 := le_trans h4 (Nat.le_mul_of_pos_left _ (by omega))
      omega
    · omega
    · intro x hx
      simp only [Sm, mem_filter, mem_Icc] at hx
      obtain ⟨⟨hx1, hxN⟩, p, ⟨hp1, -⟩, hxp⟩ := hx
      refine ⟨?_, by nlinarith⟩
      have : m * (Y + 1) ^ 2 ≤ m * p ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1 2)
      omega
    · intro x hx x' hx' hlt
      simp only [Sm, mem_filter, mem_Icc] at hx hx'
      obtain ⟨-, p, -, hxp⟩ := hx
      obtain ⟨-, p', -, hxp'⟩ := hx'
      have g1 := pell_growth hxp hxp' hlt
      have g2 := pell_growth2 hxp hxp' hlt
      rcases le_total 9 (4 * m) with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  · rw [if_neg hadm]
    apply Nat.le_of_eq
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Sm, mem_filter] at hx
    obtain ⟨-, p, -, hxp⟩ := hx
    exact hadm (admB_of_eq hxp)
lemma sqRoots_neg {p r : ℕ} (hr : r ∈ sqRoots p) (h0 : 0 < r) : p * p - r ∈ sqRoots p := by
  simp only [sqRoots, mem_filter, mem_range] at hr ⊢
  refine ⟨by omega, ?_⟩
  have hz : (((p * p - r) * (p * p - r) + 1 : ℕ) : ZMod (p * p)) = ((r * r + 1 : ℕ) : ZMod (p * p)) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr.1.le, ZMod.natCast_self]; push_cast; ring
  rw [← ZMod.natCast_eq_zero_iff] at hr ⊢
  rw [hz]; exact hr.2
theorem card_sqRoots_Icc_le {p N : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hpN : N < p * p) :
    ((Icc 1 N).filter (fun n => n % (p * p) ∈ sqRoots p)).card ≤ 2 ∧
      (2 * N < p * p → ((Icc 1 N).filter (fun n => n % (p * p) ∈ sqRoots p)).card ≤ 1) := by
  have hsub : (Icc 1 N).filter (fun n => n % (p * p) ∈ sqRoots p) ⊆ sqRoots p := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hn.1.2 hpN)] at hn; exact hn.2
  refine ⟨(card_le_card hsub).trans (card_sqRoots_le hp h2), fun h2N => ?_⟩
  rw [card_le_one]
  intro x hx y hy
  have hx' := hsub hx
  have hy' := hsub hy
  simp only [mem_filter, mem_Icc] at hx hy
  by_contra hne
  have hnx := sqRoots_neg hx' (by omega)
  have hxy : p * p - x ≠ x := by omega
  have h3 : ({x, y, p * p - x} : Finset ℕ).card ≤ 2 := by
    refine (card_le_card ?_).trans (card_sqRoots_le hp h2)
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with h | h | h <;> rw [h] <;> assumption
  have hy3 : y = p * p - x := by
    by_contra hy3
    have : ({x, y, p * p - x} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp; omega), card_pair hy3]
    omega
  omega
end M848
end

section
namespace M848
open Finset
variable {D : Finset ℕ} {L μ : ℝ}
def Uer (z₁ p₂ : ℕ) : Finset ℕ := (smallP z₁ IsU1).erase p₂
def xSetD (D : Finset ℕ) (b p₂ z₁ : ℕ) : Finset ℕ :=
  D.filter (fun x => IsStar x ∧ x % (p₂ * p₂) ∈ witRoots b p₂ ∧
    ∃ p ≤ z₁, p.Prime ∧ IsU1 p ∧ x % (p * p) ∈ sqRoots p)
noncomputable def mainU (U : Finset ℕ) (d : ℕ) : ℝ := 1 - altE U (fun p => 2 / ((p : ℝ) * p)) d
noncomputable def errU (U : Finset ℕ) (d : ℕ) : ℝ := truncErr U (fun _ => (2 : ℝ)) d
noncomputable def nonD (L μ : ℝ) (p₂ z₁ d : ℕ) : ℝ :=
  min (L / ((p₂ : ℝ) * p₂) * mainU (Uer z₁ p₂) d + μ * errU (Uer z₁ p₂) d)
    (23 / 25 * (L / ((p₂ : ℝ) * p₂)) * mainU (Uer z₁ p₂) d + 23 * μ * errU (Uer z₁ p₂) d)
noncomputable def wholeD (L μ : ℝ) (p₂ : ℕ) : ℝ := 23 / 25 * (L / ((p₂ : ℝ) * p₂)) + 3 * μ
lemma u1_two_div_mem {p : ℕ} (hp : p.Prime) : 0 ≤ 2 / ((p : ℝ) * p) ∧ 2 / ((p : ℝ) * p) ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; nlinarith
lemma mainU_nonneg (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) {d : ℕ} (hd : Odd d) : 0 ≤ mainU U d := by
  unfold mainU
  have hs := (altE_sandwich (fun p => 2 / ((p : ℝ) * p)) U (fun p hp => u1_two_div_mem (hU p hp)) d).2 hd
  have hp : ∏ p ∈ U, (1 - 2 / ((p : ℝ) * p)) ≤ 1 := prod_one_sub_le_one U hU
  linarith
lemma errU_nonneg (U : Finset ℕ) (d : ℕ) : 0 ≤ errU U d :=
  truncErr_nonneg U (fun _ _ => by norm_num) d
lemma Uer_prime {z₁ p₂ p : ℕ} (hp : p ∈ Uer z₁ p₂) : p.Prime ∧ IsU1 p ∧ p ≠ p₂ := by
  have := mem_erase.mp hp
  exact ⟨(mem_filter.mp this.2).2.1, (mem_filter.mp this.2).2.2, this.1⟩
lemma nonD_nonneg (hL : 0 ≤ L) (hμ : 0 ≤ μ) (p₂ z₁ : ℕ) {d : ℕ} (hd : Odd d) : 0 ≤ nonD L μ p₂ z₁ d := by
  have hm := mainU_nonneg (Uer z₁ p₂) (fun p hp => (Uer_prime hp).1) hd
  have he := errU_nonneg (Uer z₁ p₂) d
  unfold nonD
  apply le_min <;> positivity
lemma dom_sieveU (hD : GoodDom D L μ Odd) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (q t : ℕ) (hq : 0 < q)
    (hqo : Odd q) (ht : t < q) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime ∧ IsU1 p)
    (hcop : ∀ p ∈ U, Nat.Coprime q (p * p)) {d : ℕ} (hd : Odd d) :
    ((D.filter (fun x => x % q = t ∧ ∃ p ∈ U, x % (p * p) ∈ sqRoots p)).card : ℝ) ≤
      L / q * mainU U d + μ * errU U d := by
  have hoddp : ∀ p ∈ U, Odd p := fun p hp => (hU p hp).1.odd_of_ne_two (isU1_odd (hU p hp).2)
  have h := dom_bonf_le hD q t (fun p => p * p) (fun p => sqRoots p) U d hd hq ht
    (fun p hp => Nat.mul_pos (hU p hp).1.pos (hU p hp).1.pos)
    (fun p _ r hr => mem_range.mp (sqRoots_sub p hr)) hcop
    (fun p hp p' hp' hne => coprime_sq_of_primes (hU p hp).1 (hU p' hp').1 hne)
    (fun T hT => by
      unfold bigMod
      apply Odd.mul hqo
      apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) (by decide)
      intro p hp; exact (hoddp p (hT hp)).mul (hoddp p (hT hp)))
  have hv : ∀ p ∈ U, (0 : ℝ) ≤ ((sqRoots p).card : ℝ) / ((p * p : ℕ) : ℝ) ∧
      ((sqRoots p).card : ℝ) / ((p * p : ℕ) : ℝ) ≤ 2 / ((p : ℝ) * p) := by
    intro p hp
    have hpp : (0 : ℝ) < p * p := by have := (hU p hp).1.pos; positivity
    have hR : ((sqRoots p).card : ℝ) ≤ 2 := by
      exact_mod_cast card_sqRoots_le (hU p hp).1 (isU1_odd (hU p hp).2)
    push_cast
    exact ⟨by positivity, div_le_div_of_nonneg_right hR hpp.le⟩
  have hanti := altE_odd_anti (P := U) (v := fun p => ((sqRoots p).card : ℝ) / ((p * p : ℕ) : ℝ))
    (w := fun p => 2 / ((p : ℝ) * p)) (fun p hp => (hv p hp).2)
    (fun p hp => ⟨(hv p hp).1, (hv p hp).2.trans (u1_two_div_mem (hU p hp).1).2⟩)
    (fun p hp => u1_two_div_mem (hU p hp).1) hd
  have herr := truncErr_mono U (x := fun p => ((sqRoots p).card : ℝ)) (y := fun _ => (2 : ℝ))
    (fun p _ => by positivity)
    (fun p hp => by exact_mod_cast card_sqRoots_le (hU p hp).1 (isU1_odd (hU p hp).2)) d
  have hLq : 0 ≤ L / q := by positivity
  have e1 := mul_le_mul_of_nonneg_left (show 1 - altE U (fun p => ((sqRoots p).card : ℝ) /
    ((p * p : ℕ) : ℝ)) d ≤ mainU U d by unfold mainU; linarith) hLq
  have e2 := mul_le_mul_of_nonneg_left herr hμ
  unfold errU
  linarith
theorem card_xSetD_le (hD : GoodDom D L μ Odd) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (b p₂ z₁ : ℕ)
    (hp₂ : p₂.Prime) (h2 : p₂ ≠ 2) (h5 : p₂ ≠ 5) {d : ℕ} (hd : Odd d) :
    ((xSetD D b p₂ z₁).card : ℝ) ≤
      if p₂ * p₂ ∣ b * b + 1 then wholeD L μ p₂ else nonD L μ p₂ z₁ d := by
  classical
  have hp₂o : Odd p₂ := hp₂.odd_of_ne_two h2
  by_cases hW : witRoots b p₂ = ∅
  · have : xSetD D b p₂ z₁ = ∅ := by
      rw [xSetD, filter_eq_empty_iff]; intro x _ h; rw [hW] at h; simp at h
    rw [this, card_empty, Nat.cast_zero]
    split_ifs
    · unfold wholeD; positivity
    · exact nonD_nonneg hL hμ p₂ z₁ hd
  obtain ⟨c, hcW⟩ := nonempty_iff_ne_empty.mpr hW
  have hpp : 0 < p₂ * p₂ := Nat.mul_pos hp₂.pos hp₂.pos
  have hppo : Odd (p₂ * p₂) := hp₂o.mul hp₂o
  have hc_lt : c < p₂ * p₂ := mem_range.mp (witRoots_sub b p₂ hcW)
  have hcdvd : p₂ * p₂ ∣ c * b + 1 := (mem_filter.mp hcW).2
  have huniq : ∀ x, x % (p₂ * p₂) ∈ witRoots b p₂ → x % (p₂ * p₂) = c := fun x hx =>
    card_le_one.mp (card_witRoots_le hp₂) _ hx _ hcW
  have hcop25 := coprime_25_sq hp₂ h5
  have h25o : Odd (25 * (p₂ * p₂)) := (by decide : Odd 25).mul hppo
  have hQ' : ((p₂ * p₂ : ℕ) : ℝ) = (p₂ : ℝ) * p₂ := by push_cast; ring
  have hQ : ((25 * (p₂ * p₂) : ℕ) : ℝ) = 25 * ((p₂ : ℝ) * p₂) := by push_cast; ring
  split_ifs with hsq
  ·
    obtain ⟨t7, ht7, H7⟩ := crt_class hcop25 (a := 7) (by norm_num) hc_lt
    obtain ⟨t18, ht18, H18⟩ := crt_class hcop25 (a := 18) (by norm_num) hc_lt
    set A := D.filter (fun x => x % (p₂ * p₂) = c)
    set B7 := D.filter (fun x => x % (25 * (p₂ * p₂)) = t7)
    set B18 := D.filter (fun x => x % (25 * (p₂ * p₂)) = t18)
    have h3 := card_three_le (A := A) (X := xSetD D b p₂ z₁) (B := B7) (C := B18)
      (fun x hx => by
        simp only [xSetD, mem_filter] at hx; simp only [A, mem_filter]
        exact ⟨hx.1, huniq x hx.2.2.1⟩)
      (fun x hx => by
        simp only [B7, mem_filter] at hx; simp only [A, mem_filter]
        exact ⟨hx.1, ((H7 x).mp hx.2).2⟩)
      (fun x hx => by
        simp only [B18, mem_filter] at hx; simp only [A, mem_filter]
        exact ⟨hx.1, ((H18 x).mp hx.2).2⟩)
      (disjoint_left.mpr fun x hx hb => by
        simp only [xSetD, B7, mem_filter] at hx hb
        exact hx.2.1.1 ((H7 x).mp hb.2).1)
      (disjoint_left.mpr fun x hx hb => by
        simp only [xSetD, B18, mem_filter] at hx hb
        exact hx.2.1.2 ((H18 x).mp hb.2).1)
      (disjoint_left.mpr fun x hx hb => by
        simp only [B7, B18, mem_filter] at hx hb
        have := ((H7 x).mp hx.2).1; have := ((H18 x).mp hb.2).1; omega)
    have hA := hD (p₂ * p₂) c hpp hppo hc_lt
    have hB7 := hD (25 * (p₂ * p₂)) t7 (by omega) h25o ht7
    have hB18 := hD (25 * (p₂ * p₂)) t18 (by omega) h25o ht18
    rw [hQ'] at hA; rw [hQ] at hB7 hB18
    rw [abs_le] at hA hB7 hB18
    have h3R : ((xSetD D b p₂ z₁).card : ℝ) + B7.card + B18.card ≤ A.card := by exact_mod_cast h3
    have hdiv : L / (25 * ((p₂ : ℝ) * p₂)) = L / ((p₂ : ℝ) * p₂) / 25 := by
      rw [div_div, mul_comm]
    rw [hdiv] at hB7 hB18
    unfold wholeD
    linarith [hA.2, hB7.1, hB18.1]
  ·
    have hU' : ∀ p ∈ Uer z₁ p₂, p.Prime ∧ IsU1 p := fun p hp => ⟨(Uer_prime hp).1, (Uer_prime hp).2.1⟩
    have hmem : ∀ x ∈ xSetD D b p₂ z₁, x % (p₂ * p₂) = c ∧
        ∃ p ∈ Uer z₁ p₂, x % (p * p) ∈ sqRoots p := by
      intro x hx
      simp only [xSetD, mem_filter] at hx
      obtain ⟨-, -, hxW, p, hpz, hp, hpU, hpR⟩ := hx
      have hxc := huniq x hxW
      refine ⟨hxc, p, ?_, hpR⟩
      have hne : p ≠ p₂ := by
        rintro rfl
        rw [hxc] at hpR
        exact hsq (sq_dvd_of_roots hcdvd (mem_filter.mp hpR).2)
      exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpU⟩⟩
    have hcopU : ∀ p ∈ Uer z₁ p₂, Nat.Coprime (p₂ * p₂) (p * p) := fun p hp =>
      coprime_sq_of_primes hp₂ (hU' p hp).1 (Ne.symm (Uer_prime hp).2.2)
    have ha : ((xSetD D b p₂ z₁).card : ℝ) ≤
        L / ((p₂ : ℝ) * p₂) * mainU (Uer z₁ p₂) d + μ * errU (Uer z₁ p₂) d := by
      have hsub : xSetD D b p₂ z₁ ⊆ D.filter (fun x => x % (p₂ * p₂) = c ∧
          ∃ p ∈ Uer z₁ p₂, x % (p * p) ∈ sqRoots p) := by
        intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hmem x hx⟩
      have h := dom_sieveU hD hL hμ (p₂ * p₂) c hpp hppo hc_lt (Uer z₁ p₂) hU' hcopU hd
      rw [hQ'] at h
      have : ((xSetD D b p₂ z₁).card : ℝ) ≤ ((D.filter (fun x => x % (p₂ * p₂) = c ∧
          ∃ p ∈ Uer z₁ p₂, x % (p * p) ∈ sqRoots p)).card : ℝ) := by exact_mod_cast card_le_card hsub
      linarith
    have hc : ((xSetD D b p₂ z₁).card : ℝ) ≤
        23 / 25 * (L / ((p₂ : ℝ) * p₂)) * mainU (Uer z₁ p₂) d + 23 * μ * errU (Uer z₁ p₂) d := by
      have hcls : ∀ t ∈ T25, ∃ s < 25 * (p₂ * p₂), ∀ x, x % (25 * (p₂ * p₂)) = s ↔
          x % 25 = t ∧ x % (p₂ * p₂) = c := fun t ht =>
        crt_class hcop25 (mem_range.mp (mem_filter.mp ht).1) hc_lt
      choose! sOf hsOf hsOf' using hcls
      have hsub : xSetD D b p₂ z₁ ⊆ T25.biUnion (fun t => D.filter (fun x =>
          x % (25 * (p₂ * p₂)) = sOf t ∧ ∃ p ∈ Uer z₁ p₂, x % (p * p) ∈ sqRoots p)) := by
        intro x hx
        have hm := hmem x hx
        have hstar := (mem_filter.mp hx).2.1
        have ht : x % 25 ∈ T25 := by
          simp only [T25, mem_filter, mem_range]; unfold IsStar at hstar
          exact ⟨Nat.mod_lt _ (by norm_num), hstar⟩
        simp only [mem_biUnion, mem_filter]
        exact ⟨x % 25, ht, (mem_filter.mp hx).1, (hsOf' _ ht x).mpr ⟨rfl, hm.1⟩, hm.2⟩
      have hcopU' : ∀ p ∈ Uer z₁ p₂, Nat.Coprime (25 * (p₂ * p₂)) (p * p) := fun p hp =>
        Nat.coprime_mul_iff_left.mpr ⟨coprime_25_sq (hU' p hp).1
          (by have := (hU' p hp).2.2.2; omega), hcopU p hp⟩
      have hT : ∀ t ∈ T25, ((D.filter (fun x => x % (25 * (p₂ * p₂)) = sOf t ∧
          ∃ p ∈ Uer z₁ p₂, x % (p * p) ∈ sqRoots p)).card : ℝ) ≤
          L / (25 * ((p₂ : ℝ) * p₂)) * mainU (Uer z₁ p₂) d + μ * errU (Uer z₁ p₂) d := by
        intro t ht
        have h := dom_sieveU hD hL hμ (25 * (p₂ * p₂)) (sOf t) (by omega) h25o (hsOf t ht)
          (Uer z₁ p₂) hU' hcopU' hd
        rwa [hQ] at h
      have hbig : ((xSetD D b p₂ z₁).card : ℝ) ≤ ∑ t ∈ T25, ((D.filter (fun x =>
          x % (25 * (p₂ * p₂)) = sOf t ∧ ∃ p ∈ Uer z₁ p₂, x % (p * p) ∈ sqRoots p)).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      have hsum := sum_le_sum hT
      rw [sum_const, show T25.card = 23 by decide, nsmul_eq_mul] at hsum
      have : L / (25 * ((p₂ : ℝ) * p₂)) = L / ((p₂ : ℝ) * p₂) / 25 := by rw [div_div, mul_comm]
      rw [this] at hsum
      push_cast at hsum
      linarith
    unfold nonD
    exact le_min ha hc
theorem card_xSet5D_le (hD : GoodDom D L μ Odd) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (b z₁ : ℕ)
    {d : ℕ} (hd : Odd d) :
    ((xSetD D b 5 z₁).card : ℝ) ≤ L / 25 * mainU (smallP z₁ IsU1) d + μ * errU (smallP z₁ IsU1) d := by
  classical
  have hU : ∀ p ∈ smallP z₁ IsU1, p.Prime ∧ IsU1 p := fun p hp => (mem_filter.mp hp).2
  have hm0 := mainU_nonneg (smallP z₁ IsU1) (fun p hp => (hU p hp).1) hd
  have he0 := errU_nonneg (smallP z₁ IsU1) d
  by_cases hW : witRoots b 5 = ∅
  · have : xSetD D b 5 z₁ = ∅ := by
      rw [xSetD, filter_eq_empty_iff]; intro x _ h; rw [hW] at h; simp at h
    rw [this, card_empty, Nat.cast_zero]; positivity
  obtain ⟨c, hcW⟩ := nonempty_iff_ne_empty.mpr hW
  have hc_lt : c < 25 := mem_range.mp (witRoots_sub b 5 hcW)
  have huniq : ∀ x, x % (5 * 5) ∈ witRoots b 5 → x % (5 * 5) = c := fun x hx =>
    card_le_one.mp (card_witRoots_le Nat.prime_five) _ hx _ hcW
  have hsub : xSetD D b 5 z₁ ⊆ D.filter (fun x => x % 25 = c ∧
      ∃ p ∈ smallP z₁ IsU1, x % (p * p) ∈ sqRoots p) := by
    intro x hx
    simp only [xSetD, mem_filter] at hx
    obtain ⟨hx1, -, hxW, p, hpz, hp, hpU, hpR⟩ := hx
    exact mem_filter.mpr ⟨hx1, huniq x hxW, p,
      mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpU⟩, hpR⟩
  have h := dom_sieveU hD hL hμ 25 c (by norm_num) (by decide) hc_lt (smallP z₁ IsU1) hU
    (fun p hp => coprime_25_sq (hU p hp).1 (by have := (hU p hp).2.2.2; omega)) hd
  have : ((xSetD D b 5 z₁).card : ℝ) ≤ ((D.filter (fun x => x % 25 = c ∧
      ∃ p ∈ smallP z₁ IsU1, x % (p * p) ∈ sqRoots p)).card : ℝ) := by exact_mod_cast card_le_card hsub
  push_cast at h
  linarith
def lcResD (D : Finset ℕ) (t z₁ pB : ℕ) : Finset ℕ :=
  D.filter (fun x => x % 25 = t ∧ ∃ p ≤ pB, p.Prime ∧ (IsU1 p ∧ z₁ < p) ∧ x % (p * p) ∈ sqRoots p)
def lcMidD (D : Finset ℕ) (b z₂ pc : ℕ) : Finset ℕ :=
  D.filter (fun x => ∃ p ≤ pc, p.Prime ∧ z₂ < p ∧ x % (p * p) ∈ witRoots b p)
lemma smallP_empty_of (z : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (h : ∀ p, Q p → z < p) :
    smallP z Q = ∅ := by
  rw [smallP, filter_eq_empty_iff]; intro p hp hq; simp only [mem_range] at hp; have := h p hq.2; omega
lemma truncErr_empty (x : ℕ → ℝ) (d : ℕ) : truncErr ∅ x d = 0 := by
  unfold truncErr; rw [powerset_empty, filter_singleton, if_neg (by simp)]; simp
lemma coprime25_of_prime {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) : Nat.Coprime 25 p := by
  have := Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_five hp).mpr (Ne.symm h5))
  simpa using this
theorem card_lcResD_le (hD : GoodDom D L μ Odd) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (t z₁ pB : ℕ)
    (ht : t < 25) :
    ((lcResD D t z₁ pB).card : ℝ) ≤
      ∑ p ∈ midP z₁ pB (fun p => IsU1 p ∧ z₁ < p), (2 * (L / 25 / (p * p)) + μ * 2) := by
  have hE := smallP_empty_of z₁ (fun p => IsU1 p ∧ z₁ < p) (fun p h => h.2)
  have h := domSieve_le hD hL hμ 25 t z₁ pB 2 1 odd_one (fun p => sqRoots p) (fun p => IsU1 p ∧ z₁ < p)
    (by norm_num) ht (by norm_num) sqRoots_sub (fun p hp hU => card_sqRoots_le hp (isU1_odd hU.1))
    (fun p hp hU => coprime25_of_prime hp (by have := hU.1.2.2; omega))
    (fun T hT => by rw [hE, subset_empty] at hT; subst hT; simp [bigMod]; decide)
    (by decide)
    (fun p hp => by
      have hU := (mem_filter.mp hp).2
      have ho : Odd p := hU.1.odd_of_ne_two (isU1_odd hU.2.1)
      exact (by decide : Odd 25).mul (ho.mul ho))
  rw [hE, altE_empty, truncErr_empty] at h
  simp only [sub_self, mul_zero, zero_add, Nat.cast_ofNat] at h
  simpa [lcResD] using h
theorem card_lcMidD_le (hD : GoodDom D L μ Odd) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (b z₂ pc : ℕ)
    (hz : 2 ≤ z₂) :
    ((lcMidD D b z₂ pc).card : ℝ) ≤ ∑ p ∈ midP z₂ pc (fun p => z₂ < p), (L / (p * p) + μ) := by
  have hE := smallP_empty_of z₂ (fun p => z₂ < p) (fun p h => h)
  have h := domSieve_le hD hL hμ 1 0 z₂ pc 1 1 odd_one (witRoots b) (fun p => z₂ < p)
    one_pos one_pos (by norm_num) (witRoots_sub b) (fun p hp _ => card_witRoots_le hp)
    (fun p _ _ => Nat.coprime_one_left p)
    (fun T hT => by rw [hE, subset_empty] at hT; subst hT; simp [bigMod])
    (by decide)
    (fun p hp => by
      have hp' := (mem_filter.mp hp).2
      have hodd : Odd p := hp'.1.odd_of_ne_two (by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega)
      simpa using hodd.mul hodd)
  rw [hE, altE_empty, truncErr_empty] at h
  simp only [sub_self, mul_zero, zero_add, Nat.cast_one, one_mul, div_one, mul_one,
    Nat.mod_one, true_and] at h
  simpa [lcMidD] using h
def u1Tail (N pT : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun x => ∃ p ≤ x * x + 1, IsU1 p ∧ pT < p ∧ p * p ∣ x * x + 1)
noncomputable def hcnt (N p : ℕ) : ℝ :=
  if p * p ≤ N then 2 * ((N : ℝ) / (p * p) + 1) else if p * p ≤ 2 * N then 2 else 1
lemma card_root_class_le (N p : ℕ) (hp : IsU1 p) :
    (((Icc 1 N).filter (fun x => x % (p * p) ∈ sqRoots p)).card : ℝ) ≤ hcnt N p := by
  unfold hcnt
  have hpp : 0 < p * p := Nat.mul_pos hp.1.pos hp.1.pos
  split_ifs with h1 h2
  · have h := card_mod_mem_real N (p * p) hpp (sqRoots p) (fun r hr => mem_range.mp (sqRoots_sub p hr))
    rw [abs_le] at h
    have hR : ((sqRoots p).card : ℝ) ≤ 2 := by exact_mod_cast card_sqRoots_le hp.1 (isU1_odd hp)
    have : ((sqRoots p).card : ℝ) * ((N : ℝ) / ((p * p : ℕ) : ℝ)) ≤ 2 * ((N : ℝ) / ((p * p : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    push_cast at h this ⊢
    linarith [h.2]
  · exact_mod_cast (card_sqRoots_Icc_le hp.1 (isU1_odd hp) (by omega)).1
  · exact_mod_cast (card_sqRoots_Icc_le hp.1 (isU1_odd hp) (by omega)).2 (by omega)
theorem card_u1Tail_le (N pT Y : ℕ) (hY : 1 ≤ Y) :
    ((u1Tail N pT).card : ℝ) ≤ ∑ p ∈ midP pT Y (fun p => IsU1 p ∧ pT < p), hcnt N p +
      ∑ m ∈ Icc 1 ((N ^ 2 + 1) / (Y + 1) ^ 2), (pellTerm N Y m : ℝ) := by
  classical
  set B : ℕ → Finset ℕ := fun p => (Icc 1 N).filter (fun x => x % (p * p) ∈ sqRoots p)
  have hsub : u1Tail N pT ⊆ (midP pT Y (fun p => IsU1 p ∧ pT < p)).biUnion B ∪
      (Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), p * p ∣ n ^ 2 + 1) := by
    intro x hx
    simp only [u1Tail, mem_filter, mem_Icc] at hx
    obtain ⟨⟨hx1, hxN⟩, p, -, hU, hpT, hd⟩ := hx
    by_cases hpY : p ≤ Y
    · apply mem_union_left
      simp only [mem_biUnion, midP, mem_filter, mem_Ioc, B, mem_Icc]
      exact ⟨p, ⟨⟨hpT, hpY⟩, hU.1, hU, hpT⟩, ⟨hx1, hxN⟩, (mod_mem_sqRoots hU.1.pos x).mpr hd⟩
    · apply mem_union_right
      simp only [mem_filter, mem_Icc]
      have h1 : p * p ≤ x * x + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd
      have h3 : p ≤ N + 1 := by
        by_contra hc; push Not at hc
        have : (N + 2) * (N + 2) ≤ p * p := Nat.mul_le_mul hc hc
        nlinarith
      exact ⟨⟨hx1, hxN⟩, p, ⟨by omega, h3⟩, by rw [sq]; exact hd⟩
  have h1 : ((u1Tail N pT).card : ℝ) ≤ ∑ p ∈ midP pT Y (fun p => IsU1 p ∧ pT < p), ((B p).card : ℝ) +
      (((Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), p * p ∣ n ^ 2 + 1)).card : ℝ) := by
    have := (card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right card_biUnion_le _))
    exact_mod_cast this
  have h2 := sum_le_sum (fun p hp => card_root_class_le N p ((mem_filter.mp hp).2.2.1) :
    ∀ p ∈ midP pT Y (fun p => IsU1 p ∧ pT < p), ((B p).card : ℝ) ≤ hcnt N p)
  have h3 : (((Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), p * p ∣ n ^ 2 + 1)).card : ℝ) ≤
      ∑ m ∈ Icc 1 ((N ^ 2 + 1) / (Y + 1) ^ 2), (pellTerm N Y m : ℝ) := by
    exact_mod_cast pellWin_le N Y hY
  linarith
def lemCSetD (D : Finset ℕ) (b : ℕ) : Finset ℕ :=
  D.filter (fun x => IsStar x ∧ ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))
def lemCcore (D : Finset ℕ) (b z₁ z₂ pB pc : ℕ) : Finset ℕ :=
  T25.biUnion (fun t => lcResD D t z₁ pB) ∪
    ((smallP z₂ (· ≠ 2)).biUnion (fun p₂ => xSetD D b p₂ z₁) ∪ lcMidD D b z₂ pc)
theorem lemCD_cover {N : ℕ} (hDN : D ⊆ Icc 1 N) (b z₁ z₂ pB pc Y : ℕ)
    (h4 : ∀ x ∈ D, ¬ 2 * 2 ∣ x * b + 1) :
    lemCSetD D b ⊆ ((lemCcore D b z₁ z₂ pB pc ∪ u1Tail N pB) ∪ midSet N b pc Y) ∪ exSet N b Y := by
  intro x hx
  simp only [lemCSetD, mem_filter] at hx
  obtain ⟨hxD, hxs, hsq1, hsq2⟩ := hx
  have hxI := mem_Icc.mp (hDN hxD)
  obtain ⟨p₁, hp₁, hd₁⟩ := exists_prime_sq_dvd hsq1
  have hU₁ := isU1_of_sq_dvd hp₁ hd₁ hxs
  have hR₁ : x % (p₁ * p₁) ∈ sqRoots p₁ := (mod_mem_sqRoots hp₁.pos x).mpr hd₁
  by_cases hsmall : ∃ p ≤ z₁, p.Prime ∧ IsU1 p ∧ x % (p * p) ∈ sqRoots p
  · obtain ⟨p₂, hp₂, hd₂⟩ := exists_prime_sq_dvd hsq2
    have hR₂ : x % (p₂ * p₂) ∈ witRoots b p₂ := (mod_mem_witRoots hp₂.pos x).mpr hd₂
    have hp₂2 : p₂ ≠ 2 := by rintro rfl; exact h4 x hxD hd₂
    by_cases hz₂ : p₂ ≤ z₂
    · apply mem_union_left; apply mem_union_left; apply mem_union_left
      apply mem_union_right; apply mem_union_left
      simp only [mem_biUnion, smallP, mem_filter, mem_range, xSetD]
      exact ⟨p₂, ⟨by omega, hp₂, hp₂2⟩, hxD, hxs, hR₂, hsmall⟩
    by_cases hpc : p₂ ≤ pc
    · apply mem_union_left; apply mem_union_left; apply mem_union_left
      apply mem_union_right; apply mem_union_right
      simp only [lcMidD, mem_filter]
      exact ⟨hxD, p₂, hpc, hp₂, by omega, hR₂⟩
    by_cases hpY : p₂ ≤ Y
    · apply mem_union_left; apply mem_union_right
      simp only [midSet, mem_filter, mem_Icc]
      exact ⟨hxI, p₂, hpY, hp₂, by omega, hR₂⟩
    · apply mem_union_right
      simp only [exSet, mem_filter, mem_Icc]
      have h1 : p₂ ≤ x * b + 1 :=
        le_trans (Nat.le_mul_self p₂) (Nat.le_of_dvd (Nat.succ_pos _) hd₂)
      have h2 : x * b + 1 ≤ N * b + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right b hxI.2) 1
      exact ⟨hxI, p₂, ⟨by omega, h1.trans h2⟩, hd₂⟩
  · have hz₁ : z₁ < p₁ := by
      by_contra h; push Not at h; exact hsmall ⟨p₁, h, hp₁, hU₁, hR₁⟩
    apply mem_union_left; apply mem_union_left
    by_cases hpB : p₁ ≤ pB
    · apply mem_union_left; apply mem_union_left
      simp only [mem_biUnion, T25, mem_filter, mem_range, lcResD]
      exact ⟨x % 25, ⟨Nat.mod_lt _ (by norm_num), hxs⟩, hxD, rfl, p₁, hpB, hp₁, ⟨hU₁, hz₁⟩, hR₁⟩
    · apply mem_union_right
      simp only [u1Tail, mem_filter]
      exact ⟨hDN hxD, p₁, le_trans (Nat.le_mul_self p₁) (Nat.le_of_dvd (Nat.succ_pos _) hd₁),
        hU₁, by omega, hd₁⟩
lemma card_le_of_prefix (S : Finset ℕ) (hS : ∀ p ∈ S, IsU1 p) (X n : ℕ)
    (hSprod : (∏ p ∈ S, p) * (∏ p ∈ S, p) ≤ X * X + 1)
    (hpre : X * X + 1 < (∏ j ∈ range (n + 1), u1 j) * (∏ j ∈ range (n + 1), u1 j)) : S.card ≤ n := by
  obtain ⟨-, h2⟩ := prefix_dom (fun _ => 0) (fun _ _ _ _ _ => le_rfl) S hS
  by_contra hc; push Not at hc
  have hmono : ∏ j ∈ range (n + 1), u1 j ≤ ∏ j ∈ range S.card, u1 j := by
    apply prod_le_prod_of_subset_of_one_le' (range_subset_range.mpr hc)
    intro j _ _; exact (u1_isU1 j).1.one_lt.le
  have := Nat.mul_le_mul (hmono.trans h2) (hmono.trans h2)
  omega
noncomputable def gainD (L μ : ℝ) (p z₁ d : ℕ) : ℝ := max (wholeD L μ p - nonD L μ p z₁ d) 0
theorem card_p2_le (hD : GoodDom D L μ Odd) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (b xb z₁ z₂ nS : ℕ) (τ : ℝ)
    {d : ℕ} (hd : Odd d) (hbs : IsStar b) (hbx : b ≤ xb) (hz₂ : 5 ≤ z₂) (hτ : 0 ≤ τ)
    (hpre : xb * xb + 1 < (∏ j ∈ range (nS + 1), u1 j) * (∏ j ∈ range (nS + 1), u1 j)) :
    (((smallP z₂ (· ≠ 2)).biUnion (fun p₂ => xSetD D b p₂ z₁)).card : ℝ) ≤
      (L / 25 * mainU (smallP z₁ IsU1) d + μ * errU (smallP z₁ IsU1) d) +
      ∑ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), nonD L μ p z₁ d +
      (nS * τ + ∑ p ∈ smallP z₂ IsU1, max (gainD L μ p z₁ d - τ) 0) := by
  classical
  have hX1 : (((smallP z₂ (· ≠ 2)).biUnion (fun p₂ => xSetD D b p₂ z₁)).card : ℝ) ≤
      ∑ p ∈ smallP z₂ (· ≠ 2), ((xSetD D b p z₁).card : ℝ) := by exact_mod_cast card_biUnion_le
  have hX5 := card_xSet5D_le hD hL hμ b z₁ hd
  set S := (smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5)).filter (fun p => p * p ∣ b * b + 1)
  have hodd : ∀ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), ((xSetD D b p z₁).card : ℝ) ≤
      nonD L μ p z₁ d + if p * p ∣ b * b + 1 then gainD L μ p z₁ d else 0 := by
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have := card_xSetD_le hD hL hμ b p z₁ hpp.1 hpp.2.1 hpp.2.2 hd
    unfold gainD
    split_ifs at this ⊢
    · have := le_max_left (wholeD L μ p - nonD L μ p z₁ d) 0; linarith
    · linarith
  have hsplit : ∑ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5),
      (nonD L μ p z₁ d + if p * p ∣ b * b + 1 then gainD L μ p z₁ d else 0) =
      ∑ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), nonD L μ p z₁ d + ∑ p ∈ S, gainD L μ p z₁ d := by
    rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero]
  have hSU1 : ∀ p ∈ S, IsU1 p := fun p hp =>
    isU1_of_sq_dvd (mem_filter.mp (mem_filter.mp hp).1).2.1 (mem_filter.mp hp).2 hbs
  have hScard : S.card ≤ nS := by
    apply card_le_of_prefix S hSU1 xb nS _ hpre
    have hd' := prod_sq_dvd S (fun p hp => (hSU1 p hp).1) (fun p hp => (mem_filter.mp hp).2)
    have h1 := Nat.le_of_dvd (Nat.succ_pos _) hd'
    have h2 : b * b + 1 ≤ xb * xb + 1 := Nat.add_le_add_right (Nat.mul_le_mul hbx hbx) 1
    omega
  have hgain : ∑ p ∈ S, gainD L μ p z₁ d ≤
      nS * τ + ∑ p ∈ smallP z₂ IsU1, max (gainD L μ p z₁ d - τ) 0 := by
    have e1 : ∑ p ∈ S, gainD L μ p z₁ d ≤ ∑ p ∈ S, (τ + max (gainD L μ p z₁ d - τ) 0) :=
      sum_le_sum (fun p _ => by have := le_max_left (gainD L μ p z₁ d - τ) 0; linarith)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at e1
    have e2 : (S.card : ℝ) * τ ≤ nS * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hτ
    have hsub : S ⊆ smallP z₂ IsU1 := fun p hp => by
      have := mem_filter.mp (mem_filter.mp hp).1
      simp only [smallP, mem_filter] at this ⊢
      exact ⟨this.1, this.2.1, hSU1 p hp⟩
    have e3 : ∑ p ∈ S, max (gainD L μ p z₁ d - τ) 0 ≤ ∑ p ∈ smallP z₂ IsU1, max (gainD L μ p z₁ d - τ) 0 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => le_max_right _ _)
    linarith
  have hsum5 : ∑ p ∈ smallP z₂ (· ≠ 2), ((xSetD D b p z₁).card : ℝ) =
      ((xSetD D b 5 z₁).card : ℝ) + ∑ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), ((xSetD D b p z₁).card : ℝ) := by
    rw [smallP_odd_eq z₂ hz₂, sum_insert (by simp [smallP])]
  have := sum_le_sum hodd
  rw [hsplit] at this
  linarith
theorem card_lemCcore_le (hD : GoodDom D L μ Odd) (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (b xb z₁ z₂ pB pc nS : ℕ) (τ : ℝ) {d : ℕ} (hd : Odd d) (hbs : IsStar b) (hbx : b ≤ xb)
    (hz₂ : 5 ≤ z₂) (hτ : 0 ≤ τ)
    (hpre : xb * xb + 1 < (∏ j ∈ range (nS + 1), u1 j) * (∏ j ∈ range (nS + 1), u1 j)) :
    ((lemCcore D b z₁ z₂ pB pc).card : ℝ) ≤
      23 * ∑ p ∈ midP z₁ pB (fun p => IsU1 p ∧ z₁ < p), (2 * (L / 25 / (p * p)) + μ * 2) +
      ((L / 25 * mainU (smallP z₁ IsU1) d + μ * errU (smallP z₁ IsU1) d) +
        ∑ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), nonD L μ p z₁ d +
        (nS * τ + ∑ p ∈ smallP z₂ IsU1, max (gainD L μ p z₁ d - τ) 0)) +
      ∑ p ∈ midP z₂ pc (fun p => z₂ < p), (L / (p * p) + μ) := by
  classical
  have hU : (lemCcore D b z₁ z₂ pB pc).card ≤ (T25.biUnion (fun t => lcResD D t z₁ pB)).card +
      (((smallP z₂ (· ≠ 2)).biUnion (fun p₂ => xSetD D b p₂ z₁)).card + (lcMidD D b z₂ pc).card) := by
    unfold lemCcore
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  have hUR : ((lemCcore D b z₁ z₂ pB pc).card : ℝ) ≤ ((T25.biUnion (fun t => lcResD D t z₁ pB)).card : ℝ) +
      ((((smallP z₂ (· ≠ 2)).biUnion (fun p₂ => xSetD D b p₂ z₁)).card : ℝ) + (lcMidD D b z₂ pc).card) := by
    exact_mod_cast hU
  have hR1 : ((T25.biUnion (fun t => lcResD D t z₁ pB)).card : ℝ) ≤
      23 * ∑ p ∈ midP z₁ pB (fun p => IsU1 p ∧ z₁ < p), (2 * (L / 25 / (p * p)) + μ * 2) := by
    have h1 : ((T25.biUnion (fun t => lcResD D t z₁ pB)).card : ℝ) ≤
        ∑ t ∈ T25, ((lcResD D t z₁ pB).card : ℝ) := by exact_mod_cast card_biUnion_le
    have h2 := sum_le_sum (fun t (ht : t ∈ T25) =>
      card_lcResD_le hD hL hμ t z₁ pB (mem_range.mp (mem_filter.mp ht).1))
    rw [sum_const, show T25.card = 23 by decide, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have hX := card_p2_le hD hL hμ b xb z₁ z₂ nS τ hd hbs hbx hz₂ hτ hpre
  have hM := card_lcMidD_le hD hL hμ b z₂ pc (by omega)
  linarith
end M848
end

section
namespace M848
open Finset
def lemCCount2 (N b : ℕ) : ℕ :=
  ((Icc 1 N).filter (fun x => (x % 2 = 1 ∨ b ≤ x) ∧ IsStar x ∧ ¬ Squarefree (x * x + 1) ∧
    ¬ Squarefree (x * b + 1))).card
variable {N : ℕ} {A : Finset ℕ}
end M848
end

section
namespace M848
open Finset
lemma not25_star {a b : ℕ} (ha : a % 25 = 7 ∨ a % 25 = 18) (hb : IsStar b) :
    ¬ 5 * 5 ∣ a * b + 1 := by
  intro h
  have h0 : (a * b + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h)
  rw [mod_mul_add_one] at h0
  have := Nat.mod_lt b (show 0 < 25 by norm_num)
  unfold IsStar at hb
  rcases ha with ha | ha <;> rw [ha] at h0 <;> interval_cases hr : b % 25 <;> omega
lemma not25_7_18 {a b : ℕ} (h : (a % 25 = 7 ∧ b % 25 = 18) ∨ (a % 25 = 18 ∧ b % 25 = 7)) :
    ¬ 5 * 5 ∣ a * b + 1 := by
  intro hd
  have h0 : (a * b + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hd)
  rw [mod_mul_add_one] at h0
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at h0 <;> norm_num at h0
lemma not4_even {a b : ℕ} (h : a % 2 = 0 ∨ b % 2 = 0) : ¬ 2 * 2 ∣ a * b + 1 := by
  intro hd
  have h2 : 2 ∣ a * b + 1 := dvd_trans ⟨2, rfl⟩ hd
  have : 2 ∣ a * b := by
    rcases h with h | h
    · exact Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) b
    · exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h) a
  omega
lemma coprime25 {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) : Nat.Coprime 25 p := by
  have := (Nat.coprime_primes Nat.prime_five hp).mpr (Ne.symm h5)
  exact Nat.Coprime.pow_left 2 this
end M848
end

section
namespace M848
open Finset
def rPartI (N m b q t pc : ℕ) (excl : Finset ℕ) : Finset ℕ :=
  (Icc m N).filter (fun a => a % q = t ∧ ∃ p ≤ pc, p.Prime ∧ p ∉ excl ∧ a % (p * p) ∈ witRoots b p)
noncomputable def resR (L : ℝ) (q z pc dA : ℕ) (excl : Finset ℕ) : ℝ :=
  L / q * (1 - altE (smallP z (· ∉ excl)) (fun p => ((1 : ℕ) : ℝ) / (p * p)) dA) +
    1 * truncErr (smallP z (· ∉ excl)) (fun _ => ((1 : ℕ) : ℝ)) dA +
    ∑ p ∈ midP z pc (· ∉ excl), (((1 : ℕ) : ℝ) * (L / q / (p * p)) + 1 * ((1 : ℕ) : ℝ))
theorem card_rPartI_le (N m b q t z pc dA : ℕ) (excl : Finset ℕ) (hm : 1 ≤ m) (hmN : m ≤ N + 1)
    (hq : 0 < q) (ht : t < q) (hdA : Odd dA) (hcop : ∀ p, p.Prime → p ∉ excl → Nat.Coprime q p) :
    ((rPartI N m b q t pc excl).card : ℝ) ≤ resR ((N + 1 - m : ℕ) : ℝ) q z pc dA excl := by
  have hD := goodDom_Icc m N hm hmN
  have h := domSieve_le hD (by positivity) zero_le_one q t z pc 1 dA hdA (witRoots b) (· ∉ excl) hq ht
    (by norm_num) (witRoots_sub b) (fun p hp _ => card_witRoots_le hp) hcop
    (fun _ _ => trivial) trivial (fun _ _ => trivial)
  unfold resR rPartI
  exact h
lemma bad_part_cover (N b q t m pc Y : ℕ) (excl : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ a, P a → a % q = t ∧ m ≤ a) (hexcl : ∀ a, P a → ∀ p ∈ excl, ¬ p * p ∣ a * b + 1) :
    (Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a * b + 1)) ⊆
      (rPartI N m b q t pc excl ∪ midSet N b pc Y) ∪ exSet N b Y := by
  intro a ha
  simp only [mem_filter, mem_Icc] at ha
  obtain ⟨⟨ha1, haN⟩, hPa, hsq⟩ := ha
  obtain ⟨p, hp, hd⟩ := exists_prime_sq_dvd hsq
  have hpe : p ∉ excl := fun h => hexcl a hPa p h hd
  have hR : a % (p * p) ∈ witRoots b p := (mod_mem_witRoots hp.pos a).mpr hd
  have hqt := hP a hPa
  by_cases hpc : p ≤ pc
  · apply mem_union_left; apply mem_union_left
    simp only [rPartI, mem_filter, mem_Icc]
    exact ⟨⟨hqt.2, haN⟩, hqt.1, p, hpc, hp, hpe, hR⟩
  by_cases hpY : p ≤ Y
  · apply mem_union_left; apply mem_union_right
    simp only [midSet, mem_filter, mem_Icc]
    exact ⟨⟨ha1, haN⟩, p, hpY, hp, by omega, hR⟩
  · apply mem_union_right
    simp only [exSet, mem_filter, mem_Icc]
    have h1 : p ≤ a * b + 1 := le_trans (Nat.le_mul_self p) (Nat.le_of_dvd (Nat.succ_pos _) hd)
    have h2 : a * b + 1 ≤ N * b + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right b haN) 1
    exact ⟨⟨ha1, haN⟩, p, ⟨by omega, h1.trans h2⟩, hd⟩
theorem card_midSet_le_floor (N b pc Y : ℕ) :
    (midSet N b pc Y).card ≤ ∑ p ∈ midP pc Y (fun p => pc < p), (N / (p * p) + 1) := by
  classical
  have hsub : midSet N b pc Y ⊆ (midP pc Y (fun p => pc < p)).biUnion
      (fun p => (Icc 1 N).filter (fun a => a % (p * p) ∈ witRoots b p)) := by
    intro a ha
    simp only [midSet, mem_filter, mem_Icc] at ha
    obtain ⟨hai, p, hpY, hp, hpc, hR⟩ := ha
    simp only [mem_biUnion, midP, mem_filter, mem_Ioc, mem_Icc]
    exact ⟨p, ⟨⟨hpc, hpY⟩, hp, hpc⟩, hai, hR⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro p hp
  have hp' := (mem_filter.mp hp).2.1
  by_cases hpb : p ∣ b
  · have : witRoots b p = ∅ := by
      rw [witRoots, filter_eq_empty_iff]; intro r _; exact not_sq_dvd_of_dvd hp' hpb
    simp [this]
  · obtain ⟨c, -, hc⟩ := prime_sq_dvd_mul_add_one_iff hp' hpb
    calc ((Icc 1 N).filter (fun a => a % (p * p) ∈ witRoots b p)).card
        ≤ ((Icc 1 N).filter (fun a => a % (p * p) = c)).card := by
          apply card_le_card; intro a ha
          simp only [mem_filter] at ha ⊢
          exact ⟨ha.1, (hc a).mp ((mod_mem_witRoots hp'.pos a).mp ha.2)⟩
      _ ≤ N / (p * p) + 1 := card_mod_eq_le N (p * p) c
lemma GoodDom.mono_ok {D : Finset ℕ} {L μ : ℝ} {P P' : ℕ → Prop} (hD : GoodDom D L μ P)
    (h : ∀ Q, P' Q → P Q) : GoodDom D L μ P' :=
  fun Q r hQ hok hr => hD Q r hQ (h Q hok) hr
noncomputable def midB (N pc Y : ℕ) : ℝ := ((∑ p ∈ midP pc Y (fun p => pc < p), (N / (p * p) + 1) : ℕ) : ℝ)
lemma card_midSet_le_midB (N b pc Y : ℕ) : ((midSet N b pc Y).card : ℝ) ≤ midB N pc Y := by
  unfold midB; exact_mod_cast card_midSet_le_floor N b pc Y
noncomputable def tailB (N pT Y : ℕ) : ℝ :=
  ∑ p ∈ midP pT Y (fun p => IsU1 p ∧ pT < p), hcnt N p +
    ∑ m ∈ Icc 1 ((N ^ 2 + 1) / (Y + 1) ^ 2), (pellTerm N Y m : ℝ)
noncomputable def coreB (L μ : ℝ) (z₁ z₂ pB pc nS d : ℕ) (τ : ℝ) : ℝ :=
  23 * ∑ p ∈ midP z₁ pB (fun p => IsU1 p ∧ z₁ < p), (2 * (L / 25 / (p * p)) + μ * 2) +
      ((L / 25 * mainU (smallP z₁ IsU1) d + μ * errU (smallP z₁ IsU1) d) +
        ∑ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), nonD L μ p z₁ d +
        (nS * τ + ∑ p ∈ smallP z₂ IsU1, max (gainD L μ p z₁ d - τ) 0)) +
      ∑ p ∈ midP z₂ pc (fun p => z₂ < p), (L / (p * p) + μ)
def PrefixOK (xb nS : ℕ) : Prop :=
  xb * xb + 1 < (∏ j ∈ range (nS + 1), u1 j) * (∏ j ∈ range (nS + 1), u1 j)
lemma card_cover3 {X1 X2 X3 C1 C2 C3 T M E : Finset ℕ} (h1 : X1 ⊆ (C1 ∪ M) ∪ E)
    (h2 : X2 ⊆ (C2 ∪ M) ∪ E) (h3 : X3 ⊆ ((C3 ∪ T) ∪ M) ∪ E) (d12 : Disjoint X1 X2)
    (d3 : Disjoint (X1 ∪ X2) X3) :
    X1.card + X2.card + X3.card ≤ C1.card + C2.card + C3.card + T.card + M.card + E.card := by
  have hall : (X1 ∪ X2) ∪ X3 ⊆ ((((C1 ∪ C2) ∪ C3) ∪ T) ∪ M) ∪ E := by
    intro a ha
    simp only [mem_union] at ha ⊢
    rcases ha with (h | h) | h
    · have := h1 h; simp only [mem_union] at this; tauto
    · have := h2 h; simp only [mem_union] at this; tauto
    · have := h3 h; simp only [mem_union] at this; tauto
  rw [← card_union_of_disjoint d12, ← card_union_of_disjoint d3]
  refine (card_le_card hall).trans ?_
  have a1 := Finset.card_union_le ((((C1 ∪ C2) ∪ C3) ∪ T) ∪ M) E
  have a2 := Finset.card_union_le (((C1 ∪ C2) ∪ C3) ∪ T) M
  have a3 := Finset.card_union_le ((C1 ∪ C2) ∪ C3) T
  have a4 := Finset.card_union_le (C1 ∪ C2) C3
  have a5 := Finset.card_union_le C1 C2
  omega
theorem caseII2 (N b xb z pc dA Y z₁ z₂ pB nS dC Y' : ℕ) (τ τ' E : ℝ)
    (hw : Witness N b) (hbs : IsStar b) (hbe : b % 2 = 0) (hbx : b ≤ xb)
    (hdA : Odd dA) (hdC : Odd dC) (hz₂ : 5 ≤ z₂) (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ') (hY' : 1 ≤ Y')
    (hpre : PrefixOK xb nS) (hEx : ((exSet N b Y).card : ℝ) ≤ E) :
    ((badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount2 N b : ℕ) : ℝ) ≤
      2 * resR (N : ℝ) 25 z pc dA {2, 5} +
      min (coreB (((2 * N + 1 - b : ℕ) : ℝ) / 2) 2 z₁ z₂ pB pc nS dC τ)
          (coreB (N : ℝ) 1 z₁ z₂ pB pc nS dC τ') +
      tailB N pB Y' + midB N pc Y + E := by
  classical
  have hb1 := hw.1
  have hbN := hw.2.1
  have hcop : ∀ p, p.Prime → p ∉ ({2, 5} : Finset ℕ) → Nat.Coprime 25 p := fun p hp hne => by
    simp at hne; exact coprime25 hp hne.2
  have hexcl : ∀ a, (a % 25 = 7 ∨ a % 25 = 18) → ∀ p ∈ ({2, 5} : Finset ℕ), ¬ p * p ∣ a * b + 1 := by
    intro a ha p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact not4_even (Or.inr hbe)
    · exact not25_star ha hbs
  have c7 := bad_part_cover N b 25 7 1 pc Y {2, 5} (fun a => a % 25 = 7)
    (fun a ha => ⟨ha, by omega⟩) (fun a ha => hexcl a (Or.inl ha))
  have c18 := bad_part_cover N b 25 18 1 pc Y {2, 5} (fun a => a % 25 = 18)
    (fun a ha => ⟨ha, by omega⟩) (fun a ha => hexcl a (Or.inr ha))
  have hDs : (Icc 1 N).filter (fun a => a % 2 = 1 ∨ b ≤ a) ⊆ Icc 1 N := filter_subset _ _
  have cC := lemCD_cover hDs b z₁ z₂ pB pc Y (fun x _ => not4_even (Or.inr hbe))
  have hLC : lemCCount2 N b = (lemCSetD ((Icc 1 N).filter (fun a => a % 2 = 1 ∨ b ≤ a)) b).card := by
    unfold lemCCount2 lemCSetD; rw [filter_filter]
  have hbad : badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b ≤
      ((Icc 1 N).filter (fun a => a % 25 = 7 ∧ ¬ Squarefree (a * b + 1))).card +
      ((Icc 1 N).filter (fun a => a % 25 = 18 ∧ ¬ Squarefree (a * b + 1))).card := by
    unfold badCount
    refine (card_le_card ?_).trans (Finset.card_union_le _ _)
    intro a ha
    simp only [mem_union, mem_filter] at ha ⊢
    rcases ha.2.1 with h | h
    · exact Or.inl ⟨ha.1, h, ha.2.2⟩
    · exact Or.inr ⟨ha.1, h, ha.2.2⟩
  have d12 : Disjoint ((Icc 1 N).filter (fun a => a % 25 = 7 ∧ ¬ Squarefree (a * b + 1)))
      ((Icc 1 N).filter (fun a => a % 25 = 18 ∧ ¬ Squarefree (a * b + 1))) := by
    rw [disjoint_left]; intro a ha hb'
    simp only [mem_filter] at ha hb'; omega
  have d3 : Disjoint ((Icc 1 N).filter (fun a => a % 25 = 7 ∧ ¬ Squarefree (a * b + 1)) ∪
      (Icc 1 N).filter (fun a => a % 25 = 18 ∧ ¬ Squarefree (a * b + 1)))
      (lemCSetD ((Icc 1 N).filter (fun a => a % 2 = 1 ∨ b ≤ a)) b) := by
    rw [disjoint_left]; intro a ha hc
    simp only [mem_union, mem_filter, lemCSetD] at ha hc
    unfold IsStar at hc; omega
  have hcardS := card_cover3 c7 c18 cC d12 d3
  have cCF := lemCD_cover (subset_refl (Icc 1 N)) b z₁ z₂ pB pc Y (fun x _ => not4_even (Or.inr hbe))
  have hsubF : lemCSetD ((Icc 1 N).filter (fun a => a % 2 = 1 ∨ b ≤ a)) b ⊆ lemCSetD (Icc 1 N) b := by
    intro x hx; simp only [lemCSetD, mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
  have hcardF := card_cover3 c7 c18 (hsubF.trans cCF) d12 d3
  have hR7 := card_rPartI_le N 1 b 25 7 z pc dA {2, 5} le_rfl (by omega) (by norm_num) (by norm_num) hdA hcop
  have hR18 := card_rPartI_le N 1 b 25 18 z pc dA {2, 5} le_rfl (by omega) (by norm_num) (by norm_num) hdA hcop
  rw [show N + 1 - 1 = N by omega] at hR7 hR18
  have hDsG := goodDom_split N b hb1 (by omega)
  have hDf : GoodDom (Icc 1 N) (N : ℝ) 1 Odd := by
    have := goodDom_Icc 1 N le_rfl (by omega)
    rw [show N + 1 - 1 = N by omega] at this
    exact this.mono_ok (fun _ _ => trivial)
  have hCs := card_lemCcore_le hDsG (by positivity) (by norm_num) b xb z₁ z₂ pB pc nS τ hdC hbs hbx hz₂ hτ hpre
  have hCf := card_lemCcore_le hDf (by positivity) zero_le_one b xb z₁ z₂ pB pc nS τ' hdC hbs hbx hz₂ hτ' hpre
  have hT := card_u1Tail_le N pB Y' hY'
  have hM := card_midSet_le_midB N b pc Y
  have e1 : ((badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount2 N b : ℕ) : ℝ) ≤
      (((Icc 1 N).filter (fun a => a % 25 = 7 ∧ ¬ Squarefree (a * b + 1))).card : ℝ) +
      ((Icc 1 N).filter (fun a => a % 25 = 18 ∧ ¬ Squarefree (a * b + 1))).card +
      (lemCSetD ((Icc 1 N).filter (fun a => a % 2 = 1 ∨ b ≤ a)) b).card := by
    rw [hLC]; exact_mod_cast (by omega)
  have eS := (Nat.cast_le (α := ℝ)).mpr hcardS
  have eF := (Nat.cast_le (α := ℝ)).mpr hcardF
  push_cast at eS eF
  unfold tailB coreB
  unfold tailB at hT
  rcases min_choice (coreB (((2 * N + 1 - b : ℕ) : ℝ) / 2) 2 z₁ z₂ pB pc nS dC τ)
      (coreB (N : ℝ) 1 z₁ z₂ pB pc nS dC τ') with hm | hm
  · unfold coreB at hm; rw [hm]; push_cast at e1 hCs ⊢; linarith
  · unfold coreB at hm; rw [hm]; push_cast at e1 hCf ⊢; linarith
lemma badCount_eq (N b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    badCount N P b = ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a * b + 1))).card := rfl
theorem caseIb2 (N b b' z pc dA Y Y' : ℕ) (E E' : ℝ) (hw : Witness N b) (h7 : b % 25 = 7)
    (hw' : Witness N b') (h18 : b' % 25 = 18) (hdA : Odd dA)
    (hEx : ((exSet N b Y).card : ℝ) ≤ E) (hEx' : ((exSet N b' Y').card : ℝ) ≤ E') :
    ((badCount N (fun a => a % 25 = 18 ∧ b' ≤ a) b + badCount N (fun a => a % 25 = 7 ∧ b ≤ a) b' : ℕ) : ℝ) ≤
      (resR ((N + 1 - b' : ℕ) : ℝ) 25 z pc dA {5} + midB N pc Y + E) +
      (resR ((N + 1 - b : ℕ) : ℝ) 25 z pc dA {5} + midB N pc Y' + E') := by
  have hcop : ∀ p, p.Prime → p ∉ ({5} : Finset ℕ) → Nat.Coprime 25 p := fun p hp hne =>
    coprime25 hp (by simpa using hne)
  have c1 := bad_part_cover N b 25 18 b' pc Y {5} (fun a => a % 25 = 18 ∧ b' ≤ a) (fun a ha => ha)
    (fun a ha p hp => by rw [mem_singleton] at hp; subst hp; exact not25_7_18 (Or.inr ⟨ha.1, h7⟩))
  have c2 := bad_part_cover N b' 25 7 b pc Y' {5} (fun a => a % 25 = 7 ∧ b ≤ a) (fun a ha => ha)
    (fun a ha p hp => by rw [mem_singleton] at hp; subst hp; exact not25_7_18 (Or.inl ⟨ha.1, h18⟩))
  have k1 := (card_le_card c1).trans (by
    have := Finset.card_union_le (rPartI N b' b 25 18 pc {5} ∪ midSet N b pc Y) (exSet N b Y)
    have := Finset.card_union_le (rPartI N b' b 25 18 pc {5}) (midSet N b pc Y); omega :
    _ ≤ (rPartI N b' b 25 18 pc {5}).card + (midSet N b pc Y).card + (exSet N b Y).card)
  have k2 := (card_le_card c2).trans (by
    have := Finset.card_union_le (rPartI N b b' 25 7 pc {5} ∪ midSet N b' pc Y') (exSet N b' Y')
    have := Finset.card_union_le (rPartI N b b' 25 7 pc {5}) (midSet N b' pc Y'); omega :
    _ ≤ (rPartI N b b' 25 7 pc {5}).card + (midSet N b' pc Y').card + (exSet N b' Y').card)
  have r1 := card_rPartI_le N b' b 25 18 z pc dA {5} hw'.1 (by have := hw'.2.1; omega) (by norm_num)
    (by norm_num) hdA hcop
  have r2 := card_rPartI_le N b b' 25 7 z pc dA {5} hw.1 (by have := hw.2.1; omega) (by norm_num)
    (by norm_num) hdA hcop
  have m1 := card_midSet_le_midB N b pc Y
  have m2 := card_midSet_le_midB N b' pc Y'
  rw [← badCount_eq] at k1 k2
  have k1' := (Nat.cast_le (α := ℝ)).mpr k1
  have k2' := (Nat.cast_le (α := ℝ)).mpr k2
  push_cast at k1' k2' ⊢
  linarith
end M848
end

section
namespace M848
open Real Finset Chebyshev
theorem card_primesLE_le (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.primesLE n).card : ℝ) ≤ √(n : ℝ) + 2 * log 4 * n / log n := by
  set s := Nat.sqrt n with hs
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 < log (n : ℝ) := log_pos hn1
  have hsplit := card_filter_add_card_filter_not (s := Nat.primesLE n) (fun p => p ≤ s)
  have h1 : (((Nat.primesLE n).filter (fun p => p ≤ s)).card : ℝ) ≤ √(n : ℝ) := by
    have hc : ((Nat.primesLE n).filter (fun p => p ≤ s)).card ≤ s := by
      calc ((Nat.primesLE n).filter (fun p => p ≤ s)).card ≤ (Icc 1 s).card := by
            apply card_le_card
            intro p hp
            simp only [mem_filter, Nat.mem_primesLE] at hp
            simp only [mem_Icc]
            exact ⟨hp.1.2.one_lt.le, hp.2⟩
        _ = s := by simp
    calc (((Nat.primesLE n).filter (fun p => p ≤ s)).card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hc
      _ ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
  set L := (Nat.primesLE n).filter (fun p => ¬ p ≤ s) with hL
  have hlogp : ∀ p ∈ L, log (n : ℝ) / 2 ≤ log p := by
    intro p hp
    simp only [hL, mem_filter, Nat.mem_primesLE, not_le] at hp
    have hsp : s + 1 ≤ p := hp.2
    have hlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have hnp : (n : ℝ) ≤ (p : ℝ) ^ 2 := by
      have : n ≤ p * p := le_trans hlt.le (Nat.mul_le_mul hsp hsp)
      rw [sq]; exact_mod_cast this
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.2.pos
    have := Real.log_le_log (by positivity) hnp
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have h2 : (L.card : ℝ) * (log (n : ℝ) / 2) ≤ log 4 * n := by
    calc (L.card : ℝ) * (log (n : ℝ) / 2) = ∑ _p ∈ L, (log (n : ℝ) / 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ L, log (p : ℝ) := sum_le_sum hlogp
      _ ≤ ∑ p ∈ Nat.primesLE n, log (p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro p hp _
          exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
      _ = θ n := (theta_eq_sum_primesLE_log n).symm
      _ ≤ log 4 * n := theta_le_log4_mul_x (by positivity)
  have h3 : (L.card : ℝ) ≤ 2 * log 4 * n / log n := by
    rw [le_div_iff₀ hlogn]
    linarith
  have hsplit' : ((Nat.primesLE n).card : ℝ) =
      (((Nat.primesLE n).filter (fun p => p ≤ s)).card : ℝ) + (L.card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  rw [hsplit']
  linarith
end M848
end

section
namespace MComp
def minFacAux (n : Nat) : Nat → Nat → Nat
  | _, 0 => n
  | k, f + 1 => if n < k * k then n else if n % k == 0 then k else minFacAux n (k + 2) f
def isPrimeB (n : Nat) : Bool :=
  if n < 2 then false else if n % 2 == 0 then n == 2 else minFacAux n 3 n == n
def isU1B (n : Nat) : Bool := isPrimeB n && n % 4 == 1 && 13 ≤ n
def KS : Nat := 10 ^ 30
def ceilK (p : Nat) : Nat := (KS + p * p - 1) / (p * p)
structure PSt where
  cp : Nat
  cu : Nat
  fp : Nat
  fu : Nat
def stepSt (n : Nat) (s : PSt) : PSt :=
  if isPrimeB n then
    if isU1B n then ⟨s.cp + 1, s.cu + 1, s.fp + ceilK n, s.fu + ceilK n⟩
    else ⟨s.cp + 1, s.cu, s.fp + ceilK n, s.fu⟩
  else s
def stAt : Nat → PSt
  | 0 => ⟨0, 0, 0, 0⟩
  | n + 1 => stepSt (n + 1) (stAt n)
def lookD (tab : List (Nat × PSt)) (x : Nat) : PSt :=
  match tab.find? (fun e => e.1 == x) with
  | some e => e.2
  | none => stAt x
end MComp
end

section
namespace MComp
def PM : Nat := 20000000
def log2Lo : Rat := 6931471803 / 10000000000
def logLo (x : Nat) : Rat := (Nat.log2 x : Rat) * log2Lo + (1 - (2 ^ Nat.log2 x : Nat) / (x : Rat))
def sqrtUp (x : Nat) : Rat :=
  let s : Nat := 2 ^ (Nat.log2 x / 2)
  ((x : Rat) / s + s) / 2
def chebUp (x : Nat) : Rat :=
  if 0 < logLo x then sqrtUp x + 2 * (13863 / 10000) * x / logLo x else x
def s2P (tab : List (Nat × PSt)) (lo hi : Nat) : Rat :=
  if hi ≤ PM then (((lookD tab hi).fp - (lookD tab lo).fp : Nat) : Rat) / KS
  else if lo ≤ PM then (((lookD tab PM).fp - (lookD tab lo).fp : Nat) : Rat) / KS + 1 / PM
  else 1 / lo
def s2U (tab : List (Nat × PSt)) (lo hi : Nat) : Rat :=
  if hi ≤ PM then (((lookD tab hi).fu - (lookD tab lo).fu : Nat) : Rat) / KS
  else if lo ≤ PM then (((lookD tab PM).fu - (lookD tab lo).fu : Nat) : Rat) / KS + 1 / PM
  else 1 / lo
def cP (tab : List (Nat × PSt)) (lo hi : Nat) : Rat :=
  if hi ≤ PM then (((lookD tab hi).cp - (lookD tab lo).cp : Nat) : Rat) else chebUp hi
def cU (tab : List (Nat × PSt)) (lo hi : Nat) : Rat :=
  if hi ≤ PM then (((lookD tab hi).cu - (lookD tab lo).cu : Nat) : Rat) else chebUp hi
end MComp
end

section
namespace MComp
def prodF (cond : Nat → Bool) (f : Nat → Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => prodF cond f n * (if cond n then f n else 1)
def cntF (cond : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cntF cond n + (if cond n then 1 else 0)
def UL : List Nat := [13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173,
  181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293, 313, 317]
def ulProd : Nat → Nat
  | 0 => 1
  | l + 1 => ulProd l * UL.getD l 0
end MComp
namespace MComp
end MComp
end

section
namespace MComp
def smallPrimesL : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
  937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
  1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
  1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409,
  1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
  1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
  1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
  1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873,
  1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
  2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113,
  2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251,
  2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
  2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477,
  2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647,
  2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
  2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
  2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001,
  3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163,
  3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299,
  3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407,
  3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539,
  3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659,
  3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793,
  3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919,
  3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051,
  4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201,
  4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327,
  4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463]
def PSH : Nat :=
  1712206997547039466982080380802562617513640622660404539488732266867734052454912549211247312353510670872239109204835668619255337723406347697120578163621873004188676950202496281339613141723411755313851668223070201874897473765432878798797825303702315538257763183917479990736581855640357675819362115977545579162072041548861479842137949540240824044635600826131346583717289492135556898090908210310321583953545458293278373612303718136593713347898861174863307716186021231461352994801334844086370560863034312639820458008473225357563665749069971895913864646708678567318341055120382276955526692969603832181090329131437160325498703358342206988852834902205279045474841211815470529563730984412451072607041009386477982638899441242962956061280167336843818496872379760619421664276397568912114767324551934275021303521947691264955368056875918133507730726277661585927173243576194286843138980567823668819868297010390876136623551377521671698181784731418189823129810750377779267784511186426882600087182176517902536425298588948911945603727586511616832857611651189077032881319990509541384577233224043022983636859164543006737282909449089509941910034477021756197256306138778461273866586547626245709570305098305551070978626081565380687431353194121035701960864741842894158169783508406061505522573355999150397901038105721713910698581047286961635743226304064636262691668641269263871155270211131767040920771796814076191058091216279859206626354935145988591815472506221493598848403010368977985498273357704411623817469628683823807634962777935055117307137104627917130674478676202697456832490050411386675176334184218792989383445153088634013472791158113214998985325694669016457688316441160127453766404310719601084196494485508025226383190125498850912437235988221377088282846853321002821345148932702434206947782314406573635933913455786117433391418672835490673012301796655154950380144794559608208473257851290654036956224890277331837818736277225670
end MComp
end

section
namespace MComp
def fastP (n : Nat) : Bool := cond (Nat.blt n 4473) (isPrimeB n) (Nat.beq (Nat.gcd n PSH) 1)
def zeroSt : PSt := ⟨0, 0, 0, 0⟩
def addSt (a b : PSt) : PSt := ⟨a.cp + b.cp, a.cu + b.cu, a.fp + b.fp, a.fu + b.fu⟩
def contribF (n : Nat) : PSt :=
  cond (fastP n)
    (cond (n % 4 == 1 && decide (13 ≤ n)) ⟨1, 1, ceilK n, ceilK n⟩ ⟨1, 0, ceilK n, 0⟩)
    zeroSt
def segB (f : Nat) : Nat → Nat → PSt :=
  Nat.rec (motive := fun _ => Nat → Nat → PSt) (fun _ _ => zeroSt)
    (fun _ ih lo len => cond (Nat.beq len 0) zeroSt (cond (Nat.beq len 1) (contribF (lo + 1))
      (addSt (ih lo (len / 2)) (ih (lo + len / 2) (len - len / 2))))) f
def eqSt (a b : PSt) : Bool :=
  Nat.beq a.cp b.cp && Nat.beq a.cu b.cu && Nat.beq a.fp b.fp && Nat.beq a.fu b.fu
def chainOK : Nat → PSt → List (Nat × PSt) → Bool
  | _, _, [] => true
  | x, v, (y, w) :: rest =>
    Nat.ble x y && Nat.blt y 20007729 && eqSt w (addSt v (segB 64 x (y - x))) && chainOK y w rest
end MComp
end

section
namespace MComp
abbrev Lk := Nat → PSt
def tab3 (lk : Lk) (lo hi : Nat) : List (Nat × PSt) := [(lo, lk lo), (hi, lk hi), (PM, lk PM)]
def S2Pk (lk : Lk) (lo hi : Nat) : Rat := s2P (tab3 lk lo hi) lo hi
def S2Uk (lk : Lk) (lo hi : Nat) : Rat := s2U (tab3 lk lo hi) lo hi
def CPk (lk : Lk) (lo hi : Nat) : Rat := cP (tab3 lk lo hi) lo hi
def CUk (lk : Lk) (lo hi : Nat) : Rat := cU (tab3 lk lo hi) lo hi
def u1UpTo (z : Nat) : List Nat := (List.range (z + 1)).filter isU1B
def primesEx (z : Nat) (excl : List Nat) : List Nat :=
  (List.range (z + 1)).filter (fun p => isPrimeB p && !(excl.contains p))
def esym (f : Nat → Rat) : List Nat → Nat → Rat
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | p :: l, j + 1 => esym f l (j + 1) + f p * esym f l j
def altL (f : Nat → Rat) (l : List Nat) : Nat → Rat
  | 0 => esym f l 0
  | d + 1 => altL f l d + (-1) ^ (d + 1) * esym f l (d + 1)
def chooseN : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseN n k + chooseN n (k + 1)
def terrL (k : Nat) (c : Rat) : Nat → Rat
  | 0 => 0
  | d + 1 => terrL k c d + (chooseN k (d + 1) : Rat) * c ^ (d + 1)
def invSq (c : Nat) (p : Nat) : Rat := (c : Rat) / ((p : Rat) * p)
def resLin (lk : Lk) (q z pc dA : Nat) (excl : List Nat) : Rat × Rat :=
  let l := primesEx z excl
  ((1 - altL (invSq 1) l dA) / q + S2Pk lk z pc / q, terrL l.length 1 dA + CPk lk z pc)
def evalLin (c : Rat × Rat) (L : Rat) : Rat := c.1 * L + c.2
structure CConst where
  mU : Rat
  eU : Rat
  non : List (Rat × Rat)
  nonP : List Nat
  gainP : List Nat
  gain : List (Rat × Rat)
  s1 : Rat
  c1 : Rat
  s2 : Rat
  c2 : Rat
def mainUL (l : List Nat) (d : Nat) : Rat := 1 - altL (invSq 2) l d
def errUL (l : List Nat) (d : Nat) : Rat := terrL l.length 2 d
def cConst (lk : Lk) (z₁ z₂ pB pc d : Nat) : CConst :=
  let U := u1UpTo z₁
  let me := fun p => (mainUL (U.erase p) d, errUL (U.erase p) d)
  let np := primesEx z₂ [2, 5]
  let gp := u1UpTo z₂
  { mU := mainUL U d, eU := errUL U d, non := np.map me, nonP := np, gainP := gp,
    gain := gp.map me, s1 := S2Uk lk z₁ pB, c1 := CUk lk z₁ pB, s2 := S2Pk lk z₂ pc,
    c2 := CPk lk z₂ pc }
def nonQ (L μ : Rat) (p : Nat) (m : Rat × Rat) : Rat :=
  min (L / ((p : Rat) * p) * m.1 + μ * m.2) (23 / 25 * (L / ((p : Rat) * p)) * m.1 + 23 * μ * m.2)
def wholeQ (L μ : Rat) (p : Nat) : Rat := 23 / 25 * (L / ((p : Rat) * p)) + 3 * μ
def gainQ (L μ : Rat) (p : Nat) (m : Rat × Rat) : Rat := max (wholeQ L μ p - nonQ L μ p m) 0
def SF : Nat := 2 ^ 40
def cdiv (a b : Nat) : Nat := (a + b - 1) / b
def ceilF (x : Rat) : Nat := (-(-(x * SF)).floor).toNat
def floorF (x : Rat) : Nat := (x * SF).floor.toNat
structure PC where
  aU : Nat
  bU : Nat
  aL : Nat
  bL : Nat
  w : Nat
def mkPC (p : Nat) (m : Rat × Rat) : PC :=
  ⟨ceilF (m.1 / ((p : Rat) * p)), ceilF m.2, floorF (m.1 / ((p : Rat) * p)), floorF m.2,
    cdiv SF (p * p)⟩
def nonUp (L4 μ : Nat) (c : PC) : Nat :=
  min (cdiv (L4 * c.aU) 4 + μ * c.bU) (cdiv (23 * L4 * c.aU) 100 + 23 * μ * c.bU)
def nonLo (L4 μ : Nat) (c : PC) : Nat :=
  min (L4 * c.aL / 4 + μ * c.bL) (23 * L4 * c.aL / 100 + 23 * μ * c.bL)
def gainUp (L4 μ : Nat) (c : PC) : Nat := cdiv (23 * L4 * c.w) 100 + 3 * μ * SF - nonLo L4 μ c
def sumN : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumN xs
def maxN : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxN xs)
def kthN : Nat → List Nat → Nat
  | 0, l => maxN l
  | k + 1, l => kthN k (l.erase (maxN l))
structure CF where
  non : List PC
  gain : List PC
def mkCF (cc : CConst) : CF :=
  ⟨(cc.nonP.zip cc.non).map (fun pm => mkPC pm.1 pm.2),
    (cc.gainP.zip cc.gain).map (fun pm => mkPC pm.1 pm.2)⟩
def coreF (cc : CConst) (cf : CF) (L4 μ nS : Nat) : Rat :=
  let L : Rat := (L4 : Rat) / 4
  let gs := cf.gain.map (gainUp L4 μ)
  let T := kthN (nS - 1) gs
  23 * (2 * (L / 25) * cc.s1 + μ * 2 * cc.c1) + (L / 25 * cc.mU + μ * cc.eU) +
    ((sumN (cf.non.map (nonUp L4 μ)) + (nS * T + sumN (gs.map (· - T))) : Nat) : Rat) / SF +
    (L * cc.s2 + μ * cc.c2)
def nSOf (x : Nat) : Nat :=
  ((List.range 29).filter (fun l => ulProd (l + 1) * ulProd (l + 1) ≤ x * x + 1)).length
def nSOK (x : Nat) : Bool :=
  decide (nSOf x + 1 ≤ 30) && decide (x * x + 1 < ulProd (nSOf x + 1) * ulProd (nSOf x + 1))
def cConstOK (cc : CConst) : Bool :=
  decide (0 ≤ cc.mU) && cc.non.all (fun m => decide (0 ≤ m.1)) &&
    cc.gain.all (fun m => decide (0 ≤ m.1) && decide (m.1 ≤ 23 / 25))
def admBk (m : Nat) : Bool :=
  (m % 8 == 1 || m % 8 == 2 || m % 8 == 5) && m % 3 != 0 && m % 7 != 0 && m % 11 != 0 &&
    m % 19 != 0 && m % 23 != 0
def chainK (G X₂ : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, T => if T < X₂ then 0 else 1 + chainK G X₂ f (T / G)
def pellTermK (N Y m : Nat) : Nat :=
  if admBk m then chainK (max 9 (4 * m)) (m * (Y + 1) ^ 2 - 1) (N ^ 2 + 1) (N ^ 2) else 0
def midQ (lk : Lk) (N pc Y : Nat) : Rat :=
  let h := max pc (min Y (Nat.sqrt N))
  N * S2Pk lk pc h + CPk lk pc Y
def u1TailQ (lk : Lk) (N pT Y : Nat) : Rat :=
  let a := max pT (min Y (Nat.sqrt N))
  let b := max a (min Y (Nat.sqrt (2 * N)))
  2 * (N * S2Uk lk pT a + CUk lk pT a) + 2 * CUk lk a b + CUk lk b Y
def admCnt (lo : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => admCnt lo k + cond (admBk (lo + k + 1)) 1 0
def admBlock : Nat := 1000
def admPreOK : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | c :: cs, i, acc => Nat.beq c acc && admPreOK cs (i + 1) (acc + admCnt (i * admBlock) admBlock)
def admUpTo (pre : List Nat) (M : Nat) : Nat :=
  pre.getD (M / admBlock) 0 + admCnt (M / admBlock * admBlock) (M % admBlock)
def pellSum (N Y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => pellSum N Y k + pellTermK N Y (k + 1)
def pellQ (pre : List Nat) (N Y K : Nat) : Option Nat :=
  let M := (N ^ 2 + 1) / (Y + 1) ^ 2
  if K ≤ M ∧ M / admBlock < pre.length ∧
      (K = M ∨ N ^ 2 / max 9 (4 * (K + 1)) < (K + 1) * (Y + 1) ^ 2 - 1) then
    some (pellSum N Y K + (admUpTo pre M - admUpTo pre K))
  else none
def tailQ (lk : Lk) (pre : List Nat) (N pT Y K : Nat) : Option Rat :=
  (pellQ pre N Y K).map (fun s => u1TailQ lk N pT Y + s)
def smallW : List Nat := [3, 5, 7, 11, 13, 17, 19, 23]
def bigProd : Nat → Nat
  | 0 => 1
  | 1 => 29
  | 2 => 29 * 31
  | 3 => 29 * 31 * 37
  | 4 => 29 * 31 * 37 * 41
  | 5 => 29 * 31 * 37 * 41 * 43
  | _ => 29 * 31 * 37 * 41 * 43 * 47
def subl : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => subl xs ++ (subl xs).map (x :: ·)
def incr : List Nat → Bool
  | a :: b :: rest => Nat.blt a b && incr (b :: rest)
  | _ => true
structure DiscE where
  e : Nat
  qs : List Nat
  P : Nat
  Ssum : Nat
  bn : Nat
structure StrE where
  e : Nat
  qs : List Nat
  u : Nat
  bm : Nat
  ch : List DiscE
def twoC (e : Nat) : Nat := if e = 3 then 4 else if e = 2 then 2 else 1
def strBm (e : Nat) (qs : List Nat) (u : Nat) : Nat := 2 ^ e * qs.prod * bigProd u
def KE : Nat := 2 ^ 20
def strOK (aN bN Y En : Nat) (s : StrE) : Bool :=
  let w := s.qs.length + s.u
  Nat.ble (twoC s.e * 2 ^ w * aN * KE) En ||
    s.ch.any (fun d =>
      Nat.beq d.e s.e && d.qs.all (fun q => s.qs.contains q) &&
      Nat.ble (2 ^ (w - d.qs.length) * (d.Ssum * aN * s.bm + d.bn * bN * Y) * KE)
        (En * d.P * s.bm))
def exOK (strs : List StrE) (bNs : List Nat) (aN Y xb En : Nat) : Bool :=
  match strs, bNs with
  | s :: ss, bN :: bs => !Nat.ble s.bm xb || (strOK aN bN Y En s && exOK ss bs aN Y xb En)
  | [], _ => true
  | _ :: _, [] => false
def bNsOf (N : Nat) (strs : List StrE) : List Nat :=
  strs.map (fun s => Nat.sqrt (N * s.bm + 1) + 1 + s.bm)
def exAN (N xb Y : Nat) : Nat := N + 1 + (N * xb + 1) / ((Y + 1) * (Y + 1)) * Y
def bucketsGo (N : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | f + 1, xa =>
    if xa < N then
      let xb := min N (max (xa + 1) (xa * 13 / 10))
      (xa, xb) :: bucketsGo N f xb
    else []
def buckets (N : Nat) : List (Nat × Nat) := bucketsGo N N 1
structure BkD where
  Y : Nat
  En : Nat
def shQ (lk : Lk) (strs : List StrE) (bNs : List Nat) (N pc : Nat) (xb : Nat) (d : BkD) :
    Option Rat :=
  if 1 ≤ d.Y ∧ exOK strs bNs (exAN N xb d.Y) d.Y xb d.En then
    some (midQ lk N pc d.Y + (d.En : Rat) / ((d.Y : Rat) * KE))
  else none
def maxBk (f : Nat × Nat → BkD → Option Rat) : List (Nat × Nat) → List BkD → Option Rat
  | [], [] => some 0
  | b :: bs, d :: ds =>
    match f b d, maxBk f bs ds with
    | some x, some y => some (max x y)
    | _, _ => none
  | _, _ => none
structure Prm2 where
  z : Nat
  dA : Nat
  zB : Nat
  dB : Nat
  z₁ : Nat
  z₂ : Nat
  dC : Nat
  pc : Nat
  pB : Nat
  Yt : Nat
  Kt : Nat
def prmOK (p : Prm2) : Bool :=
  p.dA % 2 == 1 && p.dB % 2 == 1 && p.dC % 2 == 1 && decide (5 ≤ p.z₂) && decide (1 ≤ p.Yt)
structure Strs where
  any5 : List StrE
  odd : List StrE
  even : List StrE
def caseIbQ (lk : Lk) (S : Strs) (N : Nat) (p : Prm2) (ds : List BkD) : Option Rat :=
  let r := resLin lk 25 p.z p.pc p.dA [5]
  let bNs := bNsOf N S.any5
  if decide (0 ≤ r.1) then
    (maxBk (fun b d => (shQ lk S.any5 bNs N p.pc b.2 d).map
      (fun s => evalLin r ((N + 1 - b.1 : Nat) : Rat) + s)) (buckets N) ds).map (fun m => 2 * m)
  else none
def caseIIQ (lk : Lk) (pre : List Nat) (S : Strs) (N : Nat) (p : Prm2) (ds : List BkD) :
    Option Rat :=
  let r := resLin lk 25 p.z p.pc p.dA [2, 5]
  let cc := cConst lk p.z₁ p.z₂ p.pB p.pc p.dC
  let cf := mkCF cc
  let bNs := bNsOf N S.even
  if cConstOK cc && decide (0 ≤ r.1) then
    match tailQ lk pre N p.pB p.Yt p.Kt,
      maxBk (fun b d => if nSOK b.2 then (shQ lk S.even bNs N p.pc b.2 d).map (fun s =>
        min (coreF cc cf (2 * (2 * N + 1 - b.1)) 2 (nSOf b.2))
          (coreF cc cf (4 * N) 1 (nSOf b.2)) + s) else none) (buckets N) ds with
    | some t, some m => some (2 * evalLin r (N : Rat) + m + t)
    | _, _ => none
  else none
def below (lo : Nat) : Option Rat → Bool
  | some v => decide (v < ((lo : Rat) - 6) / 25)
  | none => false
def rootCnt (b m : Nat) : Nat := ((List.range b).filter (fun s => s * s * m % b == 1 % b)).length
def gLocL (e : Nat) (qs : List Nat) (m : Nat) : Nat :=
  rootCnt (2 ^ e) m * (qs.map (fun q => rootCnt q m)).prod
def discGo (e : Nat) (qs : List Nat) (P Ssum bn : Nat) : Nat → Nat → Nat → Bool
  | 0, _, G => Nat.beq G Ssum
  | f + 1, m, G =>
    (Nat.ble P m || Nat.ble (P * (G + gLocL e qs m)) (Ssum * m + bn)) &&
      discGo e qs P Ssum bn f (m + 1) (G + gLocL e qs m)
def discOK (d : DiscE) : Bool :=
  decide (d.e ≤ 3) && incr d.qs && Nat.blt 0 d.P && Nat.beq d.P (2 ^ d.e * d.qs.prod) &&
    discGo d.e d.qs d.P d.Ssum d.bn d.P 1 0
def discBEq (a b : DiscE) : Bool :=
  Nat.beq a.e b.e && decide (a.qs = b.qs) && Nat.beq a.P b.P && Nat.beq a.Ssum b.Ssum &&
    Nat.beq a.bn b.bn
def consOK (ci e : Nat) (qs : List Nat) : Bool :=
  if ci = 0 then !qs.contains 5 else if ci = 1 then Nat.beq e 0 else decide (1 ≤ e)
def strValid (disc : List DiscE) (s : StrE) : Bool :=
  decide (s.e ≤ 3) && Nat.beq s.bm (strBm s.e s.qs s.u) && s.ch.all (fun d => disc.any (discBEq d))
def sortedBm : List StrE → Bool
  | a :: b :: rest => Nat.ble a.bm b.bm && sortedBm (b :: rest)
  | _ => true
def keysOf (ci e : Nat) : List (List Nat × Nat) :=
  (subl smallW).flatMap (fun qs =>
    ((List.range 6).filter (fun u => consOK ci e qs && Nat.ble (strBm e qs u) 6200000)).map
      (fun u => (qs, u)))
def completeE (ci e : Nat) (strs : List StrE) : Bool :=
  (keysOf ci e).all (fun k => strs.any (fun s => Nat.beq s.e e && decide (s.qs = k.1) && Nat.beq s.u k.2))
end MComp
end

section
namespace MComp
end MComp
end

section
namespace M848
open Finset
open MComp
lemma minFacAux_prime {n : ℕ} (hn : n.Prime) : ∀ f k, 2 ≤ k → MComp.minFacAux n k f = n := by
  intro f
  induction f with
  | zero => intro k _; rfl
  | succ f ih =>
    intro k hk
    simp only [MComp.minFacAux]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : k ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hn.eq_one_or_self_of_dvd k hdvd with h | h
      · omega
      · subst h; push Not at h1; nlinarith
    · exact ih (k + 2) (by omega)
lemma isPrimeB_of_prime {n : ℕ} (hn : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  have h2 := hn.two_le
  have hlt : ¬ n < 2 := by omega
  simp only [hlt, ↓reduceIte]
  split_ifs with he
  · have : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using he)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp this
    simp [this]
  · simp [minFacAux_prime hn n 3 (by norm_num)]
lemma isU1B_of_isU1 {n : ℕ} (hn : IsU1 n) : isU1B n = true := by
  unfold isU1B
  simp [isPrimeB_of_prime hn.1, hn.2.1, hn.2.2]
def accP (lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter (fun n => isPrimeB n = true)
def accU (lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter (fun n => isU1B n = true)
lemma Ioc_succ (n : ℕ) : Ioc 0 (n + 1) = insert (n + 1) (Ioc 0 n) := by
  ext x; simp only [mem_Ioc, mem_insert]; omega
lemma isPrimeB_of_isU1B {n : ℕ} (h : isU1B n = true) : isPrimeB n = true := by
  unfold isU1B at h; simp only [Bool.and_eq_true] at h; exact h.1.1
theorem stAt_spec (n : ℕ) :
    (stAt n).cp = (accP 0 n).card ∧ (stAt n).cu = (accU 0 n).card ∧
    (stAt n).fp = ∑ p ∈ accP 0 n, ceilK p ∧ (stAt n).fu = ∑ p ∈ accU 0 n, ceilK p := by
  induction n with
  | zero => simp [stAt, accP, accU]
  | succ n ih =>
    have hnot : n + 1 ∉ Ioc 0 n := by simp
    have hP : accP 0 (n + 1) = if isPrimeB (n + 1) = true then insert (n + 1) (accP 0 n)
        else accP 0 n := by
      unfold accP; rw [Ioc_succ, filter_insert]
    have hU : accU 0 (n + 1) = if isU1B (n + 1) = true then insert (n + 1) (accU 0 n)
        else accU 0 n := by
      unfold accU; rw [Ioc_succ, filter_insert]
    have hnP : n + 1 ∉ accP 0 n := fun h => hnot (mem_filter.mp h).1
    have hnU : n + 1 ∉ accU 0 n := fun h => hnot (mem_filter.mp h).1
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [stAt, stepSt]
    cases hp : isPrimeB (n + 1) with
    | true =>
      cases hu : isU1B (n + 1) with
      | true =>
        simp only [ite_true, hP, hp, hU, hu, card_insert_of_notMem hnP,
          card_insert_of_notMem hnU, sum_insert hnP, sum_insert hnU]
        refine ⟨by rw [h1], by rw [h2], by rw [h3]; ring, by rw [h4]; ring⟩
      | false =>
        simp only [ite_true, Bool.false_eq_true, ite_false, hP, hp, hU, hu,
          card_insert_of_notMem hnP, sum_insert hnP]
        refine ⟨by rw [h1], h2, by rw [h3]; ring, h4⟩
    | false =>
      have hu : isU1B (n + 1) = false := by
        cases h : isU1B (n + 1)
        · rfl
        · rw [isPrimeB_of_isU1B h] at hp; exact absurd hp (by simp)
      simp only [Bool.false_eq_true, ite_false, hP, hp, hU, hu]
      exact ⟨h1, h2, h3, h4⟩
lemma lookD_eq {tab : List (ℕ × PSt)} (htab : ∀ e ∈ tab, e.2 = stAt e.1) (x : ℕ) :
    lookD tab x = stAt x := by
  unfold lookD
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hx := List.find?_some he
    simp only [beq_iff_eq] at hx
    rw [htab e hmem, hx]
  · rfl
noncomputable def S2 (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / ((p : ℝ) * p)
def primesIn (lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter Nat.Prime
def u1In (lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter IsU1
lemma S2_mono {P Q : Finset ℕ} (h : P ⊆ Q) : S2 P ≤ S2 Q :=
  sum_le_sum_of_subset_of_nonneg h (fun p _ _ => by positivity)
lemma primesIn_sub_accP (lo hi : ℕ) : primesIn lo hi ⊆ accP lo hi := fun p hp => by
  simp only [primesIn, accP, mem_filter] at hp ⊢; exact ⟨hp.1, isPrimeB_of_prime hp.2⟩
lemma u1In_sub_accU (lo hi : ℕ) : u1In lo hi ⊆ accU lo hi := fun p hp => by
  simp only [u1In, accU, mem_filter] at hp ⊢; exact ⟨hp.1, isU1B_of_isU1 hp.2⟩
lemma Ioc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Ioc a c = Ioc a b ∪ Ioc b c := by
  ext x; simp only [mem_Ioc, mem_union]; omega
lemma Ioc_disj (a b c : ℕ) : Disjoint (Ioc a b) (Ioc b c) := by
  rw [disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
lemma filter_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → Bool) :
    (Ioc a c).filter (fun n => f n = true) =
      (Ioc a b).filter (fun n => f n = true) ∪ (Ioc b c).filter (fun n => f n = true) := by
  rw [Ioc_split hab hbc, filter_union]
lemma filter_disj (a b c : ℕ) (f : ℕ → Bool) :
    Disjoint ((Ioc a b).filter (fun n => f n = true)) ((Ioc b c).filter (fun n => f n = true)) :=
  disjoint_filter_filter (Ioc_disj a b c)
lemma inv_sq_le_ceilK {p : ℕ} (hp : 1 ≤ p) : 1 / ((p : ℝ) * p) ≤ (ceilK p : ℝ) / KS := by
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have h : KS ≤ ceilK p * (p * p) := by
    unfold ceilK
    have h1 := Nat.lt_div_mul_add (a := KS + p * p - 1) hpp
    have hK : 1 ≤ KS := by unfold KS; norm_num
    generalize (KS + p * p - 1) / (p * p) * (p * p) = y at h1 ⊢
    omega
  have hR : (KS : ℝ) ≤ (ceilK p : ℝ) * ((p : ℝ) * p) := by exact_mod_cast h
  have hK : (0 : ℝ) < KS := by unfold KS; positivity
  have hp' : (0 : ℝ) < (p : ℝ) * p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  rw [div_le_div_iff₀ hp' hK]; linarith
lemma S2_accP_le (lo hi : ℕ) :
    S2 (accP lo hi) ≤ (((stAt hi).fp - (stAt lo).fp : ℕ) : ℝ) / KS := by
  by_cases h : lo ≤ hi
  · have hsplit := filter_split (Nat.zero_le lo) h isPrimeB
    have hdisj := filter_disj 0 lo hi isPrimeB
    have hfp : (stAt hi).fp = (stAt lo).fp + ∑ p ∈ accP lo hi, ceilK p := by
      rw [(stAt_spec hi).2.2.1, (stAt_spec lo).2.2.1]
      unfold accP; rw [hsplit, sum_union hdisj]
    rw [hfp, Nat.add_sub_cancel_left, Nat.cast_sum, sum_div]
    unfold S2
    apply sum_le_sum; intro p hp
    exact inv_sq_le_ceilK (by simp only [accP, mem_filter, mem_Ioc] at hp; omega)
  · have : accP lo hi = ∅ := by
      unfold accP; rw [filter_eq_empty_iff]; intro x hx; simp only [mem_Ioc] at hx; omega
    rw [this]; unfold S2; simp only [sum_empty]; positivity
lemma S2_accU_le (lo hi : ℕ) :
    S2 (accU lo hi) ≤ (((stAt hi).fu - (stAt lo).fu : ℕ) : ℝ) / KS := by
  by_cases h : lo ≤ hi
  · have hsplit := filter_split (Nat.zero_le lo) h isU1B
    have hdisj := filter_disj 0 lo hi isU1B
    have hfu : (stAt hi).fu = (stAt lo).fu + ∑ p ∈ accU lo hi, ceilK p := by
      rw [(stAt_spec hi).2.2.2, (stAt_spec lo).2.2.2]
      unfold accU; rw [hsplit, sum_union hdisj]
    rw [hfu, Nat.add_sub_cancel_left, Nat.cast_sum, sum_div]
    unfold S2
    apply sum_le_sum; intro p hp
    exact inv_sq_le_ceilK (by simp only [accU, mem_filter, mem_Ioc] at hp; omega)
  · have : accU lo hi = ∅ := by
      unfold accU; rw [filter_eq_empty_iff]; intro x hx; simp only [mem_Ioc] at hx; omega
    rw [this]; unfold S2; simp only [sum_empty]; positivity
lemma card_accP_le (lo hi : ℕ) : (accP lo hi).card ≤ (stAt hi).cp - (stAt lo).cp := by
  by_cases h : lo ≤ hi
  · have hsplit := filter_split (Nat.zero_le lo) h isPrimeB
    have hdisj := filter_disj 0 lo hi isPrimeB
    have : (stAt hi).cp = (stAt lo).cp + (accP lo hi).card := by
      rw [(stAt_spec hi).1, (stAt_spec lo).1]; unfold accP; rw [hsplit, card_union_of_disjoint hdisj]
    omega
  · have : accP lo hi = ∅ := by
      unfold accP; rw [filter_eq_empty_iff]; intro x hx; simp only [mem_Ioc] at hx; omega
    rw [this]; simp
lemma card_accU_le (lo hi : ℕ) : (accU lo hi).card ≤ (stAt hi).cu - (stAt lo).cu := by
  by_cases h : lo ≤ hi
  · have hsplit := filter_split (Nat.zero_le lo) h isU1B
    have hdisj := filter_disj 0 lo hi isU1B
    have : (stAt hi).cu = (stAt lo).cu + (accU lo hi).card := by
      rw [(stAt_spec hi).2.1, (stAt_spec lo).2.1]; unfold accU; rw [hsplit, card_union_of_disjoint hdisj]
    omega
  · have : accU lo hi = ∅ := by
      unfold accU; rw [filter_eq_empty_iff]; intro x hx; simp only [mem_Ioc] at hx; omega
    rw [this]; simp
lemma sum_inv_sq_Ioc_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ n ∈ Ioc a b, 1 / ((n : ℝ) * n) ≤ 1 / a - 1 / max a b := by
  induction b with
  | zero => rw [show Ioc a 0 = ∅ by ext; simp]; simp
  | succ b ih =>
    by_cases hab : b < a
    · have : Ioc a (b + 1) = ∅ := by
        ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
      rw [this, max_eq_left (by omega)]; simp
    · push Not at hab
      have hins : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      rw [hins, sum_insert (by simp), max_eq_right (by omega)]
      rw [max_eq_right hab] at ih
      have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      have key : 1 / (((b + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) ≤ 1 / (b : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
lemma S2_tail_le {a : ℕ} (ha : 1 ≤ a) (P : Finset ℕ) (b : ℕ) (hP : P ⊆ Ioc a b) :
    S2 P ≤ 1 / a := by
  have h1 := sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => by positivity : ∀ p ∈ Ioc a b,
    p ∉ P → (0 : ℝ) ≤ 1 / ((p : ℝ) * p))
  have h2 := sum_inv_sq_Ioc_le ha b
  have : (0 : ℝ) ≤ 1 / max (a : ℝ) b := by positivity
  unfold S2; push_cast at h2; linarith
lemma logLo_le_log (x : ℕ) (hx : 1 ≤ x) : ((logLo x : ℚ) : ℝ) ≤ Real.log x := by
  unfold logLo log2Lo
  set k := Nat.log2 x
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsplit : Real.log x = k * Real.log 2 + Real.log (x / 2 ^ k) := by
    rw [Real.log_div hxR.ne' h2k.ne', Real.log_pow]; ring
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hxR h2k)
  have hl2 := Real.log_two_gt_d9
  have hk : (0 : ℝ) ≤ k := by positivity
  push_cast
  rw [hsplit]
  rw [inv_div] at hlog
  nlinarith
lemma sqrt_le_sqrtUp (x : ℕ) : Real.sqrt x ≤ ((sqrtUp x : ℚ) : ℝ) := by
  unfold sqrtUp
  set s : ℕ := 2 ^ (Nat.log2 x / 2)
  have hs : (0 : ℝ) < s := by positivity
  push_cast
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ x by positivity)
  have : (Real.sqrt x - s) ^ 2 ≥ 0 := sq_nonneg _
  rw [div_add' _ _ _ hs.ne', le_div_iff₀ (by norm_num), le_div_iff₀ hs]
  nlinarith
lemma card_primesIn_le_cheb (lo x : ℕ) (hx : 2 ≤ x) :
    ((primesIn lo x).card : ℝ) ≤ ((chebUp x : ℚ) : ℝ) := by
  have hsub : primesIn lo x ⊆ Nat.primesLE x := by
    intro p hp; simp only [primesIn, mem_filter, mem_Ioc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
  have h1 : ((primesIn lo x).card : ℝ) ≤ (Nat.primesLE x).card := by
    exact_mod_cast card_le_card hsub
  unfold chebUp
  split_ifs with hpos
  · have hc := card_primesLE_le x hx
    have hlo := logLo_le_log x (by omega)
    have hposR : (0 : ℝ) < ((logLo x : ℚ) : ℝ) := by exact_mod_cast hpos
    have hsq := sqrt_le_sqrtUp x
    have hl4 : Real.log 4 ≤ 13863 / 10000 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    have hxR : (0 : ℝ) ≤ x := by positivity
    have hlogpos : 0 < Real.log x := lt_of_lt_of_le hposR hlo
    have h3 : 2 * Real.log 4 * x / Real.log x ≤ 2 * (13863 / 10000) * x / ((logLo x : ℚ) : ℝ) := by
      have hl4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc 2 * Real.log 4 * x / Real.log x ≤ 2 * (13863 / 10000) * x / Real.log x := by
            gcongr
        _ ≤ 2 * (13863 / 10000) * x / ((logLo x : ℚ) : ℝ) := by
            apply div_le_div_of_nonneg_left (by positivity) hposR hlo
    push_cast
    linarith
  · have : (Nat.primesLE x).card ≤ x := by
      calc (Nat.primesLE x).card ≤ (Ioc 0 x).card := by
            apply card_le_card; intro p hp
            have := Nat.mem_primesLE.mp hp
            simp only [mem_Ioc]; exact ⟨this.2.pos, this.1⟩
        _ = x := by simp
    push_cast
    exact h1.trans (by exact_mod_cast this)
lemma PM_pos : (1 : ℕ) ≤ PM := by unfold PM; norm_num
lemma S2_union_le (A B : Finset ℕ) : S2 (A ∪ B) ≤ S2 A + S2 B := by
  unfold S2
  have := sum_union_inter (s₁ := A) (s₂ := B) (f := fun p => 1 / ((p : ℝ) * p))
  have : 0 ≤ ∑ p ∈ A ∩ B, 1 / ((p : ℝ) * p) := sum_nonneg (fun p _ => by positivity)
  linarith
section
variable {tab : List (ℕ × PSt)} (htab : ∀ e ∈ tab, e.2 = stAt e.1)
include htab
theorem S2_primesIn_le (lo hi : ℕ) : S2 (primesIn lo hi) ≤ ((s2P tab lo hi : ℚ) : ℝ) := by
  unfold s2P
  simp only [lookD_eq htab]
  split_ifs with h1 h2
  · push_cast
    exact (S2_mono (primesIn_sub_accP lo hi)).trans (S2_accP_le lo hi)
  · push_cast
    have hsub : primesIn lo hi ⊆ accP lo PM ∪ primesIn PM hi := by
      intro p hp
      simp only [primesIn, accP, mem_filter, mem_Ioc, mem_union] at hp ⊢
      by_cases hpM : p ≤ PM
      · left; exact ⟨⟨hp.1.1, hpM⟩, isPrimeB_of_prime hp.2⟩
      · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have e1 := S2_mono hsub
    have e2 : S2 (accP lo PM ∪ primesIn PM hi) ≤ S2 (accP lo PM) + S2 (primesIn PM hi) := by
      exact S2_union_le _ _
    have e3 := S2_accP_le lo PM
    have e4 := S2_tail_le PM_pos (primesIn PM hi) hi (filter_subset _ _)
    linarith
  · push_cast
    have := S2_tail_le (show 1 ≤ lo by have := PM_pos; unfold PM at *; omega) (primesIn lo hi) hi
      (filter_subset _ _)
    exact this
theorem S2_u1In_le (lo hi : ℕ) : S2 (u1In lo hi) ≤ ((s2U tab lo hi : ℚ) : ℝ) := by
  unfold s2U
  simp only [lookD_eq htab]
  split_ifs with h1 h2
  · push_cast
    exact (S2_mono (u1In_sub_accU lo hi)).trans (S2_accU_le lo hi)
  · push_cast
    have hsub : u1In lo hi ⊆ accU lo PM ∪ u1In PM hi := by
      intro p hp
      simp only [u1In, accU, mem_filter, mem_Ioc, mem_union] at hp ⊢
      by_cases hpM : p ≤ PM
      · left; exact ⟨⟨hp.1.1, hpM⟩, isU1B_of_isU1 hp.2⟩
      · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have e1 := S2_mono hsub
    have e2 : S2 (accU lo PM ∪ u1In PM hi) ≤ S2 (accU lo PM) + S2 (u1In PM hi) := by
      exact S2_union_le _ _
    have e3 := S2_accU_le lo PM
    have e4 := S2_tail_le PM_pos (u1In PM hi) hi (filter_subset _ _)
    linarith
  · push_cast
    exact S2_tail_le (show 1 ≤ lo by have := PM_pos; unfold PM at *; omega) (u1In lo hi) hi (filter_subset _ _)
theorem card_primesIn_le (lo hi : ℕ) : ((primesIn lo hi).card : ℝ) ≤ ((cP tab lo hi : ℚ) : ℝ) := by
  unfold cP
  simp only [lookD_eq htab]
  split_ifs with h1
  · push_cast
    exact_mod_cast (card_le_card (primesIn_sub_accP lo hi)).trans (card_accP_le lo hi)
  · exact card_primesIn_le_cheb lo hi (by unfold PM at h1; omega)
theorem card_u1In_le (lo hi : ℕ) : ((u1In lo hi).card : ℝ) ≤ ((cU tab lo hi : ℚ) : ℝ) := by
  unfold cU
  simp only [lookD_eq htab]
  split_ifs with h1
  · push_cast
    exact_mod_cast (card_le_card (u1In_sub_accU lo hi)).trans (card_accU_le lo hi)
  · have hsub : u1In lo hi ⊆ primesIn lo hi := fun p hp => by
      simp only [u1In, primesIn, mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    exact (by exact_mod_cast card_le_card hsub : ((u1In lo hi).card : ℝ) ≤ (primesIn lo hi).card).trans
      (card_primesIn_le_cheb lo hi (by unfold PM at h1; omega))
end
end M848
end

section
namespace M848
open Finset MComp
lemma minFacAux_spec {n : ℕ} (hodd : n % 2 = 1) : ∀ f k, k % 2 = 1 → 3 ≤ k →
    n < (k + 2 * f) * (k + 2 * f) → MComp.minFacAux n k f = n →
    ∀ d, k ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro k _hk _hk3 hlt _hres d hd hdd _hdvd
    have : k * k ≤ d * d := Nat.mul_le_mul hd hd
    simp only [mul_zero, add_zero] at hlt; omega
  | succ f ih =>
    intro k hk hk3 hlt hres d hd hdd hdvd
    simp only [MComp.minFacAux] at hres
    split_ifs at hres with h1 h2
    · have : k * k ≤ d * d := Nat.mul_le_mul hd hd
      omega
    ·
      push Not at h1
      have : k * k ≤ k := hres ▸ h1
      nlinarith
    · rcases Nat.lt_or_ge d (k + 2) with hlt2 | hge
      · rcases (show d = k ∨ d = k + 1 by omega) with rfl | rfl
        · exact h2 (by simpa using Nat.mod_eq_zero_of_dvd hdvd)
        · have h2k : 2 ∣ k + 1 := by omega
          have := Nat.dvd_trans h2k hdvd
          omega
      · exact ih (k + 2) (by omega) (by omega) (by nlinarith) hres d hge hdd hdvd
lemma prime_of_isPrimeB {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  by_cases h1 : n < 2
  · simp [h1] at h
  by_cases h2 : n % 2 = 0
  · simp only [h1, h2, ↓reduceIte, beq_self_eq_true, beq_iff_eq] at h
    subst h; exact Nat.prime_two
  simp only [h1, ↓reduceIte, beq_iff_eq, h2] at h
  have hodd : n % 2 = 1 := by omega
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | h3
  · omega
  · exact minFacAux_spec hodd n 3 rfl le_rfl (by nlinarith) h m h3 hmm hdvd
lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime :=
  ⟨prime_of_isPrimeB, isPrimeB_of_prime⟩
lemma isU1B_iff (n : ℕ) : isU1B n = true ↔ IsU1 n := by
  unfold isU1B IsU1
  simp only [Bool.and_eq_true, isPrimeB_iff, beq_iff_eq, decide_eq_true_eq]
  tauto
lemma cntF_eq (cond : ℕ → Bool) (n : ℕ) :
    cntF cond n = ((range n).filter (fun p => cond p = true)).card := by
  induction n with
  | zero => simp [cntF]
  | succ n ih =>
    rw [cntF, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rw [add_zero]
lemma UL_spec : ∀ j < 30, isU1B (UL.getD j 0) = true ∧ cntF isU1B (UL.getD j 0) = j := by
  decide +kernel
lemma count_U1_eq (n : ℕ) : Nat.count IsU1 n = cntF isU1B n := by
  rw [Nat.count_eq_card_filter_range, cntF_eq]
  congr 1; apply filter_congr; intro p _; rw [isU1B_iff]
lemma u1_eq_UL {j : ℕ} (hj : j < 30) : u1 j = UL.getD j 0 := by
  obtain ⟨h1, h2⟩ := UL_spec j hj
  have hU : IsU1 (UL.getD j 0) := (isU1B_iff _).mp h1
  unfold u1
  conv_lhs => rw [← h2, ← count_U1_eq]
  exact Nat.nth_count hU
lemma midP_sub_primesIn (z w : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    midP z w Q ⊆ primesIn z w := fun p hp => by
  simp only [midP, primesIn, mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
lemma midP_sub_u1In (z w : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ p, Q p → IsU1 p) :
    midP z w Q ⊆ u1In z w := fun p hp => by
  simp only [midP, u1In, mem_filter] at hp ⊢; exact ⟨hp.1, hQ p hp.2.2⟩
section
variable {tab : List (ℕ × PSt)} (htab : ∀ e ∈ tab, e.2 = stAt e.1)
include htab
end
lemma ulProd_eq (n : ℕ) : ulProd n = ∏ j ∈ range n, UL.getD j 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ulProd, ih, prod_range_succ]
lemma ulProd_u1 {n : ℕ} (hn : n ≤ 30) : ulProd n = ∏ j ∈ range n, u1 j := by
  rw [ulProd_eq]; apply prod_congr rfl; intro j hj
  rw [u1_eq_UL (by have := mem_range.mp hj; omega)]
section
variable {tab : List (ℕ × PSt)} (htab : ∀ e ∈ tab, e.2 = stAt e.1)
include htab
end
end M848
end

section
namespace M848
open Finset MComp
lemma chooseN_eq : ∀ n k, chooseN n k = n.choose k
  | _, 0 => by simp [chooseN]
  | 0, k + 1 => by simp [chooseN]
  | n + 1, k + 1 => by
    simp only [chooseN, chooseN_eq n k, chooseN_eq n (k + 1), Nat.choose_succ_succ]
lemma esym_eq (f : ℕ → ℚ) : ∀ (l : List ℕ), l.Nodup → ∀ j,
    ((esym f l j : ℚ) : ℝ) = ∑ T ∈ powersetCard j l.toFinset, ∏ p ∈ T, ((f p : ℚ) : ℝ)
  | [], _, 0 => by simp [esym]
  | [], _, j + 1 => by
    rw [List.toFinset_nil, powersetCard_eq_empty.mpr (by simp)]; simp [esym]
  | p :: l, _, 0 => by simp [esym]
  | p :: l, h, j + 1 => by
    have hnd := (List.nodup_cons.mp h)
    have hp : p ∉ l.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons, powersetCard_succ_insert hp, sum_union, sum_image]
    · simp only [esym]
      push_cast
      rw [esym_eq f l hnd.2 (j + 1), esym_eq f l hnd.2 j, mul_sum]
      congr 1
      apply sum_congr rfl
      intro T hT
      have hpT : p ∉ T := fun hpT => hp ((mem_powersetCard.mp hT).1 hpT)
      rw [prod_insert hpT]
    · intro T₁ h₁ T₂ h₂ he
      have hp₁ : p ∉ T₁ := fun hpT => hp ((mem_powersetCard.mp h₁).1 hpT)
      have hp₂ : p ∉ T₂ := fun hpT => hp ((mem_powersetCard.mp h₂).1 hpT)
      rw [← erase_insert hp₁, ← erase_insert hp₂]
      exact congrArg (fun s => s.erase p) he
    · rw [disjoint_left]
      intro T h₁ h₂
      obtain ⟨T', _, rfl⟩ := mem_image.mp h₂
      exact hp ((mem_powersetCard.mp h₁).1 (mem_insert_self p T'))
lemma altL_eq (f : ℕ → ℚ) (l : List ℕ) : ∀ d,
    altL f l d = ∑ j ∈ range (d + 1), (-1) ^ j * esym f l j
  | 0 => by simp [altL]
  | d + 1 => by rw [altL, altL_eq f l d, sum_range_succ (n := d + 1)]
lemma altE_eq_sum (P : Finset ℕ) (v : ℕ → ℝ) (d : ℕ) :
    altE P v d = ∑ j ∈ range (d + 1), (-1) ^ j * ∑ T ∈ powersetCard j P, ∏ p ∈ T, v p := by
  unfold altE
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (d + 1))
    (fun T hT => by simp only [mem_filter, mem_range] at hT ⊢; omega)]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  have hset : (P.powerset.filter (fun T => T.card ≤ d)).filter (fun T => T.card = j) =
      powersetCard j P := by
    ext T
    simp only [mem_filter, mem_powerset, mem_powersetCard, mem_range] at hj ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hset]
  apply sum_congr rfl
  intro T hT
  rw [(mem_powersetCard.mp hT).2]
theorem altE_toFinset (f : ℕ → ℚ) (l : List ℕ) (hl : l.Nodup) (d : ℕ) :
    altE l.toFinset (fun p => ((f p : ℚ) : ℝ)) d = ((altL f l d : ℚ) : ℝ) := by
  rw [altE_eq_sum, altL_eq]
  push_cast
  apply sum_congr rfl
  intro j _
  rw [esym_eq f l hl j]
lemma terrL_eq (k : ℕ) (c : ℚ) : ∀ d,
    terrL k c d = ∑ j ∈ range d, (k.choose (j + 1) : ℚ) * c ^ (j + 1)
  | 0 => by simp [terrL]
  | d + 1 => by rw [terrL, terrL_eq k c d, sum_range_succ, chooseN_eq]
theorem truncErr_const (P : Finset ℕ) (c : ℚ) (d : ℕ) :
    truncErr P (fun _ => ((c : ℚ) : ℝ)) d = ((terrL P.card c d : ℚ) : ℝ) := by
  unfold truncErr
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (d + 1))
    (fun T hT => by simp only [mem_filter, mem_range] at hT ⊢; omega)]
  rw [terrL_eq, sum_range_succ']
  have h0 : ((P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d)).filter
      (fun T => T.card = 0)) = ∅ := by
    ext T
    simp only [mem_filter, mem_powerset, notMem_empty, iff_false, not_and]
    rintro ⟨_, hne, _⟩ h0
    exact hne.ne_empty (card_eq_zero.mp h0)
  rw [h0, sum_empty, add_zero]
  push_cast
  apply sum_congr rfl
  intro j hj
  have hset : (P.powerset.filter (fun T => T.Nonempty ∧ T.card ≤ d)).filter
      (fun T => T.card = j + 1) = powersetCard (j + 1) P := by
    ext T
    simp only [mem_filter, mem_powerset, mem_powersetCard, mem_range] at hj ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_, by omega⟩, h3⟩
      exact card_pos.mp (by omega)
  rw [hset]
  have : ∀ T ∈ powersetCard (j + 1) P, ∏ _p ∈ T, ((c : ℚ) : ℝ) = ((c : ℚ) : ℝ) ^ (j + 1) := by
    intro T hT
    rw [prod_const, (mem_powersetCard.mp hT).2]
  rw [sum_congr rfl this, sum_const, card_powersetCard, nsmul_eq_mul]
lemma primesEx_toFinset (z : ℕ) (excl : Finset ℕ) (exclL : List ℕ) (hex : ∀ p, p ∈ excl ↔ p ∈ exclL) :
    (primesEx z exclL).toFinset = smallP z (· ∉ excl) := by
  ext p
  simp only [primesEx, List.mem_toFinset, List.mem_filter, List.mem_range, smallP, mem_filter,
    mem_range, Bool.and_eq_true, isPrimeB_iff, Bool.not_eq_true', List.contains_eq_any_beq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun h => ?_⟩
    have := (hex p).mp h
    simp only [List.any_eq_false, beq_iff_eq] at h3
    exact h3 p this rfl
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    simp only [List.any_eq_false, beq_iff_eq]
    intro y hy hpy
    subst hpy
    exact h3 ((hex _).mpr hy)
lemma primesEx_nodup (z : ℕ) (exclL : List ℕ) : (primesEx z exclL).Nodup :=
  (List.nodup_range).filter _
lemma u1UpTo_toFinset (z : ℕ) : (u1UpTo z).toFinset = smallP z IsU1 := by
  ext p
  simp only [u1UpTo, List.mem_toFinset, List.mem_filter, List.mem_range, smallP, mem_filter,
    mem_range, isU1B_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.1, h2⟩
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
lemma u1UpTo_nodup (z : ℕ) : (u1UpTo z).Nodup := (List.nodup_range).filter _
lemma u1UpTo_erase_toFinset (z p : ℕ) : ((u1UpTo z).erase p).toFinset = Uer z p := by
  rw [List.Nodup.erase_eq_filter (u1UpTo_nodup z), Uer, ← u1UpTo_toFinset]
  ext x
  simp only [List.mem_toFinset, List.mem_filter, mem_erase, bne_iff_ne, ne_eq]
  tauto
lemma u1UpTo_erase_nodup (z p : ℕ) : ((u1UpTo z).erase p).Nodup := (u1UpTo_nodup z).erase p
section
variable {lk : Lk} (hlk : ∀ x, lk x = stAt x)
include hlk
lemma tab3_valid (lo hi : ℕ) : ∀ e ∈ tab3 lk lo hi, e.2 = stAt e.1 := by
  intro e he
  simp only [tab3, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact hlk _
lemma S2PK_le (lo hi : ℕ) : S2 (primesIn lo hi) ≤ ((S2Pk lk lo hi : ℚ) : ℝ) :=
  S2_primesIn_le (tab3_valid hlk lo hi) lo hi
lemma S2UK_le (lo hi : ℕ) : S2 (u1In lo hi) ≤ ((S2Uk lk lo hi : ℚ) : ℝ) :=
  S2_u1In_le (tab3_valid hlk lo hi) lo hi
lemma CPK_le (lo hi : ℕ) : ((primesIn lo hi).card : ℝ) ≤ ((CPk lk lo hi : ℚ) : ℝ) :=
  card_primesIn_le (tab3_valid hlk lo hi) lo hi
lemma CUK_le (lo hi : ℕ) : ((u1In lo hi).card : ℝ) ≤ ((CUk lk lo hi : ℚ) : ℝ) :=
  card_u1In_le (tab3_valid hlk lo hi) lo hi
end
end M848
end

section
namespace M848
open Finset MComp
lemma midsum_le_gen (P S : Finset ℕ) (hPS : P ⊆ S) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∑ p ∈ P, (a / ((p : ℝ) * p) + c) ≤ a * S2 S + c * S.card := by
  have h1 : ∑ p ∈ P, (a / ((p : ℝ) * p) + c) = a * S2 P + c * P.card := by
    unfold S2; rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    rw [mul_comm c]
    congr 1; apply sum_congr rfl; intro p _; ring
  have h2 : S2 P ≤ S2 S := S2_mono hPS
  have h3 : (P.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hPS
  rw [h1]; nlinarith
section
variable {lk : Lk} (hlk : ∀ x, lk x = stAt x)
include hlk
lemma primeSumK' (z w : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∑ p ∈ midP z w Q, (a / ((p : ℝ) * p) + c) ≤
      a * ((S2Pk lk z w : ℚ) : ℝ) + c * ((CPk lk z w : ℚ) : ℝ) := by
  have := midsum_le_gen _ _ (midP_sub_primesIn z w Q) a c ha hc
  have h1 := S2PK_le hlk z w
  have h2 := CPK_le hlk z w
  nlinarith
lemma u1SumK' (z w : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ p, Q p → IsU1 p)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∑ p ∈ midP z w Q, (a / ((p : ℝ) * p) + c) ≤
      a * ((S2Uk lk z w : ℚ) : ℝ) + c * ((CUk lk z w : ℚ) : ℝ) := by
  have := midsum_le_gen _ _ (midP_sub_u1In z w Q hQ) a c ha hc
  have h1 := S2UK_le hlk z w
  have h2 := CUK_le hlk z w
  nlinarith
omit hlk in
lemma resLin_eq (q z pc dA : ℕ) (exclL : List ℕ) :
    resLin lk q z pc dA exclL =
      ((1 - altL (invSq 1) (primesEx z exclL) dA) / q + S2Pk lk z pc / q,
        terrL (primesEx z exclL).length 1 dA + CPk lk z pc) := rfl
theorem resR_le (L : ℝ) (hL : 0 ≤ L) (q z pc dA : ℕ) (hq : 0 < q) (excl : Finset ℕ)
    (exclL : List ℕ) (hex : ∀ p, p ∈ excl ↔ p ∈ exclL) :
    resR L q z pc dA excl ≤
      (((resLin lk q z pc dA exclL).1 : ℚ) : ℝ) * L + (((resLin lk q z pc dA exclL).2 : ℚ) : ℝ) := by
  have hP := primesEx_toFinset z excl exclL hex
  have hnd := primesEx_nodup z exclL
  have hA : altE (smallP z (· ∉ excl)) (fun p => ((1 : ℕ) : ℝ) / (p * p)) dA =
      ((altL (invSq 1) (primesEx z exclL) dA : ℚ) : ℝ) := by
    rw [← hP, ← altE_toFinset _ _ hnd]
    apply altE_congr; intro p _; simp [invSq]
  have hT : truncErr (smallP z (· ∉ excl)) (fun _ => ((1 : ℕ) : ℝ)) dA =
      ((terrL (primesEx z exclL).length 1 dA : ℚ) : ℝ) := by
    rw [← hP, ← List.toFinset_card_of_nodup hnd, ← truncErr_const]; simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hM := primeSumK' hlk z pc (· ∉ excl) (L / q) 1 (by positivity) zero_le_one
  have hsum : ∑ p ∈ midP z pc (· ∉ excl), (((1 : ℕ) : ℝ) * (L / q / (p * p)) + 1 * ((1 : ℕ) : ℝ)) =
      ∑ p ∈ midP z pc (· ∉ excl), (L / q / ((p : ℝ) * p) + 1) := by
    apply sum_congr rfl; intro p _; push_cast; ring
  unfold resR
  rw [hA, hT, hsum, resLin_eq]
  push_cast
  have e1 : L / q * ((S2Pk lk z pc : ℚ) : ℝ) = ((S2Pk lk z pc : ℚ) : ℝ) / q * L := by ring
  have e2 : L / q * (1 - ((altL (invSq 1) (primesEx z exclL) dA : ℚ) : ℝ)) =
      (1 - ((altL (invSq 1) (primesEx z exclL) dA : ℚ) : ℝ)) / q * L := by ring
  nlinarith
omit hlk in
omit hlk in
lemma div_sq_eq_zero {N p : ℕ} (h : Nat.sqrt N < p) : N / (p * p) = 0 := by
  apply Nat.div_eq_of_lt
  have := Nat.lt_succ_sqrt N
  have h2 : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ p * p := Nat.mul_le_mul h h
  nlinarith
theorem midB_le (N pc Y : ℕ) : midB N pc Y ≤ ((midQ lk N pc Y : ℚ) : ℝ) := by
  set h := max pc (min Y (Nat.sqrt N)) with hh
  unfold midB midQ
  rw [← hh]
  push_cast
  rw [sum_add_distrib]
  simp only [Nat.cast_sum, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one]
  have h1 : ∑ p ∈ midP pc Y (fun p => pc < p), ((N / (p * p) : ℕ) : ℝ) ≤
      ∑ p ∈ primesIn pc h, (N : ℝ) / ((p : ℝ) * p) := by
    have hsplit : ∑ p ∈ midP pc Y (fun p => pc < p), ((N / (p * p) : ℕ) : ℝ) =
        ∑ p ∈ (midP pc Y (fun p => pc < p)).filter (· ≤ h), ((N / (p * p) : ℕ) : ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p hp
      split_ifs with hph
      · rfl
      · simp only [midP, mem_filter, mem_Ioc] at hp
        have : Nat.sqrt N < p := by
          have := le_max_right pc (min Y (Nat.sqrt N)); rw [← hh] at this
          have hm : min Y (Nat.sqrt N) < p := by omega
          rcases min_choice Y (Nat.sqrt N) with e | e <;> rw [e] at hm <;> omega
        rw [div_sq_eq_zero this]; simp
    rw [hsplit]
    refine (sum_le_sum (fun p _ => (show ((N / (p * p) : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) * p) by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := p * p); push_cast at this; exact this))).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [midP, primesIn, mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2.1⟩
    · intro p _ _; push_cast; positivity
  have h2 : ∑ p ∈ primesIn pc h, (N : ℝ) / ((p : ℝ) * p) = N * S2 (primesIn pc h) := by
    unfold S2; rw [mul_sum]; apply sum_congr rfl; intro p _; ring
  have h3 := S2PK_le hlk pc h
  have h4 : ((midP pc Y (fun p => pc < p)).card : ℝ) ≤ ((CPk lk pc Y : ℚ) : ℝ) :=
    le_trans (by exact_mod_cast card_le_card (midP_sub_primesIn pc Y _)) (CPK_le hlk pc Y)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  push_cast at h1
  nlinarith
end
lemma midB_mono {N N' : ℕ} (h : N ≤ N') (pc Y : ℕ) : midB N pc Y ≤ midB N' pc Y := by
  unfold midB
  exact_mod_cast sum_le_sum (fun p _ => Nat.add_le_add_right (Nat.div_le_div_right h) 1)
lemma hcnt_mono {N N' : ℕ} (h : N ≤ N') (p : ℕ) : hcnt N p ≤ hcnt N' p := by
  have hR : (N : ℝ) ≤ N' := by exact_mod_cast h
  have hp : (0 : ℝ) ≤ (p : ℝ) * p := by positivity
  unfold hcnt
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> try omega
  all_goals first
    | (gcongr)
    | (have : (0 : ℝ) ≤ (N' : ℝ) / (p * p) := by positivity
       linarith)
    | norm_num
lemma hcnt_le_main (N p : ℕ) : hcnt N p ≤ 2 * ((N : ℝ) / ((p : ℝ) * p) + 1) := by
  have : (0 : ℝ) ≤ (N : ℝ) / ((p : ℝ) * p) := by positivity
  unfold hcnt; split_ifs <;> linarith
lemma hcnt_le_two {N p : ℕ} (h : Nat.sqrt N < p) : hcnt N p ≤ 2 := by
  have : ¬ p * p ≤ N := by
    have := Nat.lt_succ_sqrt N
    simp only [Nat.succ_eq_add_one] at this
    have h2 : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ p * p := Nat.mul_le_mul h h
    omega
  unfold hcnt; rw [if_neg this]; split_ifs <;> norm_num
lemma hcnt_le_one {N p : ℕ} (h : Nat.sqrt (2 * N) < p) : hcnt N p ≤ 1 := by
  have h2 : ¬ p * p ≤ 2 * N := by
    have := Nat.lt_succ_sqrt (2 * N)
    simp only [Nat.succ_eq_add_one] at this
    have h2 : (Nat.sqrt (2 * N) + 1) * (Nat.sqrt (2 * N) + 1) ≤ p * p := Nat.mul_le_mul h h
    omega
  have h1 : ¬ p * p ≤ N := fun h' => h2 (by omega)
  unfold hcnt; rw [if_neg h1, if_neg h2]
section
variable {lk : Lk} (hlk : ∀ x, lk x = stAt x)
include hlk
theorem u1Tail_sum_le (N pT Y : ℕ) :
    ∑ p ∈ midP pT Y (fun p => IsU1 p ∧ pT < p), hcnt N p ≤ ((u1TailQ lk N pT Y : ℚ) : ℝ) := by
  set a := max pT (min Y (Nat.sqrt N)) with ha
  set b := max a (min Y (Nat.sqrt (2 * N))) with hb
  set P := midP pT Y (fun p => IsU1 p ∧ pT < p)
  have hsplit : ∑ p ∈ P, hcnt N p = ∑ p ∈ P.filter (· ≤ a), hcnt N p +
      (∑ p ∈ (P.filter (fun p => ¬ p ≤ a)).filter (· ≤ b), hcnt N p +
        ∑ p ∈ (P.filter (fun p => ¬ p ≤ a)).filter (fun p => ¬ p ≤ b), hcnt N p) := by
    rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not]
  have hA : ∑ p ∈ P.filter (· ≤ a), hcnt N p ≤
      2 * ((N : ℝ) * ((S2Uk lk pT a : ℚ) : ℝ) + ((CUk lk pT a : ℚ) : ℝ)) := by
    refine (sum_le_sum (fun p _ => hcnt_le_main N p)).trans ?_
    rw [← mul_sum]
    gcongr
    have hsub : P.filter (· ≤ a) ⊆ u1In pT a := by
      intro p hp
      simp only [P, midP, u1In, mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2.2.1⟩
    have := midsum_le_gen _ _ hsub (N : ℝ) 1 (Nat.cast_nonneg N) zero_le_one
    have h1 := S2UK_le hlk pT a
    have h2 := CUK_le hlk pT a
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hB : ∑ p ∈ (P.filter (fun p => ¬ p ≤ a)).filter (· ≤ b), hcnt N p ≤
      2 * ((CUk lk a b : ℚ) : ℝ) := by
    have hsub : (P.filter (fun p => ¬ p ≤ a)).filter (· ≤ b) ⊆ u1In a b := by
      intro p hp
      simp only [P, midP, u1In, mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, hp.2⟩, hp.1.1.2.2.1⟩
    have hle : ∀ p ∈ (P.filter (fun p => ¬ p ≤ a)).filter (· ≤ b), hcnt N p ≤ 2 := by
      intro p hp
      simp only [P, midP, mem_filter, mem_Ioc] at hp
      apply hcnt_le_two
      have : min Y (Nat.sqrt N) < p := by omega
      rcases min_choice Y (Nat.sqrt N) with e | e <;> rw [e] at this <;> omega
    refine (sum_le_sum hle).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have := le_trans (show (((P.filter (fun p => ¬ p ≤ a)).filter (· ≤ b)).card : ℝ) ≤ (u1In a b).card by
      exact_mod_cast card_le_card hsub) (CUK_le hlk a b)
    linarith
  have hC : ∑ p ∈ (P.filter (fun p => ¬ p ≤ a)).filter (fun p => ¬ p ≤ b), hcnt N p ≤
      ((CUk lk b Y : ℚ) : ℝ) := by
    have hsub : (P.filter (fun p => ¬ p ≤ a)).filter (fun p => ¬ p ≤ b) ⊆ u1In b Y := by
      intro p hp
      simp only [P, midP, u1In, mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, hp.1.1.1.2⟩, hp.1.1.2.2.1⟩
    have hle : ∀ p ∈ (P.filter (fun p => ¬ p ≤ a)).filter (fun p => ¬ p ≤ b), hcnt N p ≤ 1 := by
      intro p hp
      simp only [P, midP, mem_filter, mem_Ioc] at hp
      apply hcnt_le_one
      have : min Y (Nat.sqrt (2 * N)) < p := by omega
      rcases min_choice Y (Nat.sqrt (2 * N)) with e | e <;> rw [e] at this <;> omega
    refine (sum_le_sum hle).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact le_trans (by exact_mod_cast card_le_card hsub) (CUK_le hlk b Y)
  rw [hsplit]
  have hq : u1TailQ lk N pT Y = 2 * ((N : ℚ) * S2Uk lk pT a + CUk lk pT a) + 2 * CUk lk a b +
      CUk lk b Y := rfl
  rw [hq]
  push_cast
  linarith
end
lemma chainK_eq (G X : ℕ) : ∀ f T, chainK G X f T = chainCnt G X f T
  | 0, _ => rfl
  | f + 1, T => by simp only [chainK, chainCnt, chainK_eq G X f]
lemma pellTermK_eq (N Y m : ℕ) : pellTermK N Y m = pellTerm N Y m := by
  unfold pellTermK pellTerm admBk admB; simp only [chainK_eq]
lemma chainCnt_mono (G X : ℕ) : ∀ f f' T T', f ≤ f' → T ≤ T' → chainCnt G X f T ≤ chainCnt G X f' T'
  | 0, _, _, _, _, _ => by simp [chainCnt]
  | f + 1, f' + 1, T, T', hf, hT => by
    simp only [chainCnt]
    split_ifs with h1 h2 <;> try omega
    have := chainCnt_mono G X f f' (T / G) (T' / G) (by omega) (Nat.div_le_div_right hT)
    omega
  | _ + 1, 0, _, _, hf, _ => by omega
lemma pellTerm_mono {N N' : ℕ} (h : N ≤ N') (Y m : ℕ) : pellTerm N Y m ≤ pellTerm N' Y m := by
  unfold pellTerm
  split_ifs
  · exact chainCnt_mono _ _ _ _ _ _ (by gcongr) (by gcongr)
  · exact le_refl 0
lemma chainCnt_le_one (G X f T : ℕ) (h : T / G < X) : chainCnt G X f T ≤ 1 := by
  rcases f with _ | f
  · simp [chainCnt]
  · simp only [chainCnt]
    split_ifs
    · omega
    · rcases f with _ | f
      · simp [chainCnt]
      · simp only [chainCnt]; rw [if_pos h]
lemma admCnt_add (lo : ℕ) : ∀ a b, admCnt lo (a + b) = admCnt lo a + admCnt (lo + a) b
  | a, 0 => by simp [admCnt]
  | a, b + 1 => by
    rw [← Nat.add_assoc, admCnt, admCnt, admCnt_add lo a b]
    have : lo + (a + b) + 1 = lo + a + b + 1 := by omega
    rw [this]; omega
lemma admCnt_eq_card (lo : ℕ) : ∀ k, admCnt lo k = ((Ioc lo (lo + k)).filter (fun m => admBk m = true)).card
  | 0 => by simp [admCnt]
  | k + 1 => by
    rw [admCnt, admCnt_eq_card lo k]
    have hI : Ioc lo (lo + (k + 1)) = insert (lo + k + 1) (Ioc lo (lo + k)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hI, filter_insert]
    have hn : lo + k + 1 ∉ Ioc lo (lo + k) := by simp
    cases h : admBk (lo + k + 1)
    · simp
    · rw [if_pos rfl, card_insert_of_notMem (fun hm => hn (mem_filter.mp hm).1)]; simp
lemma admPreOK_spec : ∀ (pre : List ℕ) (i acc : ℕ), admPreOK pre i acc = true →
    acc = admCnt 0 (i * admBlock) → ∀ j < pre.length, pre.getD j 0 = admCnt 0 ((i + j) * admBlock)
  | [], _, _, _, _, j, hj => by simp at hj
  | c :: cs, i, acc, h, hacc, j, hj => by
    simp only [admPreOK, Bool.and_eq_true, Nat.beq_eq] at h
    rcases j with _ | j
    · simp [h.1, hacc]
    · have := admPreOK_spec cs (i + 1) _ h.2 (by
        rw [hacc, show (i + 1) * admBlock = i * admBlock + admBlock by ring, admCnt_add]; simp)
        j (by simpa using hj)
      simp only [List.getD_cons_succ]
      rw [this]; congr 2; ring
lemma admUpTo_eq {pre : List ℕ} (hpre : admPreOK pre 0 0 = true) {M : ℕ}
    (hM : M / admBlock < pre.length) : admUpTo pre M = admCnt 0 M := by
  unfold admUpTo
  rw [admPreOK_spec pre 0 0 hpre (by simp [admCnt]) _ hM]
  simp only [zero_add]
  have := admCnt_add 0 (M / admBlock * admBlock) (M % admBlock)
  rw [zero_add] at this
  rw [← this, show M / admBlock * admBlock + M % admBlock = M by
    rw [mul_comm]; exact Nat.div_add_mod M admBlock]
lemma pellSum_eq (N Y : ℕ) : ∀ K, (pellSum N Y K : ℝ) = ∑ m ∈ Icc 1 K, (pellTerm N Y m : ℝ)
  | 0 => by simp [pellSum]
  | K + 1 => by
    rw [pellSum, Nat.cast_add, pellSum_eq N Y K, pellTermK_eq]
    rw [show Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) by ext x; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp)]
    ring
theorem pell_le {pre : List ℕ} (hpre : admPreOK pre 0 0 = true) (N Y K s : ℕ)
    (h : pellQ pre N Y K = some s) :
    ∑ m ∈ Icc 1 ((N ^ 2 + 1) / (Y + 1) ^ 2), (pellTerm N Y m : ℝ) ≤ s := by
  unfold pellQ at h
  set M := (N ^ 2 + 1) / (Y + 1) ^ 2 with hM
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨hKM, hlen, hcond⟩ := hc
  simp only [Option.some.injEq] at h
  subst h
  have hKlen : K / admBlock < pre.length := lt_of_le_of_lt (Nat.div_le_div_right hKM) hlen
  rw [admUpTo_eq hpre hlen, admUpTo_eq hpre hKlen]
  have hsplit : Icc 1 M = Icc 1 K ∪ Ioc K M := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  rw [hsplit, sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega)]
  push_cast
  rw [← pellSum_eq]
  have hrest : ∑ m ∈ Ioc K M, (pellTerm N Y m : ℝ) ≤ ((admCnt 0 M - admCnt 0 K : ℕ) : ℝ) := by
    have hcnt : admCnt 0 M - admCnt 0 K = ((Ioc K M).filter (fun m => admBk m = true)).card := by
      have := admCnt_add 0 K (M - K)
      rw [show 0 + K = K by simp, show K + (M - K) = M by omega] at this
      rw [this, Nat.add_sub_cancel_left, admCnt_eq_card, show K + (M - K) = M by omega]
    rw [hcnt, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_le_sum
    intro m hm
    simp only [mem_Ioc] at hm
    rw [← pellTermK_eq]
    unfold pellTermK
    split_ifs with ha
    · rcases hcond with hKM' | hcond
      · omega
      · have hle : N ^ 2 / max 9 (4 * m) < m * (Y + 1) ^ 2 - 1 := by
          have e1 : N ^ 2 / max 9 (4 * m) ≤ N ^ 2 / max 9 (4 * (K + 1)) :=
            Nat.div_le_div_left (max_le_max le_rfl (by omega)) (by positivity)
          have e2 : (K + 1) * (Y + 1) ^ 2 ≤ m * (Y + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
          omega
        have := chainCnt_le_one (max 9 (4 * m)) (m * (Y + 1) ^ 2 - 1) (N ^ 2 + 1) (N ^ 2) hle
        rw [chainK_eq]; exact_mod_cast this
    · simp
  linarith
lemma tailB_mono {N N' : ℕ} (h : N ≤ N') (pT Y : ℕ) : tailB N pT Y ≤ tailB N' pT Y := by
  unfold tailB
  apply add_le_add
  · exact sum_le_sum (fun p _ => hcnt_mono h p)
  · calc ∑ m ∈ Icc 1 ((N ^ 2 + 1) / (Y + 1) ^ 2), (pellTerm N Y m : ℝ)
        ≤ ∑ m ∈ Icc 1 ((N ^ 2 + 1) / (Y + 1) ^ 2), (pellTerm N' Y m : ℝ) :=
          sum_le_sum (fun m _ => by exact_mod_cast pellTerm_mono h Y m)
      _ ≤ ∑ m ∈ Icc 1 ((N' ^ 2 + 1) / (Y + 1) ^ 2), (pellTerm N' Y m : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_div_right (by gcongr)))
            (fun _ _ _ => by positivity)
section
variable {lk : Lk} (hlk : ∀ x, lk x = stAt x)
include hlk
theorem tailB_le {pre : List ℕ} (hpre : admPreOK pre 0 0 = true) (N pT Y K : ℕ) (t : ℚ)
    (h : tailQ lk pre N pT Y K = some t) : tailB N pT Y ≤ (t : ℝ) := by
  cases hp : pellQ pre N Y K with
  | none => simp [tailQ, hp] at h
  | some s =>
    simp [tailQ, hp] at h
    subst h
    unfold tailB
    have h1 := u1Tail_sum_le hlk N pT Y
    have h2 := pell_le hpre N Y K s hp
    push_cast
    linarith
end
end M848
end

section
namespace M848
open Finset MComp
lemma zip_map_self {α β γ : Type*} (g : α → β → γ) (me : α → β) :
    ∀ l : List α, (l.zip (l.map me)).map (fun pm => g pm.1 pm.2) = l.map (fun p => g p (me p))
  | [] => rfl
  | p :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_self g me l]
lemma sumN_eq : ∀ l : List ℕ, sumN l = l.sum
  | [] => rfl
  | x :: l => by simp only [sumN, List.sum_cons, sumN_eq l]
lemma SF_pos : (0 : ℚ) < SF := by unfold SF; positivity
lemma ceilF_ge (x : ℚ) : x * SF ≤ (ceilF x : ℚ) := by
  unfold ceilF
  have e : (-(-(x * SF)).floor : ℤ) = ⌈x * SF⌉ := by
    change -⌊-(x * SF)⌋ = _
    rw [Int.floor_neg, neg_neg]
  rw [e]
  have h1 := Int.le_ceil (x * SF)
  have h2 : ⌈x * SF⌉ ≤ (⌈x * SF⌉.toNat : ℤ) := Int.self_le_toNat _
  have h3 : ((⌈x * SF⌉ : ℤ) : ℚ) ≤ ((⌈x * SF⌉.toNat : ℤ) : ℚ) := by exact_mod_cast h2
  push_cast at h3
  linarith
lemma floorF_le (x : ℚ) (hx : 0 ≤ x) : (floorF x : ℚ) ≤ x * SF := by
  unfold floorF
  change ((⌊x * SF⌋.toNat : ℕ) : ℚ) ≤ _
  have h0 : 0 ≤ ⌊x * SF⌋ := Int.floor_nonneg.mpr (mul_nonneg hx SF_pos.le)
  have h1 := Int.floor_le (x * SF)
  have h2 : ((⌊x * SF⌋.toNat : ℤ) : ℚ) = ((⌊x * SF⌋ : ℤ) : ℚ) := by rw [Int.toNat_of_nonneg h0]
  push_cast at h2
  linarith
lemma cdiv_ge (a b : ℕ) : (a : ℚ) / b ≤ (cdiv a b : ℚ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  unfold cdiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have h3 : a ≤ b * ((a + b - 1) / b) := by
    set q := (a + b - 1) / b
    set r := (a + b - 1) % b
    omega
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : (a : ℚ) ≤ b * ((a + b - 1) / b : ℕ) := by exact_mod_cast h3
  linarith
lemma div_floor_le (a b : ℕ) : (((a / b : ℕ) : ℚ)) ≤ (a : ℚ) / b := Nat.cast_div_le
lemma natSub_ge (a b : ℕ) : (a : ℚ) - b ≤ ((a - b : ℕ) : ℚ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a : ℚ) ≤ b := by exact_mod_cast h
    push_cast; linarith
lemma nonUp_ge (L4 μ p : ℕ) (m : ℚ × ℚ) :
    nonQ ((L4 : ℚ) / 4) μ p m * SF ≤ (nonUp L4 μ (mkPC p m) : ℚ) := by
  unfold nonQ nonUp mkPC
  dsimp only
  have hA := ceilF_ge (m.1 / ((p : ℚ) * p))
  have hB := ceilF_ge m.2
  have hL : (0 : ℚ) ≤ L4 := Nat.cast_nonneg _
  have hμ : (0 : ℚ) ≤ μ := Nat.cast_nonneg _
  have c1 := cdiv_ge (L4 * ceilF (m.1 / ((p : ℚ) * p))) 4
  have c2 := cdiv_ge (23 * L4 * ceilF (m.1 / ((p : ℚ) * p))) 100
  push_cast at c1 c2 ⊢
  rw [min_mul_of_nonneg _ _ SF_pos.le]
  apply min_le_min
  · have e : ((L4 : ℚ) / 4 / ((p : ℚ) * p) * m.1 + μ * m.2) * SF =
        (L4 : ℚ) / 4 * (m.1 / ((p : ℚ) * p) * SF) + μ * (m.2 * SF) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℚ) ≤ (L4 : ℚ) / 4)
    have := mul_le_mul_of_nonneg_left hB hμ
    nlinarith
  · have e : (23 / 25 * ((L4 : ℚ) / 4 / ((p : ℚ) * p)) * m.1 + 23 * μ * m.2) * SF =
        23 * (L4 : ℚ) / 100 * (m.1 / ((p : ℚ) * p) * SF) + 23 * μ * (m.2 * SF) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℚ) ≤ 23 * (L4 : ℚ) / 100)
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℚ) ≤ 23 * μ)
    nlinarith
lemma nonLo_le (L4 μ p : ℕ) (m : ℚ × ℚ) (h1 : 0 ≤ m.1) (h2 : 0 ≤ m.2) :
    (nonLo L4 μ (mkPC p m) : ℚ) ≤ nonQ ((L4 : ℚ) / 4) μ p m * SF := by
  unfold nonQ nonLo mkPC
  dsimp only
  have hA := floorF_le (m.1 / ((p : ℚ) * p)) (by positivity)
  have hB := floorF_le m.2 h2
  have hL : (0 : ℚ) ≤ L4 := Nat.cast_nonneg _
  have hμ : (0 : ℚ) ≤ μ := Nat.cast_nonneg _
  have c1 := div_floor_le (L4 * floorF (m.1 / ((p : ℚ) * p))) 4
  have c2 := div_floor_le (23 * L4 * floorF (m.1 / ((p : ℚ) * p))) 100
  push_cast at c1 c2 ⊢
  rw [min_mul_of_nonneg _ _ SF_pos.le]
  apply min_le_min
  · have e : ((L4 : ℚ) / 4 / ((p : ℚ) * p) * m.1 + μ * m.2) * SF =
        (L4 : ℚ) / 4 * (m.1 / ((p : ℚ) * p) * SF) + μ * (m.2 * SF) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℚ) ≤ (L4 : ℚ) / 4)
    have := mul_le_mul_of_nonneg_left hB hμ
    nlinarith
  · have e : (23 / 25 * ((L4 : ℚ) / 4 / ((p : ℚ) * p)) * m.1 + 23 * μ * m.2) * SF =
        23 * (L4 : ℚ) / 100 * (m.1 / ((p : ℚ) * p) * SF) + 23 * μ * (m.2 * SF) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℚ) ≤ 23 * (L4 : ℚ) / 100)
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℚ) ≤ 23 * μ)
    nlinarith
lemma gainUp_ge (L4 μ p : ℕ) (m : ℚ × ℚ) (h1 : 0 ≤ m.1) (h2 : 0 ≤ m.2) :
    gainQ ((L4 : ℚ) / 4) μ p m * SF ≤ (gainUp L4 μ (mkPC p m) : ℚ) := by
  have hlo := nonLo_le L4 μ p m h1 h2
  unfold gainQ gainUp
  rw [max_mul_of_nonneg _ _ SF_pos.le, zero_mul]
  apply max_le _ (Nat.cast_nonneg _)
  refine le_trans ?_ (natSub_ge _ _)
  have hw := cdiv_ge SF (p * p)
  have c := cdiv_ge (23 * L4 * cdiv SF (p * p)) 100
  have hL : (0 : ℚ) ≤ L4 := Nat.cast_nonneg _
  unfold mkPC at hlo ⊢
  dsimp only at hlo ⊢
  push_cast at hw c hlo ⊢
  have e : (wholeQ ((L4 : ℚ) / 4) μ p - nonQ ((L4 : ℚ) / 4) μ p m) * SF =
      23 * (L4 : ℚ) / 100 * (SF / ((p : ℚ) * p)) + 3 * μ * SF -
        nonQ ((L4 : ℚ) / 4) μ p m * SF := by unfold wholeQ; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℚ) ≤ 23 * (L4 : ℚ) / 100)
  nlinarith
lemma tauTerm_le (g : ℚ) (G T : ℕ) (h : g * SF ≤ G) :
    max (g - T / SF) 0 ≤ ((G - T : ℕ) : ℚ) / SF := by
  have hS := SF_pos
  apply max_le
  · rw [le_div_iff₀ hS]
    have := natSub_ge G T
    have e : (g - T / SF) * SF = g * SF - T := by field_simp
    rw [e]; linarith
  · positivity
lemma mainUL_cast (l : List ℕ) (hl : l.Nodup) (d : ℕ) :
    mainU l.toFinset d = ((mainUL l d : ℚ) : ℝ) := by
  unfold mainU mainUL
  push_cast
  rw [← altE_toFinset _ _ hl]
  congr 1
  apply altE_congr; intro p _; simp [invSq]
lemma errUL_cast (l : List ℕ) (hl : l.Nodup) (d : ℕ) :
    errU l.toFinset d = ((errUL l d : ℚ) : ℝ) := by
  unfold errU errUL
  rw [← List.toFinset_card_of_nodup hl, ← truncErr_const]
  simp
lemma mainU_U (z₁ d : ℕ) : mainU (smallP z₁ IsU1) d = ((mainUL (u1UpTo z₁) d : ℚ) : ℝ) := by
  rw [← u1UpTo_toFinset, mainUL_cast _ (u1UpTo_nodup z₁)]
lemma errU_U (z₁ d : ℕ) : errU (smallP z₁ IsU1) d = ((errUL (u1UpTo z₁) d : ℚ) : ℝ) := by
  rw [← u1UpTo_toFinset, errUL_cast _ (u1UpTo_nodup z₁)]
lemma mainU_Uer (z₁ p d : ℕ) : mainU (Uer z₁ p) d = ((mainUL ((u1UpTo z₁).erase p) d : ℚ) : ℝ) := by
  rw [← u1UpTo_erase_toFinset, mainUL_cast _ (u1UpTo_erase_nodup z₁ p)]
lemma errU_Uer (z₁ p d : ℕ) : errU (Uer z₁ p) d = ((errUL ((u1UpTo z₁).erase p) d : ℚ) : ℝ) := by
  rw [← u1UpTo_erase_toFinset, errUL_cast _ (u1UpTo_erase_nodup z₁ p)]
def meU (z₁ d p : ℕ) : ℚ × ℚ := (mainUL ((u1UpTo z₁).erase p) d, errUL ((u1UpTo z₁).erase p) d)
lemma nonD_cast (L μ : ℚ) (p z₁ d : ℕ) :
    nonD (L : ℝ) (μ : ℝ) p z₁ d = ((nonQ L μ p (meU z₁ d p) : ℚ) : ℝ) := by
  unfold nonD nonQ meU
  rw [mainU_Uer, errU_Uer]
  push_cast
  rfl
lemma gainD_cast (L μ : ℚ) (p z₁ d : ℕ) :
    gainD (L : ℝ) (μ : ℝ) p z₁ d = ((gainQ L μ p (meU z₁ d p) : ℚ) : ℝ) := by
  unfold gainD gainQ wholeD wholeQ
  rw [nonD_cast]
  push_cast
  rfl
lemma nonD_mono {L₀ L μ : ℝ} (h0 : 0 ≤ L₀) (hL : L₀ ≤ L) (p z₁ d : ℕ) (hm : 0 ≤ mainU (Uer z₁ p) d) :
    nonD L₀ μ p z₁ d ≤ nonD L μ p z₁ d := by
  unfold nonD
  have hx : L₀ / ((p : ℝ) * p) ≤ L / ((p : ℝ) * p) := by gcongr
  apply min_le_min
  · nlinarith
  · nlinarith
lemma sub_min_le_sub_min {W₀ W a₀ a c₀ c : ℝ} (ha : W₀ - a₀ ≤ W - a) (hc : W₀ - c₀ ≤ W - c) :
    W₀ - min a₀ c₀ ≤ W - min a c := by
  rcases min_choice a c with e | e <;> rw [e] <;>
    rcases min_choice a₀ c₀ with e₀ | e₀ <;> rw [e₀]
  · exact ha
  · have := min_le_right a c; rw [e] at this; linarith
  · have := min_le_left a c; rw [e] at this; linarith
  · exact hc
lemma gainD_mono {L₀ L μ : ℝ} (h0 : 0 ≤ L₀) (hL : L₀ ≤ L) (p z₁ d : ℕ)
    (hm0 : 0 ≤ mainU (Uer z₁ p) d) (hm1 : mainU (Uer z₁ p) d ≤ 23 / 25) :
    gainD L₀ μ p z₁ d ≤ gainD L μ p z₁ d := by
  unfold gainD wholeD nonD
  apply max_le_max _ le_rfl
  have hx : L₀ / ((p : ℝ) * p) ≤ L / ((p : ℝ) * p) := by gcongr
  apply sub_min_le_sub_min <;> nlinarith
lemma errUL_nonneg (l : List ℕ) (d : ℕ) : 0 ≤ errUL l d := by
  unfold errUL
  induction d with
  | zero => simp [terrL]
  | succ d ih => simp only [terrL]; positivity
section
variable {lk : Lk} (hlk : ∀ x, lk x = stAt x)
include hlk
omit hlk in
lemma cConstOK_eq (z₁ z₂ pB pc d : ℕ) : cConstOK (cConst lk z₁ z₂ pB pc d) =
    (decide (0 ≤ mainUL (u1UpTo z₁) d) &&
      ((primesEx z₂ [2, 5]).map (meU z₁ d)).all (fun m => decide (0 ≤ m.1)) &&
      ((u1UpTo z₂).map (meU z₁ d)).all (fun m => decide (0 ≤ m.1) && decide (m.1 ≤ 23 / 25))) := rfl
omit hlk in
lemma mkCF_non (z₁ z₂ pB pc d : ℕ) : (mkCF (cConst lk z₁ z₂ pB pc d)).non =
    (primesEx z₂ [2, 5]).map (fun p => mkPC p (meU z₁ d p)) :=
  zip_map_self (fun p m => mkPC p m) (meU z₁ d) _
omit hlk in
lemma mkCF_gain (z₁ z₂ pB pc d : ℕ) : (mkCF (cConst lk z₁ z₂ pB pc d)).gain =
    (u1UpTo z₂).map (fun p => mkPC p (meU z₁ d p)) :=
  zip_map_self (fun p m => mkPC p m) (meU z₁ d) _
omit hlk in
lemma smallP_odd25 (z₂ : ℕ) : smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5) = (primesEx z₂ [2, 5]).toFinset := by
  rw [primesEx_toFinset z₂ {2, 5} [2, 5] (by intro p; simp)]
  unfold smallP
  apply filter_congr
  intro p _
  simp
theorem coreB_le (z₁ z₂ pB pc d nS L4 μ : ℕ) (L₀ : ℝ) (h0 : 0 ≤ L₀) (hL : L₀ ≤ (L4 : ℝ) / 4)
    (hok : cConstOK (cConst lk z₁ z₂ pB pc d) = true) :
    ∃ τ : ℝ, 0 ≤ τ ∧ coreB L₀ μ z₁ z₂ pB pc nS d τ ≤
      ((coreF (cConst lk z₁ z₂ pB pc d) (mkCF (cConst lk z₁ z₂ pB pc d)) L4 μ nS : ℚ) : ℝ) := by
  rw [cConstOK_eq] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map] at hok
  obtain ⟨⟨hmU, hnon⟩, hgain⟩ := hok
  set cc := cConst lk z₁ z₂ pB pc d with hcc
  set gs := (mkCF cc).gain.map (gainUp L4 μ) with hgs
  set T := kthN (nS - 1) gs
  have hS : (0 : ℚ) < SF := SF_pos
  refine ⟨((T : ℚ) / SF : ℚ), by positivity, ?_⟩
  set L : ℚ := (L4 : ℚ) / 4 with hLdef
  have hμR : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have hLR : (0 : ℝ) ≤ (L : ℝ) := by rw [hLdef]; positivity
  have hL' : L₀ ≤ (L : ℝ) := by rw [hLdef]; push_cast; exact hL
  have hmUR : 0 ≤ mainU (smallP z₁ IsU1) d := by rw [mainU_U]; exact_mod_cast hmU
  have hnonR : ∀ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), 0 ≤ mainU (Uer z₁ p) d := by
    intro p hp
    rw [smallP_odd25, List.mem_toFinset] at hp
    have := hnon _ ⟨p, hp, rfl⟩
    simp only [meU] at this
    rw [mainU_Uer]; exact_mod_cast this
  have hgainR : ∀ p ∈ smallP z₂ IsU1, 0 ≤ mainU (Uer z₁ p) d ∧ mainU (Uer z₁ p) d ≤ 23 / 25 := by
    intro p hp
    rw [← u1UpTo_toFinset, List.mem_toFinset] at hp
    have := hgain _ ⟨p, hp, rfl⟩
    simp only [meU] at this
    rw [mainU_Uer]
    refine ⟨by exact_mod_cast this.1, ?_⟩
    have h2 := (Rat.cast_le (K := ℝ)).mpr this.2
    push_cast at h2
    exact h2
  have hmono : coreB L₀ μ z₁ z₂ pB pc nS d ((T : ℚ) / SF : ℚ) ≤
      coreB (L : ℝ) μ z₁ z₂ pB pc nS d ((T : ℚ) / SF : ℚ) := by
    unfold coreB
    have s1 : ∑ p ∈ midP z₁ pB (fun p => IsU1 p ∧ z₁ < p), (2 * (L₀ / 25 / (p * p)) + (μ : ℝ) * 2) ≤
        ∑ p ∈ midP z₁ pB (fun p => IsU1 p ∧ z₁ < p), (2 * ((L : ℝ) / 25 / (p * p)) + (μ : ℝ) * 2) := by
      apply sum_le_sum; intro p _; gcongr
    have s2 : L₀ / 25 * mainU (smallP z₁ IsU1) d ≤ (L : ℝ) / 25 * mainU (smallP z₁ IsU1) d := by
      gcongr
    have s3 : ∑ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), nonD L₀ μ p z₁ d ≤
        ∑ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), nonD (L : ℝ) μ p z₁ d :=
      sum_le_sum (fun p hp => nonD_mono h0 hL' p z₁ d (hnonR p hp))
    have s4 : ∑ p ∈ smallP z₂ IsU1, max (gainD L₀ μ p z₁ d - ((T : ℚ) / SF : ℚ)) 0 ≤
        ∑ p ∈ smallP z₂ IsU1, max (gainD (L : ℝ) μ p z₁ d - ((T : ℚ) / SF : ℚ)) 0 := by
      apply sum_le_sum; intro p hp
      have := gainD_mono (μ := μ) h0 hL' p z₁ d (hgainR p hp).1 (hgainR p hp).2
      exact max_le_max (by linarith) le_rfl
    have s5 : ∑ p ∈ midP z₂ pc (fun p => z₂ < p), (L₀ / (p * p) + (μ : ℝ)) ≤
        ∑ p ∈ midP z₂ pc (fun p => z₂ < p), ((L : ℝ) / (p * p) + μ) := by
      apply sum_le_sum; intro p _; gcongr
    linarith
  refine hmono.trans ?_
  unfold coreB
  have e1 : ∑ p ∈ midP z₁ pB (fun p => IsU1 p ∧ z₁ < p), (2 * ((L : ℝ) / 25 / (p * p)) + (μ : ℝ) * 2) ≤
      2 * ((L : ℝ) / 25 * ((S2Uk lk z₁ pB : ℚ) : ℝ) + μ * ((CUk lk z₁ pB : ℚ) : ℝ)) := by
    have := u1SumK' hlk z₁ pB (fun p => IsU1 p ∧ z₁ < p) (fun _ h => h.1) ((L : ℝ) / 25) μ
      (by positivity) hμR
    have he : ∑ p ∈ midP z₁ pB (fun p => IsU1 p ∧ z₁ < p), (2 * ((L : ℝ) / 25 / (p * p)) + (μ : ℝ) * 2) =
        2 * ∑ p ∈ midP z₁ pB (fun p => IsU1 p ∧ z₁ < p), ((L : ℝ) / 25 / ((p : ℝ) * p) + μ) := by
      rw [mul_sum]; apply sum_congr rfl; intro p _; ring
    rw [he]; linarith
  have e2 : ∑ p ∈ smallP z₂ (fun p => p ≠ 2 ∧ p ≠ 5), nonD (L : ℝ) μ p z₁ d ≤
      ((sumN ((mkCF cc).non.map (nonUp L4 μ)) : ℚ) / SF : ℚ) := by
    rw [smallP_odd25, List.sum_toFinset _ (primesEx_nodup z₂ [2, 5])]
    have hq : ((primesEx z₂ [2, 5]).map (fun p => nonQ L μ p (meU z₁ d p))).sum * SF ≤
        (sumN ((mkCF cc).non.map (nonUp L4 μ)) : ℚ) := by
      rw [hcc, mkCF_non, sumN_eq, List.map_map, Nat.cast_list_sum, List.map_map,
        ← List.sum_map_mul_right]
      apply List.sum_le_sum
      intro p _
      simp only [Function.comp_apply]
      exact nonUp_ge L4 μ p (meU z₁ d p)
    have hq' : ((primesEx z₂ [2, 5]).map (fun p => nonQ L μ p (meU z₁ d p))).sum ≤
        (sumN ((mkCF cc).non.map (nonUp L4 μ)) : ℚ) / SF := by
      rw [le_div_iff₀ hS]; exact hq
    have hc : ((primesEx z₂ [2, 5]).map (fun p => nonD (L : ℝ) μ p z₁ d)).sum =
        ((((primesEx z₂ [2, 5]).map (fun p => nonQ L μ p (meU z₁ d p))).sum : ℚ) : ℝ) := by
      rw [Rat.cast_list_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      have := nonD_cast L μ p z₁ d
      push_cast at this
      simp only [Function.comp_apply]
      exact this
    rw [hc]
    exact_mod_cast hq'
  have e3 : (nS : ℝ) * (((T : ℚ) / SF : ℚ) : ℝ) +
      ∑ p ∈ smallP z₂ IsU1, max (gainD (L : ℝ) μ p z₁ d - ((T : ℚ) / SF : ℚ)) 0 ≤
      ((((nS * T + sumN (gs.map (· - T)) : ℕ) : ℚ) / SF : ℚ) : ℝ) := by
    rw [← u1UpTo_toFinset, List.sum_toFinset _ (u1UpTo_nodup z₂)]
    have hq0 : ((u1UpTo z₂).map (fun p => max (gainQ L μ p (meU z₁ d p) - (T : ℚ) / SF) 0)).sum * SF ≤
        (sumN (gs.map (· - T)) : ℚ) := by
      rw [hgs, hcc, mkCF_gain, sumN_eq, List.map_map, List.map_map, Nat.cast_list_sum, List.map_map,
        ← List.sum_map_mul_right]
      apply List.sum_le_sum
      intro p hp
      simp only [Function.comp_apply]
      have hm := hgain _ ⟨p, hp, rfl⟩
      have := tauTerm_le _ _ T (gainUp_ge L4 μ p (meU z₁ d p) hm.1 (errUL_nonneg _ _))
      rwa [le_div_iff₀ hS] at this
    have hq : ((u1UpTo z₂).map (fun p => max (gainQ L μ p (meU z₁ d p) - (T : ℚ) / SF) 0)).sum ≤
        (sumN (gs.map (· - T)) : ℚ) / SF := by
      rw [le_div_iff₀ hS]; exact hq0
    have hc : ((u1UpTo z₂).map (fun p => max (gainD (L : ℝ) μ p z₁ d - (((T : ℚ) / SF : ℚ) : ℝ)) 0)).sum =
        ((((u1UpTo z₂).map (fun p => max (gainQ L μ p (meU z₁ d p) - (T : ℚ) / SF) 0)).sum : ℚ) : ℝ) := by
      rw [Rat.cast_list_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      have := gainD_cast L μ p z₁ d
      push_cast at this
      simp only [Function.comp_apply]
      rw [this]
      norm_cast
    rw [hc]
    have hq' := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hq' ⊢
    rw [add_div, mul_div_assoc]
    linarith
  have e4 : ∑ p ∈ midP z₂ pc (fun p => z₂ < p), ((L : ℝ) / (p * p) + μ) ≤
      (L : ℝ) * ((S2Pk lk z₂ pc : ℚ) : ℝ) + μ * ((CPk lk z₂ pc : ℚ) : ℝ) :=
    primeSumK' hlk z₂ pc (fun p => z₂ < p) L μ hLR hμR
  have hF : coreF cc (mkCF cc) L4 μ nS =
      23 * (2 * (L / 25) * S2Uk lk z₁ pB + μ * 2 * CUk lk z₁ pB) +
        (L / 25 * mainUL (u1UpTo z₁) d + μ * errUL (u1UpTo z₁) d) +
        ((sumN ((mkCF cc).non.map (nonUp L4 μ)) + (nS * T + sumN (gs.map (· - T))) : ℕ) : ℚ) / SF +
        (L * S2Pk lk z₂ pc + μ * CPk lk z₂ pc) := rfl
  rw [hF, mainU_U, errU_U]
  have e5 : ((((sumN ((mkCF cc).non.map (nonUp L4 μ)) + (nS * T + sumN (gs.map (· - T))) : ℕ) : ℚ) / SF :
      ℚ) : ℝ) = (((sumN ((mkCF cc).non.map (nonUp L4 μ)) : ℚ) / SF : ℚ) : ℝ) +
        ((((nS * T + sumN (gs.map (· - T)) : ℕ) : ℚ) / SF : ℚ) : ℝ) := by
    push_cast; ring
  push_cast at e1 e2 e3 e4 e5 ⊢
  nlinarith [e1, e2, e3, e4, e5]
end
end M848
end

section
namespace M848
open Finset Real
noncomputable def fE (N b Y m : ℕ) : ℝ := ((Nat.sqrt ((N * b + 1) / m) : ℝ) - Y) / b + 1
def exM (N b Y : ℕ) : ℕ := (N * b + 1) / ((Y + 1) * (Y + 1))
lemma sqrt_ge_of_le_exM {N b Y m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ exM N b Y) :
    Y + 1 ≤ Nat.sqrt ((N * b + 1) / m) := by
  apply Nat.le_sqrt.mpr
  rw [Nat.le_div_iff_mul_le (by omega)]
  unfold exM at hmM
  have := (Nat.le_div_iff_mul_le (by positivity)).mp hmM
  nlinarith
lemma card_Icc_mod_mem_le (Y X b : ℕ) (hYX : Y + 1 ≤ X + 1) (hb : 0 < b) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < b) :
    (((Icc (Y + 1) X).filter (fun p => p % b ∈ R)).card : ℝ) ≤ R.card * (((X : ℝ) - Y) / b + 1) := by
  have hD := goodDom_Icc (Y + 1) X (by omega) hYX
  have h := hD.mem_real hb trivial R hR
  rw [abs_le] at h
  have hL : (((X + 1 - (Y + 1) : ℕ) : ℝ)) = (X : ℝ) - Y := by
    rw [show X + 1 - (Y + 1) = X - Y by omega, Nat.cast_sub (by omega)]
  rw [hL] at h
  nlinarith [h.2]
theorem card_exSet_le_E0 (N b Y : ℕ) (hb : 1 ≤ b) :
    ((exSet N b Y).card : ℝ) ≤ ∑ m ∈ Icc 1 (exM N b Y), ((rootSet b m).card : ℝ) * fE N b Y m := by
  classical
  set K := N * b + 1 with hK
  set M := exM N b Y with hM
  let Pm : ℕ → Finset ℕ := fun m =>
    (Icc (Y + 1) (Nat.sqrt (K / m))).filter (fun p => p % b ∈ rootSet b m)
  have hcard : (exSet N b Y).card ≤ ((Icc 1 M).sigma Pm).card := by
    calc (exSet N b Y).card
        ≤ (((Icc 1 M).sigma Pm).image (fun x => (x.2 * x.2 * x.1 - 1) / b)).card := by
          apply card_le_card
          intro a ha
          simp only [exSet, mem_filter, mem_Icc] at ha
          obtain ⟨⟨ha1, haN⟩, p, hpI, hdvd⟩ := ha
          have hp1 : Y + 1 ≤ p := hpI.1
          obtain ⟨m, hm⟩ := hdvd
          have hab : a * b + 1 ≤ K := by rw [hK]; nlinarith
          have hm1 : 1 ≤ m := by
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · rw [h0] at hm; simp at hm
            · exact h0
          rw [mem_image]
          refine ⟨⟨m, p⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_Icc, Pm, mem_filter]
            refine ⟨⟨hm1, ?_⟩, ⟨hp1, ?_⟩, ?_⟩
            · rw [hM, exM, Nat.le_div_iff_mul_le (by positivity)]
              calc m * ((Y + 1) * (Y + 1)) ≤ m * (p * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp1 hp1)
                _ = a * b + 1 := by rw [hm]; ring
                _ ≤ K := hab
            · apply Nat.le_sqrt.mpr
              rw [Nat.le_div_iff_mul_le (by omega)]
              rw [show p * p * m = a * b + 1 by rw [hm]]; exact hab
            · simp only [rootSet, mem_filter, mem_range]
              refine ⟨Nat.mod_lt _ (by omega), ?_⟩
              have h1 : p * p * m % b = 1 % b := by
                rw [← hm, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
              have h2 : p % b * (p % b) * m % b = p * p * m % b :=
                (((Nat.mod_modEq p b).mul (Nat.mod_modEq p b)).mul_right m)
              rw [h2, h1]
          · simp only
            rw [show p * p * m = a * b + 1 by rw [hm], Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
      _ ≤ ((Icc 1 M).sigma Pm).card := card_image_le
  have hsig : (((Icc 1 M).sigma Pm).card : ℝ) ≤
      ∑ m ∈ Icc 1 M, ((rootSet b m).card : ℝ) * fE N b Y m := by
    rw [card_sigma]; push_cast
    apply sum_le_sum; intro m hm
    rw [mem_Icc] at hm
    have hX : Y + 1 ≤ Nat.sqrt (K / m) := sqrt_ge_of_le_exM hm.1 hm.2
    have := card_Icc_mod_mem_le Y (Nat.sqrt (K / m)) b (by omega) (by omega) (rootSet b m)
      (fun r hr => (mem_range.mp (mem_filter.mp hr).1))
    unfold fE; exact this
  calc ((exSet N b Y).card : ℝ) ≤ (((Icc 1 M).sigma Pm).card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := hsig
lemma fE_nonneg {N b Y m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hmM : m ≤ exM N b Y) : 0 ≤ fE N b Y m := by
  have hX := sqrt_ge_of_le_exM hm hmM
  unfold fE
  have : (Y : ℝ) + 1 ≤ (Nat.sqrt ((N * b + 1) / m) : ℝ) := by exact_mod_cast hX
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have : (0 : ℝ) ≤ ((Nat.sqrt ((N * b + 1) / m) : ℝ) - Y) / b := div_nonneg (by linarith) hb'.le
  linarith
lemma fE_anti {N b Y m m' : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hmm' : m ≤ m') : fE N b Y m' ≤ fE N b Y m := by
  unfold fE
  have h1 : (N * b + 1) / m' ≤ (N * b + 1) / m := Nat.div_le_div_left hmm' (by omega)
  have h2 : Nat.sqrt ((N * b + 1) / m') ≤ Nat.sqrt ((N * b + 1) / m) := Nat.sqrt_le_sqrt h1
  have h3 : (Nat.sqrt ((N * b + 1) / m') : ℝ) ≤ Nat.sqrt ((N * b + 1) / m) := by exact_mod_cast h2
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have := div_le_div_of_nonneg_right (sub_le_sub_right h3 (Y : ℝ)) hb'.le
  linarith
lemma fE_one_le (N b Y : ℕ) (hb : 1 ≤ b) : fE N b Y 1 ≤ ((Nat.sqrt (N * b + 1) : ℕ) : ℝ) / b + 1 := by
  unfold fE
  rw [Nat.div_one]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have : ((Nat.sqrt (N * b + 1) : ℝ) - Y) / b ≤ (Nat.sqrt (N * b + 1) : ℝ) / b :=
    div_le_div_of_nonneg_right (by have h0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y; linarith) hb'.le
  linarith
theorem sum_fE_le (N b Y : ℕ) (hb : 1 ≤ b) (hY : 1 ≤ Y) :
    ∑ m ∈ Icc 1 (exM N b Y), fE N b Y m ≤ ((N : ℝ) + 1) / Y + exM N b Y := by
  set K := N * b + 1 with hK
  set M := exM N b Y with hM
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hKpos : (0 : ℝ) < K := by positivity
  have hX : ∀ m ∈ Icc 1 M, (Nat.sqrt (K / m) : ℝ) ≤ √(K : ℝ) * (1 / √(m : ℝ)) := by
    intro m hm
    rw [mem_Icc] at hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
    have h2 : (Nat.sqrt (K / m) : ℝ) ≤ √((K / m : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h3 : ((K / m : ℕ) : ℝ) ≤ (K : ℝ) / m := Nat.cast_div_le
    have h4 : √((K / m : ℕ) : ℝ) ≤ √((K : ℝ) / m) := Real.sqrt_le_sqrt h3
    have h5 : √((K : ℝ) / m) = √(K : ℝ) * (1 / √(m : ℝ)) := by
      rw [Real.sqrt_div' _ hm0.le, div_eq_mul_one_div]
    linarith
  have hsum := sum_inv_sqrt_le M
  have hMreal : (M : ℝ) * ((Y : ℝ) + 1) ^ 2 ≤ K := by
    have : M * ((Y + 1) * (Y + 1)) ≤ K := by
      rw [hM, exM]; exact Nat.div_mul_le_self _ _
    have : ((M * ((Y + 1) * (Y + 1)) : ℕ) : ℝ) ≤ K := by exact_mod_cast this
    push_cast at this; nlinarith
  have hsqM : √(M : ℝ) * Y ≤ √(K : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ Y), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (Y : ℝ)]
  have hXsum : ∑ m ∈ Icc 1 M, ((Nat.sqrt (K / m) : ℝ) - Y) ≤ (K : ℝ) / Y := by
    calc ∑ m ∈ Icc 1 M, ((Nat.sqrt (K / m) : ℝ) - Y)
        ≤ ∑ m ∈ Icc 1 M, (√(K : ℝ) * (1 / √(m : ℝ)) - Y) := sum_le_sum (fun m hm => by linarith [hX m hm])
      _ = √(K : ℝ) * ∑ m ∈ Icc 1 M, (1 / √(m : ℝ)) - M * Y := by
          rw [sum_sub_distrib, ← mul_sum]; simp
      _ ≤ √(K : ℝ) * (2 * √(M : ℝ)) - M * Y := by
          have := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg (K : ℝ)); linarith
      _ ≤ (K : ℝ) / Y := by
          rw [le_div_iff₀ (by linarith)]
          have hsK : √(K : ℝ) * √(K : ℝ) = K := Real.mul_self_sqrt hKpos.le
          have hsM : √(M : ℝ) * √(M : ℝ) = M := Real.mul_self_sqrt (by positivity)
          nlinarith [sq_nonneg (√(K : ℝ) - √(M : ℝ) * Y)]
  have hcalc : ∑ m ∈ Icc 1 M, fE N b Y m =
      (∑ m ∈ Icc 1 M, ((Nat.sqrt (K / m) : ℝ) - Y)) / b + M := by
    unfold fE; rw [sum_add_distrib, ← sum_div, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp [hK]
  rw [hcalc]
  have hKN : (K : ℝ) / Y / b ≤ ((N : ℝ) + 1) / Y := by
    rw [hK]; push_cast
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ N) (by linarith : (0:ℝ) ≤ b - 1)]
  have := div_le_div_of_nonneg_right hXsum (by linarith : (0:ℝ) ≤ b)
  linarith
theorem card_exSet_le_E1 (N b Y : ℕ) (hb : 1 ≤ b) (hY : 1 ≤ Y) :
    ((exSet N b Y).card : ℝ) ≤ rhoBound b * (((N : ℝ) + 1) / Y + exM N b Y) := by
  have h0 := card_exSet_le_E0 N b Y hb
  have h1 : ∑ m ∈ Icc 1 (exM N b Y), ((rootSet b m).card : ℝ) * fE N b Y m ≤
      ∑ m ∈ Icc 1 (exM N b Y), (rhoBound b : ℝ) * fE N b Y m := by
    apply sum_le_sum; intro m hm
    rw [mem_Icc] at hm
    apply mul_le_mul_of_nonneg_right _ (fE_nonneg hb hm.1 hm.2)
    exact_mod_cast card_rootSet_le b m
  rw [← mul_sum] at h1
  have h2 := sum_fE_le N b Y hb hY
  have : (0 : ℝ) ≤ rhoBound b := by positivity
  nlinarith
theorem abel_le (g f : ℕ → ℝ) (α β B : ℝ) (M : ℕ)
    (hG : ∀ R ≤ M, ∑ m ∈ Icc 1 R, g m ≤ α * R + β)
    (hf0 : ∀ m, 1 ≤ m → m ≤ M → 0 ≤ f m) (hfa : ∀ m, 1 ≤ m → m + 1 ≤ M → f (m + 1) ≤ f m)
    (hB : f 1 ≤ B) (hB0 : 0 ≤ B) :
    ∑ m ∈ Icc 1 M, g m * f m ≤ α * ∑ m ∈ Icc 1 M, f m + β * B := by
  have hβ : 0 ≤ β := by have := hG 0 (Nat.zero_le _); simpa using this
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; positivity
  have key : ∀ R, 1 ≤ R → R ≤ M →
      (α * R + β - ∑ m ∈ Icc 1 R, g m) * f R ≤
        α * ∑ m ∈ Icc 1 R, f m + β * f 1 - ∑ m ∈ Icc 1 R, g m * f m := by
    intro R hR1
    induction R, hR1 using Nat.le_induction with
    | base => intro _; simp only [Icc_self, sum_singleton, Nat.cast_one]; apply le_of_eq; ring
    | succ R hR1 ih =>
      intro hRM
      have ih' := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
      have hcoef : 0 ≤ α * R + β - ∑ m ∈ Icc 1 R, g m := by have := hG R (by omega); linarith
      have hmono : f (R + 1) ≤ f R := hfa R hR1 (by omega)
      have hf1 : 0 ≤ f (R + 1) := hf0 (R + 1) (by omega) hRM
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hmono hcoef]
  have := key M hM le_rfl
  have hcoef : 0 ≤ α * M + β - ∑ m ∈ Icc 1 M, g m := by have := hG M le_rfl; linarith
  have := mul_nonneg hcoef (hf0 M hM le_rfl)
  have := mul_le_mul_of_nonneg_left hB hβ
  linarith
end M848
end

section
namespace M848
open Finset
def gLoc (e : ℕ) (Q : Finset ℕ) (m : ℕ) : ℕ := (rootSet (2 ^ e) m).card * ∏ q ∈ Q, (rootSet q m).card
lemma mem_rootSet {b m s : ℕ} : s ∈ rootSet b m ↔ s < b ∧ s * s * m % b = 1 % b := by
  simp [rootSet]
lemma card_rootSet_one (m : ℕ) : (rootSet 1 m).card = 1 := by
  rw [card_eq_one]; refine ⟨0, ?_⟩; ext s; simp [rootSet]; omega
theorem card_rootSet_mul_le {b₁ b₂ : ℕ} (h : Nat.Coprime b₁ b₂) (m : ℕ) :
    (rootSet (b₁ * b₂) m).card ≤ (rootSet b₁ m).card * (rootSet b₂ m).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun s => (s % b₁, s % b₂))
  · intro s hs
    simp only [coe_product, Set.mem_prod, mem_coe, mem_rootSet] at hs ⊢
    obtain ⟨hs1, hs2⟩ := hs
    have hb : 0 < b₁ * b₂ := by omega
    have hb1 : 0 < b₁ := Nat.pos_of_mul_pos_right hb
    have hb2 : 0 < b₂ := Nat.pos_of_mul_pos_left hb
    have key : ∀ d, d ∣ b₁ * b₂ → s % d * (s % d) * m % d = 1 % d := by
      intro d hd
      have e1 : s % d * (s % d) * m % d = s * s * m % d :=
        (((Nat.mod_modEq s d).mul (Nat.mod_modEq s d)).mul_right m)
      rw [e1, ← Nat.mod_mod_of_dvd (s * s * m) hd, hs2, Nat.mod_mod_of_dvd 1 hd]
    exact ⟨⟨Nat.mod_lt _ hb1, key b₁ (dvd_mul_right _ _)⟩, ⟨Nat.mod_lt _ hb2, key b₂ (dvd_mul_left _ _)⟩⟩
  · intro s hs t ht hst
    simp only [Prod.mk.injEq] at hst
    simp only [coe_filter, mem_coe, mem_rootSet] at hs ht
    have := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨hst.1, hst.2⟩
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt ht.1] at this
lemma rhoBound_oddPrimePow {p n : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hn : 1 ≤ n) :
    rhoBound (p ^ n) = 2 := by
  unfold rhoBound twoFactor oddOmega
  have hodd : ¬ 2 ∣ p ^ n := by
    intro h; exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)).symm
  have h8 : ¬ 8 ∣ p ^ n := fun h => hodd (dvd_trans (by norm_num) h)
  have h4 : ¬ 4 ∣ p ^ n := fun h => hodd (dvd_trans (by norm_num) h)
  rw [if_neg h8, if_neg h4, Nat.primeFactors_prime_pow (by omega) hp, filter_singleton, if_pos h2]
  simp
lemma rhoBound_twoPow {n : ℕ} (hn : 3 ≤ n) : rhoBound (2 ^ n) = 4 := by
  unfold rhoBound twoFactor oddOmega
  have h8 : 8 ∣ 2 ^ n := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact Nat.pow_dvd_pow 2 hn
  rw [if_pos h8, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
  simp
theorem card_rootSet_oddPow_le {p n : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hn : 1 ≤ n) (m : ℕ) :
    (rootSet (p ^ n) m).card ≤ (rootSet p m).card := by
  by_cases hE : rootSet (p ^ n) m = ∅
  · rw [hE]; simp
  obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr hE
  rw [mem_rootSet] at hs
  have hp2 : 3 ≤ p := by have := hp.two_le; omega
  have hpd : p ∣ p ^ n := dvd_pow_self p (by omega)
  have hred : s * s * m % p = 1 % p := by
    rw [← Nat.mod_mod_of_dvd (s * s * m) hpd, hs.2, Nat.mod_mod_of_dvd 1 hpd]
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  set u := s % p with hu
  have hu0 : u ≠ 0 := by
    intro h0
    have : s * s * m % p = 0 := by
      rw [Nat.mul_mod, Nat.mul_mod s s, ← hu, h0]; simp
    omega
  have hup : u < p := Nat.mod_lt _ (by omega)
  have hred' : u * u * m % p = 1 := by
    rw [← h1p, ← hred]
    exact (((Nat.mod_modEq s p).mul (Nat.mod_modEq s p)).mul_right m)
  have hneg : (p - u) * (p - u) * m % p = 1 := by
    have hz : (((p - u) * (p - u) * m : ℕ) : ZMod p) = ((u * u * m : ℕ) : ZMod p) := by
      push_cast [Nat.cast_sub hup.le, ZMod.natCast_self]; ring
    rw [ZMod.natCast_eq_natCast_iff'] at hz
    rw [hz, hred']
  have hdist : p - u ≠ u := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
    intro h; omega
  have htwo : 2 ≤ (rootSet p m).card := by
    have hsub : ({u, p - u} : Finset ℕ) ⊆ rootSet p m := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_rootSet, h1p]
      rcases hx with rfl | rfl
      · exact ⟨hup, hred'⟩
      · exact ⟨by omega, hneg⟩
    have := card_le_card hsub
    rwa [card_pair hdist.symm] at this
  have hle := card_rootSet_le (p ^ n) m
  rw [rhoBound_oddPrimePow hp h2 hn] at hle
  omega
theorem card_rootSet_twoPow_le (n m : ℕ) :
    (rootSet (2 ^ n) m).card ≤ (rootSet (2 ^ min n 3) m).card := by
  by_cases hn : n ≤ 3
  · rw [min_eq_left hn]
  rw [min_eq_right (by omega)]
  by_cases hE : rootSet (2 ^ n) m = ∅
  · rw [hE]; simp
  obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr hE
  rw [mem_rootSet] at hs
  have h8d : 8 ∣ 2 ^ n := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)
  have h1 : 1 % 2 ^ n = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hred : s * s * m % 8 = 1 := by
    rw [← Nat.mod_mod_of_dvd (s * s * m) h8d, hs.2, h1]
  have hm8 : m % 8 = 1 := by
    have : s * s * m % 8 = ((s % 8) * (s % 8) % 8 * (m % 8)) % 8 := by
      rw [Nat.mul_mod, Nat.mul_mod s s]
    rw [this] at hred
    have := Nat.mod_lt s (show 0 < 8 by norm_num)
    have := Nat.mod_lt m (show 0 < 8 by norm_num)
    interval_cases (s % 8) <;> interval_cases (m % 8) <;> omega
  have h4 : (rootSet (2 ^ 3) m).card = 4 := by
    have : rootSet (2 ^ 3) m = {1, 3, 5, 7} := by
      ext x
      simp only [mem_rootSet, mem_insert, mem_singleton]
      have hmm : x * x * m % 8 = (x * x % 8 * (m % 8)) % 8 := by rw [Nat.mul_mod (x * x)]
      norm_num
      rw [hmm, hm8]
      constructor
      · rintro ⟨hx, h⟩; interval_cases x <;> simp_all
      · rintro (rfl | rfl | rfl | rfl) <;> norm_num
    rw [this]; rfl
  have hle := card_rootSet_le (2 ^ n) m
  rw [rhoBound_twoPow (by omega)] at hle
  omega
lemma oddPF_one : oddPF 1 = ∅ := by simp [oddPF]
lemma oddPF_twoPow (n : ℕ) : oddPF (2 ^ n) = ∅ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [oddPF]
  · simp [oddPF, Nat.primeFactors_prime_pow (k := n) (by omega) Nat.prime_two]
lemma oddPF_oddPow {p n : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hn : 1 ≤ n) : oddPF (p ^ n) = {p} := by
  rw [oddPF, Nat.primeFactors_prime_pow (k := n) (by omega) hp, filter_singleton, if_pos h2]
lemma oddPF_mul {a c : ℕ} (h : Nat.Coprime a c) : oddPF (a * c) = oddPF a ∪ oddPF c := by
  unfold oddPF; rw [Nat.Coprime.primeFactors_mul h, filter_union]
lemma oddPF_disj {a c : ℕ} (h : Nat.Coprime a c) : Disjoint (oddPF a) (oddPF c) :=
  disjoint_filter_filter h.disjoint_primeFactors
lemma card_rootSet_twoPow_mul {x y : ℕ} (h : x = 0 ∨ y = 0) (m : ℕ) :
    (rootSet (2 ^ (x + y)) m).card = (rootSet (2 ^ x) m).card * (rootSet (2 ^ y) m).card := by
  rcases h with rfl | rfl <;> simp [card_rootSet_one]
theorem card_rootSet_le_gLoc : ∀ b, 1 ≤ b → ∀ Q ⊆ oddPF b, ∀ m,
    (rootSet b m).card ≤ 2 ^ ((oddPF b).card - Q.card) * gLoc (min (b.factorization 2) 3) Q m := by
  intro b
  induction b using Nat.recOnPrimeCoprime with
  | zero => intro h; omega
  | prime_pow p n hp =>
    intro _ Q hQ m
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, oddPF_one, subset_empty] at *
      subst hQ
      simp [gLoc, card_rootSet_one]
    by_cases h2 : p = 2
    · subst h2
      rw [oddPF_twoPow, subset_empty] at hQ
      subst hQ
      have hf2 : (2 ^ n).factorization 2 = n := by
        rw [Nat.factorization_pow]; simp [Nat.prime_two.factorization_self]
      rw [oddPF_twoPow, hf2]
      simp only [card_empty, Nat.sub_zero, pow_zero, one_mul, gLoc, prod_empty, mul_one]
      exact card_rootSet_twoPow_le n m
    · rw [oddPF_oddPow hp h2 hn] at hQ ⊢
      have hf : (p ^ n).factorization 2 = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization hp]
        simp [Ne.symm h2]
      rw [hf]
      rcases subset_singleton_iff.mp hQ with rfl | rfl
      · have hle := card_rootSet_le (p ^ n) m
        rw [rhoBound_oddPrimePow hp h2 hn] at hle
        simpa [gLoc, card_rootSet_one] using hle
      · simpa [gLoc, card_rootSet_one] using card_rootSet_oddPow_le hp h2 hn m
  | coprime a c ha hc hac iha ihc =>
    intro _ Q hQ m
    classical
    set Qa := Q.filter (· ∈ oddPF a)
    set Qc := Q.filter (· ∈ oddPF c)
    have hQac : Q = Qa ∪ Qc := by
      ext q; simp only [Qa, Qc, mem_union, mem_filter]
      constructor
      · intro hq
        have := hQ hq; rw [oddPF_mul hac, mem_union] at this
        rcases this with h | h
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr ⟨hq, h⟩
      · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
    have hdQ : Disjoint Qa Qc := by
      rw [disjoint_left]; intro q hqa hqc
      exact disjoint_left.mp (oddPF_disj hac) (mem_filter.mp hqa).2 (mem_filter.mp hqc).2
    have hQa : Qa ⊆ oddPF a := fun q hq => (mem_filter.mp hq).2
    have hQc : Qc ⊆ oddPF c := fun q hq => (mem_filter.mp hq).2
    have h1 := iha (by omega) Qa hQa m
    have h2 := ihc (by omega) Qc hQc m
    have hmul := card_rootSet_mul_le hac m
    have hfac : (a * c).factorization 2 = a.factorization 2 + c.factorization 2 :=
      Nat.factorization_mul_apply_of_coprime hac
    have hone : a.factorization 2 = 0 ∨ c.factorization 2 = 0 := by
      by_contra hcon; push Not at hcon
      have da : 2 ∣ a := Nat.dvd_of_factorization_pos hcon.1
      have dc : 2 ∣ c := Nat.dvd_of_factorization_pos hcon.2
      have := Nat.dvd_gcd da dc
      rw [Nat.Coprime.gcd_eq_one hac] at this
      norm_num at this
    have hmin : min (a.factorization 2 + c.factorization 2) 3 =
        min (a.factorization 2) 3 + min (c.factorization 2) 3 := by omega
    have hg : gLoc (min ((a * c).factorization 2) 3) Q m =
        gLoc (min (a.factorization 2) 3) Qa m * gLoc (min (c.factorization 2) 3) Qc m := by
      unfold gLoc
      rw [hfac, hmin, card_rootSet_twoPow_mul (by omega) m, hQac, prod_union hdQ]; ring
    have hcardQ : Q.card = Qa.card + Qc.card := by rw [hQac, card_union_of_disjoint hdQ]
    have hcardP : (oddPF (a * c)).card = (oddPF a).card + (oddPF c).card := by
      rw [oddPF_mul hac, card_union_of_disjoint (oddPF_disj hac)]
    have hQa' := card_le_card hQa
    have hQc' := card_le_card hQc
    have hexp : (oddPF (a * c)).card - Q.card =
        ((oddPF a).card - Qa.card) + ((oddPF c).card - Qc.card) := by omega
    rw [hg, hexp, pow_add]
    calc (rootSet (a * c) m).card ≤ (rootSet a m).card * (rootSet c m).card := hmul
      _ ≤ (2 ^ ((oddPF a).card - Qa.card) * gLoc (min (a.factorization 2) 3) Qa m) *
          (2 ^ ((oddPF c).card - Qc.card) * gLoc (min (c.factorization 2) 3) Qc m) :=
          Nat.mul_le_mul h1 h2
      _ = _ := by ring
theorem card_exSet_le_E2 (N b Y : ℕ) (hb : 1 ≤ b) (hY : 1 ≤ Y) (Q : Finset ℕ) (hQ : Q ⊆ oddPF b)
    (α β : ℝ) (hα : 0 ≤ α)
    (hG : ∀ R, ∑ m ∈ Icc 1 R, (gLoc (min (b.factorization 2) 3) Q m : ℝ) ≤ α * R + β) :
    ((exSet N b Y).card : ℝ) ≤ (2 : ℝ) ^ ((oddPF b).card - Q.card) *
      (α * (((N : ℝ) + 1) / Y + exM N b Y) + β * (((Nat.sqrt (N * b + 1) : ℕ) : ℝ) / b + 1)) := by
  set c : ℝ := (2 : ℝ) ^ ((oddPF b).card - Q.card)
  set g : ℕ → ℝ := fun m => (gLoc (min (b.factorization 2) 3) Q m : ℝ)
  have h0 := card_exSet_le_E0 N b Y hb
  have h1 : ∑ m ∈ Icc 1 (exM N b Y), ((rootSet b m).card : ℝ) * fE N b Y m ≤
      c * ∑ m ∈ Icc 1 (exM N b Y), g m * fE N b Y m := by
    rw [mul_sum]
    apply sum_le_sum; intro m hm
    rw [mem_Icc] at hm
    have hle : ((rootSet b m).card : ℝ) ≤ c * g m := by
      have := card_rootSet_le_gLoc b hb Q hQ m
      simp only [c, g]; exact_mod_cast this
    have := fE_nonneg (N := N) (Y := Y) hb hm.1 hm.2
    nlinarith
  have hB0 : (0 : ℝ) ≤ ((Nat.sqrt (N * b + 1) : ℕ) : ℝ) / b + 1 := by positivity
  have h2 := abel_le g (fE N b Y) α β (((Nat.sqrt (N * b + 1) : ℕ) : ℝ) / b + 1) (exM N b Y)
    (fun R _ => hG R) (fun m h1 h2 => fE_nonneg hb h1 h2)
    (fun m h1 _ => fE_anti hb h1 (Nat.le_succ m)) (fE_one_le N b Y hb) hB0
  have h3 := sum_fE_le N b Y hb hY
  have hc : 0 ≤ c := by positivity
  have h4 : α * ∑ m ∈ Icc 1 (exM N b Y), fE N b Y m ≤ α * (((N : ℝ) + 1) / Y + exM N b Y) :=
    mul_le_mul_of_nonneg_left h3 hα
  have h5 : ∑ m ∈ Icc 1 (exM N b Y), g m * fE N b Y m ≤
      α * (((N : ℝ) + 1) / Y + exM N b Y) + β * (((Nat.sqrt (N * b + 1) : ℕ) : ℝ) / b + 1) := by
    linarith
  have := mul_le_mul_of_nonneg_left h5 hc
  linarith
end M848
end

section
namespace M848
open Finset MComp
lemma rootCnt_eq (b m : ℕ) : rootCnt b m = (rootSet b m).card := by
  unfold rootCnt rootSet
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext s
  simp
lemma rootSet_add_period {b P : ℕ} (h : b ∣ P) (m : ℕ) : rootSet b (m + P) = rootSet b m := by
  unfold rootSet
  apply filter_congr
  intro s _
  obtain ⟨k, rfl⟩ := h
  rw [show s * s * (m + b * k) = s * s * m + b * (s * s * k) by ring, Nat.add_mul_mod_self_left]
lemma gLocL_eq (e : ℕ) {qs : List ℕ} (hqs : qs.Nodup) (m : ℕ) :
    gLocL e qs m = gLoc e qs.toFinset m := by
  unfold gLocL gLoc
  rw [List.prod_toFinset _ hqs]
  simp only [rootCnt_eq]
lemma gLocL_period (e : ℕ) (qs : List ℕ) (m : ℕ) :
    gLocL e qs (m + 2 ^ e * qs.prod) = gLocL e qs m := by
  unfold gLocL
  rw [rootCnt_eq, rootCnt_eq, rootSet_add_period (dvd_mul_right _ _)]
  congr 1
  congr 1
  apply List.map_congr_left
  intro q hq
  rw [rootCnt_eq, rootCnt_eq, rootSet_add_period]
  exact dvd_mul_of_dvd_right (List.dvd_prod hq) _
def Gsum (g : ℕ → ℕ) (r : ℕ) : ℕ := ∑ k ∈ Icc 1 r, g k
lemma Gsum_succ (g : ℕ → ℕ) (r : ℕ) : Gsum g (r + 1) = Gsum g r + g (r + 1) := by
  unfold Gsum
  rw [show Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) by ext x; simp only [mem_Icc, mem_insert]; omega,
    sum_insert (by simp)]
  ring
lemma discGo_spec (e : ℕ) (qs : List ℕ) (P S bn : ℕ) : ∀ f m G0,
    discGo e qs P S bn f m G0 = true → G0 = Gsum (gLocL e qs) (m - 1) → 1 ≤ m → m + f = P + 1 →
    (∀ r, m ≤ r → r < P → P * Gsum (gLocL e qs) r ≤ S * r + bn) ∧ Gsum (gLocL e qs) P = S
  | 0, m, G0, h, hG, hm, hf => by
    simp only [discGo, Nat.beq_eq] at h
    refine ⟨fun r h1 h2 => by omega, ?_⟩
    rw [← h, hG, show m - 1 = P by omega]
  | f + 1, m, G0, h, hG, hm, hf => by
    simp only [discGo, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hGm : G0 + gLocL e qs m = Gsum (gLocL e qs) m := by
      rw [hG]; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Gsum_succ]; simp
    rw [hGm] at h1 h2
    have ih := discGo_spec e qs P S bn f (m + 1) _ h2 (by simp) (by omega) (by omega)
    refine ⟨fun r hr1 hr2 => ?_, ih.2⟩
    rcases Nat.eq_or_lt_of_le hr1 with rfl | hr
    · rcases h1 with h1 | h1
      · omega
      · exact h1
    · exact ih.1 r hr hr2
theorem discOK_sound (d : DiscE) (h : discOK d = true) :
    d.e ≤ 3 ∧ d.qs.Nodup ∧ ∀ R, ∑ m ∈ Icc 1 R, (gLoc d.e d.qs.toFinset m : ℝ) ≤
      ((d.Ssum : ℝ) / d.P) * R + (d.bn : ℝ) / d.P := by
  unfold discOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨he, hinc⟩, hPpos⟩, hP⟩, hgo⟩ := h
  have hnd : d.qs.Nodup := by
    have : ∀ l : List ℕ, incr l = true → l.Pairwise (· < ·) := by
      intro l
      induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons a l ih =>
        intro hl
        rcases l with _ | ⟨b, l⟩
        · simp
        · simp only [incr, Bool.and_eq_true, Nat.blt_eq] at hl
          have ih' := ih hl.2
          refine List.Pairwise.cons (fun x hx => ?_) ih'
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl.1
          · exact lt_trans hl.1 (List.rel_of_pairwise_cons ih' hx)
    exact (this _ hinc).imp (fun h => ne_of_lt h)
  refine ⟨he, hnd, ?_⟩
  have hspec := discGo_spec d.e d.qs d.P d.Ssum d.bn d.P 1 0 hgo (by simp [Gsum]) le_rfl (by omega)
  set g := gLocL d.e d.qs with hg
  have hper : ∀ m, g (m + d.P) = g m := fun m => by rw [hP, hg, gLocL_period]
  have hshift : ∀ n, Gsum g (n + d.P) = Gsum g n + d.Ssum := by
    intro n
    induction n with
    | zero => rw [zero_add, hspec.2]; simp [Gsum]
    | succ n ih =>
      rw [show n + 1 + d.P = n + d.P + 1 by omega, Gsum_succ, ih, Gsum_succ,
        show n + d.P + 1 = (n + 1) + d.P by omega, hper]
      ring
  have hnat : ∀ R, d.P * Gsum g R ≤ d.Ssum * R + d.bn := by
    intro R
    induction R using Nat.strong_induction_on with
    | _ R ih =>
      by_cases hR : R < d.P
      · rcases Nat.eq_zero_or_pos R with rfl | hR0
        · simp [Gsum]
        · exact hspec.1 R hR0 hR
      · have := ih (R - d.P) (by omega)
        rw [show R = (R - d.P) + d.P by omega, hshift]
        nlinarith
  intro R
  have hsum : ∑ m ∈ Icc 1 R, (gLoc d.e d.qs.toFinset m : ℝ) = (Gsum g R : ℝ) := by
    unfold Gsum; push_cast
    apply sum_congr rfl; intro m _; rw [hg, gLocL_eq d.e hnd]
  rw [hsum]
  have hPR : (0 : ℝ) < d.P := by exact_mod_cast hPpos
  have := hnat R
  have hR : (d.P : ℝ) * (Gsum g R : ℝ) ≤ d.Ssum * R + d.bn := by exact_mod_cast this
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hPR]
  linarith
def BP : List ℕ := [29, 31, 37, 41, 43, 47]
lemma BP_complete : ∀ p < 48, p.Prime → 23 < p → p ∈ BP := by decide
lemma BP_count : ∀ a < 48, ∀ k < 6, a < BP[k]! → (BP.filter (· ≤ a)).length ≤ k := by decide
lemma bigProd_succ {k : ℕ} (hk : k < 6) : bigProd (k + 1) = bigProd k * BP[k]! := by
  interval_cases k <;> rfl
theorem bigProd_le_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 23 < p) →
    bigProd (min T.card 6) ≤ ∏ p ∈ T, p := by
  intro T
  induction T using Finset.induction_on_max with
  | empty => intro _; simp [bigProd]
  | insert a s hlt ih =>
    intro hS
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [card_insert_of_notMem has, prod_insert has]
    have ih' := ih (fun p hp => hS p (mem_insert_of_mem hp))
    have ha1 : 1 ≤ a := (hS a (mem_insert_self a s)).1.one_lt.le
    by_cases hk : 6 ≤ s.card
    · rw [show min (s.card + 1) 6 = 6 by omega]
      rw [show min s.card 6 = 6 by omega] at ih'
      calc bigProd 6 ≤ ∏ p ∈ s, p := ih'
        _ ≤ a * ∏ p ∈ s, p := Nat.le_mul_of_pos_left _ ha1
    · push Not at hk
      rw [show min (s.card + 1) 6 = s.card + 1 by omega, bigProd_succ hk]
      rw [show min s.card 6 = s.card by omega] at ih'
      have hBa : BP[s.card]! ≤ a := by
        by_contra hcon
        push Not at hcon
        have ha48 : a < 48 := lt_of_lt_of_le hcon (by interval_cases h : s.card <;> decide)
        have hsub : insert a s ⊆ (BP.filter (· ≤ a)).toFinset := by
          intro x hx
          have hxp := hS x hx
          have hxa : x ≤ a := by
            rcases mem_insert.mp hx with rfl | hx'
            · exact le_refl _
            · exact (hlt x hx').le
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨BP_complete x (by omega) hxp.1 hxp.2, by simpa using hxa⟩
        have h1 := card_le_card hsub
        rw [card_insert_of_notMem has] at h1
        have h2 := List.toFinset_card_le (BP.filter (· ≤ a))
        have h3 := BP_count a ha48 s.card hk hcon
        omega
      calc bigProd s.card * BP[s.card]! ≤ (∏ p ∈ s, p) * a := Nat.mul_le_mul ih' hBa
        _ = a * ∏ p ∈ s, p := mul_comm _ _
lemma smallW_spec : ∀ p, p ∈ smallW ↔ p ≤ 23 ∧ p.Prime ∧ p ≠ 2 := by
  intro p
  constructor
  · intro h; simp only [smallW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rintro ⟨h1, h2, h3⟩
    interval_cases p <;> simp_all +decide [smallW]
lemma smallW_nodup : smallW.Nodup := by decide
def qsOf (b : ℕ) : List ℕ := smallW.filter (fun p => p ∣ b)
def uOf (b : ℕ) : ℕ := ((oddPF b).filter (fun p => ¬ p ≤ 23)).card
lemma qsOf_toFinset {b : ℕ} (hb : b ≠ 0) : (qsOf b).toFinset = (oddPF b).filter (· ≤ 23) := by
  ext p
  simp only [qsOf, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter, oddPF,
    Nat.mem_primeFactors, smallW_spec]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨⟨h2, h4, hb⟩, h3⟩, h1⟩
  · rintro ⟨⟨⟨h2, h4, _⟩, h3⟩, h1⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
lemma qsOf_nodup (b : ℕ) : (qsOf b).Nodup := smallW_nodup.filter _
lemma card_oddPF_eq {b : ℕ} (hb : b ≠ 0) : (oddPF b).card = (qsOf b).length + uOf b := by
  rw [← List.toFinset_card_of_nodup (qsOf_nodup b), qsOf_toFinset hb, uOf,
    card_filter_add_card_filter_not]
lemma prod_oddPF_eq {b : ℕ} (hb : b ≠ 0) :
    ∏ p ∈ oddPF b, p = (qsOf b).prod * ∏ p ∈ (oddPF b).filter (fun p => ¬ p ≤ 23), p := by
  have h := List.prod_toFinset (fun p => p) (qsOf_nodup b)
  simp only [List.map_id'] at h
  rw [← h, qsOf_toFinset hb, prod_filter_mul_prod_filter_not]
lemma strBm_le {b : ℕ} (hb : 1 ≤ b) :
    strBm (min (b.factorization 2) 3) (qsOf b) (min (uOf b) 6) ≤ b := by
  have hb0 : b ≠ 0 := by omega
  unfold strBm
  set e := min (b.factorization 2) 3
  have h2e : 2 ^ e ∣ b := (pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd b 2)
  have hdvd : 2 ^ e * ∏ p ∈ oddPF b, p ∣ b :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_two_prod_oddPF b e) h2e (prod_oddPF_dvd b)
  have hle := Nat.le_of_dvd (by omega) hdvd
  rw [prod_oddPF_eq hb0] at hle
  have hbig := bigProd_le_prod ((oddPF b).filter (fun p => ¬ p ≤ 23)) (by
    intro p hp
    rw [mem_filter] at hp
    exact ⟨(oddPF_prime hp.1).1, by omega⟩)
  calc 2 ^ e * (qsOf b).prod * bigProd (min (uOf b) 6)
      ≤ 2 ^ e * (qsOf b).prod * ∏ p ∈ (oddPF b).filter (fun p => ¬ p ≤ 23), p :=
        Nat.mul_le_mul_left _ hbig
    _ = 2 ^ e * ((qsOf b).prod * ∏ p ∈ (oddPF b).filter (fun p => ¬ p ≤ 23), p) := by ring
    _ ≤ b := hle
lemma uOf_le {b : ℕ} (hb : 1 ≤ b) (hb' : b ≤ 6200000) : uOf b ≤ 5 := by
  by_contra h
  have := strBm_le hb
  unfold strBm at this
  rw [show min (uOf b) 6 = 6 by omega] at this
  have h1 : 1 ≤ 2 ^ min (b.factorization 2) 3 * (qsOf b).prod := Nat.one_le_iff_ne_zero.mpr (by
    apply mul_ne_zero (by positivity)
    apply Nat.pos_iff_ne_zero.mp
    apply List.prod_pos
    intro q hq
    have := (List.mem_filter.mp hq).1
    simp only [smallW, List.mem_cons, List.not_mem_nil, or_false] at this
    omega)
  have : bigProd 6 ≤ b := le_trans (Nat.le_mul_of_pos_left _ h1) this
  simp [bigProd] at this
  omega
lemma twoFactor_eq {b : ℕ} (hb : b ≠ 0) : twoFactor b = twoC (min (b.factorization 2) 3) := by
  have h8 : 8 ∣ b ↔ 3 ≤ b.factorization 2 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb
  have h4 : 4 ∣ b ↔ 2 ≤ b.factorization 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb
  unfold twoFactor twoC
  by_cases c3 : 3 ≤ b.factorization 2
  · rw [if_pos (h8.mpr c3), if_pos (by omega)]
  · by_cases c2 : 2 ≤ b.factorization 2
    · rw [if_neg (fun h => c3 (h8.mp h)), if_pos (h4.mpr c2), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (fun h => c3 (h8.mp h)), if_neg (fun h => c2 (h4.mp h)), if_neg (by omega),
        if_neg (by omega)]
lemma filter_mem_subl (p : ℕ → Bool) : ∀ l : List ℕ, l.filter p ∈ subl l
  | [] => by simp [subl]
  | x :: xs => by
    simp only [subl, List.filter_cons, List.mem_append, List.mem_map]
    split_ifs
    · exact Or.inr ⟨_, filter_mem_subl p xs, rfl⟩
    · exact Or.inl (filter_mem_subl p xs)
lemma sortedBm_head : ∀ (a : StrE) (l : List StrE), sortedBm (a :: l) = true → ∀ t ∈ l, a.bm ≤ t.bm
  | _, [], _, t, ht => by simp at ht
  | a, b :: l, h, t, ht => by
    simp only [sortedBm, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1
    · exact h.1.trans (sortedBm_head b l h.2 t ht)
lemma sortedBm_tail : ∀ (a : StrE) (l : List StrE), sortedBm (a :: l) = true → sortedBm l = true
  | _, [], _ => rfl
  | a, b :: l, h => by simp only [sortedBm, Bool.and_eq_true] at h; exact h.2
lemma exOK_spec (f : StrE → ℕ) (aN Y xb En : ℕ) : ∀ S : List StrE, sortedBm S = true →
    exOK S (S.map f) aN Y xb En = true → ∀ s ∈ S, s.bm ≤ xb → strOK aN (f s) Y En s = true
  | [], _, _, s, hs, _ => by simp at hs
  | a :: l, hS, h, s, hs, hsx => by
    have hab : a.bm ≤ s.bm := by
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact le_rfl
      · exact sortedBm_head a l hS s hs'
    have hle : Nat.ble a.bm xb = true := Nat.ble_eq.mpr (le_trans hab hsx)
    simp only [List.map_cons, exOK, hle, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact h.1
    · exact exOK_spec f aN Y xb En l (sortedBm_tail a l hS) h.2 s hs' hsx
lemma discBEq_eq {a b : DiscE} (h : discBEq a b = true) : a = b := by
  unfold discBEq at h
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  cases a; cases b; simp_all
lemma sqrt_ineq {N Nhi b bm : ℕ} (hN : N ≤ Nhi) (hb : bm ≤ b) :
    Nat.sqrt (N * b + 1) * bm ≤ (Nat.sqrt (Nhi * bm + 1) + 1) * b := by
  set s := Nat.sqrt (N * b + 1)
  set t := Nat.sqrt (Nhi * bm + 1)
  have hs : s * s ≤ N * b + 1 := Nat.sqrt_le _
  have ht : Nhi * bm + 1 < (t + 1) * (t + 1) := Nat.lt_succ_sqrt _
  have h1 : N * b * (bm * bm) ≤ Nhi * bm * (b * b) := by
    calc N * b * (bm * bm) = N * (b * bm) * bm := by ring
      _ ≤ Nhi * (b * bm) * b := by gcongr
      _ = Nhi * bm * (b * b) := by ring
  have h2 : bm * bm ≤ b * b := Nat.mul_le_mul hb hb
  have key : (s * bm) * (s * bm) < ((t + 1) * b) * ((t + 1) * b) ∨ b = 0 := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · exact Or.inr hb0
    left
    calc (s * bm) * (s * bm) = (s * s) * (bm * bm) := by ring
      _ ≤ (N * b + 1) * (bm * bm) := Nat.mul_le_mul_right _ hs
      _ = N * b * (bm * bm) + bm * bm := by ring
      _ ≤ Nhi * bm * (b * b) + b * b := Nat.add_le_add h1 h2
      _ = (Nhi * bm + 1) * (b * b) := by ring
      _ < (t + 1) * (t + 1) * (b * b) := Nat.mul_lt_mul_of_pos_right ht (by positivity)
      _ = ((t + 1) * b) * ((t + 1) * b) := by ring
  rcases key with key | rfl
  · exact (Nat.mul_self_lt_mul_self_iff.mp key).le
  · have : bm = 0 := by omega
    simp [this]
def ConsP (ci b : ℕ) : Prop := (ci = 0 → ¬ 5 ∣ b) ∧ (ci = 1 → b % 2 = 1) ∧ (ci = 2 → b % 2 = 0)
lemma KE_pos : (0 : ℝ) < KE := by unfold KE; positivity
theorem ex_le {D : List DiscE} {S : List StrE} {ci : ℕ} (hci : ci ≤ 2) (hS : sortedBm S = true)
    (hval : S.all (strValid D) = true) (hcomp : ∀ e ≤ 3, completeE ci e S = true)
    (hdisc : D.all discOK = true)
    {N Nhi xb Y En : ℕ} (hN : N ≤ Nhi) (hxb : xb ≤ 6200000) (hY : 1 ≤ Y)
    (hok : exOK S (bNsOf Nhi S) (exAN Nhi xb Y) Y xb En = true)
    {b : ℕ} (hb1 : 1 ≤ b) (hbx : b ≤ xb) (hc : ConsP ci b) :
    ((exSet N b Y).card : ℝ) ≤ (En : ℝ) / ((Y : ℝ) * KE) := by
  have hb0 : b ≠ 0 := by omega
  have hu5 := uOf_le hb1 (by omega)
  have hbm := strBm_le hb1
  rw [show min (uOf b) 6 = uOf b by omega] at hbm
  set e := min (b.factorization 2) 3 with he
  have hcons : consOK ci e (qsOf b) = true := by
    obtain ⟨c0, c1, c2⟩ := hc
    unfold consOK
    split_ifs with h0 h1
    · have h5 : 5 ∉ qsOf b := by
        intro h; exact c0 h0 (List.mem_filter.mp h |>.2 |> of_decide_eq_true)
      simpa using h5
    · have hodd := c1 h1
      have : b.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      simp [he, this]
    · have heven := c2 (by omega)
      have : 1 ≤ b.factorization 2 := by
        rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb0]; simpa using
          Nat.dvd_of_mod_eq_zero heven
      simp only [decide_eq_true_eq]; omega
  have hkey : (qsOf b, uOf b) ∈ keysOf ci e := by
    unfold keysOf
    rw [List.mem_flatMap]
    refine ⟨qsOf b, filter_mem_subl _ smallW, ?_⟩
    rw [List.mem_map]
    refine ⟨uOf b, ?_, rfl⟩
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    simp only [hcons, Bool.true_and, Nat.ble_eq]
    omega
  have hcomp' := hcomp e (min_le_right _ _)
  unfold completeE at hcomp'
  rw [List.all_eq_true] at hcomp'
  obtain ⟨s, hsS, hs⟩ := List.any_eq_true.mp (hcomp' _ hkey)
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨hse, hsq⟩, hsu⟩ := hs
  have hsv := List.all_eq_true.mp hval s hsS
  unfold strValid at hsv
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, List.all_eq_true] at hsv
  obtain ⟨⟨_, hsbm⟩, hch⟩ := hsv
  have hsbm' : s.bm ≤ b := by rw [hsbm, hse, hsq, hsu]; exact hbm
  have hbm1 : 1 ≤ s.bm := by
    rw [hsbm]; unfold strBm
    apply Nat.one_le_iff_ne_zero.mpr
    apply mul_ne_zero (mul_ne_zero (by positivity) ?_) (by unfold bigProd; split <;> norm_num)
    apply Nat.pos_iff_ne_zero.mp; apply List.prod_pos; intro q hq
    rw [hsq] at hq
    have := (List.mem_filter.mp hq).1
    simp only [smallW, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  have hstr := exOK_spec (fun s => Nat.sqrt (Nhi * s.bm + 1) + 1 + s.bm) _ Y xb En S hS hok s hsS
    (by omega)
  set aN := exAN Nhi xb Y
  set bN := Nat.sqrt (Nhi * s.bm + 1) + 1 + s.bm
  set w := s.qs.length + s.u
  have hw : (oddPF b).card = w := by rw [card_oddPF_eq hb0]; simp only [w, hsq, hsu]
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hA : ((N : ℝ) + 1) / Y + exM N b Y ≤ (aN : ℝ) / Y := by
    have hM : exM N b Y ≤ exM Nhi xb Y := Nat.div_le_div_right (by gcongr)
    have : (aN : ℝ) = Nhi + 1 + (exM Nhi xb Y : ℝ) * Y := by simp [aN, exAN, exM]
    have h0 : (aN : ℝ) / Y = ((Nhi : ℝ) + 1) / Y + exM Nhi xb Y := by
      rw [this]; field_simp
    rw [h0]
    have h1 : ((N : ℝ) + 1) / Y ≤ ((Nhi : ℝ) + 1) / Y := by gcongr
    have h2 : (exM N b Y : ℝ) ≤ exM Nhi xb Y := by exact_mod_cast hM
    linarith
  have hA0 : (0 : ℝ) ≤ ((N : ℝ) + 1) / Y + exM N b Y := by positivity
  unfold strOK at hstr
  simp only [Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq,
    List.all_eq_true, List.contains_iff_mem] at hstr
  rcases hstr with htriv | ⟨d, hdch, ⟨hde, hdq⟩, hdin⟩
  ·
    have hE1 := card_exSet_le_E1 N b Y hb1 hY
    have hrho : (rhoBound b : ℝ) = (twoC s.e : ℝ) * 2 ^ w := by
      unfold rhoBound; rw [twoFactor_eq hb0, oddOmega_eq, hw, hse]; push_cast; ring
    rw [hrho] at hE1
    have hnat : ((twoC s.e * 2 ^ w * aN * KE : ℕ) : ℝ) ≤ En := by exact_mod_cast htriv
    push_cast at hnat
    rw [le_div_iff₀ (by have := KE_pos; positivity)]
    have h2 : (0 : ℝ) ≤ (twoC s.e : ℝ) * 2 ^ w := by positivity
    calc ((exSet N b Y).card : ℝ) * (Y * KE)
        ≤ (twoC s.e : ℝ) * 2 ^ w * (((N : ℝ) + 1) / Y + exM N b Y) * (Y * KE) := by
          gcongr
      _ ≤ (twoC s.e : ℝ) * 2 ^ w * ((aN : ℝ) / Y) * (Y * KE) := by gcongr
      _ = (twoC s.e : ℝ) * 2 ^ w * aN * KE := by field_simp
      _ ≤ En := hnat
  ·
    obtain ⟨d', hd'D, hdd'⟩ := List.any_eq_true.mp (hch d hdch)
    have hdeq := discBEq_eq hdd'
    subst hdeq
    obtain ⟨_, hdnd, hG⟩ := discOK_sound d (List.all_eq_true.mp hdisc d hd'D)
    have hQ : d.qs.toFinset ⊆ oddPF b := by
      intro q hq
      rw [List.mem_toFinset] at hq
      have hq' := hdq q hq
      rw [hsq] at hq'
      have h1 := List.mem_filter.mp hq'
      have h2 := (smallW_spec q).mp h1.1
      unfold oddPF
      rw [mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨h2.2.1, of_decide_eq_true h1.2, hb0⟩, h2.2.2⟩
    have hP0 : (0 : ℝ) < d.P := by
      have := List.all_eq_true.mp hdisc d hd'D
      unfold discOK at this
      simp only [Bool.and_eq_true, Nat.blt_eq] at this
      exact_mod_cast this.1.1.2
    have hE2 := card_exSet_le_E2 N b Y hb1 hY d.qs.toFinset hQ ((d.Ssum : ℝ) / d.P) ((d.bn : ℝ) / d.P)
      (by positivity) (by rw [← he, ← hse, ← hde]; exact hG)
    rw [hw, List.toFinset_card_of_nodup hdnd] at hE2
    have hB : ((Nat.sqrt (N * b + 1) : ℕ) : ℝ) / b + 1 ≤ (bN : ℝ) / s.bm := by
      have hsq' := sqrt_ineq (N := N) (Nhi := Nhi) hN hsbm'
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb1
      have hbmR : (0 : ℝ) < s.bm := by exact_mod_cast hbm1
      have : ((Nat.sqrt (N * b + 1) : ℕ) : ℝ) * s.bm ≤ ((Nat.sqrt (Nhi * s.bm + 1) : ℕ) + 1) * b := by
        exact_mod_cast hsq'
      simp only [bN]; push_cast
      rw [div_add_one hbR.ne', div_le_div_iff₀ hbR hbmR]
      nlinarith
    have hnat : ((2 ^ (w - d.qs.length) * (d.Ssum * aN * s.bm + d.bn * bN * Y) * KE : ℕ) : ℝ) ≤
        ((En * d.P * s.bm : ℕ) : ℝ) := by exact_mod_cast hdin
    push_cast at hnat
    have hbmR : (0 : ℝ) < s.bm := by exact_mod_cast hbm1
    have hc0 : (0 : ℝ) ≤ 2 ^ (w - d.qs.length) := by positivity
    have hB0 : (0 : ℝ) ≤ ((Nat.sqrt (N * b + 1) : ℕ) : ℝ) / b + 1 := by positivity
    calc ((exSet N b Y).card : ℝ)
        ≤ 2 ^ (w - d.qs.length) * ((d.Ssum : ℝ) / d.P * (((N : ℝ) + 1) / Y + exM N b Y) +
            (d.bn : ℝ) / d.P * ((Nat.sqrt (N * b + 1) : ℕ) / b + 1)) := hE2
      _ ≤ 2 ^ (w - d.qs.length) * ((d.Ssum : ℝ) / d.P * ((aN : ℝ) / Y) +
            (d.bn : ℝ) / d.P * ((bN : ℝ) / s.bm)) := by gcongr
      _ = 2 ^ (w - d.qs.length) * (d.Ssum * aN * s.bm + d.bn * bN * Y) * KE /
            (d.P * s.bm * (Y * KE)) := by
          have := KE_pos; field_simp
      _ ≤ (En * d.P * s.bm) / (d.P * s.bm * (Y * KE)) := by
          gcongr
      _ = (En : ℝ) / (Y * KE) := by
          have := KE_pos; field_simp
end M848
end

section
namespace M848
open Finset MComp
lemma bucketsGo_cover (N : ℕ) : ∀ f xa, N ≤ xa + f → ∀ b, xa ≤ b → b ≤ N → xa < N →
    ∃ bk ∈ bucketsGo N f xa, bk.1 ≤ b ∧ b ≤ bk.2 ∧ xa ≤ bk.1 ∧ bk.2 ≤ N
  | 0, xa, hf, b, h1, h2, h3 => by omega
  | f + 1, xa, hf, b, h1, h2, h3 => by
    simp only [bucketsGo, if_pos h3]
    set xb := min N (max (xa + 1) (xa * 13 / 10))
    by_cases hb : b ≤ xb
    · exact ⟨(xa, xb), List.mem_cons_self .., h1, hb, le_rfl, min_le_left _ _⟩
    · have hxb : xa + 1 ≤ xb ∨ xb = N := by
        rcases min_choice N (max (xa + 1) (xa * 13 / 10)) with e | e
        · right; exact e
        · left; rw [show xb = max (xa + 1) (xa * 13 / 10) from e]; exact le_max_left _ _
      have hxbN : xb ≤ N := min_le_left _ _
      obtain ⟨bk, hbk, h⟩ := bucketsGo_cover N f xb (by omega) b (by omega) h2 (by omega)
      exact ⟨bk, List.mem_cons_of_mem _ hbk, h.1, h.2.1, by omega, h.2.2.2⟩
lemma buckets_cover {N b : ℕ} (hb1 : 1 ≤ b) (hbN : b ≤ N) (hN : 2 ≤ N) :
    ∃ bk ∈ buckets N, bk.1 ≤ b ∧ b ≤ bk.2 ∧ 1 ≤ bk.1 ∧ bk.2 ≤ N :=
  bucketsGo_cover N N 1 (by omega) b hb1 hbN (by omega)
lemma maxBk_spec (f : ℕ × ℕ → BkD → Option ℚ) : ∀ (bks : List (ℕ × ℕ)) (ds : List BkD) (m : ℚ),
    maxBk f bks ds = some m → ∀ bk ∈ bks, ∃ d v, f bk d = some v ∧ v ≤ m
  | [], [], _, _, bk, hbk => by simp at hbk
  | b :: bs, d :: ds, m, h, bk, hbk => by
    simp only [maxBk] at h
    cases h1 : f b d with
    | none => rw [h1] at h; simp at h
    | some x =>
      cases h2 : maxBk f bs ds with
      | none => rw [h1, h2] at h; simp at h
      | some y =>
        rw [h1, h2] at h
        simp only [Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hbk with rfl | hbk
        · exact ⟨d, x, h1, le_max_left _ _⟩
        · obtain ⟨d', v, hv, hvy⟩ := maxBk_spec f bs ds y h2 bk hbk
          exact ⟨d', v, hv, hvy.trans (le_max_right _ _)⟩
  | [], _ :: _, _, h, _, _ => by simp [maxBk] at h
  | _ :: _, [], _, h, _, _ => by simp [maxBk] at h
lemma bucket_of_maxBk {f : ℕ × ℕ → BkD → Option ℚ} {hi : ℕ} {ds : List BkD} {m : ℚ}
    (h : maxBk f (buckets hi) ds = some m) {b : ℕ} (hb1 : 1 ≤ b) (hbh : b ≤ hi) (hhi : 2 ≤ hi) :
    ∃ bk : ℕ × ℕ, bk.1 ≤ b ∧ b ≤ bk.2 ∧ 1 ≤ bk.1 ∧ bk.2 ≤ hi ∧ ∃ d v, f bk d = some v ∧ v ≤ m := by
  obtain ⟨bk, hbk, h1, h2, h3, h4⟩ := buckets_cover hb1 hbh hhi
  exact ⟨bk, h1, h2, h3, h4, maxBk_spec f _ ds m h bk hbk⟩
structure StrsOK (S : List StrE) (ci : ℕ) (D : List DiscE) : Prop where
  sorted : sortedBm S = true
  valid : S.all (strValid D) = true
  comp : ∀ e ≤ 3, completeE ci e S = true
structure DataOK (S : Strs) (D : List DiscE) : Prop where
  any5 : StrsOK S.any5 0 D
  even : StrsOK S.even 2 D
  disc : D.all discOK = true
section
variable {lk : Lk} (hlk : ∀ x, lk x = stAt x)
include hlk
lemma sh_of_shQ {strs : List StrE} {ci : ℕ} {D : List DiscE} (hS : StrsOK strs ci D)
    (hD : D.all discOK = true) (hci : ci ≤ 2) {N hi pc xb : ℕ} {d : BkD} {s : ℚ}
    (h : shQ lk strs (bNsOf hi strs) hi pc xb d = some s) (hN : N ≤ hi) (hxb : xb ≤ 6200000)
    {b : ℕ} (hb1 : 1 ≤ b) (hbx : b ≤ xb) (hc : ConsP ci b) :
    ∃ E : ℚ, ((exSet N b d.Y).card : ℝ) ≤ E ∧ midB N pc d.Y + E ≤ (s : ℝ) := by
  unfold shQ at h
  split_ifs at h with hc'
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hY, hok⟩ := hc'
  refine ⟨(d.En : ℚ) / ((d.Y : ℚ) * KE), ?_, ?_⟩
  · have := ex_le hci hS.sorted hS.valid hS.comp hD hN hxb hY hok hb1 hbx hc
    push_cast; exact this
  · have h1 := midB_mono hN pc d.Y
    have h2 := midB_le hlk hi pc d.Y
    push_cast
    linarith
end
lemma le_c7_of_lt {x lo N : ℕ} (hx : (x : ℝ) < ((lo : ℝ) - 6) / 25) (hlo : lo ≤ N) : x ≤ c7 N := by
  have hc7 : ((N : ℝ) - 6) / 25 ≤ c7 N := by
    unfold c7
    have := Nat.div_add_mod (N + 18) 25
    have := Nat.mod_lt (N + 18) (show 0 < 25 by norm_num)
    have h : N ≤ 25 * ((N + 18) / 25) + 6 := by omega
    have hR : (N : ℝ) ≤ 25 * (((N + 18) / 25 : ℕ) : ℝ) + 6 := by exact_mod_cast h
    linarith
  have hloR : (lo : ℝ) ≤ N := by exact_mod_cast hlo
  have : (x : ℝ) < c7 N + 1 := by linarith
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
lemma below_spec {lo : ℕ} {o : Option ℚ} (h : below lo o = true) :
    ∃ v, o = some v ∧ (v : ℝ) < ((lo : ℝ) - 6) / 25 := by
  cases o with
  | none => simp [below] at h
  | some v =>
    simp only [below, decide_eq_true_eq] at h
    refine ⟨v, rfl, ?_⟩
    have := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at this; exact this
lemma resR_le_at {lk : Lk} (hlk : ∀ x, lk x = stAt x) {L L' : ℕ} (hL : L ≤ L') (q z pc dA : ℕ)
    (hq : 0 < q) (excl : Finset ℕ) (exclL : List ℕ) (hex : ∀ p, p ∈ excl ↔ p ∈ exclL)
    (h0 : 0 ≤ (resLin lk q z pc dA exclL).1) :
    resR (L : ℝ) q z pc dA excl ≤ ((evalLin (resLin lk q z pc dA exclL) (L' : ℚ) : ℚ) : ℝ) := by
  have := resR_le hlk (L : ℝ) (Nat.cast_nonneg L) q z pc dA hq excl exclL hex
  unfold evalLin; push_cast
  have h0R : (0 : ℝ) ≤ (((resLin lk q z pc dA exclL).1 : ℚ) : ℝ) := by exact_mod_cast h0
  have hLR : (L : ℝ) ≤ L' := by exact_mod_cast hL
  nlinarith
lemma prmOK_spec {p : Prm2} (h : prmOK p = true) :
    Odd p.dA ∧ Odd p.dB ∧ Odd p.dC ∧ 5 ≤ p.z₂ ∧ 1 ≤ p.Yt := by
  unfold prmOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨Nat.odd_iff.mpr h1, Nat.odd_iff.mpr h2, Nat.odd_iff.mpr h3, h4, h5⟩
lemma consP0 {b : ℕ} (h : b % 25 = 7 ∨ b % 25 = 18) : ConsP 0 b :=
  ⟨fun _ h5 => by omega, fun h => by omega, fun h => by omega⟩
section
variable {lk : Lk} (hlk : ∀ x, lk x = stAt x)
include hlk
theorem caseIb_of {S : Strs} {D : List DiscE} (hSD : DataOK S D) {lo hi N : ℕ} {p : Prm2}
    {ds : List BkD} (hb : below lo (caseIbQ lk S hi p ds) = true) (hp : prmOK p = true)
    (hlo : lo ≤ N) (hhi : N ≤ hi) (hhi' : hi ≤ 6200000) (h7 : 7 ≤ lo) :
    ∀ b b', Witness N b → b % 25 = 7 → Witness N b' → b' % 25 = 18 →
      badCount N (fun a => a % 25 = 18 ∧ b' ≤ a) b +
        badCount N (fun a => a % 25 = 7 ∧ b ≤ a) b' ≤ c7 N := by
  obtain ⟨v, hv, hvlt⟩ := below_spec hb
  obtain ⟨hdA, -, -, -, -⟩ := prmOK_spec hp
  unfold caseIbQ at hv
  dsimp only at hv
  split_ifs at hv with hr
  set r := resLin lk 25 p.z p.pc p.dA [5]
  cases hm : maxBk (fun b d => (shQ lk S.any5 (bNsOf hi S.any5) hi p.pc b.2 d).map
      (fun s => evalLin r ((hi + 1 - b.1 : ℕ) : ℚ) + s)) (buckets hi) ds with
  | none => rw [hm] at hv; simp at hv
  | some m =>
  rw [hm] at hv
  simp only [Option.map_some, Option.some.injEq] at hv
  subst hv
  intro b b' hw h7b hw' h18
  have hr0 : 0 ≤ r.1 := by simpa using hr
  have key : ∀ c, Witness N c → (c % 25 = 7 ∨ c % 25 = 18) → ∃ Y : ℕ, ∃ E : ℚ,
      ((exSet N c Y).card : ℝ) ≤ E ∧
      resR ((N + 1 - c : ℕ) : ℝ) 25 p.z p.pc p.dA {5} + midB N p.pc Y + E ≤ (m : ℝ) := by
    intro c hw hc
    obtain ⟨bk, h1, h2, h3, h4, d, v, hf, hvm⟩ :=
      bucket_of_maxBk hm hw.1 (hw.2.1.trans hhi) (by omega)
    cases hs : shQ lk S.any5 (bNsOf hi S.any5) hi p.pc bk.2 d with
    | none => rw [hs] at hf; simp at hf
    | some s =>
    rw [hs] at hf
    simp only [Option.map_some, Option.some.injEq] at hf
    subst hf
    obtain ⟨E, hE, hmid⟩ := sh_of_shQ hlk hSD.any5 hSD.disc (by norm_num) hs hhi (by omega) hw.1 h2
      (consP0 hc)
    refine ⟨d.Y, E, hE, ?_⟩
    have hR := resR_le_at hlk (L := N + 1 - c) (L' := hi + 1 - bk.1) (by omega) 25 p.z p.pc p.dA
      (by norm_num) {5} [5] (by intro q; simp) hr0
    have hvm' : ((evalLin r ((hi + 1 - bk.1 : ℕ) : ℚ) + s : ℚ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hvm
    push_cast at hvm'
    linarith
  obtain ⟨Y, E, hE, hY⟩ := key b hw (Or.inl h7b)
  obtain ⟨Y', E', hE', hY'⟩ := key b' hw' (Or.inr h18)
  have := caseIb2 N b b' p.z p.pc p.dA Y Y' E E' hw h7b hw' h18 hdA hE hE'
  apply le_c7_of_lt _ hlo
  push_cast at hvlt this ⊢
  linarith
end
lemma nSOK_spec {x : ℕ} (h : nSOK x = true) : PrefixOK x (nSOf x) := by
  unfold nSOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold PrefixOK
  rw [← ulProd_u1 h.1]
  exact h.2
section
variable {lk : Lk} (hlk : ∀ x, lk x = stAt x)
include hlk
theorem caseII_of {pre : List ℕ} (hpre : admPreOK pre 0 0 = true) {S : Strs} {D : List DiscE}
    (hSD : DataOK S D) {lo hi N : ℕ} {p : Prm2} {ds : List BkD}
    (hb : below lo (caseIIQ lk pre S hi p ds) = true) (hp : prmOK p = true)
    (hlo : lo ≤ N) (hhi : N ≤ hi) (hhi' : hi ≤ 6200000) (h7 : 7 ≤ lo) :
    ∀ b, Witness N b → IsStar b → b % 2 = 0 →
      badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount2 N b ≤ c7 N := by
  obtain ⟨v, hv, hvlt⟩ := below_spec hb
  obtain ⟨hdA, -, hdC, hz₂, hYt⟩ := prmOK_spec hp
  unfold caseIIQ at hv
  dsimp only at hv
  split_ifs at hv with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hcc, hr0⟩ := hc
  set r := resLin lk 25 p.z p.pc p.dA [2, 5]
  set cc := cConst lk p.z₁ p.z₂ p.pB p.pc p.dC
  cases ht : tailQ lk pre hi p.pB p.Yt p.Kt with
  | none => rw [ht] at hv; simp at hv
  | some t =>
  cases hm : maxBk (fun b d => if nSOK b.2 then (shQ lk S.even (bNsOf hi S.even) hi p.pc b.2 d).map
      (fun s => min (coreF cc (mkCF cc) (2 * (2 * hi + 1 - b.1)) 2 (nSOf b.2))
        (coreF cc (mkCF cc) (4 * hi) 1 (nSOf b.2)) + s) else none) (buckets hi) ds with
  | none => rw [ht, hm] at hv; simp at hv
  | some m =>
  rw [ht, hm] at hv
  simp only [Option.some.injEq] at hv
  subst hv
  intro b hw hs he
  obtain ⟨bk, h1, h2, h3, h4, d, v, hf, hvm⟩ := bucket_of_maxBk hm hw.1 (hw.2.1.trans hhi) (by omega)
  split_ifs at hf with hns
  cases hsh : shQ lk S.even (bNsOf hi S.even) hi p.pc bk.2 d with
  | none => rw [hsh] at hf; simp at hf
  | some s =>
  rw [hsh] at hf
  simp only [Option.map_some, Option.some.injEq] at hf
  subst hf
  obtain ⟨E, hE, hmid⟩ := sh_of_shQ hlk hSD.even hSD.disc (by norm_num) hsh hhi (by omega) hw.1 h2
    ⟨fun h => by omega, fun h => by omega, fun _ => he⟩
  obtain ⟨τ₁, hτ₁, hc₁⟩ := coreB_le hlk p.z₁ p.z₂ p.pB p.pc p.dC (nSOf bk.2)
    (2 * (2 * hi + 1 - bk.1)) 2 (((2 * N + 1 - b : ℕ) : ℝ) / 2) (by positivity)
    (by
      have hb' : ((2 * N + 1 - b : ℕ) : ℝ) ≤ ((2 * hi + 1 - bk.1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * N + 1 - b ≤ 2 * hi + 1 - bk.1)
      push_cast [Nat.cast_mul]; linarith) hcc
  obtain ⟨τ₂, hτ₂, hc₂⟩ := coreB_le hlk p.z₁ p.z₂ p.pB p.pc p.dC (nSOf bk.2) (4 * hi) 1 (N : ℝ)
    (Nat.cast_nonneg N)
    (by have : (N : ℝ) ≤ hi := by exact_mod_cast hhi
        push_cast; linarith) hcc
  have := caseII2 N b bk.2 p.z p.pc p.dA d.Y p.z₁ p.z₂ p.pB (nSOf bk.2) p.dC p.Yt τ₁ τ₂ E
    hw hs he h2 hdA hdC hz₂ hτ₁ hτ₂ hYt (nSOK_spec hns) hE
  have hR := resR_le_at hlk (L := N) (L' := hi) hhi 25 p.z p.pc p.dA (by norm_num) {2, 5} [2, 5]
    (by intro q; simp) (by simpa using hr0)
  have hT := (tailB_mono hhi p.pB p.Yt).trans (tailB_le hlk hpre hi p.pB p.Yt p.Kt t ht)
  have hmin : min (coreB (((2 * N + 1 - b : ℕ) : ℝ) / 2) 2 p.z₁ p.z₂ p.pB p.pc (nSOf bk.2) p.dC τ₁)
      (coreB (N : ℝ) 1 p.z₁ p.z₂ p.pB p.pc (nSOf bk.2) p.dC τ₂) ≤
      ((min (coreF cc (mkCF cc) (2 * (2 * hi + 1 - bk.1)) 2 (nSOf bk.2))
        (coreF cc (mkCF cc) (4 * hi) 1 (nSOf bk.2)) : ℚ) : ℝ) := by
    push_cast; exact min_le_min (by push_cast at hc₁; exact hc₁) (by push_cast at hc₂; exact hc₂)
  have hvm' := (Rat.cast_le (K := ℝ)).mpr hvm
  apply le_c7_of_lt _ hlo
  push_cast at hvlt this hvm' hmin ⊢
  unfold evalLin at hR hvlt
  push_cast at hR hvlt
  linarith
end
end M848
end

section
namespace M848
open MComp Finset
theorem smallPrimes_filter : (List.range 4473).filter isPrimeB = smallPrimesL := by decide +kernel
theorem PSH_eq : PSH = smallPrimesL.prod := by decide +kernel
lemma mem_smallPrimes {p : ℕ} : p ∈ smallPrimesL ↔ p < 4473 ∧ p.Prime := by
  rw [← smallPrimes_filter, List.mem_filter, List.mem_range, isPrimeB_iff]
theorem fastP_eq {n : ℕ} (hn : n < 20007729) : fastP n = isPrimeB n := by
  unfold fastP
  by_cases hs : n < 4473
  · rw [show Nat.blt n 4473 = true from Nat.blt_eq.mpr hs, cond_true]
  · have hb : Nat.blt n 4473 = false := by
      cases h : Nat.blt n 4473
      · rfl
      · exact absurd (Nat.blt_eq.mp h) hs
    rw [hb, cond_false]
    have key : Nat.gcd n PSH = 1 ↔ n.Prime := by
      rw [PSH_eq]
      constructor
      · intro h
        by_contra hnp
        have hn0 : 0 < n := by omega
        have hsq := Nat.minFac_sq_le_self hn0 hnp
        have hmf : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
        have hlt : Nat.minFac n < 4473 := by
          by_contra hge; push Not at hge
          have : 4473 * 4473 ≤ Nat.minFac n ^ 2 := by nlinarith
          omega
        have hmem : Nat.minFac n ∈ smallPrimesL := mem_smallPrimes.mpr ⟨hlt, hmf⟩
        have hd1 : Nat.minFac n ∣ Nat.gcd n smallPrimesL.prod :=
          Nat.dvd_gcd (Nat.minFac_dvd n) (List.dvd_prod hmem)
        rw [h] at hd1
        exact hmf.one_lt.ne' (Nat.dvd_one.mp hd1)
      · intro hp
        have : Nat.Coprime n smallPrimesL.prod := by
          rw [Nat.coprime_list_prod_right_iff]
          intro q hq
          have hq' := mem_smallPrimes.mp hq
          rw [Nat.coprime_primes hp hq'.2]
          omega
        exact this
    have e1 : (Nat.beq (Nat.gcd n PSH) 1 = true) ↔ (isPrimeB n = true) := by
      rw [Nat.beq_eq, key, isPrimeB_iff]
    cases h1 : Nat.beq (Nat.gcd n PSH) 1 <;> cases h2 : isPrimeB n <;> simp_all
lemma addSt_zero (a : PSt) : addSt a zeroSt = a := by cases a; simp [addSt, zeroSt]
lemma zero_addSt (a : PSt) : addSt zeroSt a = a := by cases a; simp [addSt, zeroSt]
lemma addSt_assoc (a b c : PSt) : addSt (addSt a b) c = addSt a (addSt b c) := by
  cases a; cases b; cases c; simp [addSt]; omega
lemma stepSt_eq_add {n : ℕ} (hn : n < 20007729) (s : PSt) : stepSt n s = addSt s (contribF n) := by
  have hf := fastP_eq hn
  unfold stepSt contribF isU1B
  rw [hf]
  cases hp : isPrimeB n
  · simp [addSt_zero]
  · cases hu : (n % 4 == 1 && decide (13 ≤ n))
    · simp [hu, addSt]
    · simp [hu, addSt]
def segSeq (lo : ℕ) : ℕ → PSt
  | 0 => zeroSt
  | k + 1 => addSt (segSeq lo k) (contribF (lo + k + 1))
lemma segSeq_add (lo a : ℕ) : ∀ b, segSeq lo (a + b) = addSt (segSeq lo a) (segSeq (lo + a) b) := by
  intro b
  induction b with
  | zero => simp [segSeq, addSt_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, segSeq, ih, segSeq, addSt_assoc]
    congr 3; omega
lemma segB_eq : ∀ f lo len, len ≤ 2 ^ f → segB (f + 1) lo len = segSeq lo len := by
  intro f
  induction f with
  | zero =>
    intro lo len hlen
    simp only [pow_zero] at hlen
    interval_cases len
    · rfl
    · show contribF (lo + 1) = addSt zeroSt (contribF (lo + 0 + 1))
      rw [zero_addSt]
  | succ f ih =>
    intro lo len hlen
    show (cond (Nat.beq len 0) zeroSt (cond (Nat.beq len 1) (contribF (lo + 1))
      (addSt (segB (f + 1) lo (len / 2)) (segB (f + 1) (lo + len / 2) (len - len / 2))))) =
      segSeq lo len
    rcases Nat.lt_or_ge len 2 with h | h
    · interval_cases len
      · rfl
      · show contribF (lo + 1) = addSt zeroSt (contribF (lo + 0 + 1))
        rw [zero_addSt]
    · have h0 : Nat.beq len 0 = false := by
        cases hh : Nat.beq len 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) (by omega)
      have h1 : Nat.beq len 1 = false := by
        cases hh : Nat.beq len 1
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) (by omega)
      rw [h0, h1, cond_false, cond_false, ih lo (len / 2) (by rw [pow_succ] at hlen; omega),
        ih (lo + len / 2) (len - len / 2) (by rw [pow_succ] at hlen; omega), ← segSeq_add]
      congr 1; omega
lemma stAt_add_segSeq (lo : ℕ) : ∀ k, lo + k < 20007729 → stAt (lo + k) = addSt (stAt lo) (segSeq lo k) := by
  intro k
  induction k with
  | zero => intro _; simp [segSeq, addSt_zero]
  | succ k ih =>
    intro hk
    rw [← Nat.add_assoc, stAt, ih (by omega), stepSt_eq_add (by omega), segSeq, addSt_assoc]
theorem stAt_add_segB {lo len : ℕ} (h : lo + len < 20007729) :
    stAt (lo + len) = addSt (stAt lo) (segB 64 lo len) := by
  have h63 : (20007729 : ℕ) ≤ 2 ^ 63 := by norm_num
  rw [segB_eq 63 lo len (by omega), stAt_add_segSeq lo len h]
lemma eqSt_true {a b : PSt} (h : eqSt a b = true) : a = b := by
  unfold eqSt at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  cases a; cases b; simp_all
theorem chainOK_sound : ∀ (tab : List (ℕ × PSt)) (x : ℕ) (v : PSt), v = stAt x →
    chainOK x v tab = true → ∀ e ∈ tab, e.2 = stAt e.1 := by
  intro tab
  induction tab with
  | nil => intro _ _ _ _ e he; simp at he
  | cons hd rest ih =>
    obtain ⟨y, w⟩ := hd
    intro x v hv hc e he
    unfold chainOK at hc
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨hxy, hy⟩, heq⟩, hrest⟩ := hc
    have hw : w = stAt y := by
      rw [eqSt_true heq, hv, show y = x + (y - x) by omega, ← stAt_add_segB (by omega)]
      congr 1; omega
    rcases List.mem_cons.mp he with rfl | he
    · exact hw
    · exact ih y w hw hrest e he
end M848
end

section
namespace MComp
def dE1 : DiscE := ⟨0, [3], 3, 2, 4⟩
def dE4 : DiscE := ⟨0, [7], 7, 6, 18⟩
def dE5 : DiscE := ⟨0, [3, 7], 21, 12, 120⟩
def dE8 : DiscE := ⟨0, [11], 11, 10, 38⟩
def dE9 : DiscE := ⟨0, [3, 11], 33, 20, 184⟩
def dE12 : DiscE := ⟨0, [7, 11], 77, 60, 656⟩
def dE13 : DiscE := ⟨0, [3, 7, 11], 231, 120, 6744⟩
def dE16 : DiscE := ⟨0, [13], 13, 12, 30⟩
def dE17 : DiscE := ⟨0, [3, 13], 39, 24, 336⟩
def dE20 : DiscE := ⟨0, [7, 13], 91, 72, 1116⟩
def dE24 : DiscE := ⟨0, [11, 13], 143, 120, 3004⟩
def dE29 : DiscE := ⟨0, [17], 17, 16, 38⟩
def dE30 : DiscE := ⟨0, [3, 17], 51, 32, 424⟩
def dE37 : DiscE := ⟨0, [11, 17], 187, 160, 3012⟩
def dE42 : DiscE := ⟨0, [13, 17], 221, 192, 1816⟩
def dE47 : DiscE := ⟨0, [19], 19, 18, 68⟩
def dE48 : DiscE := ⟨0, [3, 19], 57, 36, 432⟩
def dE55 : DiscE := ⟨0, [11, 19], 209, 180, 2884⟩
def dE64 : DiscE := ⟨0, [17, 19], 323, 288, 5040⟩
def dE68 : DiscE := ⟨0, [23], 23, 22, 128⟩
def dE76 : DiscE := ⟨0, [11, 23], 253, 220, 5236⟩
def dE88 : DiscE := ⟨0, [19, 23], 437, 396, 9508⟩
def dE91 : DiscE := ⟨1, [], 2, 1, 1⟩
def dE92 : DiscE := ⟨1, [3], 6, 2, 10⟩
def dE93 : DiscE := ⟨1, [5], 10, 4, 16⟩
def dE94 : DiscE := ⟨1, [3, 5], 30, 8, 112⟩
def dE95 : DiscE := ⟨1, [7], 14, 6, 22⟩
def dE96 : DiscE := ⟨1, [3, 7], 42, 12, 156⟩
def dE97 : DiscE := ⟨1, [5, 7], 70, 24, 576⟩
def dE98 : DiscE := ⟨1, [3, 5, 7], 210, 48, 1968⟩
def dE99 : DiscE := ⟨1, [11], 22, 10, 86⟩
def dE100 : DiscE := ⟨1, [3, 11], 66, 20, 340⟩
def dE101 : DiscE := ⟨1, [5, 11], 110, 40, 760⟩
def dE102 : DiscE := ⟨1, [3, 5, 11], 330, 80, 4000⟩
def dE103 : DiscE := ⟨1, [7, 11], 154, 60, 1580⟩
def dE104 : DiscE := ⟨1, [3, 7, 11], 462, 120, 6744⟩
def dE105 : DiscE := ⟨1, [5, 7, 11], 770, 240, 10160⟩
def dE107 : DiscE := ⟨1, [13], 26, 12, 68⟩
def dE108 : DiscE := ⟨1, [3, 13], 78, 24, 408⟩
def dE109 : DiscE := ⟨1, [5, 13], 130, 48, 792⟩
def dE111 : DiscE := ⟨1, [7, 13], 182, 72, 2008⟩
def dE115 : DiscE := ⟨1, [11, 13], 286, 120, 3624⟩
def dE119 : DiscE := ⟨1, [17], 34, 16, 76⟩
def dE120 : DiscE := ⟨1, [3, 17], 102, 32, 1120⟩
def dE121 : DiscE := ⟨1, [5, 17], 170, 64, 1376⟩
def dE133 : DiscE := ⟨1, [19], 38, 18, 182⟩
def dE134 : DiscE := ⟨1, [3, 19], 114, 36, 1044⟩
def dE149 : DiscE := ⟨1, [23], 46, 22, 118⟩
def dE166 : DiscE := ⟨2, [], 4, 2, 6⟩
def dE167 : DiscE := ⟨2, [3], 12, 4, 44⟩
def dE168 : DiscE := ⟨2, [5], 20, 8, 88⟩
def dE169 : DiscE := ⟨2, [3, 5], 60, 16, 464⟩
def dE170 : DiscE := ⟨2, [7], 28, 12, 116⟩
def dE171 : DiscE := ⟨2, [3, 7], 84, 24, 1128⟩
def dE172 : DiscE := ⟨2, [5, 7], 140, 48, 1968⟩
def dE173 : DiscE := ⟨2, [3, 5, 7], 420, 96, 10656⟩
def dE174 : DiscE := ⟨2, [11], 44, 20, 348⟩
def dE175 : DiscE := ⟨2, [3, 11], 132, 40, 2264⟩
def dE176 : DiscE := ⟨2, [5, 11], 220, 80, 3440⟩
def dE178 : DiscE := ⟨2, [7, 11], 308, 120, 8328⟩
def dE181 : DiscE := ⟨2, [13], 52, 24, 344⟩
def dE182 : DiscE := ⟨2, [3, 13], 156, 48, 2064⟩
def dE183 : DiscE := ⟨2, [5, 13], 260, 96, 8416⟩
def dE191 : DiscE := ⟨2, [17], 68, 32, 576⟩
def dE202 : DiscE := ⟨2, [19], 76, 36, 620⟩
def dE214 : DiscE := ⟨2, [23], 92, 44, 564⟩
def dE224 : DiscE := ⟨3, [], 8, 4, 28⟩
def dE225 : DiscE := ⟨3, [3], 24, 8, 184⟩
def dE226 : DiscE := ⟨3, [5], 40, 16, 496⟩
def dE227 : DiscE := ⟨3, [3, 5], 120, 32, 2272⟩
def dE228 : DiscE := ⟨3, [7], 56, 24, 744⟩
def dE229 : DiscE := ⟨3, [3, 7], 168, 48, 4176⟩
def dE230 : DiscE := ⟨3, [5, 7], 280, 96, 8096⟩
def dE231 : DiscE := ⟨3, [3, 5, 7], 840, 192, 65088⟩
def dE232 : DiscE := ⟨3, [11], 88, 40, 1112⟩
def dE233 : DiscE := ⟨3, [3, 11], 264, 80, 9136⟩
def dE234 : DiscE := ⟨3, [5, 11], 440, 160, 20960⟩
def dE236 : DiscE := ⟨3, [7, 11], 616, 240, 36368⟩
def dE238 : DiscE := ⟨3, [13], 104, 48, 2128⟩
def dE239 : DiscE := ⟨3, [3, 13], 312, 96, 10272⟩
def dE242 : DiscE := ⟨3, [7, 13], 728, 288, 35040⟩
def dE244 : DiscE := ⟨3, [11, 13], 1144, 480, 71712⟩
def dE245 : DiscE := ⟨3, [17], 136, 64, 2304⟩
def dE252 : DiscE := ⟨3, [13, 17], 1768, 768, 136192⟩
def dE253 : DiscE := ⟨3, [19], 152, 72, 3064⟩
def dE259 : DiscE := ⟨3, [13, 19], 1976, 864, 165664⟩
def dE261 : DiscE := ⟨3, [23], 184, 88, 3176⟩
def discC0 : List DiscE := [dE91, dE1, dE166, dE92, dE4, dE224, dE93, dE8, dE167, dE16, dE95, dE29, dE47, dE168, dE5, dE99, dE68, dE225, dE107, dE170, dE94, dE9, dE119, dE133, dE17, dE226, dE96, dE174, dE149, dE30, dE181, dE228, dE48, dE169, dE100, dE191, dE97, dE202, dE12, dE108, dE171, dE232, dE20, dE214, dE120, dE238, dE101, dE134, dE227, dE109]
def discC1 : List DiscE := [dE175, dE245, dE172, dE24, dE253, dE103, dE182, dE229, dE121, dE111, dE261, dE37, dE55, dE98]
def discC2 : List DiscE := [dE176, dE42, dE13, dE76, dE183, dE233, dE230, dE115, dE178]
def discC3 : List DiscE := [dE239, dE64, dE102, dE173, dE88, dE234]
def discC4 : List DiscE := [dE104, dE236, dE242]
def discC5 : List DiscE := [dE105, dE231]
def discC6 : List DiscE := [dE244]
def discC7 : List DiscE := [dE252]
def discC8 : List DiscE := [dE259]
def discT : List DiscE :=
  discC0 ++ (discC1 ++ (discC2 ++ (discC3 ++ (discC4 ++ (discC5 ++ (discC6 ++ (discC7 ++ (discC8))))))))
def strsAny0 : List StrE := [
  ⟨0, [], 0, 1, []⟩,
  ⟨1, [], 0, 2, [dE91]⟩,
  ⟨0, [3], 0, 3, [dE1]⟩,
  ⟨2, [], 0, 4, [dE166]⟩,
  ⟨1, [3], 0, 6, [dE92, dE91]⟩,
  ⟨0, [7], 0, 7, [dE4]⟩,
  ⟨3, [], 0, 8, [dE224]⟩,
  ⟨0, [11], 0, 11, [dE8]⟩,
  ⟨2, [3], 0, 12, [dE167, dE166]⟩,
  ⟨0, [13], 0, 13, [dE16]⟩,
  ⟨1, [7], 0, 14, [dE95, dE91]⟩,
  ⟨0, [17], 0, 17, [dE29]⟩,
  ⟨0, [19], 0, 19, [dE47]⟩,
  ⟨0, [3, 7], 0, 21, [dE5, dE1]⟩,
  ⟨1, [11], 0, 22, [dE99, dE91]⟩,
  ⟨0, [23], 0, 23, [dE68]⟩,
  ⟨3, [3], 0, 24, [dE225, dE224]⟩,
  ⟨1, [13], 0, 26, [dE107, dE91]⟩,
  ⟨2, [7], 0, 28, [dE170, dE166]⟩,
  ⟨0, [], 1, 29, []⟩,
  ⟨0, [3, 11], 0, 33, [dE9, dE1]⟩,
  ⟨1, [17], 0, 34, [dE119, dE91]⟩,
  ⟨1, [19], 0, 38, [dE133, dE91]⟩,
  ⟨0, [3, 13], 0, 39, [dE17, dE1]⟩,
  ⟨1, [3, 7], 0, 42, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [11], 0, 44, [dE174, dE166]⟩,
  ⟨1, [23], 0, 46, [dE149, dE91]⟩,
  ⟨0, [3, 17], 0, 51, [dE30, dE1]⟩,
  ⟨2, [13], 0, 52, [dE181, dE166]⟩,
  ⟨3, [7], 0, 56, [dE228, dE224]⟩,
  ⟨0, [3, 19], 0, 57, [dE48, dE1]⟩,
  ⟨1, [], 1, 58, [dE91]⟩,
  ⟨1, [3, 11], 0, 66, [dE100, dE92, dE91]⟩,
  ⟨2, [17], 0, 68, [dE191, dE166]⟩,
  ⟨0, [3, 23], 0, 69, [dE1]⟩,
  ⟨2, [19], 0, 76, [dE202, dE166]⟩,
  ⟨0, [7, 11], 0, 77, [dE12, dE4]⟩,
  ⟨1, [3, 13], 0, 78, [dE108, dE92, dE91]⟩,
  ⟨2, [3, 7], 0, 84, [dE171, dE167, dE166]⟩,
  ⟨0, [3], 1, 87, [dE1]⟩,
  ⟨3, [11], 0, 88, [dE232, dE224]⟩,
  ⟨0, [7, 13], 0, 91, [dE20, dE4, dE16]⟩,
  ⟨2, [23], 0, 92, [dE214, dE166]⟩,
  ⟨1, [3, 17], 0, 102, [dE120, dE92, dE91]⟩,
  ⟨3, [13], 0, 104, [dE238, dE224]⟩,
  ⟨1, [3, 19], 0, 114, [dE134, dE92, dE91]⟩,
  ⟨2, [], 1, 116, [dE166]⟩,
  ⟨0, [7, 17], 0, 119, [dE4, dE29]⟩,
  ⟨2, [3, 11], 0, 132, [dE175, dE167, dE166]⟩,
  ⟨0, [7, 19], 0, 133, [dE4]⟩,
  ⟨3, [17], 0, 136, [dE245, dE224]⟩,
  ⟨1, [3, 23], 0, 138, [dE92, dE91]⟩,
  ⟨0, [11, 13], 0, 143, [dE24, dE8, dE16]⟩,
  ⟨3, [19], 0, 152, [dE253, dE224]⟩,
  ⟨1, [7, 11], 0, 154, [dE103, dE95, dE91]⟩,
  ⟨2, [3, 13], 0, 156, [dE182, dE167, dE166]⟩,
  ⟨0, [7, 23], 0, 161, [dE4]⟩,
  ⟨3, [3, 7], 0, 168, [dE229, dE225, dE224]⟩,
  ⟨1, [3], 1, 174, [dE92, dE91]⟩,
  ⟨1, [7, 13], 0, 182, [dE111, dE95, dE91]⟩]
def strsAny1 : List StrE := [
  ⟨3, [23], 0, 184, [dE261, dE224]⟩,
  ⟨0, [11, 17], 0, 187, [dE37, dE8, dE29]⟩,
  ⟨0, [7], 1, 203, [dE4]⟩,
  ⟨2, [3, 17], 0, 204, [dE167, dE166]⟩,
  ⟨0, [11, 19], 0, 209, [dE55, dE8]⟩,
  ⟨0, [13, 17], 0, 221, [dE42, dE16, dE29]⟩,
  ⟨2, [3, 19], 0, 228, [dE167, dE166]⟩,
  ⟨0, [3, 7, 11], 0, 231, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [], 1, 232, [dE224]⟩,
  ⟨1, [7, 17], 0, 238, [dE95, dE91]⟩,
  ⟨0, [13, 19], 0, 247, [dE16]⟩,
  ⟨0, [11, 23], 0, 253, [dE76, dE8]⟩,
  ⟨3, [3, 11], 0, 264, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 19], 0, 266, [dE95, dE91]⟩,
  ⟨0, [3, 7, 13], 0, 273, [dE5, dE1]⟩,
  ⟨2, [3, 23], 0, 276, [dE167, dE166]⟩,
  ⟨1, [11, 13], 0, 286, [dE115, dE99, dE107, dE91]⟩,
  ⟨0, [13, 23], 0, 299, [dE16]⟩,
  ⟨2, [7, 11], 0, 308, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 13], 0, 312, [dE239, dE225, dE224]⟩,
  ⟨0, [11], 1, 319, [dE8]⟩,
  ⟨1, [7, 23], 0, 322, [dE95, dE91]⟩,
  ⟨0, [17, 19], 0, 323, [dE64, dE29]⟩,
  ⟨2, [3], 1, 348, [dE167, dE166]⟩,
  ⟨0, [3, 7, 17], 0, 357, [dE5, dE1]⟩,
  ⟨2, [7, 13], 0, 364, [dE170, dE166]⟩,
  ⟨1, [11, 17], 0, 374, [dE99, dE119, dE91]⟩,
  ⟨0, [13], 1, 377, [dE16]⟩,
  ⟨0, [17, 23], 0, 391, [dE29]⟩,
  ⟨0, [3, 7, 19], 0, 399, [dE5, dE1]⟩,
  ⟨1, [7], 1, 406, [dE95, dE91]⟩,
  ⟨3, [3, 17], 0, 408, [dE225, dE224]⟩,
  ⟨1, [11, 19], 0, 418, [dE99, dE91]⟩,
  ⟨0, [3, 11, 13], 0, 429, [dE9, dE1]⟩,
  ⟨0, [19, 23], 0, 437, [dE88, dE47]⟩,
  ⟨1, [13, 17], 0, 442, [dE107, dE119, dE91]⟩,
  ⟨3, [3, 19], 0, 456, [dE225, dE224]⟩,
  ⟨1, [3, 7, 11], 0, 462, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [7, 17], 0, 476, [dE170, dE166]⟩,
  ⟨0, [3, 7, 23], 0, 483, [dE5, dE1]⟩,
  ⟨0, [17], 1, 493, [dE29]⟩,
  ⟨1, [13, 19], 0, 494, [dE107, dE91]⟩,
  ⟨1, [11, 23], 0, 506, [dE99, dE149, dE91]⟩,
  ⟨2, [7, 19], 0, 532, [dE170, dE166]⟩,
  ⟨1, [3, 7, 13], 0, 546, [dE96, dE92, dE95, dE91]⟩,
  ⟨0, [19], 1, 551, [dE47]⟩,
  ⟨3, [3, 23], 0, 552, [dE225, dE224]⟩,
  ⟨0, [3, 11, 17], 0, 561, [dE9, dE1]⟩,
  ⟨2, [11, 13], 0, 572, [dE174, dE181, dE166]⟩,
  ⟨1, [13, 23], 0, 598, [dE107, dE149, dE91]⟩,
  ⟨0, [3, 7], 1, 609, [dE5, dE1]⟩,
  ⟨3, [7, 11], 0, 616, [dE236, dE228, dE232, dE224]⟩,
  ⟨0, [3, 11, 19], 0, 627, [dE9, dE1]⟩,
  ⟨1, [11], 1, 638, [dE99, dE91]⟩,
  ⟨2, [7, 23], 0, 644, [dE170, dE166]⟩,
  ⟨1, [17, 19], 0, 646, [dE119, dE91]⟩,
  ⟨0, [3, 13, 17], 0, 663, [dE17, dE30, dE42, dE1]⟩,
  ⟨0, [23], 1, 667, [dE68]⟩,
  ⟨3, [3], 1, 696, [dE225, dE224]⟩,
  ⟨1, [3, 7, 17], 0, 714, [dE96, dE92, dE95, dE91]⟩]
def strsAny2 : List StrE := [
  ⟨3, [7, 13], 0, 728, [dE242, dE228, dE224]⟩,
  ⟨0, [3, 13, 19], 0, 741, [dE17, dE48, dE1]⟩,
  ⟨2, [11, 17], 0, 748, [dE174, dE166]⟩,
  ⟨1, [13], 1, 754, [dE107, dE91]⟩,
  ⟨0, [3, 11, 23], 0, 759, [dE9, dE1]⟩,
  ⟨1, [17, 23], 0, 782, [dE119, dE91]⟩,
  ⟨1, [3, 7, 19], 0, 798, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [7], 1, 812, [dE170, dE166]⟩,
  ⟨2, [11, 19], 0, 836, [dE174, dE166]⟩,
  ⟨1, [3, 11, 13], 0, 858, [dE100, dE92, dE91]⟩,
  ⟨1, [19, 23], 0, 874, [dE133, dE149, dE91]⟩,
  ⟨2, [13, 17], 0, 884, [dE181, dE166]⟩,
  ⟨0, [3, 13, 23], 0, 897, [dE17, dE1]⟩,
  ⟨0, [], 2, 899, []⟩,
  ⟨2, [3, 7, 11], 0, 924, [dE171, dE167, dE166]⟩,
  ⟨3, [7, 17], 0, 952, [dE228, dE224]⟩,
  ⟨0, [3, 11], 1, 957, [dE9, dE1]⟩,
  ⟨1, [3, 7, 23], 0, 966, [dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 17, 19], 0, 969, [dE30, dE48, dE1]⟩,
  ⟨1, [17], 1, 986, [dE119, dE91]⟩,
  ⟨2, [13, 19], 0, 988, [dE181, dE166]⟩,
  ⟨0, [7, 11, 13], 0, 1001, [dE12, dE4, dE16]⟩,
  ⟨2, [11, 23], 0, 1012, [dE174, dE214, dE166]⟩,
  ⟨3, [7, 19], 0, 1064, [dE228, dE224]⟩,
  ⟨2, [3, 7, 13], 0, 1092, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [19], 1, 1102, [dE133, dE91]⟩,
  ⟨1, [3, 11, 17], 0, 1122, [dE100, dE92, dE91]⟩,
  ⟨0, [3, 13], 1, 1131, [dE17, dE1]⟩,
  ⟨3, [11, 13], 0, 1144, [dE244, dE232, dE224]⟩,
  ⟨0, [3, 17, 23], 0, 1173, [dE30, dE1]⟩,
  ⟨2, [13, 23], 0, 1196, [dE181, dE214, dE166]⟩,
  ⟨1, [3, 7], 1, 1218, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 11, 19], 0, 1254, [dE100, dE92, dE91]⟩,
  ⟨2, [11], 1, 1276, [dE174, dE166]⟩,
  ⟨3, [7, 23], 0, 1288, [dE228, dE224]⟩,
  ⟨2, [17, 19], 0, 1292, [dE191, dE202, dE166]⟩,
  ⟨0, [7, 11, 17], 0, 1309, [dE12, dE4, dE29]⟩,
  ⟨0, [3, 19, 23], 0, 1311, [dE48, dE1]⟩,
  ⟨1, [3, 13, 17], 0, 1326, [dE108, dE92, dE91]⟩,
  ⟨1, [23], 1, 1334, [dE149, dE91]⟩,
  ⟨2, [3, 7, 17], 0, 1428, [dE171, dE167, dE166]⟩,
  ⟨0, [7, 11, 19], 0, 1463, [dE12, dE4]⟩,
  ⟨0, [3, 17], 1, 1479, [dE30, dE1]⟩,
  ⟨1, [3, 13, 19], 0, 1482, [dE108, dE92, dE91]⟩,
  ⟨3, [11, 17], 0, 1496, [dE232, dE224]⟩,
  ⟨2, [13], 1, 1508, [dE181, dE166]⟩,
  ⟨1, [3, 11, 23], 0, 1518, [dE100, dE92, dE91]⟩,
  ⟨0, [7, 13, 17], 0, 1547, [dE20, dE42, dE4, dE16, dE29]⟩,
  ⟨2, [17, 23], 0, 1564, [dE191, dE214, dE166]⟩,
  ⟨2, [3, 7, 19], 0, 1596, [dE171, dE167, dE166]⟩,
  ⟨3, [7], 1, 1624, [dE228, dE224]⟩,
  ⟨0, [3, 19], 1, 1653, [dE48, dE1]⟩,
  ⟨3, [11, 19], 0, 1672, [dE232, dE224]⟩,
  ⟨2, [3, 11, 13], 0, 1716, [dE175, dE182, dE167, dE166]⟩,
  ⟨0, [7, 13, 19], 0, 1729, [dE20, dE4, dE16]⟩,
  ⟨2, [19, 23], 0, 1748, [dE202, dE214, dE166]⟩,
  ⟨3, [13, 17], 0, 1768, [dE252, dE238, dE245, dE224]⟩,
  ⟨0, [7, 11, 23], 0, 1771, [dE12, dE4]⟩,
  ⟨1, [3, 13, 23], 0, 1794, [dE108, dE92, dE91]⟩,
  ⟨1, [], 2, 1798, [dE91]⟩]
def strsAny3 : List StrE := [
  ⟨3, [3, 7, 11], 0, 1848, [dE229, dE225, dE224]⟩,
  ⟨1, [3, 11], 1, 1914, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 7, 23], 0, 1932, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 17, 19], 0, 1938, [dE120, dE134, dE92, dE91]⟩,
  ⟨2, [17], 1, 1972, [dE191, dE166]⟩,
  ⟨3, [13, 19], 0, 1976, [dE259, dE238, dE253, dE224]⟩,
  ⟨0, [3, 23], 1, 2001, [dE1]⟩,
  ⟨1, [7, 11, 13], 0, 2002, [dE103, dE95, dE91]⟩,
  ⟨3, [11, 23], 0, 2024, [dE232, dE224]⟩,
  ⟨0, [7, 13, 23], 0, 2093, [dE20, dE4, dE16]⟩,
  ⟨3, [3, 7, 13], 0, 2184, [dE229, dE225, dE224]⟩,
  ⟨2, [19], 1, 2204, [dE202, dE166]⟩,
  ⟨0, [7, 11], 1, 2233, [dE12, dE4]⟩,
  ⟨2, [3, 11, 17], 0, 2244, [dE175, dE167, dE166]⟩,
  ⟨0, [7, 17, 19], 0, 2261, [dE4, dE29]⟩,
  ⟨1, [3, 13], 1, 2262, [dE108, dE92, dE91]⟩,
  ⟨1, [3, 17, 23], 0, 2346, [dE120, dE92, dE91]⟩,
  ⟨3, [13, 23], 0, 2392, [dE238, dE261, dE224]⟩,
  ⟨0, [11, 13, 17], 0, 2431, [dE24, dE37, dE42, dE8, dE16, dE29]⟩,
  ⟨2, [3, 7], 1, 2436, [dE171, dE167, dE166]⟩,
  ⟨2, [3, 11, 19], 0, 2508, [dE175, dE167, dE166]⟩,
  ⟨3, [11], 1, 2552, [dE232, dE224]⟩,
  ⟨3, [17, 19], 0, 2584, [dE245, dE224]⟩,
  ⟨1, [7, 11, 17], 0, 2618, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 19, 23], 0, 2622, [dE134, dE92, dE91]⟩,
  ⟨0, [7, 13], 1, 2639, [dE20, dE4, dE16]⟩,
  ⟨2, [3, 13, 17], 0, 2652, [dE182, dE167, dE166]⟩,
  ⟨2, [23], 1, 2668, [dE214, dE166]⟩,
  ⟨0, [3], 2, 2697, [dE1]⟩,
  ⟨0, [11, 13, 19], 0, 2717, [dE24, dE55, dE8, dE16]⟩,
  ⟨0, [7, 17, 23], 0, 2737, [dE4, dE29]⟩,
  ⟨3, [3, 7, 17], 0, 2856, [dE229, dE225, dE224]⟩,
  ⟨1, [7, 11, 19], 0, 2926, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 17], 1, 2958, [dE120, dE92, dE91]⟩,
  ⟨2, [3, 13, 19], 0, 2964, [dE182, dE167, dE166]⟩,
  ⟨0, [3, 7, 11, 13], 0, 3003, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [13], 1, 3016, [dE238, dE224]⟩,
  ⟨2, [3, 11, 23], 0, 3036, [dE175, dE167, dE166]⟩,
  ⟨0, [7, 19, 23], 0, 3059, [dE4]⟩,
  ⟨1, [7, 13, 17], 0, 3094, [dE111, dE95, dE91]⟩,
  ⟨3, [17, 23], 0, 3128, [dE245, dE224]⟩,
  ⟨3, [3, 7, 19], 0, 3192, [dE229, dE225, dE224]⟩,
  ⟨0, [11, 13, 23], 0, 3289, [dE24, dE76, dE8, dE16]⟩,
  ⟨1, [3, 19], 1, 3306, [dE134, dE92, dE91]⟩,
  ⟨3, [3, 11, 13], 0, 3432, [dE233, dE239, dE225, dE224]⟩,
  ⟨0, [7, 17], 1, 3451, [dE4, dE29]⟩,
  ⟨1, [7, 13, 19], 0, 3458, [dE111, dE95, dE91]⟩,
  ⟨3, [19, 23], 0, 3496, [dE253, dE261, dE224]⟩,
  ⟨1, [7, 11, 23], 0, 3542, [dE103, dE95, dE91]⟩,
  ⟨0, [11, 17, 19], 0, 3553, [dE37, dE55, dE8, dE29]⟩,
  ⟨2, [3, 13, 23], 0, 3588, [dE182, dE167, dE166]⟩,
  ⟨2, [], 2, 3596, [dE166]⟩,
  ⟨2, [3, 11], 1, 3828, [dE175, dE167, dE166]⟩,
  ⟨0, [7, 19], 1, 3857, [dE4]⟩,
  ⟨3, [3, 7, 23], 0, 3864, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 17, 19], 0, 3876, [dE167, dE166]⟩,
  ⟨0, [3, 7, 11, 17], 0, 3927, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [17], 1, 3944, [dE245, dE224]⟩,
  ⟨1, [3, 23], 1, 4002, [dE92, dE91]⟩,
  ⟨2, [7, 11, 13], 0, 4004, [dE178, dE170, dE166]⟩]
def strsAny4 : List StrE := [
  ⟨0, [11, 13], 1, 4147, [dE24, dE8, dE16]⟩,
  ⟨1, [7, 13, 23], 0, 4186, [dE111, dE95, dE91]⟩,
  ⟨0, [13, 17, 19], 0, 4199, [dE42, dE16, dE29]⟩,
  ⟨0, [11, 17, 23], 0, 4301, [dE37, dE8, dE29]⟩,
  ⟨0, [3, 7, 11, 19], 0, 4389, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [19], 1, 4408, [dE253, dE224]⟩,
  ⟨1, [7, 11], 1, 4466, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 17], 0, 4488, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 17, 19], 0, 4522, [dE95, dE91]⟩,
  ⟨2, [3, 13], 1, 4524, [dE182, dE167, dE166]⟩,
  ⟨0, [3, 7, 13, 17], 0, 4641, [dE5, dE1]⟩,
  ⟨0, [7, 23], 1, 4669, [dE4]⟩,
  ⟨2, [3, 17, 23], 0, 4692, [dE167, dE166]⟩,
  ⟨0, [11, 19, 23], 0, 4807, [dE55, dE8]⟩,
  ⟨1, [11, 13, 17], 0, 4862, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [3, 7], 1, 4872, [dE229, dE225, dE224]⟩,
  ⟨3, [3, 11, 19], 0, 5016, [dE233, dE225, dE224]⟩,
  ⟨0, [13, 17, 23], 0, 5083, [dE42, dE16, dE29]⟩,
  ⟨0, [3, 7, 13, 19], 0, 5187, [dE5, dE1]⟩,
  ⟨2, [7, 11, 17], 0, 5236, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 19, 23], 0, 5244, [dE167, dE166]⟩,
  ⟨1, [7, 13], 1, 5278, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 13, 17], 0, 5304, [dE239, dE225, dE224]⟩,
  ⟨0, [3, 7, 11, 23], 0, 5313, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [23], 1, 5336, [dE261, dE224]⟩,
  ⟨1, [3], 2, 5394, [dE92, dE91]⟩,
  ⟨0, [11, 17], 1, 5423, [dE37, dE8, dE29]⟩,
  ⟨1, [11, 13, 19], 0, 5434, [dE115, dE99, dE107, dE91]⟩,
  ⟨1, [7, 17, 23], 0, 5474, [dE95, dE91]⟩,
  ⟨0, [13, 19, 23], 0, 5681, [dE16]⟩,
  ⟨2, [7, 11, 19], 0, 5852, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 17], 1, 5916, [dE167, dE166]⟩,
  ⟨3, [3, 13, 19], 0, 5928, [dE239, dE225, dE224]⟩,
  ⟨1, [3, 7, 11, 13], 0, 6006, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨0, [11, 19], 1, 6061, [dE55, dE8]⟩,
  ⟨3, [3, 11, 23], 0, 6072, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 19, 23], 0, 6118, [dE95, dE91]⟩,
  ⟨2, [7, 13, 17], 0, 6188, [dE170, dE166]⟩,
  ⟨0, [3, 7, 13, 23], 0, 6279, [dE5, dE1]⟩,
  ⟨0, [7], 2, 6293, [dE4]⟩,
  ⟨0, [13, 17], 1, 6409, [dE42, dE16, dE29]⟩,
  ⟨1, [11, 13, 23], 0, 6578, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨2, [3, 19], 1, 6612, [dE167, dE166]⟩,
  ⟨0, [3, 7, 11], 1, 6699, [dE13, dE5, dE9, dE1]⟩,
  ⟨0, [3, 7, 17, 19], 0, 6783, [dE5, dE1]⟩,
  ⟨1, [7, 17], 1, 6902, [dE95, dE91]⟩,
  ⟨2, [7, 13, 19], 0, 6916, [dE170, dE166]⟩,
  ⟨2, [7, 11, 23], 0, 7084, [dE178, dE170, dE166]⟩,
  ⟨1, [11, 17, 19], 0, 7106, [dE99, dE119, dE91]⟩,
  ⟨0, [13, 19], 1, 7163, [dE16]⟩,
  ⟨3, [3, 13, 23], 0, 7176, [dE239, dE225, dE224]⟩,
  ⟨3, [], 2, 7192, [dE224]⟩,
  ⟨0, [3, 11, 13, 17], 0, 7293, [dE9, dE1]⟩,
  ⟨0, [11, 23], 1, 7337, [dE76, dE8]⟩,
  ⟨0, [17, 19, 23], 0, 7429, [dE64, dE29]⟩,
  ⟨3, [3, 11], 1, 7656, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 19], 1, 7714, [dE95, dE91]⟩,
  ⟨3, [3, 17, 19], 0, 7752, [dE225, dE224]⟩,
  ⟨1, [3, 7, 11, 17], 0, 7854, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 7, 13], 1, 7917, [dE5, dE1]⟩]
def strsAny5 : List StrE := [
  ⟨2, [3, 23], 1, 8004, [dE167, dE166]⟩,
  ⟨3, [7, 11, 13], 0, 8008, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨0, [3, 11, 13, 19], 0, 8151, [dE9, dE1]⟩,
  ⟨0, [3, 7, 17, 23], 0, 8211, [dE5, dE1]⟩,
  ⟨1, [11, 13], 1, 8294, [dE115, dE99, dE107, dE91]⟩,
  ⟨2, [7, 13, 23], 0, 8372, [dE170, dE166]⟩,
  ⟨1, [13, 17, 19], 0, 8398, [dE107, dE119, dE91]⟩,
  ⟨1, [11, 17, 23], 0, 8602, [dE99, dE119, dE91]⟩,
  ⟨0, [13, 23], 1, 8671, [dE16]⟩,
  ⟨1, [3, 7, 11, 19], 0, 8778, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [7, 11], 1, 8932, [dE178, dE170, dE166]⟩,
  ⟨2, [7, 17, 19], 0, 9044, [dE170, dE166]⟩,
  ⟨3, [3, 13], 1, 9048, [dE239, dE225, dE224]⟩,
  ⟨0, [3, 7, 19, 23], 0, 9177, [dE5, dE1]⟩,
  ⟨1, [3, 7, 13, 17], 0, 9282, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 23], 1, 9338, [dE95, dE91]⟩,
  ⟨0, [17, 19], 1, 9367, [dE64, dE29]⟩,
  ⟨3, [3, 17, 23], 0, 9384, [dE225, dE224]⟩,
  ⟨1, [11, 19, 23], 0, 9614, [dE99, dE149, dE91]⟩,
  ⟨2, [11, 13, 17], 0, 9724, [dE174, dE181, dE166]⟩,
  ⟨0, [3, 11, 13, 23], 0, 9867, [dE9, dE1]⟩,
  ⟨0, [11], 2, 9889, [dE8]⟩,
  ⟨1, [13, 17, 23], 0, 10166, [dE107, dE119, dE91]⟩,
  ⟨0, [3, 7, 17], 1, 10353, [dE5, dE1]⟩,
  ⟨1, [3, 7, 13, 19], 0, 10374, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 11, 17], 0, 10472, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [3, 19, 23], 0, 10488, [dE225, dE224]⟩,
  ⟨2, [7, 13], 1, 10556, [dE170, dE166]⟩,
  ⟨1, [3, 7, 11, 23], 0, 10626, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 11, 17, 19], 0, 10659, [dE9, dE1]⟩,
  ⟨2, [3], 2, 10788, [dE167, dE166]⟩,
  ⟨1, [11, 17], 1, 10846, [dE99, dE119, dE91]⟩,
  ⟨2, [11, 13, 19], 0, 10868, [dE174, dE181, dE166]⟩,
  ⟨2, [7, 17, 23], 0, 10948, [dE170, dE166]⟩,
  ⟨0, [17, 23], 1, 11339, [dE29]⟩,
  ⟨1, [13, 19, 23], 0, 11362, [dE107, dE149, dE91]⟩,
  ⟨0, [3, 7, 19], 1, 11571, [dE5, dE1]⟩,
  ⟨0, [13], 2, 11687, [dE16]⟩,
  ⟨3, [7, 11, 19], 0, 11704, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [3, 17], 1, 11832, [dE225, dE224]⟩,
  ⟨2, [3, 7, 11, 13], 0, 12012, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [11, 19], 1, 12122, [dE99, dE91]⟩,
  ⟨2, [7, 19, 23], 0, 12236, [dE170, dE166]⟩,
  ⟨3, [7, 13, 17], 0, 12376, [dE242, dE228, dE224]⟩,
  ⟨0, [3, 11, 13], 1, 12441, [dE9, dE1]⟩,
  ⟨1, [3, 7, 13, 23], 0, 12558, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7], 2, 12586, [dE95, dE91]⟩,
  ⟨0, [3, 13, 17, 19], 0, 12597, [dE17, dE30, dE48, dE1]⟩,
  ⟨0, [19, 23], 1, 12673, [dE88, dE47]⟩,
  ⟨1, [13, 17], 1, 12818, [dE107, dE119, dE91]⟩,
  ⟨0, [3, 11, 17, 23], 0, 12903, [dE9, dE1]⟩,
  ⟨2, [11, 13, 23], 0, 13156, [dE174, dE181, dE214, dE166]⟩,
  ⟨3, [3, 19], 1, 13224, [dE225, dE224]⟩,
  ⟨1, [3, 7, 11], 1, 13398, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 7, 17, 19], 0, 13566, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [7, 17], 1, 13804, [dE170, dE166]⟩,
  ⟨3, [7, 13, 19], 0, 13832, [dE242, dE228, dE224]⟩,
  ⟨0, [3, 7, 23], 1, 14007, [dE5, dE1]⟩,
  ⟨3, [7, 11, 23], 0, 14168, [dE236, dE228, dE232, dE224]⟩,
  ⟨2, [11, 17, 19], 0, 14212, [dE174, dE166]⟩]
def strsAny6 : List StrE := [
  ⟨1, [13, 19], 1, 14326, [dE107, dE91]⟩,
  ⟨0, [3, 11, 19, 23], 0, 14421, [dE9, dE1]⟩,
  ⟨1, [3, 11, 13, 17], 0, 14586, [dE100, dE92, dE91]⟩,
  ⟨1, [11, 23], 1, 14674, [dE99, dE149, dE91]⟩,
  ⟨1, [17, 19, 23], 0, 14858, [dE119, dE91]⟩,
  ⟨0, [3, 13, 17, 23], 0, 15249, [dE17, dE30, dE1]⟩,
  ⟨0, [17], 2, 15283, [dE29]⟩,
  ⟨2, [7, 19], 1, 15428, [dE170, dE166]⟩,
  ⟨2, [3, 7, 11, 17], 0, 15708, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 7, 13], 1, 15834, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 23], 1, 16008, [dE225, dE224]⟩,
  ⟨0, [3, 11, 17], 1, 16269, [dE9, dE1]⟩,
  ⟨1, [3, 11, 13, 19], 0, 16302, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 7, 17, 23], 0, 16422, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [11, 13], 1, 16588, [dE174, dE181, dE166]⟩,
  ⟨3, [7, 13, 23], 0, 16744, [dE242, dE228, dE224]⟩,
  ⟨2, [13, 17, 19], 0, 16796, [dE181, dE166]⟩,
  ⟨0, [7, 11, 13, 17], 0, 17017, [dE12, dE42, dE4, dE16, dE29]⟩,
  ⟨0, [3, 13, 19, 23], 0, 17043, [dE17, dE48, dE1]⟩,
  ⟨0, [19], 2, 17081, [dE47]⟩,
  ⟨2, [11, 17, 23], 0, 17204, [dE174, dE214, dE166]⟩,
  ⟨1, [13, 23], 1, 17342, [dE107, dE149, dE91]⟩,
  ⟨2, [3, 7, 11, 19], 0, 17556, [dE171, dE167, dE166]⟩,
  ⟨3, [7, 11], 1, 17864, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [7, 17, 19], 0, 18088, [dE228, dE224]⟩,
  ⟨0, [3, 11, 19], 1, 18183, [dE9, dE1]⟩,
  ⟨1, [3, 7, 19, 23], 0, 18354, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 13, 17], 0, 18564, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 23], 1, 18676, [dE170, dE166]⟩,
  ⟨1, [17, 19], 1, 18734, [dE119, dE91]⟩,
  ⟨0, [3, 7], 2, 18879, [dE5, dE1]⟩,
  ⟨0, [7, 11, 13, 19], 0, 19019, [dE12, dE4, dE16]⟩,
  ⟨0, [3, 13, 17], 1, 19227, [dE17, dE30, dE42, dE1]⟩,
  ⟨2, [11, 19, 23], 0, 19228, [dE174, dE214, dE166]⟩,
  ⟨3, [11, 13, 17], 0, 19448, [dE244, dE232, dE224]⟩,
  ⟨1, [3, 11, 13, 23], 0, 19734, [dE100, dE92, dE91]⟩,
  ⟨1, [11], 2, 19778, [dE99, dE91]⟩,
  ⟨2, [13, 17, 23], 0, 20332, [dE181, dE214, dE166]⟩,
  ⟨0, [23], 2, 20677, [dE68]⟩,
  ⟨1, [3, 7, 17], 1, 20706, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 13, 19], 0, 20748, [dE171, dE182, dE167, dE166]⟩,
  ⟨3, [7, 13], 1, 21112, [dE242, dE228, dE224]⟩,
  ⟨2, [3, 7, 11, 23], 0, 21252, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 11, 17, 19], 0, 21318, [dE100, dE92, dE91]⟩,
  ⟨0, [3, 13, 19], 1, 21489, [dE17, dE48, dE1]⟩,
  ⟨3, [3], 2, 21576, [dE225, dE224]⟩,
  ⟨2, [11, 17], 1, 21692, [dE174, dE166]⟩,
  ⟨3, [11, 13, 19], 0, 21736, [dE244, dE232, dE224]⟩,
  ⟨3, [7, 17, 23], 0, 21896, [dE228, dE224]⟩,
  ⟨0, [3, 11, 23], 1, 22011, [dE9, dE1]⟩,
  ⟨0, [3, 17, 19, 23], 0, 22287, [dE30, dE48, dE1]⟩,
  ⟨1, [17, 23], 1, 22678, [dE119, dE91]⟩,
  ⟨2, [13, 19, 23], 0, 22724, [dE181, dE214, dE166]⟩,
  ⟨0, [7, 11, 13, 23], 0, 23023, [dE12, dE4, dE16]⟩,
  ⟨1, [3, 7, 19], 1, 23142, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [13], 2, 23374, [dE107, dE91]⟩,
  ⟨3, [3, 7, 11, 13], 0, 24024, [dE229, dE225, dE224]⟩,
  ⟨2, [11, 19], 1, 24244, [dE174, dE166]⟩,
  ⟨3, [7, 19, 23], 0, 24472, [dE228, dE224]⟩,
  ⟨0, [7, 11, 17, 19], 0, 24871, [dE12, dE4, dE29]⟩]
def strsAny7 : List StrE := [
  ⟨1, [3, 11, 13], 1, 24882, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 7, 13, 23], 0, 25116, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7], 2, 25172, [dE170, dE166]⟩,
  ⟨1, [3, 13, 17, 19], 0, 25194, [dE108, dE92, dE91]⟩,
  ⟨1, [19, 23], 1, 25346, [dE133, dE149, dE91]⟩,
  ⟨2, [13, 17], 1, 25636, [dE181, dE166]⟩,
  ⟨1, [3, 11, 17, 23], 0, 25806, [dE100, dE92, dE91]⟩,
  ⟨0, [3, 13, 23], 1, 26013, [dE17, dE1]⟩,
  ⟨3, [11, 13, 23], 0, 26312, [dE244, dE232, dE224]⟩,
  ⟨2, [3, 7, 11], 1, 26796, [dE171, dE167, dE166]⟩,
  ⟨2, [3, 7, 17, 19], 0, 27132, [dE171, dE167, dE166]⟩,
  ⟨3, [7, 17], 1, 27608, [dE228, dE224]⟩,
  ⟨1, [3, 7, 23], 1, 28014, [dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 17, 19], 1, 28101, [dE30, dE48, dE1]⟩,
  ⟨3, [11, 17, 19], 0, 28424, [dE232, dE224]⟩,
  ⟨2, [13, 19], 1, 28652, [dE181, dE166]⟩,
  ⟨1, [3, 11, 19, 23], 0, 28842, [dE100, dE92, dE91]⟩,
  ⟨0, [7, 11, 13], 1, 29029, [dE12, dE4, dE16]⟩,
  ⟨2, [3, 11, 13, 17], 0, 29172, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [11, 23], 1, 29348, [dE174, dE214, dE166]⟩,
  ⟨0, [7, 13, 17, 19], 0, 29393, [dE20, dE42, dE4, dE16, dE29]⟩,
  ⟨0, [3, 11], 2, 29667, [dE9, dE1]⟩,
  ⟨2, [17, 19, 23], 0, 29716, [dE191, dE202, dE214, dE166]⟩,
  ⟨0, [7, 11, 17, 23], 0, 30107, [dE12, dE4, dE29]⟩,
  ⟨1, [3, 13, 17, 23], 0, 30498, [dE108, dE92, dE91]⟩,
  ⟨1, [17], 2, 30566, [dE119, dE91]⟩,
  ⟨3, [7, 19], 1, 30856, [dE228, dE224]⟩,
  ⟨3, [3, 7, 11, 17], 0, 31416, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 7, 13], 1, 31668, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [3, 11, 17], 1, 32538, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 11, 13, 19], 0, 32604, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [3, 7, 17, 23], 0, 32844, [dE171, dE167, dE166]⟩,
  ⟨3, [11, 13], 1, 33176, [dE244, dE232, dE224]⟩,
  ⟨0, [], 3, 33263, []⟩,
  ⟨3, [13, 17, 19], 0, 33592, [dE252, dE238, dE245, dE224]⟩,
  ⟨0, [7, 11, 19, 23], 0, 33649, [dE12, dE4]⟩,
  ⟨0, [3, 17, 23], 1, 34017, [dE30, dE1]⟩,
  ⟨1, [7, 11, 13, 17], 0, 34034, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 13, 19, 23], 0, 34086, [dE108, dE92, dE91]⟩,
  ⟨1, [19], 2, 34162, [dE133, dE91]⟩,
  ⟨3, [11, 17, 23], 0, 34408, [dE232, dE224]⟩,
  ⟨2, [13, 23], 1, 34684, [dE181, dE214, dE166]⟩,
  ⟨0, [3, 13], 2, 35061, [dE17, dE1]⟩,
  ⟨3, [3, 7, 11, 19], 0, 35112, [dE229, dE225, dE224]⟩,
  ⟨0, [7, 13, 17, 23], 0, 35581, [dE20, dE42, dE4, dE16, dE29]⟩,
  ⟨1, [3, 11, 19], 1, 36366, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 7, 19, 23], 0, 36708, [dE171, dE167, dE166]⟩,
  ⟨3, [3, 7, 13, 17], 0, 37128, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 23], 1, 37352, [dE228, dE224]⟩,
  ⟨2, [17, 19], 1, 37468, [dE191, dE202, dE166]⟩,
  ⟨1, [3, 7], 2, 37758, [dE96, dE92, dE95, dE91]⟩,
  ⟨0, [7, 11, 17], 1, 37961, [dE12, dE4, dE29]⟩,
  ⟨0, [3, 19, 23], 1, 38019, [dE48, dE1]⟩,
  ⟨1, [7, 11, 13, 19], 0, 38038, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 13, 17], 1, 38454, [dE108, dE92, dE91]⟩,
  ⟨3, [11, 19, 23], 0, 38456, [dE232, dE224]⟩,
  ⟨2, [3, 11, 13, 23], 0, 39468, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [11], 2, 39556, [dE174, dE166]⟩,
  ⟨0, [7, 13, 19, 23], 0, 39767, [dE20, dE4, dE16]⟩,
  ⟨3, [13, 17, 23], 0, 40664, [dE252, dE238, dE245, dE224]⟩]
def strsAny8 : List StrE := [
  ⟨1, [23], 2, 41354, [dE149, dE91]⟩,
  ⟨2, [3, 7, 17], 1, 41412, [dE171, dE167, dE166]⟩,
  ⟨3, [3, 7, 13, 19], 0, 41496, [dE229, dE225, dE224]⟩,
  ⟨0, [7, 11, 19], 1, 42427, [dE12, dE4]⟩,
  ⟨3, [3, 7, 11, 23], 0, 42504, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 11, 17, 19], 0, 42636, [dE175, dE167, dE166]⟩,
  ⟨1, [3, 13, 19], 1, 42978, [dE108, dE92, dE91]⟩,
  ⟨3, [11, 17], 1, 43384, [dE232, dE224]⟩,
  ⟨1, [3, 11, 23], 1, 44022, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 17, 19, 23], 0, 44574, [dE120, dE134, dE92, dE91]⟩,
  ⟨0, [7, 13, 17], 1, 44863, [dE20, dE42, dE4, dE16, dE29]⟩,
  ⟨2, [17, 23], 1, 45356, [dE191, dE214, dE166]⟩,
  ⟨3, [13, 19, 23], 0, 45448, [dE259, dE238, dE253, dE261, dE224]⟩,
  ⟨0, [3, 17], 2, 45849, [dE30, dE1]⟩,
  ⟨1, [7, 11, 13, 23], 0, 46046, [dE103, dE95, dE91]⟩,
  ⟨0, [11, 13, 17, 19], 0, 46189, [dE24, dE37, dE55, dE42, dE8, dE16, dE29]⟩,
  ⟨2, [3, 7, 19], 1, 46284, [dE171, dE167, dE166]⟩,
  ⟨2, [13], 2, 46748, [dE181, dE166]⟩,
  ⟨3, [11, 19], 1, 48488, [dE232, dE224]⟩,
  ⟨1, [7, 11, 17, 19], 0, 49742, [dE103, dE95, dE91]⟩,
  ⟨2, [3, 11, 13], 1, 49764, [dE175, dE182, dE167, dE166]⟩,
  ⟨0, [7, 13, 19], 1, 50141, [dE20, dE4, dE16]⟩,
  ⟨3, [3, 7, 13, 23], 0, 50232, [dE229, dE225, dE224]⟩,
  ⟨3, [7], 2, 50344, [dE228, dE224]⟩,
  ⟨2, [3, 13, 17, 19], 0, 50388, [dE182, dE167, dE166]⟩,
  ⟨2, [19, 23], 1, 50692, [dE202, dE214, dE166]⟩,
  ⟨0, [3, 7, 11, 13, 17], 0, 51051, [dE13, dE5, dE9, dE1]⟩,
  ⟨0, [3, 19], 2, 51243, [dE48, dE1]⟩,
  ⟨3, [13, 17], 1, 51272, [dE252, dE238, dE245, dE224]⟩,
  ⟨0, [7, 11, 23], 1, 51359, [dE12, dE4]⟩,
  ⟨2, [3, 11, 17, 23], 0, 51612, [dE175, dE167, dE166]⟩,
  ⟨0, [7, 17, 19, 23], 0, 52003, [dE4, dE29]⟩,
  ⟨1, [3, 13, 23], 1, 52026, [dE108, dE92, dE91]⟩,
  ⟨3, [3, 7, 11], 1, 53592, [dE229, dE225, dE224]⟩,
  ⟨3, [3, 7, 17, 19], 0, 54264, [dE229, dE225, dE224]⟩,
  ⟨0, [11, 13, 17, 23], 0, 55913, [dE24, dE37, dE42, dE8, dE16, dE29]⟩,
  ⟨2, [3, 7, 23], 1, 56028, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 17, 19], 1, 56202, [dE120, dE134, dE92, dE91]⟩,
  ⟨0, [3, 7, 11, 13, 19], 0, 57057, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [13, 19], 1, 57304, [dE259, dE238, dE253, dE224]⟩,
  ⟨2, [3, 11, 19, 23], 0, 57684, [dE175, dE167, dE166]⟩,
  ⟨1, [7, 11, 13], 1, 58058, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 13, 17], 0, 58344, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [11, 23], 1, 58696, [dE232, dE224]⟩,
  ⟨1, [7, 13, 17, 19], 0, 58786, [dE111, dE95, dE91]⟩,
  ⟨1, [3, 11], 2, 59334, [dE100, dE92, dE91]⟩,
  ⟨3, [17, 19, 23], 0, 59432, [dE245, dE224]⟩,
  ⟨1, [7, 11, 17, 23], 0, 60214, [dE103, dE95, dE91]⟩,
  ⟨0, [7, 13, 23], 1, 60697, [dE20, dE4, dE16]⟩,
  ⟨2, [3, 13, 17, 23], 0, 60996, [dE182, dE167, dE166]⟩,
  ⟨2, [17], 2, 61132, [dE191, dE166]⟩,
  ⟨0, [3, 23], 2, 62031, [dE1]⟩,
  ⟨0, [11, 13, 19, 23], 0, 62491, [dE24, dE55, dE8, dE16]⟩,
  ⟨3, [3, 7, 13], 1, 63336, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 11, 17], 1, 65076, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 11, 13, 19], 0, 65208, [dE233, dE239, dE225, dE224]⟩,
  ⟨0, [7, 17, 19], 1, 65569, [dE4, dE29]⟩,
  ⟨3, [3, 7, 17, 23], 0, 65688, [dE229, dE225, dE224]⟩,
  ⟨1, [], 3, 66526, [dE91]⟩,
  ⟨1, [7, 11, 19, 23], 0, 67298, [dE103, dE95, dE91]⟩]
def strsAny9 : List StrE := [
  ⟨1, [3, 17, 23], 1, 68034, [dE120, dE92, dE91]⟩,
  ⟨2, [7, 11, 13, 17], 0, 68068, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 13, 19, 23], 0, 68172, [dE182, dE167, dE166]⟩,
  ⟨2, [19], 2, 68324, [dE202, dE166]⟩,
  ⟨0, [3, 7, 11, 13, 23], 0, 69069, [dE13, dE5, dE9, dE1]⟩,
  ⟨0, [7, 11], 2, 69223, [dE12, dE4]⟩,
  ⟨3, [13, 23], 1, 69368, [dE238, dE261, dE224]⟩,
  ⟨1, [3, 13], 2, 70122, [dE108, dE92, dE91]⟩,
  ⟨0, [11, 13, 17], 1, 70499, [dE24, dE37, dE42, dE8, dE16, dE29]⟩,
  ⟨1, [7, 13, 17, 23], 0, 71162, [dE111, dE95, dE91]⟩,
  ⟨2, [3, 11, 19], 1, 72732, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 7, 19, 23], 0, 73416, [dE229, dE225, dE224]⟩,
  ⟨0, [3, 7, 11, 17, 19], 0, 74613, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [17, 19], 1, 74936, [dE245, dE224]⟩,
  ⟨2, [3, 7], 2, 75516, [dE171, dE167, dE166]⟩,
  ⟨1, [7, 11, 17], 1, 75922, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 19, 23], 1, 76038, [dE134, dE92, dE91]⟩,
  ⟨2, [7, 11, 13, 19], 0, 76076, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 13, 17], 1, 76908, [dE182, dE167, dE166]⟩,
  ⟨0, [11, 13, 19], 1, 78793, [dE24, dE55, dE8, dE16]⟩,
  ⟨3, [3, 11, 13, 23], 0, 78936, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [11], 2, 79112, [dE232, dE224]⟩,
  ⟨0, [7, 17, 23], 1, 79373, [dE4, dE29]⟩,
  ⟨1, [7, 13, 19, 23], 0, 79534, [dE111, dE95, dE91]⟩,
  ⟨0, [11, 17, 19, 23], 0, 81719, [dE37, dE55, dE8, dE29]⟩,
  ⟨0, [7, 13], 2, 81809, [dE20, dE4, dE16]⟩,
  ⟨2, [23], 2, 82708, [dE214, dE166]⟩,
  ⟨3, [3, 7, 17], 1, 82824, [dE229, dE225, dE224]⟩,
  ⟨1, [7, 11, 19], 1, 84854, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 17, 19], 0, 85272, [dE233, dE225, dE224]⟩,
  ⟨2, [3, 13, 19], 1, 85956, [dE182, dE167, dE166]⟩,
  ⟨0, [3, 7, 11, 13], 1, 87087, [dE13, dE5, dE9, dE1]⟩,
  ⟨2, [3, 11, 23], 1, 88044, [dE175, dE167, dE166]⟩,
  ⟨0, [3, 7, 13, 17, 19], 0, 88179, [dE5, dE1]⟩,
  ⟨0, [7, 19, 23], 1, 88711, [dE4]⟩,
  ⟨2, [3, 17, 19, 23], 0, 89148, [dE167, dE166]⟩,
  ⟨1, [7, 13, 17], 1, 89726, [dE111, dE95, dE91]⟩,
  ⟨0, [3, 7, 11, 17, 23], 0, 90321, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [17, 23], 1, 90712, [dE245, dE224]⟩,
  ⟨1, [3, 17], 2, 91698, [dE120, dE92, dE91]⟩,
  ⟨2, [7, 11, 13, 23], 0, 92092, [dE178, dE170, dE166]⟩,
  ⟨1, [11, 13, 17, 19], 0, 92378, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [3, 7, 19], 1, 92568, [dE229, dE225, dE224]⟩,
  ⟨3, [13], 2, 93496, [dE238, dE224]⟩,
  ⟨0, [11, 13, 23], 1, 95381, [dE24, dE76, dE8, dE16]⟩,
  ⟨0, [13, 17, 19, 23], 0, 96577, [dE42, dE16, dE29]⟩,
  ⟨2, [7, 11, 17, 19], 0, 99484, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 11, 13], 1, 99528, [dE233, dE239, dE225, dE224]⟩,
  ⟨0, [3], 3, 99789, [dE1]⟩,
  ⟨1, [7, 13, 19], 1, 100282, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 13, 17, 19], 0, 100776, [dE239, dE225, dE224]⟩,
  ⟨0, [3, 7, 11, 19, 23], 0, 100947, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [19, 23], 1, 101384, [dE253, dE261, dE224]⟩,
  ⟨1, [3, 7, 11, 13, 17], 0, 102102, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 19], 2, 102486, [dE134, dE92, dE91]⟩,
  ⟨1, [7, 11, 23], 1, 102718, [dE103, dE95, dE91]⟩,
  ⟨0, [11, 17, 19], 1, 103037, [dE37, dE55, dE8, dE29]⟩,
  ⟨3, [3, 11, 17, 23], 0, 103224, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 17, 19, 23], 0, 104006, [dE95, dE91]⟩,
  ⟨2, [3, 13, 23], 1, 104052, [dE182, dE167, dE166]⟩]
def strsAny10 : List StrE := [
  ⟨0, [3, 7, 13, 17, 23], 0, 106743, [dE5, dE1]⟩,
  ⟨0, [7, 17], 2, 106981, [dE4, dE29]⟩,
  ⟨1, [11, 13, 17, 23], 0, 111826, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [3, 7, 23], 1, 112056, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 17, 19], 1, 112404, [dE167, dE166]⟩,
  ⟨0, [3, 7, 11, 17], 1, 113883, [dE13, dE5, dE9, dE1]⟩,
  ⟨1, [3, 7, 11, 13, 19], 0, 114114, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 11, 19, 23], 0, 115368, [dE233, dE225, dE224]⟩,
  ⟨2, [7, 11, 13], 1, 116116, [dE178, dE170, dE166]⟩,
  ⟨2, [7, 13, 17, 19], 0, 117572, [dE170, dE166]⟩,
  ⟨2, [3, 11], 2, 118668, [dE175, dE167, dE166]⟩,
  ⟨0, [3, 7, 13, 19, 23], 0, 119301, [dE5, dE1]⟩,
  ⟨0, [7, 19], 2, 119567, [dE4]⟩,
  ⟨2, [7, 11, 17, 23], 0, 120428, [dE178, dE170, dE166]⟩,
  ⟨1, [7, 13, 23], 1, 121394, [dE111, dE95, dE91]⟩,
  ⟨0, [13, 17, 19], 1, 121771, [dE42, dE16, dE29]⟩,
  ⟨3, [3, 13, 17, 23], 0, 121992, [dE239, dE225, dE224]⟩,
  ⟨3, [17], 2, 122264, [dE245, dE224]⟩,
  ⟨1, [3, 23], 2, 124062, [dE92, dE91]⟩,
  ⟨0, [11, 17, 23], 1, 124729, [dE37, dE8, dE29]⟩,
  ⟨1, [11, 13, 19, 23], 0, 124982, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨0, [3, 7, 11, 19], 1, 127281, [dE13, dE5, dE9, dE1]⟩,
  ⟨0, [11, 13], 2, 128557, [dE24, dE8, dE16]⟩,
  ⟨3, [3, 11, 17], 1, 130152, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 17, 19], 1, 131138, [dE95, dE91]⟩,
  ⟨2, [], 3, 133052, [dE166]⟩,
  ⟨0, [3, 7, 13, 17], 1, 134589, [dE5, dE1]⟩,
  ⟨2, [7, 11, 19, 23], 0, 134596, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 17, 23], 1, 136068, [dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 17], 0, 136136, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨3, [3, 13, 19, 23], 0, 136344, [dE239, dE225, dE224]⟩,
  ⟨3, [19], 2, 136648, [dE253, dE224]⟩,
  ⟨1, [3, 7, 11, 13, 23], 0, 138138, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11], 2, 138446, [dE103, dE95, dE91]⟩,
  ⟨0, [3, 11, 13, 17, 19], 0, 138567, [dE9, dE1]⟩,
  ⟨0, [11, 19, 23], 1, 139403, [dE55, dE8]⟩,
  ⟨2, [3, 13], 2, 140244, [dE182, dE167, dE166]⟩,
  ⟨1, [11, 13, 17], 1, 140998, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨2, [7, 13, 17, 23], 0, 142324, [dE170, dE166]⟩,
  ⟨0, [7, 23], 2, 144739, [dE4]⟩,
  ⟨3, [3, 11, 19], 1, 145464, [dE233, dE225, dE224]⟩,
  ⟨0, [13, 17, 23], 1, 147407, [dE42, dE16, dE29]⟩,
  ⟨1, [3, 7, 11, 17, 19], 0, 149226, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 7, 13, 19], 1, 150423, [dE5, dE1]⟩,
  ⟨3, [3, 7], 2, 151032, [dE229, dE225, dE224]⟩,
  ⟨2, [7, 11, 17], 1, 151844, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 19, 23], 1, 152076, [dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 19], 0, 152152, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨3, [3, 13, 17], 1, 153816, [dE239, dE225, dE224]⟩,
  ⟨0, [3, 7, 11, 23], 1, 154077, [dE13, dE5, dE9, dE1]⟩,
  ⟨0, [3, 7, 17, 19, 23], 0, 156009, [dE5, dE1]⟩,
  ⟨1, [11, 13, 19], 1, 157586, [dE115, dE99, dE107, dE91]⟩,
  ⟨1, [7, 17, 23], 1, 158746, [dE95, dE91]⟩,
  ⟨2, [7, 13, 19, 23], 0, 159068, [dE170, dE166]⟩,
  ⟨1, [11, 17, 19, 23], 0, 163438, [dE99, dE119, dE91]⟩,
  ⟨1, [7, 13], 2, 163618, [dE111, dE95, dE91]⟩,
  ⟨0, [13, 19, 23], 1, 164749, [dE16]⟩,
  ⟨3, [23], 2, 165416, [dE261, dE224]⟩,
  ⟨0, [3, 11, 13, 17, 23], 0, 167739, [dE9, dE1]⟩,
  ⟨0, [11, 17], 2, 168113, [dE37, dE8, dE29]⟩]
def strsAny11 : List StrE := [
  ⟨2, [7, 11, 19], 1, 169708, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 13, 19], 1, 171912, [dE239, dE225, dE224]⟩,
  ⟨1, [3, 7, 11, 13], 1, 174174, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 11, 23], 1, 176088, [dE233, dE225, dE224]⟩,
  ⟨1, [3, 7, 13, 17, 19], 0, 176358, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 19, 23], 1, 177422, [dE95, dE91]⟩,
  ⟨3, [3, 17, 19, 23], 0, 178296, [dE225, dE224]⟩,
  ⟨2, [7, 13, 17], 1, 179452, [dE170, dE166]⟩,
  ⟨1, [3, 7, 11, 17, 23], 0, 180642, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 7, 13, 23], 1, 182091, [dE5, dE1]⟩,
  ⟨2, [3, 17], 2, 183396, [dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 23], 0, 184184, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨2, [11, 13, 17, 19], 0, 184756, [dE174, dE181, dE166]⟩,
  ⟨0, [3, 11, 13, 19, 23], 0, 187473, [dE9, dE1]⟩,
  ⟨0, [11, 19], 2, 187891, [dE55, dE8]⟩,
  ⟨1, [11, 13, 23], 1, 190762, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨1, [13, 17, 19, 23], 0, 193154, [dE107, dE119, dE91]⟩,
  ⟨0, [3, 7, 17, 19], 1, 196707, [dE5, dE1]⟩,
  ⟨0, [13, 17], 2, 198679, [dE42, dE16, dE29]⟩,
  ⟨3, [7, 11, 17, 19], 0, 198968, [dE236, dE228, dE232, dE224]⟩,
  ⟨1, [3], 3, 199578, [dE92, dE91]⟩,
  ⟨2, [7, 13, 19], 1, 200564, [dE170, dE166]⟩,
  ⟨1, [3, 7, 11, 19, 23], 0, 201894, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 11, 13, 17], 0, 204204, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [3, 19], 2, 204972, [dE167, dE166]⟩,
  ⟨2, [7, 11, 23], 1, 205436, [dE178, dE170, dE166]⟩,
  ⟨1, [11, 17, 19], 1, 206074, [dE99, dE119, dE91]⟩,
  ⟨0, [3, 7, 11], 2, 207669, [dE13, dE5, dE9, dE1]⟩,
  ⟨2, [7, 17, 19, 23], 0, 208012, [dE170, dE166]⟩,
  ⟨3, [3, 13, 23], 1, 208104, [dE239, dE225, dE224]⟩,
  ⟨0, [3, 11, 13, 17], 1, 211497, [dE9, dE1]⟩,
  ⟨1, [3, 7, 13, 17, 23], 0, 213486, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 17], 2, 213962, [dE95, dE91]⟩,
  ⟨0, [17, 19, 23], 1, 215441, [dE64, dE29]⟩,
  ⟨0, [13, 19], 2, 222053, [dE16]⟩,
  ⟨2, [11, 13, 17, 23], 0, 223652, [dE174, dE181, dE214, dE166]⟩,
  ⟨3, [3, 17, 19], 1, 224808, [dE225, dE224]⟩,
  ⟨0, [11, 23], 2, 227447, [dE76, dE8]⟩,
  ⟨1, [3, 7, 11, 17], 1, 227766, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 11, 13, 19], 0, 228228, [dE171, dE182, dE167, dE166]⟩,
  ⟨3, [7, 11, 13], 1, 232232, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨0, [7], 3, 232841, [dE4]⟩,
  ⟨3, [7, 13, 17, 19], 0, 235144, [dE242, dE228, dE224]⟩,
  ⟨0, [3, 11, 13, 19], 1, 236379, [dE9, dE1]⟩,
  ⟨3, [3, 11], 2, 237336, [dE233, dE225, dE224]⟩,
  ⟨0, [3, 7, 17, 23], 1, 238119, [dE5, dE1]⟩,
  ⟨1, [3, 7, 13, 19, 23], 0, 238602, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 19], 2, 239134, [dE95, dE91]⟩,
  ⟨3, [7, 11, 17, 23], 0, 240856, [dE236, dE228, dE232, dE224]⟩,
  ⟨2, [7, 13, 23], 1, 242788, [dE170, dE166]⟩,
  ⟨1, [13, 17, 19], 1, 243542, [dE107, dE119, dE91]⟩,
  ⟨0, [3, 11, 17, 19, 23], 0, 245157, [dE9, dE1]⟩,
  ⟨0, [3, 7, 13], 2, 245427, [dE5, dE1]⟩,
  ⟨2, [3, 23], 2, 248124, [dE167, dE166]⟩,
  ⟨1, [11, 17, 23], 1, 249458, [dE99, dE119, dE91]⟩,
  ⟨2, [11, 13, 19, 23], 0, 249964, [dE174, dE181, dE214, dE166]⟩,
  ⟨1, [3, 7, 11, 19], 1, 254562, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [11, 13], 2, 257114, [dE115, dE99, dE107, dE91]⟩,
  ⟨2, [7, 17, 19], 1, 262276, [dE170, dE166]⟩,
  ⟨3, [], 3, 266104, [dE224]⟩]
def strsAny12 : List StrE := [
  ⟨0, [3, 7, 19, 23], 1, 266133, [dE5, dE1]⟩,
  ⟨0, [13, 23], 2, 268801, [dE16]⟩,
  ⟨1, [3, 7, 13, 17], 1, 269178, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 11, 19, 23], 0, 269192, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [3, 17, 23], 1, 272136, [dE225, dE224]⟩,
  ⟨2, [3, 7, 11, 13, 23], 0, 276276, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 11], 2, 276892, [dE178, dE170, dE166]⟩,
  ⟨1, [3, 11, 13, 17, 19], 0, 277134, [dE100, dE92, dE91]⟩,
  ⟨1, [11, 19, 23], 1, 278806, [dE99, dE149, dE91]⟩,
  ⟨3, [3, 13], 2, 280488, [dE239, dE225, dE224]⟩,
  ⟨2, [11, 13, 17], 1, 281996, [dE174, dE181, dE166]⟩,
  ⟨3, [7, 13, 17, 23], 0, 284648, [dE242, dE228, dE224]⟩,
  ⟨0, [3, 11, 13, 23], 1, 286143, [dE9, dE1]⟩,
  ⟨1, [7, 23], 2, 289478, [dE95, dE91]⟩,
  ⟨0, [3, 13, 17, 19, 23], 0, 289731, [dE17, dE30, dE48, dE1]⟩,
  ⟨0, [17, 19], 2, 290377, [dE64, dE29]⟩,
  ⟨1, [13, 17, 23], 1, 294814, [dE107, dE119, dE91]⟩,
  ⟨2, [3, 7, 11, 17, 19], 0, 298452, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 7, 13, 19], 1, 300846, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 11, 17], 1, 303688, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [3, 19, 23], 1, 304152, [dE225, dE224]⟩,
  ⟨1, [3, 7, 11, 23], 1, 308154, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 11, 17, 19], 1, 309111, [dE9, dE1]⟩,
  ⟨1, [3, 7, 17, 19, 23], 0, 312018, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [11, 13, 19], 1, 315172, [dE174, dE181, dE166]⟩,
  ⟨2, [7, 17, 23], 1, 317492, [dE170, dE166]⟩,
  ⟨3, [7, 13, 19, 23], 0, 318136, [dE242, dE228, dE224]⟩,
  ⟨0, [3, 7, 17], 2, 320943, [dE5, dE1]⟩,
  ⟨0, [7, 11, 13, 17, 19], 0, 323323, [dE12, dE42, dE4, dE16, dE29]⟩,
  ⟨2, [11, 17, 19, 23], 0, 326876, [dE174, dE214, dE166]⟩,
  ⟨2, [7, 13], 2, 327236, [dE170, dE166]⟩,
  ⟨1, [13, 19, 23], 1, 329498, [dE107, dE149, dE91]⟩,
  ⟨1, [3, 11, 13, 17, 23], 0, 335478, [dE100, dE92, dE91]⟩,
  ⟨1, [11, 17], 2, 336226, [dE99, dE119, dE91]⟩,
  ⟨3, [7, 11, 19], 1, 339416, [dE236, dE228, dE232, dE224]⟩,
  ⟨2, [3, 7, 11, 13], 1, 348348, [dE171, dE182, dE167, dE166]⟩,
  ⟨0, [17, 23], 2, 351509, [dE29]⟩,
  ⟨2, [3, 7, 13, 17, 19], 0, 352716, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 19, 23], 1, 354844, [dE170, dE166]⟩,
  ⟨0, [3, 7, 19], 2, 358701, [dE5, dE1]⟩,
  ⟨3, [7, 13, 17], 1, 358904, [dE242, dE228, dE224]⟩,
  ⟨2, [3, 7, 11, 17, 23], 0, 361284, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 7, 13, 23], 1, 364182, [dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 13, 17, 19], 1, 365313, [dE17, dE30, dE48, dE1]⟩,
  ⟨0, [11], 3, 365893, [dE8]⟩,
  ⟨3, [3, 17], 2, 366792, [dE225, dE224]⟩,
  ⟨3, [11, 13, 17, 19], 0, 369512, [dE244, dE232, dE224]⟩,
  ⟨0, [3, 11, 17, 23], 1, 374187, [dE9, dE1]⟩,
  ⟨1, [3, 11, 13, 19, 23], 0, 374946, [dE100, dE92, dE91]⟩,
  ⟨1, [11, 19], 2, 375782, [dE99, dE91]⟩,
  ⟨2, [11, 13, 23], 1, 381524, [dE174, dE181, dE214, dE166]⟩,
  ⟨0, [3, 11, 13], 2, 385671, [dE9, dE1]⟩,
  ⟨2, [13, 17, 19, 23], 0, 386308, [dE181, dE214, dE166]⟩,
  ⟨0, [7, 11, 13, 17, 23], 0, 391391, [dE12, dE42, dE4, dE16, dE29]⟩,
  ⟨0, [19, 23], 2, 392863, [dE88, dE47]⟩,
  ⟨1, [3, 7, 17, 19], 1, 393414, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [13, 17], 2, 397358, [dE107, dE119, dE91]⟩,
  ⟨2, [3], 3, 399156, [dE167, dE166]⟩,
  ⟨3, [7, 13, 19], 1, 401128, [dE242, dE228, dE224]⟩,
  ⟨2, [3, 7, 11, 19, 23], 0, 403788, [dE171, dE167, dE166]⟩]
def strsAny13 : List StrE := [
  ⟨3, [3, 7, 11, 13, 17], 0, 408408, [dE229, dE225, dE224]⟩,
  ⟨3, [3, 19], 2, 409944, [dE225, dE224]⟩,
  ⟨3, [7, 11, 23], 1, 410872, [dE236, dE228, dE232, dE224]⟩,
  ⟨2, [11, 17, 19], 1, 412148, [dE174, dE166]⟩,
  ⟨1, [3, 7, 11], 2, 415338, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 17, 19, 23], 0, 416024, [dE228, dE224]⟩,
  ⟨0, [3, 11, 19, 23], 1, 418209, [dE9, dE1]⟩,
  ⟨1, [3, 11, 13, 17], 1, 422994, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 7, 13, 17, 23], 0, 426972, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 17], 2, 427924, [dE170, dE166]⟩,
  ⟨1, [17, 19, 23], 1, 430882, [dE119, dE91]⟩,
  ⟨0, [13], 3, 432419, [dE16]⟩,
  ⟨0, [3, 7, 23], 2, 434217, [dE5, dE1]⟩,
  ⟨0, [7, 11, 13, 19, 23], 0, 437437, [dE12, dE4, dE16]⟩,
  ⟨0, [3, 13, 17, 23], 1, 442221, [dE17, dE30, dE1]⟩,
  ⟨1, [13, 19], 2, 444106, [dE107, dE91]⟩,
  ⟨3, [11, 13, 17, 23], 0, 447304, [dE244, dE232, dE224]⟩,
  ⟨1, [11, 23], 2, 454894, [dE99, dE149, dE91]⟩,
  ⟨2, [3, 7, 11, 17], 1, 455532, [dE171, dE167, dE166]⟩,
  ⟨3, [3, 7, 11, 13, 19], 0, 456456, [dE229, dE225, dE224]⟩,
  ⟨1, [7], 3, 465682, [dE95, dE91]⟩,
  ⟨1, [3, 11, 13, 19], 1, 472758, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 7, 17, 23], 1, 476238, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 13, 19, 23], 0, 477204, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 19], 2, 478268, [dE170, dE166]⟩,
  ⟨3, [7, 13, 23], 1, 485576, [dE242, dE228, dE224]⟩,
  ⟨2, [13, 17, 19], 1, 487084, [dE181, dE166]⟩,
  ⟨1, [3, 11, 17, 19, 23], 0, 490314, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 7, 13], 2, 490854, [dE96, dE92, dE95, dE91]⟩,
  ⟨0, [7, 11, 13, 17], 1, 493493, [dE12, dE42, dE4, dE16, dE29]⟩,
  ⟨0, [3, 13, 19, 23], 1, 494247, [dE17, dE48, dE1]⟩,
  ⟨3, [3, 23], 2, 496248, [dE225, dE224]⟩,
  ⟨2, [11, 17, 23], 1, 498916, [dE174, dE214, dE166]⟩,
  ⟨3, [11, 13, 19, 23], 0, 499928, [dE244, dE232, dE224]⟩,
  ⟨0, [3, 11, 17], 2, 504339, [dE9, dE1]⟩,
  ⟨2, [3, 7, 11, 19], 1, 509124, [dE171, dE167, dE166]⟩,
  ⟨2, [11, 13], 2, 514228, [dE174, dE181, dE166]⟩,
  ⟨3, [7, 17, 19], 1, 524552, [dE228, dE224]⟩,
  ⟨1, [3, 7, 19, 23], 1, 532266, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [13, 23], 2, 537602, [dE107, dE149, dE91]⟩,
  ⟨2, [3, 7, 13, 17], 1, 538356, [dE171, dE182, dE167, dE166]⟩,
  ⟨0, [7, 11, 13, 19], 1, 551551, [dE12, dE4, dE16]⟩,
  ⟨3, [3, 7, 11, 13, 23], 0, 552552, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 11], 2, 553784, [dE236, dE228, dE232, dE224]⟩,
  ⟨2, [3, 11, 13, 17, 19], 0, 554268, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [11, 19, 23], 1, 557612, [dE174, dE214, dE166]⟩,
  ⟨0, [3, 11, 19], 2, 563673, [dE9, dE1]⟩,
  ⟨3, [11, 13, 17], 1, 563992, [dE244, dE232, dE224]⟩,
  ⟨0, [17], 3, 565471, [dE29]⟩,
  ⟨0, [7, 11, 17, 19, 23], 0, 572033, [dE12, dE4, dE29]⟩,
  ⟨1, [3, 11, 13, 23], 1, 572286, [dE100, dE92, dE91]⟩,
  ⟨2, [7, 23], 2, 578956, [dE170, dE166]⟩,
  ⟨1, [3, 13, 17, 19, 23], 0, 579462, [dE108, dE92, dE91]⟩,
  ⟨1, [17, 19], 2, 580754, [dE119, dE91]⟩,
  ⟨2, [13, 17, 23], 1, 589628, [dE181, dE214, dE166]⟩,
  ⟨0, [3, 13, 17], 2, 596037, [dE17, dE30, dE42, dE1]⟩,
  ⟨3, [3, 7, 11, 17, 19], 0, 596904, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 7, 13, 19], 1, 601692, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [3, 7, 11, 23], 1, 616308, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 11, 17, 19], 1, 618222, [dE100, dE92, dE91]⟩]
def strsAny14 : List StrE := [
  ⟨2, [3, 7, 17, 19, 23], 0, 624036, [dE171, dE167, dE166]⟩,
  ⟨3, [11, 13, 19], 1, 630344, [dE244, dE232, dE224]⟩,
  ⟨0, [19], 3, 631997, [dE47]⟩,
  ⟨3, [7, 17, 23], 1, 634984, [dE228, dE224]⟩,
  ⟨1, [3, 7, 17], 2, 641886, [dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 17, 19, 23], 1, 646323, [dE30, dE48, dE1]⟩,
  ⟨1, [7, 11, 13, 17, 19], 0, 646646, [dE103, dE95, dE91]⟩,
  ⟨3, [11, 17, 19, 23], 0, 653752, [dE232, dE224]⟩,
  ⟨3, [7, 13], 2, 654472, [dE242, dE228, dE224]⟩,
  ⟨2, [13, 19, 23], 1, 658996, [dE181, dE214, dE166]⟩,
  ⟨0, [3, 13, 19], 2, 666159, [dE17, dE48, dE1]⟩,
  ⟨0, [7, 11, 13, 23], 1, 667667, [dE12, dE4, dE16]⟩,
  ⟨2, [3, 11, 13, 17, 23], 0, 670956, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [11, 17], 2, 672452, [dE174, dE166]⟩,
  ⟨0, [7, 13, 17, 19, 23], 0, 676039, [dE20, dE42, dE4, dE16, dE29]⟩,
  ⟨0, [3, 11, 23], 2, 682341, [dE9, dE1]⟩,
  ⟨3, [3, 7, 11, 13], 1, 696696, [dE229, dE225, dE224]⟩,
  ⟨0, [3, 7], 3, 698523, [dE5, dE1]⟩,
  ⟨1, [17, 23], 2, 703018, [dE119, dE91]⟩,
  ⟨3, [3, 7, 13, 17, 19], 0, 705432, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 19, 23], 1, 709688, [dE228, dE224]⟩,
  ⟨1, [3, 7, 19], 2, 717402, [dE96, dE92, dE95, dE91]⟩,
  ⟨0, [7, 11, 17, 19], 1, 721259, [dE12, dE4, dE29]⟩,
  ⟨3, [3, 7, 11, 17, 23], 0, 722568, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 7, 13, 23], 1, 728364, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [3, 13, 17, 19], 1, 730626, [dE108, dE92, dE91]⟩,
  ⟨1, [11], 3, 731786, [dE99, dE91]⟩,
  ⟨1, [3, 11, 17, 23], 1, 748374, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 11, 13, 19, 23], 0, 749892, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [11, 19], 2, 751564, [dE174, dE166]⟩,
  ⟨3, [11, 13, 23], 1, 763048, [dE244, dE232, dE224]⟩,
  ⟨0, [23], 3, 765049, [dE68]⟩,
  ⟨1, [3, 11, 13], 2, 771342, [dE100, dE92, dE91]⟩,
  ⟨3, [13, 17, 19, 23], 0, 772616, [dE252, dE238, dE245, dE224]⟩,
  ⟨1, [7, 11, 13, 17, 23], 0, 782782, [dE103, dE95, dE91]⟩,
  ⟨1, [19, 23], 2, 785726, [dE133, dE149, dE91]⟩,
  ⟨2, [3, 7, 17, 19], 1, 786828, [dE171, dE167, dE166]⟩,
  ⟨2, [13, 17], 2, 794716, [dE181, dE166]⟩,
  ⟨3, [3], 3, 798312, [dE225, dE224]⟩,
  ⟨0, [3, 13, 23], 2, 806403, [dE17, dE1]⟩,
  ⟨3, [3, 7, 11, 19, 23], 0, 807576, [dE229, dE225, dE224]⟩,
  ⟨3, [11, 17, 19], 1, 824296, [dE232, dE224]⟩,
  ⟨2, [3, 7, 11], 2, 830676, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 11, 19, 23], 1, 836418, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 11, 13, 17], 1, 845988, [dE175, dE182, dE167, dE166]⟩,
  ⟨0, [7, 13, 17, 19], 1, 852397, [dE20, dE42, dE4, dE16, dE29]⟩,
  ⟨3, [3, 7, 13, 17, 23], 0, 853944, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 17], 2, 855848, [dE228, dE224]⟩,
  ⟨2, [17, 19, 23], 1, 861764, [dE191, dE202, dE214, dE166]⟩,
  ⟨1, [13], 3, 864838, [dE107, dE91]⟩,
  ⟨1, [3, 7, 23], 2, 868434, [dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 17, 19], 2, 871131, [dE30, dE48, dE1]⟩,
  ⟨0, [7, 11, 17, 23], 1, 873103, [dE12, dE4, dE29]⟩,
  ⟨1, [7, 11, 13, 19, 23], 0, 874874, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 13, 17, 23], 1, 884442, [dE108, dE92, dE91]⟩,
  ⟨2, [13, 19], 2, 888212, [dE181, dE166]⟩,
  ⟨0, [7, 11, 13], 2, 899899, [dE12, dE4, dE16]⟩,
  ⟨2, [11, 23], 2, 909788, [dE174, dE214, dE166]⟩,
  ⟨3, [3, 7, 11, 17], 1, 911064, [dE229, dE225, dE224]⟩,
  ⟨2, [7], 3, 931364, [dE170, dE166]⟩]
def strsAny15 : List StrE := [
  ⟨2, [3, 11, 13, 19], 1, 945516, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [3, 7, 17, 23], 1, 952476, [dE171, dE167, dE166]⟩,
  ⟨3, [3, 7, 13, 19, 23], 0, 954408, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 19], 2, 956536, [dE228, dE224]⟩,
  ⟨0, [3, 7, 11, 13, 17, 19], 0, 969969, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [13, 17, 19], 1, 974168, [dE252, dE238, dE245, dE224]⟩,
  ⟨0, [7, 11, 19, 23], 1, 975821, [dE12, dE4]⟩,
  ⟨2, [3, 11, 17, 19, 23], 0, 980628, [dE175, dE167, dE166]⟩,
  ⟨2, [3, 7, 13], 2, 981708, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [7, 11, 13, 17], 1, 986986, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 13, 19, 23], 1, 988494, [dE108, dE92, dE91]⟩,
  ⟨3, [11, 17, 23], 1, 997832, [dE232, dE224]⟩,
  ⟨1, [3, 11, 17], 2, 1008678, [dE100, dE92, dE91]⟩,
  ⟨3, [3, 7, 11, 19], 1, 1018248, [dE229, dE225, dE224]⟩,
  ⟨3, [11, 13], 2, 1028456, [dE244, dE232, dE224]⟩,
  ⟨0, [7, 13, 17, 23], 1, 1031849, [dE20, dE42, dE4, dE16, dE29]⟩,
  ⟨0, [3, 17, 23], 2, 1054527, [dE30, dE1]⟩,
  ⟨0, [11, 13, 17, 19, 23], 0, 1062347, [dE24, dE37, dE55, dE42, dE8, dE16, dE29]⟩,
  ⟨2, [3, 7, 19, 23], 1, 1064532, [dE171, dE167, dE166]⟩,
  ⟨2, [13, 23], 2, 1075204, [dE181, dE214, dE166]⟩,
  ⟨3, [3, 7, 13, 17], 1, 1076712, [dE229, dE225, dE224]⟩,
  ⟨0, [3, 11], 3, 1097679, [dE9, dE1]⟩,
  ⟨1, [7, 11, 13, 19], 1, 1103102, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 13, 17, 19], 0, 1108536, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [11, 19, 23], 1, 1115224, [dE232, dE224]⟩,
  ⟨1, [3, 11, 19], 2, 1127346, [dE100, dE92, dE91]⟩,
  ⟨1, [17], 3, 1130942, [dE119, dE91]⟩,
  ⟨1, [7, 11, 17, 19, 23], 0, 1144066, [dE103, dE95, dE91]⟩,
  ⟨2, [3, 11, 13, 23], 1, 1144572, [dE175, dE182, dE167, dE166]⟩,
  ⟨0, [7, 13, 19, 23], 1, 1153243, [dE20, dE4, dE16]⟩,
  ⟨3, [7, 23], 2, 1157912, [dE228, dE224]⟩,
  ⟨2, [3, 13, 17, 19, 23], 0, 1158924, [dE182, dE167, dE166]⟩,
  ⟨2, [17, 19], 2, 1161508, [dE191, dE202, dE166]⟩,
  ⟨0, [3, 7, 11, 13, 17, 23], 0, 1174173, [dE13, dE5, dE9, dE1]⟩,
  ⟨0, [7, 11, 17], 2, 1176791, [dE12, dE4, dE29]⟩,
  ⟨0, [3, 19, 23], 2, 1178589, [dE48, dE1]⟩,
  ⟨3, [13, 17, 23], 1, 1179256, [dE252, dE238, dE245, dE224]⟩,
  ⟨1, [3, 13, 17], 2, 1192074, [dE108, dE92, dE91]⟩,
  ⟨3, [3, 7, 13, 19], 1, 1203384, [dE229, dE225, dE224]⟩,
  ⟨3, [3, 7, 11, 23], 1, 1232616, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 11, 17, 19], 1, 1236444, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 7, 17, 19, 23], 0, 1248072, [dE229, dE225, dE224]⟩,
  ⟨1, [19], 3, 1263994, [dE133, dE91]⟩,
  ⟨2, [3, 7, 17], 2, 1283772, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 17, 19, 23], 1, 1292646, [dE120, dE134, dE92, dE91]⟩,
  ⟨2, [7, 11, 13, 17, 19], 0, 1293292, [dE178, dE170, dE166]⟩,
  ⟨0, [3, 13], 3, 1297257, [dE17, dE1]⟩,
  ⟨0, [3, 7, 11, 13, 19, 23], 0, 1312311, [dE13, dE5, dE9, dE1]⟩,
  ⟨0, [7, 11, 19], 2, 1315237, [dE12, dE4]⟩,
  ⟨3, [13, 19, 23], 1, 1317992, [dE259, dE238, dE253, dE261, dE224]⟩,
  ⟨1, [3, 13, 19], 2, 1332318, [dE108, dE92, dE91]⟩,
  ⟨1, [7, 11, 13, 23], 1, 1335334, [dE103, dE95, dE91]⟩,
  ⟨0, [11, 13, 17, 19], 1, 1339481, [dE24, dE37, dE55, dE42, dE8, dE16, dE29]⟩,
  ⟨3, [3, 11, 13, 17, 23], 0, 1341912, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [11, 17], 2, 1344904, [dE232, dE224]⟩,
  ⟨1, [7, 13, 17, 19, 23], 0, 1352078, [dE111, dE95, dE91]⟩,
  ⟨0, [], 4, 1363783, []⟩,
  ⟨1, [3, 11, 23], 2, 1364682, [dE100, dE92, dE91]⟩,
  ⟨0, [7, 13, 17], 2, 1390753, [dE20, dE42, dE4, dE16, dE29]⟩,
  ⟨1, [3, 7], 3, 1397046, [dE96, dE92, dE95, dE91]⟩]
def strsAny16 : List StrE := [
  ⟨2, [17, 23], 2, 1406036, [dE191, dE214, dE166]⟩,
  ⟨2, [3, 7, 19], 2, 1434804, [dE171, dE167, dE166]⟩,
  ⟨1, [7, 11, 17, 19], 1, 1442518, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 7, 13, 23], 1, 1456728, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 13, 17, 19], 1, 1461252, [dE182, dE167, dE166]⟩,
  ⟨2, [11], 3, 1463572, [dE174, dE166]⟩,
  ⟨0, [3, 7, 11, 13, 17], 1, 1480479, [dE13, dE5, dE9, dE1]⟩,
  ⟨2, [3, 11, 17, 23], 1, 1496748, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 11, 13, 19, 23], 0, 1499784, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [11, 19], 2, 1503128, [dE232, dE224]⟩,
  ⟨0, [7, 17, 19, 23], 1, 1508087, [dE4, dE29]⟩,
  ⟨1, [23], 3, 1530098, [dE149, dE91]⟩,
  ⟨2, [3, 11, 13], 2, 1542684, [dE175, dE182, dE167, dE166]⟩,
  ⟨0, [7, 13, 19], 2, 1554371, [dE20, dE4, dE16]⟩,
  ⟨2, [7, 11, 13, 17, 23], 0, 1565564, [dE178, dE170, dE166]⟩,
  ⟨2, [19, 23], 2, 1571452, [dE202, dE214, dE166]⟩,
  ⟨3, [3, 7, 17, 19], 1, 1573656, [dE229, dE225, dE224]⟩,
  ⟨3, [13, 17], 2, 1589432, [dE252, dE238, dE245, dE224]⟩,
  ⟨0, [7, 11, 23], 2, 1592129, [dE12, dE4]⟩,
  ⟨1, [3, 13, 23], 2, 1612806, [dE108, dE92, dE91]⟩,
  ⟨0, [11, 13, 17, 23], 1, 1621477, [dE24, dE37, dE42, dE8, dE16, dE29]⟩,
  ⟨0, [3, 7, 11, 13, 19], 1, 1654653, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [3, 7, 11], 2, 1661352, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 11, 19, 23], 1, 1672836, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 11, 13, 17], 1, 1691976, [dE233, dE239, dE225, dE224]⟩,
  ⟨0, [3, 17], 3, 1696413, [dE30, dE1]⟩,
  ⟨1, [7, 13, 17, 19], 1, 1704794, [dE111, dE95, dE91]⟩,
  ⟨0, [3, 7, 11, 17, 19, 23], 0, 1716099, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [17, 19, 23], 1, 1723528, [dE245, dE224]⟩,
  ⟨2, [13], 3, 1729676, [dE181, dE166]⟩,
  ⟨2, [3, 7, 23], 2, 1736868, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 17, 19], 2, 1742262, [dE120, dE134, dE92, dE91]⟩,
  ⟨1, [7, 11, 17, 23], 1, 1746206, [dE103, dE95, dE91]⟩,
  ⟨2, [7, 11, 13, 19, 23], 0, 1749748, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 13, 17, 23], 1, 1768884, [dE182, dE167, dE166]⟩,
  ⟨3, [13, 19], 2, 1776424, [dE259, dE238, dE253, dE224]⟩,
  ⟨1, [7, 11, 13], 2, 1799798, [dE103, dE95, dE91]⟩,
  ⟨0, [11, 13, 19, 23], 1, 1812239, [dE24, dE55, dE8, dE16]⟩,
  ⟨3, [11, 23], 2, 1819576, [dE232, dE224]⟩,
  ⟨3, [7], 3, 1862728, [dE228, dE224]⟩,
  ⟨0, [7, 13, 23], 2, 1881607, [dE20, dE4, dE16]⟩,
  ⟨3, [3, 11, 13, 19], 1, 1891032, [dE233, dE239, dE225, dE224]⟩,
  ⟨0, [3, 19], 3, 1895991, [dE48, dE1]⟩,
  ⟨3, [3, 7, 17, 23], 1, 1904952, [dE229, dE225, dE224]⟩,
  ⟨1, [3, 7, 11, 13, 17, 19], 0, 1939938, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11, 19, 23], 1, 1951642, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 17, 19, 23], 0, 1961256, [dE233, dE225, dE224]⟩,
  ⟨3, [3, 7, 13], 2, 1963416, [dE229, dE225, dE224]⟩,
  ⟨2, [7, 11, 13, 17], 1, 1973972, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 13, 19, 23], 1, 1976988, [dE182, dE167, dE166]⟩,
  ⟨0, [3, 7, 11, 13, 23], 1, 2003001, [dE13, dE5, dE9, dE1]⟩,
  ⟨2, [3, 11, 17], 2, 2017356, [dE175, dE167, dE166]⟩,
  ⟨0, [3, 7, 13, 17, 19, 23], 0, 2028117, [dE5, dE1]⟩,
  ⟨0, [7, 17, 19], 2, 2032639, [dE4, dE29]⟩,
  ⟨1, [7, 13, 17, 23], 1, 2063698, [dE111, dE95, dE91]⟩,
  ⟨1, [3, 17, 23], 2, 2109054, [dE120, dE92, dE91]⟩,
  ⟨1, [11, 13, 17, 19, 23], 0, 2124694, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [3, 7, 19, 23], 1, 2129064, [dE229, dE225, dE224]⟩,
  ⟨3, [13, 23], 2, 2150408, [dE238, dE261, dE224]⟩,
  ⟨0, [3, 7, 11, 17, 19], 1, 2163777, [dE13, dE5, dE9, dE1]⟩]
def strsAny17 : List StrE := [
  ⟨0, [11, 13, 17], 2, 2185469, [dE24, dE37, dE42, dE8, dE16, dE29]⟩,
  ⟨1, [3, 11], 3, 2195358, [dE100, dE92, dE91]⟩,
  ⟨2, [7, 11, 13, 19], 1, 2206204, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 11, 19], 2, 2254692, [dE175, dE167, dE166]⟩,
  ⟨2, [17], 3, 2261884, [dE191, dE166]⟩,
  ⟨2, [7, 11, 17, 19, 23], 0, 2288132, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 11, 13, 23], 1, 2289144, [dE233, dE239, dE225, dE224]⟩,
  ⟨0, [3, 23], 3, 2295147, [dE1]⟩,
  ⟨1, [7, 13, 19, 23], 1, 2306486, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 13, 17, 19, 23], 0, 2317848, [dE239, dE225, dE224]⟩,
  ⟨3, [17, 19], 2, 2323016, [dE245, dE224]⟩,
  ⟨1, [3, 7, 11, 13, 17, 23], 0, 2348346, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11, 17], 2, 2353582, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 19, 23], 2, 2357178, [dE134, dE92, dE91]⟩,
  ⟨0, [11, 17, 19, 23], 1, 2369851, [dE37, dE55, dE8, dE29]⟩,
  ⟨2, [3, 13, 17], 2, 2384148, [dE182, dE167, dE166]⟩,
  ⟨0, [11, 13, 19], 2, 2442583, [dE24, dE55, dE8, dE16]⟩,
  ⟨0, [7, 17, 23], 2, 2460563, [dE4, dE29]⟩,
  ⟨3, [3, 11, 17, 19], 1, 2472888, [dE233, dE225, dE224]⟩,
  ⟨2, [19], 3, 2527988, [dE202, dE166]⟩,
  ⟨0, [3, 7, 13, 17, 19], 1, 2557191, [dE5, dE1]⟩,
  ⟨0, [7, 11], 3, 2561251, [dE12, dE4]⟩,
  ⟨3, [3, 7, 17], 2, 2567544, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 17, 19, 23], 1, 2585292, [dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 17, 19], 0, 2586584, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨1, [3, 13], 3, 2594514, [dE108, dE92, dE91]⟩,
  ⟨0, [3, 7, 11, 17, 23], 1, 2619309, [dE13, dE5, dE9, dE1]⟩,
  ⟨1, [3, 7, 11, 13, 19, 23], 0, 2624622, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11, 19], 2, 2630474, [dE103, dE95, dE91]⟩,
  ⟨2, [3, 13, 19], 2, 2664636, [dE182, dE167, dE166]⟩,
  ⟨2, [7, 11, 13, 23], 1, 2670668, [dE178, dE170, dE166]⟩,
  ⟨1, [11, 13, 17, 19], 1, 2678962, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨0, [3, 7, 11, 13], 2, 2699697, [dE13, dE5, dE9, dE1]⟩,
  ⟨2, [7, 13, 17, 19, 23], 0, 2704156, [dE170, dE166]⟩,
  ⟨1, [], 4, 2727566, [dE91]⟩,
  ⟨2, [3, 11, 23], 2, 2729364, [dE175, dE167, dE166]⟩,
  ⟨0, [7, 19, 23], 2, 2750041, [dE4]⟩,
  ⟨1, [7, 13, 17], 2, 2781506, [dE111, dE95, dE91]⟩,
  ⟨2, [3, 7], 3, 2794092, [dE171, dE167, dE166]⟩,
  ⟨0, [13, 17, 19, 23], 1, 2800733, [dE42, dE16, dE29]⟩,
  ⟨3, [17, 23], 2, 2812072, [dE245, dE224]⟩,
  ⟨3, [3, 7, 19], 2, 2869608, [dE229, dE225, dE224]⟩,
  ⟨2, [7, 11, 17, 19], 1, 2885036, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 13, 17, 19], 1, 2922504, [dE239, dE225, dE224]⟩,
  ⟨3, [11], 3, 2927144, [dE232, dE224]⟩,
  ⟨0, [3, 7, 11, 19, 23], 1, 2927463, [dE13, dE5, dE9, dE1]⟩,
  ⟨0, [11, 13, 23], 2, 2956811, [dE24, dE76, dE8, dE16]⟩,
  ⟨1, [3, 7, 11, 13, 17], 1, 2960958, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 11, 17, 23], 1, 2993496, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 17, 19, 23], 1, 3016174, [dE95, dE91]⟩,
  ⟨0, [7, 13], 3, 3026933, [dE20, dE4, dE16]⟩,
  ⟨2, [23], 3, 3060196, [dE214, dE166]⟩,
  ⟨3, [3, 11, 13], 2, 3085368, [dE233, dE239, dE225, dE224]⟩,
  ⟨0, [3, 7, 13, 17, 23], 1, 3095547, [dE5, dE1]⟩,
  ⟨1, [7, 13, 19], 2, 3108742, [dE111, dE95, dE91]⟩,
  ⟨3, [7, 11, 13, 17, 23], 0, 3131128, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨3, [19, 23], 2, 3142904, [dE253, dE261, dE224]⟩,
  ⟨1, [7, 11, 23], 2, 3184258, [dE103, dE95, dE91]⟩,
  ⟨0, [3, 11, 13, 17, 19, 23], 0, 3187041, [dE9, dE1]⟩,
  ⟨0, [11, 17, 19], 2, 3194147, [dE37, dE55, dE8, dE29]⟩]
def strsAny18 : List StrE := [
  ⟨2, [3, 13, 23], 2, 3225612, [dE182, dE167, dE166]⟩,
  ⟨1, [11, 13, 17, 23], 1, 3242954, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨1, [3, 7, 11, 13, 19], 1, 3309306, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 11, 19, 23], 1, 3345672, [dE233, dE225, dE224]⟩,
  ⟨1, [3, 17], 3, 3392826, [dE120, dE92, dE91]⟩,
  ⟨2, [7, 13, 17, 19], 1, 3409588, [dE170, dE166]⟩,
  ⟨1, [3, 7, 11, 17, 19, 23], 0, 3432198, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [13], 3, 3459352, [dE238, dE224]⟩,
  ⟨0, [3, 7, 13, 19, 23], 1, 3459729, [dE5, dE1]⟩,
  ⟨3, [3, 7, 23], 2, 3473736, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 17, 19], 2, 3484524, [dE167, dE166]⟩,
  ⟨2, [7, 11, 17, 23], 1, 3492412, [dE178, dE170, dE166]⟩,
  ⟨3, [7, 11, 13, 19, 23], 0, 3499496, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨0, [3, 7, 11, 17], 2, 3530373, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [3, 13, 17, 23], 1, 3537768, [dE239, dE225, dE224]⟩,
  ⟨2, [7, 11, 13], 2, 3599596, [dE178, dE170, dE166]⟩,
  ⟨1, [11, 13, 19, 23], 1, 3624478, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨1, [7, 13, 23], 2, 3763214, [dE111, dE95, dE91]⟩,
  ⟨0, [13, 17, 19], 2, 3774901, [dE42, dE16, dE29]⟩,
  ⟨1, [3, 19], 3, 3791982, [dE134, dE92, dE91]⟩,
  ⟨0, [11, 17, 23], 2, 3866599, [dE37, dE8, dE29]⟩,
  ⟨2, [3, 7, 11, 13, 17, 19], 0, 3879876, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 11, 19, 23], 1, 3903284, [dE178, dE170, dE166]⟩,
  ⟨0, [3, 7, 11, 19], 2, 3945711, [dE13, dE5, dE9, dE1]⟩,
  ⟨3, [7, 11, 13, 17], 1, 3947944, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨3, [3, 13, 19, 23], 1, 3953976, [dE239, dE225, dE224]⟩,
  ⟨0, [7, 17], 3, 3958297, [dE4, dE29]⟩,
  ⟨1, [3, 7, 11, 13, 23], 1, 4006002, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨0, [3, 11, 13, 17, 19], 1, 4018443, [dE9, dE1]⟩,
  ⟨3, [3, 11, 17], 2, 4034712, [dE233, dE225, dE224]⟩,
  ⟨1, [3, 7, 13, 17, 19, 23], 0, 4056234, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 17, 19], 2, 4065278, [dE95, dE91]⟩,
  ⟨0, [3], 4, 4091349, [dE1]⟩,
  ⟨2, [7, 13, 17, 23], 1, 4127396, [dE170, dE166]⟩,
  ⟨0, [3, 7, 13, 17], 2, 4172259, [dE5, dE1]⟩,
  ⟨2, [3, 17, 23], 2, 4218108, [dE167, dE166]⟩,
  ⟨2, [11, 13, 17, 19, 23], 0, 4249388, [dE174, dE181, dE214, dE166]⟩,
  ⟨0, [11, 19, 23], 2, 4321493, [dE55, dE8]⟩,
  ⟨1, [3, 7, 11, 17, 19], 1, 4327554, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [11, 13, 17], 2, 4370938, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨2, [3, 11], 3, 4390716, [dE175, dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 19], 1, 4412408, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨0, [7, 19], 3, 4423979, [dE4]⟩,
  ⟨3, [3, 11, 19], 2, 4509384, [dE233, dE225, dE224]⟩,
  ⟨3, [17], 3, 4523768, [dE245, dE224]⟩,
  ⟨0, [3, 7, 17, 19, 23], 1, 4524261, [dE5, dE1]⟩,
  ⟨0, [13, 17, 23], 2, 4569617, [dE42, dE16, dE29]⟩,
  ⟨3, [7, 11, 17, 19, 23], 0, 4576264, [dE236, dE228, dE232, dE224]⟩,
  ⟨1, [3, 23], 3, 4590294, [dE92, dE91]⟩,
  ⟨2, [7, 13, 19, 23], 1, 4612972, [dE170, dE166]⟩,
  ⟨0, [3, 7, 13, 19], 2, 4663113, [dE5, dE1]⟩,
  ⟨2, [3, 7, 11, 13, 17, 23], 0, 4696692, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 11, 17], 2, 4707164, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 19, 23], 2, 4714356, [dE167, dE166]⟩,
  ⟨1, [11, 17, 19, 23], 1, 4739702, [dE99, dE119, dE91]⟩,
  ⟨0, [11, 13], 3, 4756609, [dE24, dE8, dE16]⟩,
  ⟨3, [3, 13, 17], 2, 4768296, [dE239, dE225, dE224]⟩,
  ⟨0, [3, 7, 11, 23], 2, 4776387, [dE13, dE5, dE9, dE1]⟩,
  ⟨0, [3, 11, 13, 17, 23], 1, 4864431, [dE9, dE1]⟩,
  ⟨1, [11, 13, 19], 2, 4885166, [dE115, dE99, dE107, dE91]⟩]
def strsAny19 : List StrE := [
  ⟨1, [7, 17, 23], 2, 4921126, [dE95, dE91]⟩,
  ⟨3, [19], 3, 5055976, [dE253, dE224]⟩,
  ⟨0, [13, 19, 23], 2, 5107219, [dE16]⟩,
  ⟨1, [3, 7, 13, 17, 19], 1, 5114382, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11], 3, 5122502, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 17, 19, 23], 1, 5170584, [dE225, dE224]⟩,
  ⟨2, [3, 13], 3, 5189028, [dE182, dE167, dE166]⟩,
  ⟨1, [3, 7, 11, 17, 23], 1, 5238618, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 11, 13, 19, 23], 0, 5249244, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 11, 19], 2, 5260948, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 13, 19], 2, 5329272, [dE239, dE225, dE224]⟩,
  ⟨3, [7, 11, 13, 23], 1, 5341336, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨0, [7, 23], 3, 5355343, [dE4]⟩,
  ⟨2, [11, 13, 17, 19], 1, 5357924, [dE174, dE181, dE166]⟩,
  ⟨1, [3, 7, 11, 13], 2, 5399394, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 13, 17, 19, 23], 0, 5408312, [dE242, dE228, dE224]⟩,
  ⟨0, [3, 11, 13, 19, 23], 1, 5436717, [dE9, dE1]⟩,
  ⟨2, [], 4, 5455132, [dE166]⟩,
  ⟨3, [3, 11, 23], 2, 5458728, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 19, 23], 2, 5500082, [dE95, dE91]⟩,
  ⟨2, [7, 13, 17], 2, 5563012, [dE170, dE166]⟩,
  ⟨3, [3, 7], 3, 5588184, [dE229, dE225, dE224]⟩,
  ⟨1, [13, 17, 19, 23], 1, 5601466, [dE107, dE119, dE91]⟩,
  ⟨0, [3, 7, 13, 23], 2, 5644821, [dE5, dE1]⟩,
  ⟨3, [7, 11, 17, 19], 1, 5770072, [dE236, dE228, dE232, dE224]⟩,
  ⟨1, [3, 7, 11, 19, 23], 1, 5854926, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [11, 13, 23], 2, 5913622, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨2, [3, 7, 11, 13, 17], 1, 5921916, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 17, 19, 23], 1, 6032348, [dE170, dE166]⟩,
  ⟨1, [7, 13], 3, 6053866, [dE111, dE95, dE91]⟩,
  ⟨0, [3, 7, 17, 19], 2, 6097917, [dE5, dE1]⟩,
  ⟨3, [23], 3, 6120392, [dE261, dE224]⟩,
  ⟨1, [3, 7, 13, 17, 23], 1, 6191094, [dE96, dE92, dE95, dE91]⟩]
def strsAny : List StrE :=
  strsAny0 ++ (strsAny1 ++ (strsAny2 ++ (strsAny3 ++ (strsAny4 ++ (strsAny5 ++ (strsAny6 ++ (strsAny7 ++ (strsAny8 ++ (strsAny9 ++ (strsAny10 ++ (strsAny11 ++ (strsAny12 ++ (strsAny13 ++ (strsAny14 ++ (strsAny15 ++ (strsAny16 ++ (strsAny17 ++ (strsAny18 ++ (strsAny19)))))))))))))))))))
def strsEven0 : List StrE := [
  ⟨1, [], 0, 2, [dE91]⟩,
  ⟨2, [], 0, 4, [dE166]⟩,
  ⟨1, [3], 0, 6, [dE92, dE91]⟩,
  ⟨3, [], 0, 8, [dE224]⟩,
  ⟨1, [5], 0, 10, [dE93, dE91]⟩,
  ⟨2, [3], 0, 12, [dE167, dE166]⟩,
  ⟨1, [7], 0, 14, [dE95, dE91]⟩,
  ⟨2, [5], 0, 20, [dE168, dE166]⟩,
  ⟨1, [11], 0, 22, [dE99, dE91]⟩,
  ⟨3, [3], 0, 24, [dE225, dE224]⟩,
  ⟨1, [13], 0, 26, [dE107, dE91]⟩,
  ⟨2, [7], 0, 28, [dE170, dE166]⟩,
  ⟨1, [3, 5], 0, 30, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [17], 0, 34, [dE119, dE91]⟩,
  ⟨1, [19], 0, 38, [dE133, dE91]⟩,
  ⟨3, [5], 0, 40, [dE226, dE224]⟩,
  ⟨1, [3, 7], 0, 42, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [11], 0, 44, [dE174, dE166]⟩,
  ⟨1, [23], 0, 46, [dE149, dE91]⟩,
  ⟨2, [13], 0, 52, [dE181, dE166]⟩,
  ⟨3, [7], 0, 56, [dE228, dE224]⟩,
  ⟨1, [], 1, 58, [dE91]⟩,
  ⟨2, [3, 5], 0, 60, [dE169, dE167, dE166]⟩,
  ⟨1, [3, 11], 0, 66, [dE100, dE92, dE91]⟩,
  ⟨2, [17], 0, 68, [dE191, dE166]⟩,
  ⟨1, [5, 7], 0, 70, [dE97, dE93, dE95, dE91]⟩,
  ⟨2, [19], 0, 76, [dE202, dE166]⟩,
  ⟨1, [3, 13], 0, 78, [dE108, dE92, dE91]⟩,
  ⟨2, [3, 7], 0, 84, [dE171, dE167, dE166]⟩,
  ⟨3, [11], 0, 88, [dE232, dE224]⟩,
  ⟨2, [23], 0, 92, [dE214, dE166]⟩,
  ⟨1, [3, 17], 0, 102, [dE120, dE92, dE91]⟩,
  ⟨3, [13], 0, 104, [dE238, dE224]⟩,
  ⟨1, [5, 11], 0, 110, [dE101, dE93, dE91]⟩,
  ⟨1, [3, 19], 0, 114, [dE134, dE92, dE91]⟩,
  ⟨2, [], 1, 116, [dE166]⟩,
  ⟨3, [3, 5], 0, 120, [dE227, dE225, dE224]⟩,
  ⟨1, [5, 13], 0, 130, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 11], 0, 132, [dE175, dE167, dE166]⟩,
  ⟨3, [17], 0, 136, [dE245, dE224]⟩,
  ⟨1, [3, 23], 0, 138, [dE92, dE91]⟩,
  ⟨2, [5, 7], 0, 140, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [19], 0, 152, [dE253, dE224]⟩,
  ⟨1, [7, 11], 0, 154, [dE103, dE95, dE91]⟩,
  ⟨2, [3, 13], 0, 156, [dE182, dE167, dE166]⟩,
  ⟨3, [3, 7], 0, 168, [dE229, dE225, dE224]⟩,
  ⟨1, [5, 17], 0, 170, [dE121, dE93, dE91]⟩,
  ⟨1, [3], 1, 174, [dE92, dE91]⟩,
  ⟨1, [7, 13], 0, 182, [dE111, dE95, dE91]⟩,
  ⟨3, [23], 0, 184, [dE261, dE224]⟩,
  ⟨1, [5, 19], 0, 190, [dE93, dE91]⟩,
  ⟨2, [3, 17], 0, 204, [dE167, dE166]⟩,
  ⟨1, [3, 5, 7], 0, 210, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [5, 11], 0, 220, [dE176, dE168, dE166]⟩,
  ⟨2, [3, 19], 0, 228, [dE167, dE166]⟩,
  ⟨1, [5, 23], 0, 230, [dE93, dE91]⟩,
  ⟨3, [], 1, 232, [dE224]⟩,
  ⟨1, [7, 17], 0, 238, [dE95, dE91]⟩,
  ⟨2, [5, 13], 0, 260, [dE183, dE168, dE166]⟩,
  ⟨3, [3, 11], 0, 264, [dE233, dE225, dE224]⟩]
def strsEven1 : List StrE := [
  ⟨1, [7, 19], 0, 266, [dE95, dE91]⟩,
  ⟨2, [3, 23], 0, 276, [dE167, dE166]⟩,
  ⟨3, [5, 7], 0, 280, [dE230, dE226, dE224]⟩,
  ⟨1, [11, 13], 0, 286, [dE115, dE99, dE107, dE91]⟩,
  ⟨1, [5], 1, 290, [dE93, dE91]⟩,
  ⟨2, [7, 11], 0, 308, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 13], 0, 312, [dE239, dE225, dE224]⟩,
  ⟨1, [7, 23], 0, 322, [dE95, dE91]⟩,
  ⟨1, [3, 5, 11], 0, 330, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨2, [5, 17], 0, 340, [dE168, dE166]⟩,
  ⟨2, [3], 1, 348, [dE167, dE166]⟩,
  ⟨2, [7, 13], 0, 364, [dE170, dE166]⟩,
  ⟨1, [11, 17], 0, 374, [dE99, dE119, dE91]⟩,
  ⟨2, [5, 19], 0, 380, [dE168, dE166]⟩,
  ⟨1, [3, 5, 13], 0, 390, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [7], 1, 406, [dE95, dE91]⟩,
  ⟨3, [3, 17], 0, 408, [dE225, dE224]⟩,
  ⟨1, [11, 19], 0, 418, [dE99, dE91]⟩,
  ⟨2, [3, 5, 7], 0, 420, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [5, 11], 0, 440, [dE234, dE226, dE224]⟩,
  ⟨1, [13, 17], 0, 442, [dE107, dE119, dE91]⟩,
  ⟨3, [3, 19], 0, 456, [dE225, dE224]⟩,
  ⟨2, [5, 23], 0, 460, [dE168, dE166]⟩,
  ⟨1, [3, 7, 11], 0, 462, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [7, 17], 0, 476, [dE170, dE166]⟩,
  ⟨1, [13, 19], 0, 494, [dE107, dE91]⟩,
  ⟨1, [11, 23], 0, 506, [dE99, dE149, dE91]⟩,
  ⟨1, [3, 5, 17], 0, 510, [dE94, dE92, dE93, dE91]⟩,
  ⟨3, [5, 13], 0, 520, [dE226, dE224]⟩,
  ⟨2, [7, 19], 0, 532, [dE170, dE166]⟩,
  ⟨1, [3, 7, 13], 0, 546, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 23], 0, 552, [dE225, dE224]⟩,
  ⟨1, [3, 5, 19], 0, 570, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [11, 13], 0, 572, [dE174, dE181, dE166]⟩,
  ⟨2, [5], 1, 580, [dE168, dE166]⟩,
  ⟨1, [13, 23], 0, 598, [dE107, dE149, dE91]⟩,
  ⟨3, [7, 11], 0, 616, [dE236, dE228, dE232, dE224]⟩,
  ⟨1, [11], 1, 638, [dE99, dE91]⟩,
  ⟨2, [7, 23], 0, 644, [dE170, dE166]⟩,
  ⟨1, [17, 19], 0, 646, [dE119, dE91]⟩,
  ⟨2, [3, 5, 11], 0, 660, [dE169, dE167, dE166]⟩,
  ⟨3, [5, 17], 0, 680, [dE226, dE224]⟩,
  ⟨1, [3, 5, 23], 0, 690, [dE94, dE92, dE93, dE91]⟩,
  ⟨3, [3], 1, 696, [dE225, dE224]⟩,
  ⟨1, [3, 7, 17], 0, 714, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 13], 0, 728, [dE242, dE228, dE224]⟩,
  ⟨2, [11, 17], 0, 748, [dE174, dE166]⟩,
  ⟨1, [13], 1, 754, [dE107, dE91]⟩,
  ⟨3, [5, 19], 0, 760, [dE226, dE224]⟩,
  ⟨1, [5, 7, 11], 0, 770, [dE105, dE93, dE95, dE91]⟩,
  ⟨2, [3, 5, 13], 0, 780, [dE169, dE167, dE166]⟩,
  ⟨1, [17, 23], 0, 782, [dE119, dE91]⟩,
  ⟨1, [3, 7, 19], 0, 798, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [7], 1, 812, [dE170, dE166]⟩,
  ⟨2, [11, 19], 0, 836, [dE174, dE166]⟩,
  ⟨3, [3, 5, 7], 0, 840, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [3, 11, 13], 0, 858, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 5], 1, 870, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [19, 23], 0, 874, [dE133, dE149, dE91]⟩,
  ⟨2, [13, 17], 0, 884, [dE181, dE166]⟩]
def strsEven2 : List StrE := [
  ⟨1, [5, 7, 13], 0, 910, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [5, 23], 0, 920, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11], 0, 924, [dE171, dE167, dE166]⟩,
  ⟨3, [7, 17], 0, 952, [dE228, dE224]⟩,
  ⟨1, [3, 7, 23], 0, 966, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [17], 1, 986, [dE119, dE91]⟩,
  ⟨2, [13, 19], 0, 988, [dE181, dE166]⟩,
  ⟨2, [11, 23], 0, 1012, [dE174, dE214, dE166]⟩,
  ⟨2, [3, 5, 17], 0, 1020, [dE169, dE167, dE166]⟩,
  ⟨3, [7, 19], 0, 1064, [dE228, dE224]⟩,
  ⟨2, [3, 7, 13], 0, 1092, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [19], 1, 1102, [dE133, dE91]⟩,
  ⟨1, [3, 11, 17], 0, 1122, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 5, 19], 0, 1140, [dE169, dE167, dE166]⟩,
  ⟨3, [11, 13], 0, 1144, [dE244, dE232, dE224]⟩,
  ⟨3, [5], 1, 1160, [dE226, dE224]⟩,
  ⟨1, [5, 7, 17], 0, 1190, [dE97, dE121, dE93, dE95, dE91]⟩,
  ⟨2, [13, 23], 0, 1196, [dE181, dE214, dE166]⟩,
  ⟨1, [3, 7], 1, 1218, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 11, 19], 0, 1254, [dE100, dE92, dE91]⟩,
  ⟨2, [11], 1, 1276, [dE174, dE166]⟩,
  ⟨3, [7, 23], 0, 1288, [dE228, dE224]⟩,
  ⟨2, [17, 19], 0, 1292, [dE191, dE202, dE166]⟩,
  ⟨3, [3, 5, 11], 0, 1320, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 13, 17], 0, 1326, [dE108, dE92, dE91]⟩,
  ⟨1, [5, 7, 19], 0, 1330, [dE97, dE93, dE95, dE91]⟩,
  ⟨1, [23], 1, 1334, [dE149, dE91]⟩,
  ⟨2, [3, 5, 23], 0, 1380, [dE169, dE167, dE166]⟩,
  ⟨2, [3, 7, 17], 0, 1428, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 11, 13], 0, 1430, [dE101, dE109, dE93, dE91]⟩,
  ⟨1, [3, 13, 19], 0, 1482, [dE108, dE92, dE91]⟩,
  ⟨3, [11, 17], 0, 1496, [dE232, dE224]⟩,
  ⟨2, [13], 1, 1508, [dE181, dE166]⟩,
  ⟨1, [3, 11, 23], 0, 1518, [dE100, dE92, dE91]⟩,
  ⟨2, [5, 7, 11], 0, 1540, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [3, 5, 13], 0, 1560, [dE227, dE225, dE224]⟩,
  ⟨2, [17, 23], 0, 1564, [dE191, dE214, dE166]⟩,
  ⟨2, [3, 7, 19], 0, 1596, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 7, 23], 0, 1610, [dE97, dE93, dE95, dE91]⟩,
  ⟨3, [7], 1, 1624, [dE228, dE224]⟩,
  ⟨3, [11, 19], 0, 1672, [dE232, dE224]⟩,
  ⟨2, [3, 11, 13], 0, 1716, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [3, 5], 1, 1740, [dE169, dE167, dE166]⟩,
  ⟨2, [19, 23], 0, 1748, [dE202, dE214, dE166]⟩,
  ⟨3, [13, 17], 0, 1768, [dE252, dE238, dE245, dE224]⟩,
  ⟨1, [3, 13, 23], 0, 1794, [dE108, dE92, dE91]⟩,
  ⟨1, [], 2, 1798, [dE91]⟩,
  ⟨2, [5, 7, 13], 0, 1820, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [3, 7, 11], 0, 1848, [dE229, dE225, dE224]⟩,
  ⟨1, [5, 11, 17], 0, 1870, [dE101, dE93, dE91]⟩,
  ⟨1, [3, 11], 1, 1914, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 7, 23], 0, 1932, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 17, 19], 0, 1938, [dE120, dE134, dE92, dE91]⟩,
  ⟨2, [17], 1, 1972, [dE191, dE166]⟩,
  ⟨3, [13, 19], 0, 1976, [dE259, dE238, dE253, dE224]⟩,
  ⟨1, [7, 11, 13], 0, 2002, [dE103, dE95, dE91]⟩,
  ⟨3, [11, 23], 0, 2024, [dE232, dE224]⟩,
  ⟨1, [5, 7], 1, 2030, [dE97, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 17], 0, 2040, [dE227, dE225, dE224]⟩,
  ⟨1, [5, 11, 19], 0, 2090, [dE101, dE93, dE91]⟩]
def strsEven3 : List StrE := [
  ⟨3, [3, 7, 13], 0, 2184, [dE229, dE225, dE224]⟩,
  ⟨2, [19], 1, 2204, [dE202, dE166]⟩,
  ⟨1, [5, 13, 17], 0, 2210, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 11, 17], 0, 2244, [dE175, dE167, dE166]⟩,
  ⟨1, [3, 13], 1, 2262, [dE108, dE92, dE91]⟩,
  ⟨3, [3, 5, 19], 0, 2280, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 5, 7, 11], 0, 2310, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [3, 17, 23], 0, 2346, [dE120, dE92, dE91]⟩,
  ⟨2, [5, 7, 17], 0, 2380, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [13, 23], 0, 2392, [dE238, dE261, dE224]⟩,
  ⟨2, [3, 7], 1, 2436, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 13, 19], 0, 2470, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 11, 19], 0, 2508, [dE175, dE167, dE166]⟩,
  ⟨1, [5, 11, 23], 0, 2530, [dE101, dE93, dE91]⟩,
  ⟨3, [11], 1, 2552, [dE232, dE224]⟩,
  ⟨3, [17, 19], 0, 2584, [dE245, dE224]⟩,
  ⟨1, [7, 11, 17], 0, 2618, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 19, 23], 0, 2622, [dE134, dE92, dE91]⟩,
  ⟨2, [3, 13, 17], 0, 2652, [dE182, dE167, dE166]⟩,
  ⟨2, [5, 7, 19], 0, 2660, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [23], 1, 2668, [dE214, dE166]⟩,
  ⟨1, [3, 5, 7, 13], 0, 2730, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 23], 0, 2760, [dE227, dE225, dE224]⟩,
  ⟨3, [3, 7, 17], 0, 2856, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 11, 13], 0, 2860, [dE176, dE168, dE166]⟩,
  ⟨1, [7, 11, 19], 0, 2926, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 17], 1, 2958, [dE120, dE92, dE91]⟩,
  ⟨2, [3, 13, 19], 0, 2964, [dE182, dE167, dE166]⟩,
  ⟨1, [5, 13, 23], 0, 2990, [dE109, dE93, dE91]⟩,
  ⟨3, [13], 1, 3016, [dE238, dE224]⟩,
  ⟨2, [3, 11, 23], 0, 3036, [dE175, dE167, dE166]⟩,
  ⟨3, [5, 7, 11], 0, 3080, [dE230, dE226, dE224]⟩,
  ⟨1, [7, 13, 17], 0, 3094, [dE111, dE95, dE91]⟩,
  ⟨3, [17, 23], 0, 3128, [dE245, dE224]⟩,
  ⟨1, [5, 11], 1, 3190, [dE101, dE93, dE91]⟩,
  ⟨3, [3, 7, 19], 0, 3192, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 7, 23], 0, 3220, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [5, 17, 19], 0, 3230, [dE121, dE93, dE91]⟩,
  ⟨1, [3, 19], 1, 3306, [dE134, dE92, dE91]⟩,
  ⟨3, [3, 11, 13], 0, 3432, [dE233, dE239, dE225, dE224]⟩,
  ⟨1, [7, 13, 19], 0, 3458, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 5], 1, 3480, [dE227, dE225, dE224]⟩,
  ⟨3, [19, 23], 0, 3496, [dE253, dE261, dE224]⟩,
  ⟨1, [7, 11, 23], 0, 3542, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 5, 7, 17], 0, 3570, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 13, 23], 0, 3588, [dE182, dE167, dE166]⟩,
  ⟨2, [], 2, 3596, [dE166]⟩,
  ⟨3, [5, 7, 13], 0, 3640, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 11, 17], 0, 3740, [dE176, dE168, dE166]⟩,
  ⟨1, [5, 13], 1, 3770, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 11], 1, 3828, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 7, 23], 0, 3864, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 17, 19], 0, 3876, [dE167, dE166]⟩,
  ⟨1, [5, 17, 23], 0, 3910, [dE121, dE93, dE91]⟩,
  ⟨3, [17], 1, 3944, [dE245, dE224]⟩,
  ⟨1, [3, 5, 7, 19], 0, 3990, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [3, 23], 1, 4002, [dE92, dE91]⟩,
  ⟨2, [7, 11, 13], 0, 4004, [dE178, dE170, dE166]⟩,
  ⟨2, [5, 7], 1, 4060, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [5, 11, 19], 0, 4180, [dE176, dE168, dE166]⟩]
def strsEven4 : List StrE := [
  ⟨1, [7, 13, 23], 0, 4186, [dE111, dE95, dE91]⟩,
  ⟨1, [3, 5, 11, 13], 0, 4290, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 19, 23], 0, 4370, [dE93, dE91]⟩,
  ⟨3, [19], 1, 4408, [dE253, dE224]⟩,
  ⟨2, [5, 13, 17], 0, 4420, [dE183, dE168, dE166]⟩,
  ⟨1, [7, 11], 1, 4466, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 17], 0, 4488, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 17, 19], 0, 4522, [dE95, dE91]⟩,
  ⟨2, [3, 13], 1, 4524, [dE182, dE167, dE166]⟩,
  ⟨2, [3, 5, 7, 11], 0, 4620, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [3, 17, 23], 0, 4692, [dE167, dE166]⟩,
  ⟨3, [5, 7, 17], 0, 4760, [dE230, dE226, dE224]⟩,
  ⟨1, [3, 5, 7, 23], 0, 4830, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [11, 13, 17], 0, 4862, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [3, 7], 1, 4872, [dE229, dE225, dE224]⟩,
  ⟨1, [5, 17], 1, 4930, [dE121, dE93, dE91]⟩,
  ⟨2, [5, 13, 19], 0, 4940, [dE183, dE168, dE166]⟩,
  ⟨3, [3, 11, 19], 0, 5016, [dE233, dE225, dE224]⟩,
  ⟨2, [5, 11, 23], 0, 5060, [dE176, dE168, dE166]⟩,
  ⟨2, [7, 11, 17], 0, 5236, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 19, 23], 0, 5244, [dE167, dE166]⟩,
  ⟨1, [7, 13], 1, 5278, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 13, 17], 0, 5304, [dE239, dE225, dE224]⟩,
  ⟨3, [5, 7, 19], 0, 5320, [dE230, dE226, dE224]⟩,
  ⟨3, [23], 1, 5336, [dE261, dE224]⟩,
  ⟨1, [3], 2, 5394, [dE92, dE91]⟩,
  ⟨1, [11, 13, 19], 0, 5434, [dE115, dE99, dE107, dE91]⟩,
  ⟨2, [3, 5, 7, 13], 0, 5460, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [7, 17, 23], 0, 5474, [dE95, dE91]⟩,
  ⟨1, [5, 19], 1, 5510, [dE93, dE91]⟩,
  ⟨1, [3, 5, 11, 17], 0, 5610, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨3, [5, 11, 13], 0, 5720, [dE234, dE226, dE224]⟩,
  ⟨2, [7, 11, 19], 0, 5852, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 17], 1, 5916, [dE167, dE166]⟩,
  ⟨3, [3, 13, 19], 0, 5928, [dE239, dE225, dE224]⟩,
  ⟨2, [5, 13, 23], 0, 5980, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 13], 0, 6006, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 11, 23], 0, 6072, [dE233, dE225, dE224]⟩,
  ⟨1, [3, 5, 7], 1, 6090, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [7, 19, 23], 0, 6118, [dE95, dE91]⟩,
  ⟨2, [7, 13, 17], 0, 6188, [dE170, dE166]⟩,
  ⟨1, [3, 5, 11, 19], 0, 6270, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨2, [5, 11], 1, 6380, [dE176, dE168, dE166]⟩,
  ⟨3, [5, 7, 23], 0, 6440, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 17, 19], 0, 6460, [dE168, dE166]⟩,
  ⟨1, [11, 13, 23], 0, 6578, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨2, [3, 19], 1, 6612, [dE167, dE166]⟩,
  ⟨1, [3, 5, 13, 17], 0, 6630, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 23], 1, 6670, [dE93, dE91]⟩,
  ⟨1, [7, 17], 1, 6902, [dE95, dE91]⟩,
  ⟨2, [7, 13, 19], 0, 6916, [dE170, dE166]⟩,
  ⟨2, [7, 11, 23], 0, 7084, [dE178, dE170, dE166]⟩,
  ⟨1, [11, 17, 19], 0, 7106, [dE99, dE119, dE91]⟩,
  ⟨2, [3, 5, 7, 17], 0, 7140, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 13, 23], 0, 7176, [dE239, dE225, dE224]⟩,
  ⟨3, [], 2, 7192, [dE224]⟩,
  ⟨1, [3, 5, 13, 19], 0, 7410, [dE94, dE92, dE93, dE91]⟩,
  ⟨3, [5, 11, 17], 0, 7480, [dE234, dE226, dE224]⟩,
  ⟨2, [5, 13], 1, 7540, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 5, 11, 23], 0, 7590, [dE102, dE94, dE92, dE93, dE91]⟩]
def strsEven5 : List StrE := [
  ⟨3, [3, 11], 1, 7656, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 19], 1, 7714, [dE95, dE91]⟩,
  ⟨3, [3, 17, 19], 0, 7752, [dE225, dE224]⟩,
  ⟨2, [5, 17, 23], 0, 7820, [dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 17], 0, 7854, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 5, 7, 19], 0, 7980, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [3, 23], 1, 8004, [dE167, dE166]⟩,
  ⟨3, [7, 11, 13], 0, 8008, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨3, [5, 7], 1, 8120, [dE230, dE226, dE224]⟩,
  ⟨1, [11, 13], 1, 8294, [dE115, dE99, dE107, dE91]⟩,
  ⟨3, [5, 11, 19], 0, 8360, [dE234, dE226, dE224]⟩,
  ⟨2, [7, 13, 23], 0, 8372, [dE170, dE166]⟩,
  ⟨1, [13, 17, 19], 0, 8398, [dE107, dE119, dE91]⟩,
  ⟨2, [3, 5, 11, 13], 0, 8580, [dE169, dE167, dE166]⟩,
  ⟨1, [11, 17, 23], 0, 8602, [dE99, dE119, dE91]⟩,
  ⟨2, [5, 19, 23], 0, 8740, [dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 19], 0, 8778, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [5, 13, 17], 0, 8840, [dE226, dE224]⟩,
  ⟨2, [7, 11], 1, 8932, [dE178, dE170, dE166]⟩,
  ⟨1, [3, 5, 13, 23], 0, 8970, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5], 2, 8990, [dE93, dE91]⟩,
  ⟨2, [7, 17, 19], 0, 9044, [dE170, dE166]⟩,
  ⟨3, [3, 13], 1, 9048, [dE239, dE225, dE224]⟩,
  ⟨3, [3, 5, 7, 11], 0, 9240, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [3, 7, 13, 17], 0, 9282, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 23], 1, 9338, [dE95, dE91]⟩,
  ⟨3, [3, 17, 23], 0, 9384, [dE225, dE224]⟩,
  ⟨1, [3, 5, 11], 1, 9570, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [11, 19, 23], 0, 9614, [dE99, dE149, dE91]⟩,
  ⟨2, [3, 5, 7, 23], 0, 9660, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [3, 5, 17, 19], 0, 9690, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [11, 13, 17], 0, 9724, [dE174, dE181, dE166]⟩,
  ⟨2, [5, 17], 1, 9860, [dE168, dE166]⟩,
  ⟨3, [5, 13, 19], 0, 9880, [dE226, dE224]⟩,
  ⟨1, [5, 7, 11, 13], 0, 10010, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [5, 11, 23], 0, 10120, [dE234, dE226, dE224]⟩,
  ⟨1, [13, 17, 23], 0, 10166, [dE107, dE119, dE91]⟩,
  ⟨1, [3, 7, 13, 19], 0, 10374, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 11, 17], 0, 10472, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [3, 19, 23], 0, 10488, [dE225, dE224]⟩,
  ⟨2, [7, 13], 1, 10556, [dE170, dE166]⟩,
  ⟨1, [3, 7, 11, 23], 0, 10626, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3], 2, 10788, [dE167, dE166]⟩,
  ⟨1, [11, 17], 1, 10846, [dE99, dE119, dE91]⟩,
  ⟨2, [11, 13, 19], 0, 10868, [dE174, dE181, dE166]⟩,
  ⟨3, [3, 5, 7, 13], 0, 10920, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [7, 17, 23], 0, 10948, [dE170, dE166]⟩,
  ⟨2, [5, 19], 1, 11020, [dE168, dE166]⟩,
  ⟨2, [3, 5, 11, 17], 0, 11220, [dE169, dE167, dE166]⟩,
  ⟨1, [3, 5, 13], 1, 11310, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [13, 19, 23], 0, 11362, [dE107, dE149, dE91]⟩,
  ⟨3, [7, 11, 19], 0, 11704, [dE236, dE228, dE232, dE224]⟩,
  ⟨1, [3, 5, 17, 23], 0, 11730, [dE94, dE92, dE93, dE91]⟩,
  ⟨3, [3, 17], 1, 11832, [dE225, dE224]⟩,
  ⟨3, [5, 13, 23], 0, 11960, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11, 13], 0, 12012, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [11, 19], 1, 12122, [dE99, dE91]⟩,
  ⟨2, [3, 5, 7], 1, 12180, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [7, 19, 23], 0, 12236, [dE170, dE166]⟩,
  ⟨3, [7, 13, 17], 0, 12376, [dE242, dE228, dE224]⟩]
def strsEven6 : List StrE := [
  ⟨2, [3, 5, 11, 19], 0, 12540, [dE169, dE167, dE166]⟩,
  ⟨1, [3, 7, 13, 23], 0, 12558, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7], 2, 12586, [dE95, dE91]⟩,
  ⟨3, [5, 11], 1, 12760, [dE234, dE226, dE224]⟩,
  ⟨1, [13, 17], 1, 12818, [dE107, dE119, dE91]⟩,
  ⟨3, [5, 17, 19], 0, 12920, [dE226, dE224]⟩,
  ⟨1, [5, 7, 11, 17], 0, 13090, [dE105, dE93, dE95, dE91]⟩,
  ⟨1, [3, 5, 19, 23], 0, 13110, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [11, 13, 23], 0, 13156, [dE174, dE181, dE214, dE166]⟩,
  ⟨3, [3, 19], 1, 13224, [dE225, dE224]⟩,
  ⟨2, [3, 5, 13, 17], 0, 13260, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 23], 1, 13340, [dE168, dE166]⟩,
  ⟨1, [3, 7, 11], 1, 13398, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 7, 17, 19], 0, 13566, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [7, 17], 1, 13804, [dE170, dE166]⟩,
  ⟨3, [7, 13, 19], 0, 13832, [dE242, dE228, dE224]⟩,
  ⟨3, [7, 11, 23], 0, 14168, [dE236, dE228, dE232, dE224]⟩,
  ⟨2, [11, 17, 19], 0, 14212, [dE174, dE166]⟩,
  ⟨3, [3, 5, 7, 17], 0, 14280, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [13, 19], 1, 14326, [dE107, dE91]⟩,
  ⟨1, [3, 11, 13, 17], 0, 14586, [dE100, dE92, dE91]⟩,
  ⟨1, [5, 7, 11, 19], 0, 14630, [dE105, dE93, dE95, dE91]⟩,
  ⟨1, [11, 23], 1, 14674, [dE99, dE149, dE91]⟩,
  ⟨1, [3, 5, 17], 1, 14790, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [3, 5, 13, 19], 0, 14820, [dE169, dE167, dE166]⟩,
  ⟨1, [17, 19, 23], 0, 14858, [dE119, dE91]⟩,
  ⟨3, [5, 13], 1, 15080, [dE226, dE224]⟩,
  ⟨2, [3, 5, 11, 23], 0, 15180, [dE169, dE167, dE166]⟩,
  ⟨2, [7, 19], 1, 15428, [dE170, dE166]⟩,
  ⟨1, [5, 7, 13, 17], 0, 15470, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [5, 17, 23], 0, 15640, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11, 17], 0, 15708, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 7, 13], 1, 15834, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 5, 7, 19], 0, 15960, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [3, 23], 1, 16008, [dE225, dE224]⟩,
  ⟨1, [3, 11, 13, 19], 0, 16302, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 7, 17, 23], 0, 16422, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 5, 19], 1, 16530, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [11, 13], 1, 16588, [dE174, dE181, dE166]⟩,
  ⟨3, [7, 13, 23], 0, 16744, [dE242, dE228, dE224]⟩,
  ⟨2, [13, 17, 19], 0, 16796, [dE181, dE166]⟩,
  ⟨3, [3, 5, 11, 13], 0, 17160, [dE227, dE225, dE224]⟩,
  ⟨2, [11, 17, 23], 0, 17204, [dE174, dE214, dE166]⟩,
  ⟨1, [5, 7, 13, 19], 0, 17290, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨1, [13, 23], 1, 17342, [dE107, dE149, dE91]⟩,
  ⟨3, [5, 19, 23], 0, 17480, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11, 19], 0, 17556, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 7, 11, 23], 0, 17710, [dE105, dE93, dE95, dE91]⟩,
  ⟨3, [7, 11], 1, 17864, [dE236, dE228, dE232, dE224]⟩,
  ⟨2, [3, 5, 13, 23], 0, 17940, [dE169, dE167, dE166]⟩,
  ⟨2, [5], 2, 17980, [dE168, dE166]⟩,
  ⟨3, [7, 17, 19], 0, 18088, [dE228, dE224]⟩,
  ⟨1, [3, 7, 19, 23], 0, 18354, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 13, 17], 0, 18564, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 23], 1, 18676, [dE170, dE166]⟩,
  ⟨1, [17, 19], 1, 18734, [dE119, dE91]⟩,
  ⟨2, [3, 5, 11], 1, 19140, [dE169, dE167, dE166]⟩,
  ⟨2, [11, 19, 23], 0, 19228, [dE174, dE214, dE166]⟩,
  ⟨3, [3, 5, 7, 23], 0, 19320, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [3, 5, 17, 19], 0, 19380, [dE169, dE167, dE166]⟩]
def strsEven7 : List StrE := [
  ⟨3, [11, 13, 17], 0, 19448, [dE244, dE232, dE224]⟩,
  ⟨3, [5, 17], 1, 19720, [dE226, dE224]⟩,
  ⟨1, [3, 11, 13, 23], 0, 19734, [dE100, dE92, dE91]⟩,
  ⟨1, [11], 2, 19778, [dE99, dE91]⟩,
  ⟨1, [3, 5, 23], 1, 20010, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [5, 7, 11, 13], 0, 20020, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [13, 17, 23], 0, 20332, [dE181, dE214, dE166]⟩,
  ⟨1, [3, 7, 17], 1, 20706, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 13, 19], 0, 20748, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [5, 7, 13, 23], 0, 20930, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [7, 13], 1, 21112, [dE242, dE228, dE224]⟩,
  ⟨2, [3, 7, 11, 23], 0, 21252, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 11, 17, 19], 0, 21318, [dE100, dE92, dE91]⟩,
  ⟨3, [3], 2, 21576, [dE225, dE224]⟩,
  ⟨2, [11, 17], 1, 21692, [dE174, dE166]⟩,
  ⟨3, [11, 13, 19], 0, 21736, [dE244, dE232, dE224]⟩,
  ⟨3, [7, 17, 23], 0, 21896, [dE228, dE224]⟩,
  ⟨3, [5, 19], 1, 22040, [dE226, dE224]⟩,
  ⟨1, [5, 7, 11], 1, 22330, [dE105, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 11, 17], 0, 22440, [dE227, dE225, dE224]⟩,
  ⟨1, [5, 7, 17, 19], 0, 22610, [dE97, dE121, dE93, dE95, dE91]⟩,
  ⟨2, [3, 5, 13], 1, 22620, [dE169, dE167, dE166]⟩,
  ⟨1, [17, 23], 1, 22678, [dE119, dE91]⟩,
  ⟨2, [13, 19, 23], 0, 22724, [dE181, dE214, dE166]⟩,
  ⟨1, [3, 7, 19], 1, 23142, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [13], 2, 23374, [dE107, dE91]⟩,
  ⟨2, [3, 5, 17, 23], 0, 23460, [dE169, dE167, dE166]⟩,
  ⟨3, [3, 7, 11, 13], 0, 24024, [dE229, dE225, dE224]⟩,
  ⟨2, [11, 19], 1, 24244, [dE174, dE166]⟩,
  ⟨1, [5, 11, 13, 17], 0, 24310, [dE101, dE109, dE93, dE91]⟩,
  ⟨3, [3, 5, 7], 1, 24360, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [7, 19, 23], 0, 24472, [dE228, dE224]⟩,
  ⟨1, [3, 11, 13], 1, 24882, [dE100, dE92, dE91]⟩,
  ⟨3, [3, 5, 11, 19], 0, 25080, [dE227, dE225, dE224]⟩,
  ⟨2, [3, 7, 13, 23], 0, 25116, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7], 2, 25172, [dE170, dE166]⟩,
  ⟨1, [3, 13, 17, 19], 0, 25194, [dE108, dE92, dE91]⟩,
  ⟨1, [19, 23], 1, 25346, [dE133, dE149, dE91]⟩,
  ⟨2, [13, 17], 1, 25636, [dE181, dE166]⟩,
  ⟨1, [3, 11, 17, 23], 0, 25806, [dE100, dE92, dE91]⟩,
  ⟨2, [5, 7, 11, 17], 0, 26180, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [3, 5, 19, 23], 0, 26220, [dE169, dE167, dE166]⟩,
  ⟨3, [11, 13, 23], 0, 26312, [dE244, dE232, dE224]⟩,
  ⟨1, [5, 7, 13], 1, 26390, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 13, 17], 0, 26520, [dE227, dE225, dE224]⟩,
  ⟨3, [5, 23], 1, 26680, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11], 1, 26796, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 5], 2, 26970, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [3, 7, 17, 19], 0, 27132, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 11, 13, 19], 0, 27170, [dE101, dE109, dE93, dE91]⟩,
  ⟨1, [5, 7, 17, 23], 0, 27370, [dE97, dE121, dE93, dE95, dE91]⟩,
  ⟨3, [7, 17], 1, 27608, [dE228, dE224]⟩,
  ⟨1, [3, 7, 23], 1, 28014, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [11, 17, 19], 0, 28424, [dE232, dE224]⟩,
  ⟨2, [13, 19], 1, 28652, [dE181, dE166]⟩,
  ⟨1, [3, 11, 19, 23], 0, 28842, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 11, 13, 17], 0, 29172, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [5, 7, 11, 19], 0, 29260, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [11, 23], 1, 29348, [dE174, dE214, dE166]⟩,
  ⟨2, [3, 5, 17], 1, 29580, [dE169, dE167, dE166]⟩]
def strsEven8 : List StrE := [
  ⟨3, [3, 5, 13, 19], 0, 29640, [dE227, dE225, dE224]⟩,
  ⟨2, [17, 19, 23], 0, 29716, [dE191, dE202, dE214, dE166]⟩,
  ⟨1, [3, 5, 7, 11, 13], 0, 30030, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 11, 23], 0, 30360, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 13, 17, 23], 0, 30498, [dE108, dE92, dE91]⟩,
  ⟨1, [17], 2, 30566, [dE119, dE91]⟩,
  ⟨1, [5, 7, 19, 23], 0, 30590, [dE97, dE93, dE95, dE91]⟩,
  ⟨3, [7, 19], 1, 30856, [dE228, dE224]⟩,
  ⟨2, [5, 7, 13, 17], 0, 30940, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [3, 7, 11, 17], 0, 31416, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 7, 13], 1, 31668, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [3, 11, 17], 1, 32538, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 11, 13, 19], 0, 32604, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [3, 7, 17, 23], 0, 32844, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 11, 13, 23], 0, 32890, [dE101, dE109, dE93, dE91]⟩,
  ⟨2, [3, 5, 19], 1, 33060, [dE169, dE167, dE166]⟩,
  ⟨3, [11, 13], 1, 33176, [dE244, dE232, dE224]⟩,
  ⟨3, [13, 17, 19], 0, 33592, [dE252, dE238, dE245, dE224]⟩,
  ⟨1, [7, 11, 13, 17], 0, 34034, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 13, 19, 23], 0, 34086, [dE108, dE92, dE91]⟩,
  ⟨1, [19], 2, 34162, [dE133, dE91]⟩,
  ⟨3, [11, 17, 23], 0, 34408, [dE232, dE224]⟩,
  ⟨1, [5, 7, 17], 1, 34510, [dE97, dE121, dE93, dE95, dE91]⟩,
  ⟨2, [5, 7, 13, 19], 0, 34580, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [13, 23], 1, 34684, [dE181, dE214, dE166]⟩,
  ⟨3, [3, 7, 11, 19], 0, 35112, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 7, 11, 23], 0, 35420, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [5, 11, 17, 19], 0, 35530, [dE101, dE93, dE91]⟩,
  ⟨3, [3, 5, 13, 23], 0, 35880, [dE227, dE225, dE224]⟩,
  ⟨3, [5], 2, 35960, [dE226, dE224]⟩,
  ⟨1, [3, 11, 19], 1, 36366, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 7, 19, 23], 0, 36708, [dE171, dE167, dE166]⟩,
  ⟨3, [3, 7, 13, 17], 0, 37128, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 23], 1, 37352, [dE228, dE224]⟩,
  ⟨2, [17, 19], 1, 37468, [dE191, dE202, dE166]⟩,
  ⟨1, [3, 7], 2, 37758, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11, 13, 19], 0, 38038, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 5, 11], 1, 38280, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 13, 17], 1, 38454, [dE108, dE92, dE91]⟩,
  ⟨3, [11, 19, 23], 0, 38456, [dE232, dE224]⟩,
  ⟨1, [5, 7, 19], 1, 38570, [dE97, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 17, 19], 0, 38760, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 5, 7, 11, 17], 0, 39270, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 11, 13, 23], 0, 39468, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [11], 2, 39556, [dE174, dE166]⟩,
  ⟨2, [3, 5, 23], 1, 40020, [dE169, dE167, dE166]⟩,
  ⟨3, [5, 7, 11, 13], 0, 40040, [dE230, dE226, dE224]⟩,
  ⟨3, [13, 17, 23], 0, 40664, [dE252, dE238, dE245, dE224]⟩,
  ⟨1, [23], 2, 41354, [dE149, dE91]⟩,
  ⟨2, [3, 7, 17], 1, 41412, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 11, 13], 1, 41470, [dE101, dE109, dE93, dE91]⟩,
  ⟨3, [3, 7, 13, 19], 0, 41496, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 7, 13, 23], 0, 41860, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [5, 13, 17, 19], 0, 41990, [dE109, dE93, dE91]⟩,
  ⟨3, [3, 7, 11, 23], 0, 42504, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 11, 17, 19], 0, 42636, [dE175, dE167, dE166]⟩,
  ⟨1, [3, 13, 19], 1, 42978, [dE108, dE92, dE91]⟩,
  ⟨1, [5, 11, 17, 23], 0, 43010, [dE101, dE93, dE91]⟩,
  ⟨3, [11, 17], 1, 43384, [dE232, dE224]⟩,
  ⟨1, [3, 5, 7, 11, 19], 0, 43890, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩]
def strsEven9 : List StrE := [
  ⟨1, [3, 11, 23], 1, 44022, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 17, 19, 23], 0, 44574, [dE120, dE134, dE92, dE91]⟩,
  ⟨2, [5, 7, 11], 1, 44660, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [5, 7, 17, 19], 0, 45220, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [3, 5, 13], 1, 45240, [dE227, dE225, dE224]⟩,
  ⟨2, [17, 23], 1, 45356, [dE191, dE214, dE166]⟩,
  ⟨3, [13, 19, 23], 0, 45448, [dE259, dE238, dE253, dE261, dE224]⟩,
  ⟨1, [7, 11, 13, 23], 0, 46046, [dE103, dE95, dE91]⟩,
  ⟨2, [3, 7, 19], 1, 46284, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 5, 7, 13, 17], 0, 46410, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [5, 7, 23], 1, 46690, [dE97, dE93, dE95, dE91]⟩,
  ⟨2, [13], 2, 46748, [dE181, dE166]⟩,
  ⟨3, [3, 5, 17, 23], 0, 46920, [dE227, dE225, dE224]⟩,
  ⟨1, [5, 11, 19, 23], 0, 48070, [dE101, dE93, dE91]⟩,
  ⟨3, [11, 19], 1, 48488, [dE232, dE224]⟩,
  ⟨2, [5, 11, 13, 17], 0, 48620, [dE176, dE168, dE166]⟩,
  ⟨1, [7, 11, 17, 19], 0, 49742, [dE103, dE95, dE91]⟩,
  ⟨2, [3, 11, 13], 1, 49764, [dE175, dE182, dE167, dE166]⟩,
  ⟨3, [3, 7, 13, 23], 0, 50232, [dE229, dE225, dE224]⟩,
  ⟨3, [7], 2, 50344, [dE228, dE224]⟩,
  ⟨2, [3, 13, 17, 19], 0, 50388, [dE182, dE167, dE166]⟩,
  ⟨2, [19, 23], 1, 50692, [dE202, dE214, dE166]⟩,
  ⟨1, [5, 13, 17, 23], 0, 50830, [dE109, dE93, dE91]⟩,
  ⟨3, [13, 17], 1, 51272, [dE252, dE238, dE245, dE224]⟩,
  ⟨2, [3, 11, 17, 23], 0, 51612, [dE175, dE167, dE166]⟩,
  ⟨1, [3, 5, 7, 13, 19], 0, 51870, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [3, 13, 23], 1, 52026, [dE108, dE92, dE91]⟩,
  ⟨3, [5, 7, 11, 17], 0, 52360, [dE230, dE226, dE224]⟩,
  ⟨3, [3, 5, 19, 23], 0, 52440, [dE227, dE225, dE224]⟩,
  ⟨2, [5, 7, 13], 1, 52780, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [3, 5, 7, 11, 23], 0, 53130, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨3, [3, 7, 11], 1, 53592, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 5], 2, 53940, [dE169, dE167, dE166]⟩,
  ⟨1, [5, 11, 17], 1, 54230, [dE101, dE93, dE91]⟩,
  ⟨3, [3, 7, 17, 19], 0, 54264, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 11, 13, 19], 0, 54340, [dE176, dE168, dE166]⟩,
  ⟨2, [5, 7, 17, 23], 0, 54740, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [3, 7, 23], 1, 56028, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 17, 19], 1, 56202, [dE120, dE134, dE92, dE91]⟩,
  ⟨1, [5, 13, 19, 23], 0, 56810, [dE109, dE93, dE91]⟩,
  ⟨3, [13, 19], 1, 57304, [dE259, dE238, dE253, dE224]⟩,
  ⟨2, [3, 11, 19, 23], 0, 57684, [dE175, dE167, dE166]⟩,
  ⟨1, [7, 11, 13], 1, 58058, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 13, 17], 0, 58344, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [5, 7, 11, 19], 0, 58520, [dE230, dE226, dE224]⟩,
  ⟨3, [11, 23], 1, 58696, [dE232, dE224]⟩,
  ⟨1, [7, 13, 17, 19], 0, 58786, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 5, 17], 1, 59160, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 11], 2, 59334, [dE100, dE92, dE91]⟩,
  ⟨3, [17, 19, 23], 0, 59432, [dE245, dE224]⟩,
  ⟨2, [3, 5, 7, 11, 13], 0, 60060, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [7, 11, 17, 23], 0, 60214, [dE103, dE95, dE91]⟩,
  ⟨1, [5, 11, 19], 1, 60610, [dE101, dE93, dE91]⟩,
  ⟨2, [3, 13, 17, 23], 0, 60996, [dE182, dE167, dE166]⟩,
  ⟨2, [17], 2, 61132, [dE191, dE166]⟩,
  ⟨2, [5, 7, 19, 23], 0, 61180, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [5, 7, 13, 17], 0, 61880, [dE230, dE226, dE224]⟩,
  ⟨1, [3, 5, 7, 13, 23], 0, 62790, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [5, 7], 2, 62930, [dE97, dE93, dE95, dE91]⟩,
  ⟨3, [3, 7, 13], 1, 63336, [dE229, dE225, dE224]⟩]
def strsEven10 : List StrE := [
  ⟨1, [5, 13, 17], 1, 64090, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 11, 17], 1, 65076, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 11, 13, 19], 0, 65208, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [3, 7, 17, 23], 0, 65688, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 11, 13, 23], 0, 65780, [dE176, dE168, dE166]⟩,
  ⟨3, [3, 5, 19], 1, 66120, [dE227, dE225, dE224]⟩,
  ⟨1, [], 3, 66526, [dE91]⟩,
  ⟨1, [3, 5, 7, 11], 1, 66990, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [7, 11, 19, 23], 0, 67298, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 5, 7, 17, 19], 0, 67830, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [3, 17, 23], 1, 68034, [dE120, dE92, dE91]⟩,
  ⟨2, [7, 11, 13, 17], 0, 68068, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 13, 19, 23], 0, 68172, [dE182, dE167, dE166]⟩,
  ⟨2, [19], 2, 68324, [dE202, dE166]⟩,
  ⟨2, [5, 7, 17], 1, 69020, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [5, 7, 13, 19], 0, 69160, [dE230, dE226, dE224]⟩,
  ⟨3, [13, 23], 1, 69368, [dE238, dE261, dE224]⟩,
  ⟨1, [3, 13], 2, 70122, [dE108, dE92, dE91]⟩,
  ⟨3, [5, 7, 11, 23], 0, 70840, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 11, 17, 19], 0, 71060, [dE176, dE168, dE166]⟩,
  ⟨1, [7, 13, 17, 23], 0, 71162, [dE111, dE95, dE91]⟩,
  ⟨1, [5, 13, 19], 1, 71630, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 11, 19], 1, 72732, [dE175, dE167, dE166]⟩,
  ⟨1, [3, 5, 11, 13, 17], 0, 72930, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 11, 23], 1, 73370, [dE101, dE93, dE91]⟩,
  ⟨3, [3, 7, 19, 23], 0, 73416, [dE229, dE225, dE224]⟩,
  ⟨1, [5, 17, 19, 23], 0, 74290, [dE121, dE93, dE91]⟩,
  ⟨3, [17, 19], 1, 74936, [dE245, dE224]⟩,
  ⟨2, [3, 7], 2, 75516, [dE171, dE167, dE166]⟩,
  ⟨1, [7, 11, 17], 1, 75922, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 19, 23], 1, 76038, [dE134, dE92, dE91]⟩,
  ⟨2, [7, 11, 13, 19], 0, 76076, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 13, 17], 1, 76908, [dE182, dE167, dE166]⟩,
  ⟨2, [5, 7, 19], 1, 77140, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [3, 5, 7, 11, 17], 0, 78540, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 11, 13, 23], 0, 78936, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [11], 2, 79112, [dE232, dE224]⟩,
  ⟨1, [3, 5, 7, 13], 1, 79170, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [7, 13, 19, 23], 0, 79534, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 5, 23], 1, 80040, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 5, 11, 13, 19], 0, 81510, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [3, 5, 7, 17, 23], 0, 82110, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [23], 2, 82708, [dE214, dE166]⟩,
  ⟨3, [3, 7, 17], 1, 82824, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 11, 13], 1, 82940, [dE176, dE168, dE166]⟩,
  ⟨3, [5, 7, 13, 23], 0, 83720, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 13, 17, 19], 0, 83980, [dE183, dE168, dE166]⟩,
  ⟨1, [7, 11, 19], 1, 84854, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 17, 19], 0, 85272, [dE233, dE225, dE224]⟩,
  ⟨2, [3, 13, 19], 1, 85956, [dE182, dE167, dE166]⟩,
  ⟨2, [5, 11, 17, 23], 0, 86020, [dE176, dE168, dE166]⟩,
  ⟨1, [5, 13, 23], 1, 86710, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 5, 7, 11, 19], 0, 87780, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [3, 11, 23], 1, 88044, [dE175, dE167, dE166]⟩,
  ⟨2, [3, 17, 19, 23], 0, 89148, [dE167, dE166]⟩,
  ⟨3, [5, 7, 11], 1, 89320, [dE230, dE226, dE224]⟩,
  ⟨1, [7, 13, 17], 1, 89726, [dE111, dE95, dE91]⟩,
  ⟨3, [5, 7, 17, 19], 0, 90440, [dE230, dE226, dE224]⟩,
  ⟨3, [17, 23], 1, 90712, [dE245, dE224]⟩,
  ⟨1, [3, 17], 2, 91698, [dE120, dE92, dE91]⟩]
def strsEven11 : List StrE := [
  ⟨1, [3, 5, 7, 19, 23], 0, 91770, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [7, 11, 13, 23], 0, 92092, [dE178, dE170, dE166]⟩,
  ⟨1, [11, 13, 17, 19], 0, 92378, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [3, 7, 19], 1, 92568, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 5, 7, 13, 17], 0, 92820, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [5, 7, 23], 1, 93380, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [13], 2, 93496, [dE238, dE224]⟩,
  ⟨1, [5, 17, 19], 1, 93670, [dE121, dE93, dE91]⟩,
  ⟨2, [5, 11, 19, 23], 0, 96140, [dE176, dE168, dE166]⟩,
  ⟨3, [5, 11, 13, 17], 0, 97240, [dE234, dE226, dE224]⟩,
  ⟨1, [3, 5, 11, 13, 23], 0, 98670, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 11], 2, 98890, [dE101, dE93, dE91]⟩,
  ⟨2, [7, 11, 17, 19], 0, 99484, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 11, 13], 1, 99528, [dE233, dE239, dE225, dE224]⟩,
  ⟨1, [7, 13, 19], 1, 100282, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 13, 17, 19], 0, 100776, [dE239, dE225, dE224]⟩,
  ⟨3, [19, 23], 1, 101384, [dE253, dE261, dE224]⟩,
  ⟨2, [5, 13, 17, 23], 0, 101660, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 13, 17], 0, 102102, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 19], 2, 102486, [dE134, dE92, dE91]⟩,
  ⟨1, [7, 11, 23], 1, 102718, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 17, 23], 0, 103224, [dE233, dE225, dE224]⟩,
  ⟨1, [3, 5, 7, 17], 1, 103530, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 5, 7, 13, 19], 0, 103740, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [7, 17, 19, 23], 0, 104006, [dE95, dE91]⟩,
  ⟨2, [3, 13, 23], 1, 104052, [dE182, dE167, dE166]⟩,
  ⟨3, [5, 7, 13], 1, 105560, [dE230, dE226, dE224]⟩,
  ⟨2, [3, 5, 7, 11, 23], 0, 106260, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [3, 5, 11, 17, 19], 0, 106590, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨3, [3, 5], 2, 107880, [dE227, dE225, dE224]⟩,
  ⟨2, [5, 11, 17], 1, 108460, [dE176, dE168, dE166]⟩,
  ⟨3, [5, 11, 13, 19], 0, 108680, [dE234, dE226, dE224]⟩,
  ⟨3, [5, 7, 17, 23], 0, 109480, [dE230, dE226, dE224]⟩,
  ⟨1, [11, 13, 17, 23], 0, 111826, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [3, 7, 23], 1, 112056, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 17, 19], 1, 112404, [dE167, dE166]⟩,
  ⟨1, [5, 17, 23], 1, 113390, [dE121, dE93, dE91]⟩,
  ⟨2, [5, 13, 19, 23], 0, 113620, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 13, 19], 0, 114114, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 11, 19, 23], 0, 115368, [dE233, dE225, dE224]⟩,
  ⟨1, [3, 5, 7, 19], 1, 115710, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [7, 11, 13], 1, 116116, [dE178, dE170, dE166]⟩,
  ⟨1, [5, 13], 2, 116870, [dE109, dE93, dE91]⟩,
  ⟨2, [7, 13, 17, 19], 0, 117572, [dE170, dE166]⟩,
  ⟨2, [3, 11], 2, 118668, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 5, 7, 11, 13], 0, 120120, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [7, 11, 17, 23], 0, 120428, [dE178, dE170, dE166]⟩,
  ⟨2, [5, 11, 19], 1, 121220, [dE176, dE168, dE166]⟩,
  ⟨1, [7, 13, 23], 1, 121394, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 13, 17, 23], 0, 121992, [dE239, dE225, dE224]⟩,
  ⟨3, [17], 2, 122264, [dE245, dE224]⟩,
  ⟨3, [5, 7, 19, 23], 0, 122360, [dE230, dE226, dE224]⟩,
  ⟨1, [3, 23], 2, 124062, [dE92, dE91]⟩,
  ⟨1, [3, 5, 11, 13], 1, 124410, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [11, 13, 19, 23], 0, 124982, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨2, [3, 5, 7, 13, 23], 0, 125580, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [5, 7], 2, 125860, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [3, 5, 13, 17, 19], 0, 125970, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 19, 23], 1, 126730, [dE93, dE91]⟩,
  ⟨2, [5, 13, 17], 1, 128180, [dE183, dE168, dE166]⟩]
def strsEven12 : List StrE := [
  ⟨1, [3, 5, 11, 17, 23], 0, 129030, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨3, [3, 11, 17], 1, 130152, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 17, 19], 1, 131138, [dE95, dE91]⟩,
  ⟨3, [5, 11, 13, 23], 0, 131560, [dE234, dE226, dE224]⟩,
  ⟨2, [], 3, 133052, [dE166]⟩,
  ⟨2, [3, 5, 7, 11], 1, 133980, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [7, 11, 19, 23], 0, 134596, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 5, 7, 17, 19], 0, 135660, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [3, 17, 23], 1, 136068, [dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 17], 0, 136136, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨3, [3, 13, 19, 23], 0, 136344, [dE239, dE225, dE224]⟩,
  ⟨3, [19], 2, 136648, [dE253, dE224]⟩,
  ⟨3, [5, 7, 17], 1, 138040, [dE230, dE226, dE224]⟩,
  ⟨1, [3, 7, 11, 13, 23], 0, 138138, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11], 2, 138446, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 5, 7, 23], 1, 140070, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 13], 2, 140244, [dE182, dE167, dE166]⟩,
  ⟨1, [11, 13, 17], 1, 140998, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [5, 11, 17, 19], 0, 142120, [dE234, dE226, dE224]⟩,
  ⟨2, [7, 13, 17, 23], 0, 142324, [dE170, dE166]⟩,
  ⟨2, [5, 13, 19], 1, 143260, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 5, 11, 19, 23], 0, 144210, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨3, [3, 11, 19], 1, 145464, [dE233, dE225, dE224]⟩,
  ⟨2, [3, 5, 11, 13, 17], 0, 145860, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 11, 23], 1, 146740, [dE176, dE168, dE166]⟩,
  ⟨2, [5, 17, 19, 23], 0, 148580, [dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 17, 19], 0, 149226, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 7], 2, 151032, [dE229, dE225, dE224]⟩,
  ⟨2, [7, 11, 17], 1, 151844, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 19, 23], 1, 152076, [dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 19], 0, 152152, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨1, [3, 5, 13, 17, 23], 0, 152490, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 17], 2, 152830, [dE121, dE93, dE91]⟩,
  ⟨3, [3, 13, 17], 1, 153816, [dE239, dE225, dE224]⟩,
  ⟨3, [5, 7, 19], 1, 154280, [dE230, dE226, dE224]⟩,
  ⟨3, [3, 5, 7, 11, 17], 0, 157080, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [11, 13, 19], 1, 157586, [dE115, dE99, dE107, dE91]⟩,
  ⟨2, [3, 5, 7, 13], 1, 158340, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [7, 17, 23], 1, 158746, [dE95, dE91]⟩,
  ⟨2, [7, 13, 19, 23], 0, 159068, [dE170, dE166]⟩,
  ⟨1, [3, 5, 11, 17], 1, 162690, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨2, [3, 5, 11, 13, 19], 0, 163020, [dE169, dE167, dE166]⟩,
  ⟨1, [11, 17, 19, 23], 0, 163438, [dE99, dE119, dE91]⟩,
  ⟨1, [7, 13], 2, 163618, [dE111, dE95, dE91]⟩,
  ⟨2, [3, 5, 7, 17, 23], 0, 164220, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [23], 2, 165416, [dE261, dE224]⟩,
  ⟨3, [5, 11, 13], 1, 165880, [dE234, dE226, dE224]⟩,
  ⟨3, [5, 13, 17, 19], 0, 167960, [dE226, dE224]⟩,
  ⟨2, [7, 11, 19], 1, 169708, [dE178, dE170, dE166]⟩,
  ⟨1, [5, 7, 11, 13, 17], 0, 170170, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨1, [3, 5, 13, 19, 23], 0, 170430, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 19], 2, 170810, [dE93, dE91]⟩,
  ⟨3, [3, 13, 19], 1, 171912, [dE239, dE225, dE224]⟩,
  ⟨3, [5, 11, 17, 23], 0, 172040, [dE234, dE226, dE224]⟩,
  ⟨2, [5, 13, 23], 1, 173420, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 13], 1, 174174, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 5, 7, 11, 19], 0, 175560, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [3, 11, 23], 1, 176088, [dE233, dE225, dE224]⟩,
  ⟨1, [3, 7, 13, 17, 19], 0, 176358, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 19, 23], 1, 177422, [dE95, dE91]⟩]
def strsEven13 : List StrE := [
  ⟨3, [3, 17, 19, 23], 0, 178296, [dE225, dE224]⟩,
  ⟨2, [7, 13, 17], 1, 179452, [dE170, dE166]⟩,
  ⟨1, [3, 7, 11, 17, 23], 0, 180642, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 5, 11, 19], 1, 181830, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨2, [3, 17], 2, 183396, [dE167, dE166]⟩,
  ⟨2, [3, 5, 7, 19, 23], 0, 183540, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 23], 0, 184184, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨2, [11, 13, 17, 19], 0, 184756, [dE174, dE181, dE166]⟩,
  ⟨3, [3, 5, 7, 13, 17], 0, 185640, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [5, 7, 23], 1, 186760, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 17, 19], 1, 187340, [dE168, dE166]⟩,
  ⟨1, [3, 5, 7], 2, 188790, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [5, 7, 11, 13, 19], 0, 190190, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨1, [11, 13, 23], 1, 190762, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨1, [3, 5, 13, 17], 1, 192270, [dE94, dE92, dE93, dE91]⟩,
  ⟨3, [5, 11, 19, 23], 0, 192280, [dE234, dE226, dE224]⟩,
  ⟨1, [13, 17, 19, 23], 0, 193154, [dE107, dE119, dE91]⟩,
  ⟨2, [3, 5, 11, 13, 23], 0, 197340, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 11], 2, 197780, [dE176, dE168, dE166]⟩,
  ⟨3, [7, 11, 17, 19], 0, 198968, [dE236, dE228, dE232, dE224]⟩,
  ⟨1, [3], 3, 199578, [dE92, dE91]⟩,
  ⟨2, [7, 13, 19], 1, 200564, [dE170, dE166]⟩,
  ⟨1, [3, 7, 11, 19, 23], 0, 201894, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [5, 13, 17, 23], 0, 203320, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11, 13, 17], 0, 204204, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [3, 19], 2, 204972, [dE167, dE166]⟩,
  ⟨2, [7, 11, 23], 1, 205436, [dE178, dE170, dE166]⟩,
  ⟨1, [11, 17, 19], 1, 206074, [dE99, dE119, dE91]⟩,
  ⟨1, [5, 23], 2, 206770, [dE93, dE91]⟩,
  ⟨2, [3, 5, 7, 17], 1, 207060, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 5, 7, 13, 19], 0, 207480, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [7, 17, 19, 23], 0, 208012, [dE170, dE166]⟩,
  ⟨3, [3, 13, 23], 1, 208104, [dE239, dE225, dE224]⟩,
  ⟨3, [3, 5, 7, 11, 23], 0, 212520, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [3, 5, 11, 17, 19], 0, 213180, [dE169, dE167, dE166]⟩,
  ⟨1, [3, 7, 13, 17, 23], 0, 213486, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 17], 2, 213962, [dE95, dE91]⟩,
  ⟨1, [3, 5, 13, 19], 1, 214890, [dE94, dE92, dE93, dE91]⟩,
  ⟨3, [5, 11, 17], 1, 216920, [dE234, dE226, dE224]⟩,
  ⟨1, [3, 5, 11, 23], 1, 220110, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [3, 5, 17, 19, 23], 0, 222870, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [11, 13, 17, 23], 0, 223652, [dE174, dE181, dE214, dE166]⟩,
  ⟨3, [3, 17, 19], 1, 224808, [dE225, dE224]⟩,
  ⟨2, [5, 17, 23], 1, 226780, [dE168, dE166]⟩,
  ⟨3, [5, 13, 19, 23], 0, 227240, [dE226, dE224]⟩,
  ⟨1, [3, 7, 11, 17], 1, 227766, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 11, 13, 19], 0, 228228, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [5, 7, 11, 13, 23], 0, 230230, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨2, [3, 5, 7, 19], 1, 231420, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [7, 11, 13], 1, 232232, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨2, [5, 13], 2, 233740, [dE183, dE168, dE166]⟩,
  ⟨3, [7, 13, 17, 19], 0, 235144, [dE242, dE228, dE224]⟩,
  ⟨3, [3, 11], 2, 237336, [dE233, dE225, dE224]⟩,
  ⟨1, [3, 7, 13, 19, 23], 0, 238602, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 19], 2, 239134, [dE95, dE91]⟩,
  ⟨3, [7, 11, 17, 23], 0, 240856, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [5, 11, 19], 1, 242440, [dE234, dE226, dE224]⟩,
  ⟨2, [7, 13, 23], 1, 242788, [dE170, dE166]⟩,
  ⟨1, [13, 17, 19], 1, 243542, [dE107, dE119, dE91]⟩,
  ⟨2, [3, 23], 2, 248124, [dE167, dE166]⟩]
def strsEven14 : List StrE := [
  ⟨1, [5, 7, 11, 17, 19], 0, 248710, [dE105, dE93, dE95, dE91]⟩,
  ⟨2, [3, 5, 11, 13], 1, 248820, [dE169, dE167, dE166]⟩,
  ⟨1, [11, 17, 23], 1, 249458, [dE99, dE119, dE91]⟩,
  ⟨2, [11, 13, 19, 23], 0, 249964, [dE174, dE181, dE214, dE166]⟩,
  ⟨3, [3, 5, 7, 13, 23], 0, 251160, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [5, 7], 2, 251720, [dE230, dE226, dE224]⟩,
  ⟨2, [3, 5, 13, 17, 19], 0, 251940, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 19, 23], 1, 253460, [dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 19], 1, 254562, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [5, 13, 17], 1, 256360, [dE226, dE224]⟩,
  ⟨1, [11, 13], 2, 257114, [dE115, dE99, dE107, dE91]⟩,
  ⟨2, [3, 5, 11, 17, 23], 0, 258060, [dE169, dE167, dE166]⟩,
  ⟨1, [3, 5, 13, 23], 1, 260130, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [7, 17, 19], 1, 262276, [dE170, dE166]⟩,
  ⟨3, [], 3, 266104, [dE224]⟩,
  ⟨3, [3, 5, 7, 11], 1, 267960, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [3, 7, 13, 17], 1, 269178, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 11, 19, 23], 0, 269192, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [3, 5, 7, 17, 19], 0, 271320, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [3, 17, 23], 1, 272136, [dE225, dE224]⟩,
  ⟨2, [3, 7, 11, 13, 23], 0, 276276, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 11], 2, 276892, [dE178, dE170, dE166]⟩,
  ⟨1, [3, 11, 13, 17, 19], 0, 277134, [dE100, dE92, dE91]⟩,
  ⟨1, [11, 19, 23], 1, 278806, [dE99, dE149, dE91]⟩,
  ⟨2, [3, 5, 7, 23], 1, 280140, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 13], 2, 280488, [dE239, dE225, dE224]⟩,
  ⟨1, [3, 5, 17, 19], 1, 281010, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [11, 13, 17], 1, 281996, [dE174, dE181, dE166]⟩,
  ⟨3, [7, 13, 17, 23], 0, 284648, [dE242, dE228, dE224]⟩,
  ⟨3, [5, 13, 19], 1, 286520, [dE226, dE224]⟩,
  ⟨2, [3, 5, 11, 19, 23], 0, 288420, [dE169, dE167, dE166]⟩,
  ⟨1, [7, 23], 2, 289478, [dE95, dE91]⟩,
  ⟨1, [5, 7, 11, 13], 1, 290290, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 11, 13, 17], 0, 291720, [dE227, dE225, dE224]⟩,
  ⟨3, [5, 11, 23], 1, 293480, [dE234, dE226, dE224]⟩,
  ⟨1, [5, 7, 13, 17, 19], 0, 293930, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨1, [13, 17, 23], 1, 294814, [dE107, dE119, dE91]⟩,
  ⟨1, [3, 5, 11], 2, 296670, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨3, [5, 17, 19, 23], 0, 297160, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11, 17, 19], 0, 298452, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 7, 13, 19], 1, 300846, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [5, 7, 11, 17, 23], 0, 301070, [dE105, dE93, dE95, dE91]⟩,
  ⟨3, [7, 11, 17], 1, 303688, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [3, 19, 23], 1, 304152, [dE225, dE224]⟩,
  ⟨2, [3, 5, 13, 17, 23], 0, 304980, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 17], 2, 305660, [dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 23], 1, 308154, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 7, 17, 19, 23], 0, 312018, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [11, 13, 19], 1, 315172, [dE174, dE181, dE166]⟩,
  ⟨3, [3, 5, 7, 13], 1, 316680, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [7, 17, 23], 1, 317492, [dE170, dE166]⟩,
  ⟨3, [7, 13, 19, 23], 0, 318136, [dE242, dE228, dE224]⟩,
  ⟨2, [3, 5, 11, 17], 1, 325380, [dE169, dE167, dE166]⟩,
  ⟨3, [3, 5, 11, 13, 19], 0, 326040, [dE227, dE225, dE224]⟩,
  ⟨2, [11, 17, 19, 23], 0, 326876, [dE174, dE214, dE166]⟩,
  ⟨2, [7, 13], 2, 327236, [dE170, dE166]⟩,
  ⟨3, [3, 5, 7, 17, 23], 0, 328440, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [13, 19, 23], 1, 329498, [dE107, dE149, dE91]⟩,
  ⟨1, [5], 3, 332630, [dE93, dE91]⟩,
  ⟨1, [3, 11, 13, 17, 23], 0, 335478, [dE100, dE92, dE91]⟩]
def strsEven15 : List StrE := [
  ⟨1, [11, 17], 2, 336226, [dE99, dE119, dE91]⟩,
  ⟨1, [5, 7, 11, 19, 23], 0, 336490, [dE105, dE93, dE95, dE91]⟩,
  ⟨3, [7, 11, 19], 1, 339416, [dE236, dE228, dE232, dE224]⟩,
  ⟨1, [3, 5, 17, 23], 1, 340170, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [5, 7, 11, 13, 17], 0, 340340, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [3, 5, 13, 19, 23], 0, 340860, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 19], 2, 341620, [dE168, dE166]⟩,
  ⟨3, [5, 13, 23], 1, 346840, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11, 13], 1, 348348, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [3, 5, 13], 2, 350610, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [3, 7, 13, 17, 19], 0, 352716, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 19, 23], 1, 354844, [dE170, dE166]⟩,
  ⟨1, [5, 7, 13, 17, 23], 0, 355810, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [7, 13, 17], 1, 358904, [dE242, dE228, dE224]⟩,
  ⟨2, [3, 7, 11, 17, 23], 0, 361284, [dE171, dE167, dE166]⟩,
  ⟨2, [3, 5, 11, 19], 1, 363660, [dE169, dE167, dE166]⟩,
  ⟨1, [3, 7, 13, 23], 1, 364182, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 17], 2, 366792, [dE225, dE224]⟩,
  ⟨3, [3, 5, 7, 19, 23], 0, 367080, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [11, 13, 17, 19], 0, 369512, [dE244, dE232, dE224]⟩,
  ⟨3, [5, 17, 19], 1, 374680, [dE226, dE224]⟩,
  ⟨1, [3, 11, 13, 19, 23], 0, 374946, [dE100, dE92, dE91]⟩,
  ⟨1, [11, 19], 2, 375782, [dE99, dE91]⟩,
  ⟨2, [3, 5, 7], 2, 377580, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [5, 7, 11, 17], 1, 379610, [dE105, dE93, dE95, dE91]⟩,
  ⟨1, [3, 5, 19, 23], 1, 380190, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [5, 7, 11, 13, 19], 0, 380380, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [11, 13, 23], 1, 381524, [dE174, dE181, dE214, dE166]⟩,
  ⟨2, [3, 5, 13, 17], 1, 384540, [dE169, dE167, dE166]⟩,
  ⟨2, [13, 17, 19, 23], 0, 386308, [dE181, dE214, dE166]⟩,
  ⟨1, [3, 7, 17, 19], 1, 393414, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 5, 11, 13, 23], 0, 394680, [dE227, dE225, dE224]⟩,
  ⟨3, [5, 11], 2, 395560, [dE234, dE226, dE224]⟩,
  ⟨1, [13, 17], 2, 397358, [dE107, dE119, dE91]⟩,
  ⟨1, [5, 7, 13, 19, 23], 0, 397670, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨2, [3], 3, 399156, [dE167, dE166]⟩,
  ⟨3, [7, 13, 19], 1, 401128, [dE242, dE228, dE224]⟩,
  ⟨2, [3, 7, 11, 19, 23], 0, 403788, [dE171, dE167, dE166]⟩,
  ⟨3, [3, 7, 11, 13, 17], 0, 408408, [dE229, dE225, dE224]⟩,
  ⟨3, [3, 19], 2, 409944, [dE225, dE224]⟩,
  ⟨3, [7, 11, 23], 1, 410872, [dE236, dE228, dE232, dE224]⟩,
  ⟨2, [11, 17, 19], 1, 412148, [dE174, dE166]⟩,
  ⟨2, [5, 23], 2, 413540, [dE168, dE166]⟩,
  ⟨3, [3, 5, 7, 17], 1, 414120, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [3, 7, 11], 2, 415338, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 17, 19, 23], 0, 416024, [dE228, dE224]⟩,
  ⟨1, [3, 11, 13, 17], 1, 422994, [dE100, dE92, dE91]⟩,
  ⟨1, [5, 7, 11, 19], 1, 424270, [dE105, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 11, 17, 19], 0, 426360, [dE227, dE225, dE224]⟩,
  ⟨2, [3, 7, 13, 17, 23], 0, 426972, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 17], 2, 427924, [dE170, dE166]⟩,
  ⟨2, [3, 5, 13, 19], 1, 429780, [dE169, dE167, dE166]⟩,
  ⟨1, [17, 19, 23], 1, 430882, [dE119, dE91]⟩,
  ⟨2, [3, 5, 11, 23], 1, 440220, [dE169, dE167, dE166]⟩,
  ⟨1, [13, 19], 2, 444106, [dE107, dE91]⟩,
  ⟨2, [3, 5, 17, 19, 23], 0, 445740, [dE169, dE167, dE166]⟩,
  ⟨3, [11, 13, 17, 23], 0, 447304, [dE244, dE232, dE224]⟩,
  ⟨1, [5, 7, 13, 17], 1, 448630, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [5, 17, 23], 1, 453560, [dE226, dE224]⟩,
  ⟨1, [11, 23], 2, 454894, [dE99, dE149, dE91]⟩]
def strsEven16 : List StrE := [
  ⟨2, [3, 7, 11, 17], 1, 455532, [dE171, dE167, dE166]⟩,
  ⟨3, [3, 7, 11, 13, 19], 0, 456456, [dE229, dE225, dE224]⟩,
  ⟨1, [3, 5, 17], 2, 458490, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [5, 7, 11, 13, 23], 0, 460460, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [5, 11, 13, 17, 19], 0, 461890, [dE101, dE109, dE93, dE91]⟩,
  ⟨3, [3, 5, 7, 19], 1, 462840, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [7], 3, 465682, [dE95, dE91]⟩,
  ⟨3, [5, 13], 2, 467480, [dE226, dE224]⟩,
  ⟨1, [3, 11, 13, 19], 1, 472758, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 7, 17, 23], 1, 476238, [dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 13, 19, 23], 0, 477204, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 19], 2, 478268, [dE170, dE166]⟩,
  ⟨3, [7, 13, 23], 1, 485576, [dE242, dE228, dE224]⟩,
  ⟨2, [13, 17, 19], 1, 487084, [dE181, dE166]⟩,
  ⟨1, [3, 11, 17, 19, 23], 0, 490314, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 7, 13], 2, 490854, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 23], 2, 496248, [dE225, dE224]⟩,
  ⟨2, [5, 7, 11, 17, 19], 0, 497420, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [3, 5, 11, 13], 1, 497640, [dE227, dE225, dE224]⟩,
  ⟨2, [11, 17, 23], 1, 498916, [dE174, dE214, dE166]⟩,
  ⟨3, [11, 13, 19, 23], 0, 499928, [dE244, dE232, dE224]⟩,
  ⟨1, [5, 7, 13, 19], 1, 501410, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 13, 17, 19], 0, 503880, [dE227, dE225, dE224]⟩,
  ⟨3, [5, 19, 23], 1, 506920, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11, 19], 1, 509124, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 5, 7, 11, 13, 17], 0, 510510, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [3, 5, 19], 2, 512430, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 7, 11, 23], 1, 513590, [dE105, dE93, dE95, dE91]⟩,
  ⟨2, [11, 13], 2, 514228, [dE174, dE181, dE166]⟩,
  ⟨3, [3, 5, 11, 17, 23], 0, 516120, [dE227, dE225, dE224]⟩,
  ⟨1, [5, 7, 17, 19, 23], 0, 520030, [dE97, dE121, dE93, dE95, dE91]⟩,
  ⟨2, [3, 5, 13, 23], 1, 520260, [dE169, dE167, dE166]⟩,
  ⟨3, [7, 17, 19], 1, 524552, [dE228, dE224]⟩,
  ⟨1, [3, 7, 19, 23], 1, 532266, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [13, 23], 2, 537602, [dE107, dE149, dE91]⟩,
  ⟨2, [3, 7, 13, 17], 1, 538356, [dE171, dE182, dE167, dE166]⟩,
  ⟨3, [3, 7, 11, 13, 23], 0, 552552, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 11], 2, 553784, [dE236, dE228, dE232, dE224]⟩,
  ⟨2, [3, 11, 13, 17, 19], 0, 554268, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [11, 19, 23], 1, 557612, [dE174, dE214, dE166]⟩,
  ⟨1, [5, 11, 13, 17, 23], 0, 559130, [dE101, dE109, dE93, dE91]⟩,
  ⟨3, [3, 5, 7, 23], 1, 560280, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [3, 5, 17, 19], 1, 562020, [dE169, dE167, dE166]⟩,
  ⟨3, [11, 13, 17], 1, 563992, [dE244, dE232, dE224]⟩,
  ⟨1, [3, 5, 7, 11, 13, 19], 0, 570570, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [3, 11, 13, 23], 1, 572286, [dE100, dE92, dE91]⟩,
  ⟨3, [3, 5, 11, 19, 23], 0, 576840, [dE227, dE225, dE224]⟩,
  ⟨2, [7, 23], 2, 578956, [dE170, dE166]⟩,
  ⟨1, [3, 13, 17, 19, 23], 0, 579462, [dE108, dE92, dE91]⟩,
  ⟨2, [5, 7, 11, 13], 1, 580580, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [17, 19], 2, 580754, [dE119, dE91]⟩,
  ⟨2, [5, 7, 13, 17, 19], 0, 587860, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [13, 17, 23], 1, 589628, [dE181, dE214, dE166]⟩,
  ⟨2, [3, 5, 11], 2, 593340, [dE169, dE167, dE166]⟩,
  ⟨3, [3, 7, 11, 17, 19], 0, 596904, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 7, 13, 19], 1, 601692, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [5, 7, 11, 17, 23], 0, 602140, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [5, 7, 13, 23], 1, 606970, [dE97, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 13, 17, 23], 0, 609960, [dE227, dE225, dE224]⟩,
  ⟨3, [5, 17], 2, 611320, [dE226, dE224]⟩]
def strsEven17 : List StrE := [
  ⟨2, [3, 7, 11, 23], 1, 616308, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 11, 17, 19], 1, 618222, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 5, 23], 2, 620310, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [3, 7, 17, 19, 23], 0, 624036, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 11, 13, 19, 23], 0, 624910, [dE101, dE109, dE93, dE91]⟩,
  ⟨3, [11, 13, 19], 1, 630344, [dE244, dE232, dE224]⟩,
  ⟨3, [7, 17, 23], 1, 634984, [dE228, dE224]⟩,
  ⟨1, [3, 7, 17], 2, 641886, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11, 13, 17, 19], 0, 646646, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 5, 11, 17], 1, 650760, [dE227, dE225, dE224]⟩,
  ⟨3, [11, 17, 19, 23], 0, 653752, [dE232, dE224]⟩,
  ⟨3, [7, 13], 2, 654472, [dE242, dE228, dE224]⟩,
  ⟨1, [5, 7, 17, 19], 1, 655690, [dE97, dE121, dE93, dE95, dE91]⟩,
  ⟨2, [13, 19, 23], 1, 658996, [dE181, dE214, dE166]⟩,
  ⟨2, [5], 3, 665260, [dE168, dE166]⟩,
  ⟨2, [3, 11, 13, 17, 23], 0, 670956, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [11, 17], 2, 672452, [dE174, dE166]⟩,
  ⟨2, [5, 7, 11, 19, 23], 0, 672980, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [3, 5, 17, 23], 1, 680340, [dE169, dE167, dE166]⟩,
  ⟨3, [5, 7, 11, 13, 17], 0, 680680, [dE230, dE226, dE224]⟩,
  ⟨3, [3, 5, 13, 19, 23], 0, 681720, [dE227, dE225, dE224]⟩,
  ⟨3, [5, 19], 2, 683240, [dE226, dE224]⟩,
  ⟨1, [3, 5, 7, 11, 13, 23], 0, 690690, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [5, 7, 11], 2, 692230, [dE105, dE93, dE95, dE91]⟩,
  ⟨3, [3, 7, 11, 13], 1, 696696, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 5, 13], 2, 701220, [dE169, dE167, dE166]⟩,
  ⟨1, [17, 23], 2, 703018, [dE119, dE91]⟩,
  ⟨1, [5, 11, 13, 17], 1, 704990, [dE101, dE109, dE93, dE91]⟩,
  ⟨3, [3, 7, 13, 17, 19], 0, 705432, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 19, 23], 1, 709688, [dE228, dE224]⟩,
  ⟨2, [5, 7, 13, 17, 23], 0, 711620, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [3, 7, 19], 2, 717402, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 7, 11, 17, 23], 0, 722568, [dE229, dE225, dE224]⟩,
  ⟨3, [3, 5, 11, 19], 1, 727320, [dE227, dE225, dE224]⟩,
  ⟨2, [3, 7, 13, 23], 1, 728364, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [3, 13, 17, 19], 1, 730626, [dE108, dE92, dE91]⟩,
  ⟨1, [11], 3, 731786, [dE99, dE91]⟩,
  ⟨1, [3, 5, 7, 11, 17, 19], 0, 746130, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [3, 11, 17, 23], 1, 748374, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 11, 13, 19, 23], 0, 749892, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [11, 19], 2, 751564, [dE174, dE166]⟩,
  ⟨3, [3, 5, 7], 2, 755160, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [5, 7, 11, 17], 1, 759220, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [3, 5, 19, 23], 1, 760380, [dE169, dE167, dE166]⟩,
  ⟨3, [5, 7, 11, 13, 19], 0, 760760, [dE230, dE226, dE224]⟩,
  ⟨3, [11, 13, 23], 1, 763048, [dE244, dE232, dE224]⟩,
  ⟨3, [3, 5, 13, 17], 1, 769080, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 11, 13], 2, 771342, [dE100, dE92, dE91]⟩,
  ⟨3, [13, 17, 19, 23], 0, 772616, [dE252, dE238, dE245, dE224]⟩,
  ⟨1, [7, 11, 13, 17, 23], 0, 782782, [dE103, dE95, dE91]⟩,
  ⟨1, [19, 23], 2, 785726, [dE133, dE149, dE91]⟩,
  ⟨2, [3, 7, 17, 19], 1, 786828, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 11, 13, 19], 1, 787930, [dE101, dE109, dE93, dE91]⟩,
  ⟨1, [5, 7, 17, 23], 1, 793730, [dE97, dE121, dE93, dE95, dE91]⟩,
  ⟨2, [13, 17], 2, 794716, [dE181, dE166]⟩,
  ⟨2, [5, 7, 13, 19, 23], 0, 795340, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [3], 3, 798312, [dE225, dE224]⟩,
  ⟨3, [3, 7, 11, 19, 23], 0, 807576, [dE229, dE225, dE224]⟩,
  ⟨1, [5, 11, 17, 19, 23], 0, 817190, [dE101, dE93, dE91]⟩,
  ⟨1, [5, 7, 13], 2, 818090, [dE97, dE109, dE93, dE95, dE91]⟩]
def strsEven18 : List StrE := [
  ⟨3, [11, 17, 19], 1, 824296, [dE232, dE224]⟩,
  ⟨3, [5, 23], 2, 827080, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11], 2, 830676, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 11, 19, 23], 1, 836418, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 11, 13, 17], 1, 845988, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [5, 7, 11, 19], 1, 848540, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [3, 7, 13, 17, 23], 0, 853944, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 17], 2, 855848, [dE228, dE224]⟩,
  ⟨3, [3, 5, 13, 19], 1, 859560, [dE227, dE225, dE224]⟩,
  ⟨2, [17, 19, 23], 1, 861764, [dE191, dE202, dE214, dE166]⟩,
  ⟨1, [13], 3, 864838, [dE107, dE91]⟩,
  ⟨1, [3, 7, 23], 2, 868434, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 5, 7, 11, 13], 1, 870870, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [7, 11, 13, 19, 23], 0, 874874, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 5, 11, 23], 1, 880440, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 5, 7, 13, 17, 19], 0, 881790, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [3, 13, 17, 23], 1, 884442, [dE108, dE92, dE91]⟩,
  ⟨1, [5, 7, 19, 23], 1, 887110, [dE97, dE93, dE95, dE91]⟩,
  ⟨2, [13, 19], 2, 888212, [dE181, dE166]⟩,
  ⟨3, [3, 5, 17, 19, 23], 0, 891480, [dE227, dE225, dE224]⟩,
  ⟨2, [5, 7, 13, 17], 1, 897260, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [3, 5, 7, 11, 17, 23], 0, 903210, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [11, 23], 2, 909788, [dE174, dE214, dE166]⟩,
  ⟨3, [3, 7, 11, 17], 1, 911064, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 5, 17], 2, 916980, [dE169, dE167, dE166]⟩,
  ⟨3, [5, 7, 11, 13, 23], 0, 920920, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 11, 13, 17, 19], 0, 923780, [dE176, dE168, dE166]⟩,
  ⟨2, [7], 3, 931364, [dE170, dE166]⟩,
  ⟨2, [3, 11, 13, 19], 1, 945516, [dE175, dE182, dE167, dE166]⟩,
  ⟨2, [3, 7, 17, 23], 1, 952476, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 11, 13, 23], 1, 953810, [dE101, dE109, dE93, dE91]⟩,
  ⟨3, [3, 7, 13, 19, 23], 0, 954408, [dE229, dE225, dE224]⟩,
  ⟨3, [7, 19], 2, 956536, [dE228, dE224]⟩,
  ⟨1, [5, 13, 17, 19, 23], 0, 965770, [dE109, dE93, dE91]⟩,
  ⟨3, [13, 17, 19], 1, 974168, [dE252, dE238, dE245, dE224]⟩,
  ⟨2, [3, 11, 17, 19, 23], 0, 980628, [dE175, dE167, dE166]⟩,
  ⟨2, [3, 7, 13], 2, 981708, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [7, 11, 13, 17], 1, 986986, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 13, 19, 23], 1, 988494, [dE108, dE92, dE91]⟩,
  ⟨3, [5, 7, 11, 17, 19], 0, 994840, [dE230, dE226, dE224]⟩,
  ⟨3, [11, 17, 23], 1, 997832, [dE232, dE224]⟩,
  ⟨1, [3, 5], 3, 997890, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [5, 7, 13, 19], 1, 1002820, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [3, 11, 17], 2, 1008678, [dE100, dE92, dE91]⟩,
  ⟨1, [3, 5, 7, 11, 19, 23], 0, 1009470, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨3, [3, 7, 11, 19], 1, 1018248, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 5, 7, 11, 13, 17], 0, 1021020, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [3, 5, 19], 2, 1024860, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 7, 11, 23], 1, 1027180, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [11, 13], 2, 1028456, [dE244, dE232, dE224]⟩,
  ⟨1, [5, 11, 17, 19], 1, 1030370, [dE101, dE93, dE91]⟩,
  ⟨2, [5, 7, 17, 19, 23], 0, 1040060, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [3, 5, 13, 23], 1, 1040520, [dE227, dE225, dE224]⟩,
  ⟨2, [3, 7, 19, 23], 1, 1064532, [dE171, dE167, dE166]⟩,
  ⟨1, [3, 5, 7, 13, 17, 23], 0, 1067430, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [5, 7, 17], 2, 1069810, [dE97, dE121, dE93, dE95, dE91]⟩,
  ⟨2, [13, 23], 2, 1075204, [dE181, dE214, dE166]⟩,
  ⟨3, [3, 7, 13, 17], 1, 1076712, [dE229, dE225, dE224]⟩,
  ⟨1, [7, 11, 13, 19], 1, 1103102, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 13, 17, 19], 0, 1108536, [dE233, dE239, dE225, dE224]⟩]
def strsEven19 : List StrE := [
  ⟨3, [11, 19, 23], 1, 1115224, [dE232, dE224]⟩,
  ⟨2, [5, 11, 13, 17, 23], 0, 1118260, [dE176, dE168, dE166]⟩,
  ⟨3, [3, 5, 17, 19], 1, 1124040, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 11, 19], 2, 1127346, [dE100, dE92, dE91]⟩,
  ⟨1, [17], 3, 1130942, [dE119, dE91]⟩,
  ⟨1, [3, 5, 7, 11, 17], 1, 1138830, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 5, 7, 11, 13, 19], 0, 1141140, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [7, 11, 17, 19, 23], 0, 1144066, [dE103, dE95, dE91]⟩,
  ⟨2, [3, 11, 13, 23], 1, 1144572, [dE175, dE182, dE167, dE166]⟩,
  ⟨3, [7, 23], 2, 1157912, [dE228, dE224]⟩,
  ⟨2, [3, 13, 17, 19, 23], 0, 1158924, [dE182, dE167, dE166]⟩,
  ⟨3, [5, 7, 11, 13], 1, 1161160, [dE230, dE226, dE224]⟩,
  ⟨2, [17, 19], 2, 1161508, [dE191, dE202, dE166]⟩,
  ⟨3, [5, 7, 13, 17, 19], 0, 1175720, [dE230, dE226, dE224]⟩,
  ⟨3, [13, 17, 23], 1, 1179256, [dE252, dE238, dE245, dE224]⟩,
  ⟨3, [3, 5, 11], 2, 1186680, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 13, 17], 2, 1192074, [dE108, dE92, dE91]⟩,
  ⟨1, [3, 5, 7, 13, 19, 23], 0, 1193010, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [5, 7, 19], 2, 1195670, [dE97, dE93, dE95, dE91]⟩,
  ⟨3, [3, 7, 13, 19], 1, 1203384, [dE229, dE225, dE224]⟩,
  ⟨3, [5, 7, 11, 17, 23], 0, 1204280, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 7, 13, 23], 1, 1213940, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [5, 13, 17, 19], 1, 1217710, [dE109, dE93, dE91]⟩,
  ⟨3, [3, 7, 11, 23], 1, 1232616, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 11, 17, 19], 1, 1236444, [dE175, dE167, dE166]⟩,
  ⟨2, [3, 5, 23], 2, 1240620, [dE169, dE167, dE166]⟩,
  ⟨1, [5, 11, 17, 23], 1, 1247290, [dE101, dE93, dE91]⟩,
  ⟨3, [3, 7, 17, 19, 23], 0, 1248072, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 11, 13, 19, 23], 0, 1249820, [dE176, dE168, dE166]⟩,
  ⟨1, [19], 3, 1263994, [dE133, dE91]⟩,
  ⟨1, [3, 5, 7, 11, 19], 1, 1272810, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 7, 17], 2, 1283772, [dE171, dE167, dE166]⟩,
  ⟨1, [5, 11, 13], 2, 1285570, [dE101, dE109, dE93, dE91]⟩,
  ⟨1, [3, 17, 19, 23], 1, 1292646, [dE120, dE134, dE92, dE91]⟩,
  ⟨2, [7, 11, 13, 17, 19], 0, 1293292, [dE178, dE170, dE166]⟩,
  ⟨2, [5, 7, 17, 19], 1, 1311380, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [13, 19, 23], 1, 1317992, [dE259, dE238, dE253, dE261, dE224]⟩,
  ⟨3, [5], 3, 1330520, [dE226, dE224]⟩,
  ⟨1, [3, 13, 19], 2, 1332318, [dE108, dE92, dE91]⟩,
  ⟨1, [7, 11, 13, 23], 1, 1335334, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 13, 17, 23], 0, 1341912, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [11, 17], 2, 1344904, [dE232, dE224]⟩,
  ⟨1, [3, 5, 7, 13, 17], 1, 1345890, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨3, [5, 7, 11, 19, 23], 0, 1345960, [dE230, dE226, dE224]⟩,
  ⟨1, [7, 13, 17, 19, 23], 0, 1352078, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 5, 17, 23], 1, 1360680, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 11, 23], 2, 1364682, [dE100, dE92, dE91]⟩,
  ⟨2, [3, 5, 7, 11, 13, 23], 0, 1381380, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [5, 7, 11], 2, 1384460, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [3, 5, 11, 13, 17, 19], 0, 1385670, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 11, 19, 23], 1, 1394030, [dE101, dE93, dE91]⟩,
  ⟨1, [3, 7], 3, 1397046, [dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 5, 13], 2, 1402440, [dE227, dE225, dE224]⟩,
  ⟨2, [17, 23], 2, 1406036, [dE191, dE214, dE166]⟩,
  ⟨2, [5, 11, 13, 17], 1, 1409980, [dE176, dE168, dE166]⟩,
  ⟨3, [5, 7, 13, 17, 23], 0, 1423240, [dE230, dE226, dE224]⟩,
  ⟨2, [3, 7, 19], 2, 1434804, [dE171, dE167, dE166]⟩,
  ⟨1, [7, 11, 17, 19], 1, 1442518, [dE103, dE95, dE91]⟩,
  ⟨1, [5, 7, 23], 2, 1447390, [dE97, dE93, dE95, dE91]⟩,
  ⟨3, [3, 7, 13, 23], 1, 1456728, [dE229, dE225, dE224]⟩]
def strsEven20 : List StrE := [
  ⟨2, [3, 13, 17, 19], 1, 1461252, [dE182, dE167, dE166]⟩,
  ⟨2, [11], 3, 1463572, [dE174, dE166]⟩,
  ⟨1, [5, 13, 17, 23], 1, 1474070, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 5, 7, 11, 17, 19], 0, 1492260, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [3, 11, 17, 23], 1, 1496748, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 11, 13, 19, 23], 0, 1499784, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [11, 19], 2, 1503128, [dE232, dE224]⟩,
  ⟨1, [3, 5, 7, 13, 19], 1, 1504230, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨3, [5, 7, 11, 17], 1, 1518440, [dE230, dE226, dE224]⟩,
  ⟨3, [3, 5, 19, 23], 1, 1520760, [dE227, dE225, dE224]⟩,
  ⟨1, [23], 3, 1530098, [dE149, dE91]⟩,
  ⟨1, [3, 5, 7, 11, 23], 1, 1540770, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 11, 13], 2, 1542684, [dE175, dE182, dE167, dE166]⟩,
  ⟨1, [3, 5, 7, 17, 19, 23], 0, 1560090, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [7, 11, 13, 17, 23], 0, 1565564, [dE178, dE170, dE166]⟩,
  ⟨2, [19, 23], 2, 1571452, [dE202, dE214, dE166]⟩,
  ⟨3, [3, 7, 17, 19], 1, 1573656, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 11, 13, 19], 1, 1575860, [dE176, dE168, dE166]⟩,
  ⟨2, [5, 7, 17, 23], 1, 1587460, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [13, 17], 2, 1589432, [dE252, dE238, dE245, dE224]⟩,
  ⟨3, [5, 7, 13, 19, 23], 0, 1590680, [dE230, dE226, dE224]⟩,
  ⟨1, [3, 13, 23], 2, 1612806, [dE108, dE92, dE91]⟩,
  ⟨2, [5, 11, 17, 19, 23], 0, 1634380, [dE176, dE168, dE166]⟩,
  ⟨2, [5, 7, 13], 2, 1636180, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [5, 13, 19, 23], 1, 1647490, [dE109, dE93, dE91]⟩,
  ⟨3, [3, 7, 11], 2, 1661352, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 11, 19, 23], 1, 1672836, [dE175, dE167, dE166]⟩,
  ⟨1, [3, 5, 11, 13, 17, 23], 0, 1677390, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 11, 17], 2, 1681130, [dE101, dE93, dE91]⟩,
  ⟨3, [3, 11, 13, 17], 1, 1691976, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [5, 7, 11, 19], 1, 1697080, [dE230, dE226, dE224]⟩,
  ⟨1, [7, 13, 17, 19], 1, 1704794, [dE111, dE95, dE91]⟩,
  ⟨3, [17, 19, 23], 1, 1723528, [dE245, dE224]⟩,
  ⟨2, [13], 3, 1729676, [dE181, dE166]⟩,
  ⟨2, [3, 7, 23], 2, 1736868, [dE171, dE167, dE166]⟩,
  ⟨2, [3, 5, 7, 11, 13], 1, 1741740, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [3, 17, 19], 2, 1742262, [dE120, dE134, dE92, dE91]⟩,
  ⟨1, [7, 11, 17, 23], 1, 1746206, [dE103, dE95, dE91]⟩,
  ⟨2, [7, 11, 13, 19, 23], 0, 1749748, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 5, 7, 13, 17, 19], 0, 1763580, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [3, 13, 17, 23], 1, 1768884, [dE182, dE167, dE166]⟩,
  ⟨2, [5, 7, 19, 23], 1, 1774220, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [13, 19], 2, 1776424, [dE259, dE238, dE253, dE224]⟩,
  ⟨3, [5, 7, 13, 17], 1, 1794520, [dE230, dE226, dE224]⟩,
  ⟨1, [7, 11, 13], 2, 1799798, [dE103, dE95, dE91]⟩,
  ⟨2, [3, 5, 7, 11, 17, 23], 0, 1806420, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [11, 23], 2, 1819576, [dE232, dE224]⟩,
  ⟨1, [3, 5, 7, 13, 23], 1, 1820910, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 17], 2, 1833960, [dE227, dE225, dE224]⟩,
  ⟨3, [5, 11, 13, 17, 19], 0, 1847560, [dE234, dE226, dE224]⟩,
  ⟨3, [7], 3, 1862728, [dE228, dE224]⟩,
  ⟨1, [3, 5, 11, 13, 19, 23], 0, 1874730, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 11, 19], 2, 1878910, [dE101, dE93, dE91]⟩,
  ⟨3, [3, 11, 13, 19], 1, 1891032, [dE233, dE239, dE225, dE224]⟩,
  ⟨3, [3, 7, 17, 23], 1, 1904952, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 11, 13, 23], 1, 1907620, [dE176, dE168, dE166]⟩,
  ⟨2, [5, 13, 17, 19, 23], 0, 1931540, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 13, 17, 19], 0, 1939938, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11, 19, 23], 1, 1951642, [dE103, dE95, dE91]⟩,
  ⟨3, [3, 11, 17, 19, 23], 0, 1961256, [dE233, dE225, dE224]⟩]
def strsEven21 : List StrE := [
  ⟨3, [3, 7, 13], 2, 1963416, [dE229, dE225, dE224]⟩,
  ⟨1, [3, 5, 7, 17, 19], 1, 1967070, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [7, 11, 13, 17], 1, 1973972, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 13, 19, 23], 1, 1976988, [dE182, dE167, dE166]⟩,
  ⟨1, [5, 13, 17], 2, 1986790, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 5], 3, 1995780, [dE169, dE167, dE166]⟩,
  ⟨3, [5, 7, 13, 19], 1, 2005640, [dE230, dE226, dE224]⟩,
  ⟨2, [3, 11, 17], 2, 2017356, [dE175, dE167, dE166]⟩,
  ⟨2, [3, 5, 7, 11, 19, 23], 0, 2018940, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 5, 7, 11, 13, 17], 0, 2042040, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [3, 5, 19], 2, 2049720, [dE227, dE225, dE224]⟩,
  ⟨3, [5, 7, 11, 23], 1, 2054360, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 11, 17, 19], 1, 2060740, [dE176, dE168, dE166]⟩,
  ⟨1, [7, 13, 17, 23], 1, 2063698, [dE111, dE95, dE91]⟩,
  ⟨1, [3, 5, 7, 11], 2, 2076690, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨3, [5, 7, 17, 19, 23], 0, 2080120, [dE230, dE226, dE224]⟩,
  ⟨1, [3, 17, 23], 2, 2109054, [dE120, dE92, dE91]⟩,
  ⟨1, [3, 5, 11, 13, 17], 1, 2114970, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [11, 13, 17, 19, 23], 0, 2124694, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [3, 7, 19, 23], 1, 2129064, [dE229, dE225, dE224]⟩,
  ⟨2, [3, 5, 7, 13, 17, 23], 0, 2134860, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [5, 7, 17], 2, 2139620, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [13, 23], 2, 2150408, [dE238, dE261, dE224]⟩,
  ⟨1, [5, 17, 19, 23], 1, 2154410, [dE121, dE93, dE91]⟩,
  ⟨1, [3, 11], 3, 2195358, [dE100, dE92, dE91]⟩,
  ⟨2, [7, 11, 13, 19], 1, 2206204, [dE178, dE170, dE166]⟩,
  ⟨1, [5, 13, 19], 2, 2220530, [dE109, dE93, dE91]⟩,
  ⟨3, [5, 11, 13, 17, 23], 0, 2236520, [dE234, dE226, dE224]⟩,
  ⟨2, [3, 11, 19], 2, 2254692, [dE175, dE167, dE166]⟩,
  ⟨2, [17], 3, 2261884, [dE191, dE166]⟩,
  ⟨1, [5, 11, 23], 2, 2274470, [dE101, dE93, dE91]⟩,
  ⟨2, [3, 5, 7, 11, 17], 1, 2277660, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 5, 7, 11, 13, 19], 0, 2282280, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [7, 11, 17, 19, 23], 0, 2288132, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 11, 13, 23], 1, 2289144, [dE233, dE239, dE225, dE224]⟩,
  ⟨1, [7, 13, 19, 23], 1, 2306486, [dE111, dE95, dE91]⟩,
  ⟨3, [3, 13, 17, 19, 23], 0, 2317848, [dE239, dE225, dE224]⟩,
  ⟨3, [17, 19], 2, 2323016, [dE245, dE224]⟩,
  ⟨1, [5, 7], 3, 2328410, [dE97, dE93, dE95, dE91]⟩,
  ⟨1, [3, 7, 11, 13, 17, 23], 0, 2348346, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11, 17], 2, 2353582, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 19, 23], 2, 2357178, [dE134, dE92, dE91]⟩,
  ⟨1, [3, 5, 11, 13, 19], 1, 2363790, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [3, 5, 7, 17, 23], 1, 2381190, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 13, 17], 2, 2384148, [dE182, dE167, dE166]⟩,
  ⟨2, [3, 5, 7, 13, 19, 23], 0, 2386020, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [5, 7, 19], 2, 2391340, [dE172, dE168, dE170, dE166]⟩,
  ⟨3, [5, 7, 13, 23], 1, 2427880, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 13, 17, 19], 1, 2435420, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 5, 11, 17, 19, 23], 0, 2451570, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [3, 5, 7, 13], 2, 2454270, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨3, [3, 11, 17, 19], 1, 2472888, [dE233, dE225, dE224]⟩,
  ⟨3, [3, 5, 23], 2, 2481240, [dE227, dE225, dE224]⟩,
  ⟨2, [5, 11, 17, 23], 1, 2494580, [dE176, dE168, dE166]⟩,
  ⟨3, [5, 11, 13, 19, 23], 0, 2499640, [dE234, dE226, dE224]⟩,
  ⟨2, [19], 3, 2527988, [dE202, dE166]⟩,
  ⟨2, [3, 5, 7, 11, 19], 1, 2545620, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 7, 17], 2, 2567544, [dE229, dE225, dE224]⟩,
  ⟨2, [5, 11, 13], 2, 2571140, [dE176, dE168, dE166]⟩,
  ⟨2, [3, 17, 19, 23], 1, 2585292, [dE167, dE166]⟩]
def strsEven22 : List StrE := [
  ⟨3, [7, 11, 13, 17, 19], 0, 2586584, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨1, [3, 13], 3, 2594514, [dE108, dE92, dE91]⟩,
  ⟨3, [5, 7, 17, 19], 1, 2622760, [dE230, dE226, dE224]⟩,
  ⟨1, [3, 7, 11, 13, 19, 23], 0, 2624622, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11, 19], 2, 2630474, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 5, 7, 19, 23], 1, 2661330, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 13, 19], 2, 2664636, [dE182, dE167, dE166]⟩,
  ⟨2, [7, 11, 13, 23], 1, 2670668, [dE178, dE170, dE166]⟩,
  ⟨1, [11, 13, 17, 19], 1, 2678962, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨1, [5, 13, 23], 2, 2688010, [dE109, dE93, dE91]⟩,
  ⟨2, [3, 5, 7, 13, 17], 1, 2691780, [dE173, dE169, dE167, dE166]⟩,
  ⟨2, [7, 13, 17, 19, 23], 0, 2704156, [dE170, dE166]⟩,
  ⟨1, [], 4, 2727566, [dE91]⟩,
  ⟨2, [3, 11, 23], 2, 2729364, [dE175, dE167, dE166]⟩,
  ⟨3, [3, 5, 7, 11, 13, 23], 0, 2762760, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [5, 7, 11], 2, 2768920, [dE230, dE226, dE224]⟩,
  ⟨2, [3, 5, 11, 13, 17, 19], 0, 2771340, [dE169, dE167, dE166]⟩,
  ⟨1, [7, 13, 17], 2, 2781506, [dE111, dE95, dE91]⟩,
  ⟨2, [5, 11, 19, 23], 1, 2788060, [dE176, dE168, dE166]⟩,
  ⟨2, [3, 7], 3, 2794092, [dE171, dE167, dE166]⟩,
  ⟨3, [17, 23], 2, 2812072, [dE245, dE224]⟩,
  ⟨3, [5, 11, 13, 17], 1, 2819960, [dE234, dE226, dE224]⟩,
  ⟨1, [3, 5, 11, 13, 23], 1, 2861430, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨3, [3, 7, 19], 2, 2869608, [dE229, dE225, dE224]⟩,
  ⟨2, [7, 11, 17, 19], 1, 2885036, [dE178, dE170, dE166]⟩,
  ⟨2, [5, 7, 23], 2, 2894780, [dE172, dE168, dE170, dE166]⟩,
  ⟨1, [3, 5, 13, 17, 19, 23], 0, 2897310, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 17, 19], 2, 2903770, [dE121, dE93, dE91]⟩,
  ⟨3, [3, 13, 17, 19], 1, 2922504, [dE239, dE225, dE224]⟩,
  ⟨3, [11], 3, 2927144, [dE232, dE224]⟩,
  ⟨2, [5, 13, 17, 23], 1, 2948140, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 13, 17], 1, 2960958, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 5, 7, 11, 17, 19], 0, 2984520, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [3, 11, 17, 23], 1, 2993496, [dE233, dE225, dE224]⟩,
  ⟨2, [3, 5, 7, 13, 19], 1, 3008460, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [7, 17, 19, 23], 1, 3016174, [dE95, dE91]⟩,
  ⟨2, [23], 3, 3060196, [dE214, dE166]⟩,
  ⟨2, [3, 5, 7, 11, 23], 1, 3081540, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 11, 13], 2, 3085368, [dE233, dE239, dE225, dE224]⟩,
  ⟨1, [3, 5, 11, 17, 19], 1, 3091110, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [7, 13, 19], 2, 3108742, [dE111, dE95, dE91]⟩,
  ⟨2, [3, 5, 7, 17, 19, 23], 0, 3120180, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 17, 23], 0, 3131128, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨3, [19, 23], 2, 3142904, [dE253, dE261, dE224]⟩,
  ⟨3, [5, 11, 13, 19], 1, 3151720, [dE234, dE226, dE224]⟩,
  ⟨3, [5, 7, 17, 23], 1, 3174920, [dE230, dE226, dE224]⟩,
  ⟨1, [7, 11, 23], 2, 3184258, [dE103, dE95, dE91]⟩,
  ⟨1, [3, 5, 7, 17], 2, 3209430, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [3, 13, 23], 2, 3225612, [dE182, dE167, dE166]⟩,
  ⟨1, [5, 7, 11, 13, 17, 19], 0, 3233230, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨1, [11, 13, 17, 23], 1, 3242954, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨3, [5, 11, 17, 19, 23], 0, 3268760, [dE234, dE226, dE224]⟩,
  ⟨3, [5, 7, 13], 2, 3272360, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 13, 19, 23], 1, 3294980, [dE183, dE168, dE166]⟩,
  ⟨1, [3, 7, 11, 13, 19], 1, 3309306, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 11, 19, 23], 1, 3345672, [dE233, dE225, dE224]⟩,
  ⟨2, [3, 5, 11, 13, 17, 23], 0, 3354780, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 11, 17], 2, 3362260, [dE176, dE168, dE166]⟩,
  ⟨1, [3, 17], 3, 3392826, [dE120, dE92, dE91]⟩,
  ⟨2, [7, 13, 17, 19], 1, 3409588, [dE170, dE166]⟩]
def strsEven23 : List StrE := [
  ⟨1, [3, 7, 11, 17, 19, 23], 0, 3432198, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [13], 3, 3459352, [dE238, dE224]⟩,
  ⟨3, [3, 7, 23], 2, 3473736, [dE229, dE225, dE224]⟩,
  ⟨3, [3, 5, 7, 11, 13], 1, 3483480, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [3, 17, 19], 2, 3484524, [dE167, dE166]⟩,
  ⟨2, [7, 11, 17, 23], 1, 3492412, [dE178, dE170, dE166]⟩,
  ⟨3, [7, 11, 13, 19, 23], 0, 3499496, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨1, [5, 17, 23], 2, 3515090, [dE121, dE93, dE91]⟩,
  ⟨3, [3, 5, 7, 13, 17, 19], 0, 3527160, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [3, 13, 17, 23], 1, 3537768, [dE239, dE225, dE224]⟩,
  ⟨3, [5, 7, 19, 23], 1, 3548440, [dE230, dE226, dE224]⟩,
  ⟨1, [3, 5, 7, 19], 2, 3587010, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨2, [7, 11, 13], 2, 3599596, [dE178, dE170, dE166]⟩,
  ⟨3, [3, 5, 7, 11, 17, 23], 0, 3612840, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [11, 13, 19, 23], 1, 3624478, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨2, [3, 5, 7, 13, 23], 1, 3641820, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [3, 5, 13, 17, 19], 1, 3653130, [dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 11], 3, 3658930, [dE101, dE93, dE91]⟩,
  ⟨1, [3, 5, 11, 17, 23], 1, 3741870, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨2, [3, 5, 11, 13, 19, 23], 0, 3749460, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 11, 19], 2, 3757820, [dE176, dE168, dE166]⟩,
  ⟨1, [7, 13, 23], 2, 3763214, [dE111, dE95, dE91]⟩,
  ⟨1, [3, 19], 3, 3791982, [dE134, dE92, dE91]⟩,
  ⟨3, [5, 11, 13, 23], 1, 3815240, [dE234, dE226, dE224]⟩,
  ⟨1, [3, 5, 11, 13], 2, 3856710, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨3, [5, 13, 17, 19, 23], 0, 3863080, [dE226, dE224]⟩,
  ⟨2, [3, 7, 11, 13, 17, 19], 0, 3879876, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 11, 19, 23], 1, 3903284, [dE178, dE170, dE166]⟩,
  ⟨1, [5, 7, 11, 13, 17, 23], 0, 3913910, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨1, [5, 19, 23], 2, 3928630, [dE93, dE91]⟩,
  ⟨2, [3, 5, 7, 17, 19], 1, 3934140, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 17], 1, 3947944, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨3, [3, 13, 19, 23], 1, 3953976, [dE239, dE225, dE224]⟩,
  ⟨2, [5, 13, 17], 2, 3973580, [dE183, dE168, dE166]⟩,
  ⟨3, [3, 5], 3, 3991560, [dE227, dE225, dE224]⟩,
  ⟨1, [3, 7, 11, 13, 23], 1, 4006002, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [3, 11, 17], 2, 4034712, [dE233, dE225, dE224]⟩,
  ⟨3, [3, 5, 7, 11, 19, 23], 0, 4037880, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [3, 7, 13, 17, 19, 23], 0, 4056234, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 17, 19], 2, 4065278, [dE95, dE91]⟩,
  ⟨3, [5, 11, 17, 19], 1, 4121480, [dE234, dE226, dE224]⟩,
  ⟨2, [7, 13, 17, 23], 1, 4127396, [dE170, dE166]⟩,
  ⟨2, [3, 5, 7, 11], 2, 4153380, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [3, 5, 11, 19, 23], 1, 4182090, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨2, [3, 17, 23], 2, 4218108, [dE167, dE166]⟩,
  ⟨2, [3, 5, 11, 13, 17], 1, 4229940, [dE169, dE167, dE166]⟩,
  ⟨2, [11, 13, 17, 19, 23], 0, 4249388, [dE174, dE181, dE214, dE166]⟩,
  ⟨3, [3, 5, 7, 13, 17, 23], 0, 4269720, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [5, 7, 17], 2, 4279240, [dE230, dE226, dE224]⟩,
  ⟨2, [5, 17, 19, 23], 1, 4308820, [dE168, dE166]⟩,
  ⟨1, [5, 13], 3, 4324190, [dE109, dE93, dE91]⟩,
  ⟨1, [3, 7, 11, 17, 19], 1, 4327554, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨1, [3, 5, 7, 23], 2, 4342170, [dE98, dE94, dE96, dE92, dE93, dE95, dE91]⟩,
  ⟨1, [11, 13, 17], 2, 4370938, [dE115, dE99, dE107, dE119, dE91]⟩,
  ⟨1, [5, 7, 11, 13, 19, 23], 0, 4374370, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨2, [3, 11], 3, 4390716, [dE175, dE167, dE166]⟩,
  ⟨3, [7, 11, 13, 19], 1, 4412408, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨1, [3, 5, 13, 17, 23], 1, 4422210, [dE94, dE92, dE93, dE91]⟩,
  ⟨2, [5, 13, 19], 2, 4441060, [dE183, dE168, dE166]⟩,
  ⟨3, [3, 11, 19], 2, 4509384, [dE233, dE225, dE224]⟩]
def strsEven24 : List StrE := [
  ⟨3, [17], 3, 4523768, [dE245, dE224]⟩,
  ⟨2, [5, 11, 23], 2, 4548940, [dE176, dE168, dE166]⟩,
  ⟨3, [3, 5, 7, 11, 17], 1, 4555320, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [7, 11, 17, 19, 23], 0, 4576264, [dE236, dE228, dE232, dE224]⟩,
  ⟨1, [3, 23], 3, 4590294, [dE92, dE91]⟩,
  ⟨2, [7, 13, 19, 23], 1, 4612972, [dE170, dE166]⟩,
  ⟨2, [5, 7], 3, 4656820, [dE172, dE168, dE170, dE166]⟩,
  ⟨2, [3, 7, 11, 13, 17, 23], 0, 4696692, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 11, 17], 2, 4707164, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 19, 23], 2, 4714356, [dE167, dE166]⟩,
  ⟨2, [3, 5, 11, 13, 19], 1, 4727580, [dE169, dE167, dE166]⟩,
  ⟨1, [11, 17, 19, 23], 1, 4739702, [dE99, dE119, dE91]⟩,
  ⟨2, [3, 5, 7, 17, 23], 1, 4762380, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 13, 17], 2, 4768296, [dE239, dE225, dE224]⟩,
  ⟨3, [3, 5, 7, 13, 19, 23], 0, 4772040, [dE231, dE227, dE225, dE224]⟩,
  ⟨3, [5, 7, 19], 2, 4782680, [dE230, dE226, dE224]⟩,
  ⟨3, [5, 13, 17, 19], 1, 4870840, [dE226, dE224]⟩,
  ⟨1, [11, 13, 19], 2, 4885166, [dE115, dE99, dE107, dE91]⟩,
  ⟨2, [3, 5, 11, 17, 19, 23], 0, 4903140, [dE169, dE167, dE166]⟩,
  ⟨2, [3, 5, 7, 13], 2, 4908540, [dE173, dE169, dE167, dE166]⟩,
  ⟨1, [7, 17, 23], 2, 4921126, [dE95, dE91]⟩,
  ⟨1, [5, 7, 11, 13, 17], 1, 4934930, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨1, [3, 5, 13, 19, 23], 1, 4942470, [dE94, dE92, dE93, dE91]⟩,
  ⟨3, [5, 11, 17, 23], 1, 4989160, [dE234, dE226, dE224]⟩,
  ⟨1, [3, 5, 11, 17], 2, 5043390, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨3, [19], 3, 5055976, [dE253, dE224]⟩,
  ⟨3, [3, 5, 7, 11, 19], 1, 5091240, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [3, 7, 13, 17, 19], 1, 5114382, [dE96, dE92, dE95, dE91]⟩,
  ⟨1, [7, 11], 3, 5122502, [dE103, dE95, dE91]⟩,
  ⟨3, [5, 11, 13], 2, 5142280, [dE234, dE226, dE224]⟩,
  ⟨3, [3, 17, 19, 23], 1, 5170584, [dE225, dE224]⟩,
  ⟨2, [3, 13], 3, 5189028, [dE182, dE167, dE166]⟩,
  ⟨1, [3, 7, 11, 17, 23], 1, 5238618, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨2, [3, 7, 11, 13, 19, 23], 0, 5249244, [dE171, dE182, dE167, dE166]⟩,
  ⟨2, [7, 11, 19], 2, 5260948, [dE178, dE170, dE166]⟩,
  ⟨2, [3, 5, 7, 19, 23], 1, 5322660, [dE173, dE169, dE167, dE166]⟩,
  ⟨3, [3, 13, 19], 2, 5329272, [dE239, dE225, dE224]⟩,
  ⟨3, [7, 11, 13, 23], 1, 5341336, [dE236, dE242, dE228, dE232, dE224]⟩,
  ⟨2, [11, 13, 17, 19], 1, 5357924, [dE174, dE181, dE166]⟩,
  ⟨2, [5, 13, 23], 2, 5376020, [dE183, dE168, dE166]⟩,
  ⟨3, [3, 5, 7, 13, 17], 1, 5383560, [dE231, dE227, dE225, dE224]⟩,
  ⟨1, [3, 7, 11, 13], 2, 5399394, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [7, 13, 17, 19, 23], 0, 5408312, [dE242, dE228, dE224]⟩,
  ⟨2, [], 4, 5455132, [dE166]⟩,
  ⟨3, [3, 11, 23], 2, 5458728, [dE233, dE225, dE224]⟩,
  ⟨1, [7, 19, 23], 2, 5500082, [dE95, dE91]⟩,
  ⟨1, [5, 7, 11, 13, 19], 1, 5515510, [dE105, dE109, dE93, dE95, dE91]⟩,
  ⟨3, [3, 5, 11, 13, 17, 19], 0, 5542680, [dE227, dE225, dE224]⟩,
  ⟨2, [7, 13, 17], 2, 5563012, [dE170, dE166]⟩,
  ⟨3, [5, 11, 19, 23], 1, 5576120, [dE234, dE226, dE224]⟩,
  ⟨3, [3, 7], 3, 5588184, [dE229, dE225, dE224]⟩,
  ⟨1, [13, 17, 19, 23], 1, 5601466, [dE107, dE119, dE91]⟩,
  ⟨1, [3, 5, 11, 19], 2, 5636730, [dE102, dE94, dE92, dE93, dE91]⟩,
  ⟨1, [5, 17], 3, 5654710, [dE121, dE93, dE91]⟩,
  ⟨1, [5, 7, 11, 17, 19, 23], 0, 5720330, [dE105, dE93, dE95, dE91]⟩,
  ⟨2, [3, 5, 11, 13, 23], 1, 5722860, [dE169, dE167, dE166]⟩,
  ⟨3, [7, 11, 17, 19], 1, 5770072, [dE236, dE228, dE232, dE224]⟩,
  ⟨3, [5, 7, 23], 2, 5789560, [dE230, dE226, dE224]⟩,
  ⟨2, [3, 5, 13, 17, 19, 23], 0, 5794620, [dE169, dE167, dE166]⟩,
  ⟨2, [5, 17, 19], 2, 5807540, [dE168, dE166]⟩]
def strsEven25 : List StrE := [
  ⟨1, [3, 7, 11, 19, 23], 1, 5854926, [dE104, dE96, dE92, dE95, dE91]⟩,
  ⟨3, [5, 13, 17, 23], 1, 5896280, [dE226, dE224]⟩,
  ⟨1, [11, 13, 23], 2, 5913622, [dE115, dE99, dE107, dE149, dE91]⟩,
  ⟨2, [3, 7, 11, 13, 17], 1, 5921916, [dE171, dE182, dE167, dE166]⟩,
  ⟨1, [3, 5, 13, 17], 2, 5960370, [dE94, dE92, dE93, dE91]⟩,
  ⟨3, [3, 5, 7, 13, 19], 1, 6016920, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [7, 17, 19, 23], 1, 6032348, [dE170, dE166]⟩,
  ⟨1, [7, 13], 3, 6053866, [dE111, dE95, dE91]⟩,
  ⟨3, [23], 3, 6120392, [dE261, dE224]⟩,
  ⟨3, [3, 5, 7, 11, 23], 1, 6163080, [dE231, dE227, dE225, dE224]⟩,
  ⟨2, [3, 5, 11, 17, 19], 1, 6182220, [dE169, dE167, dE166]⟩,
  ⟨1, [3, 7, 13, 17, 23], 1, 6191094, [dE96, dE92, dE95, dE91]⟩]
def strsEven : List StrE :=
  strsEven0 ++ (strsEven1 ++ (strsEven2 ++ (strsEven3 ++ (strsEven4 ++ (strsEven5 ++ (strsEven6 ++ (strsEven7 ++ (strsEven8 ++ (strsEven9 ++ (strsEven10 ++ (strsEven11 ++ (strsEven12 ++ (strsEven13 ++ (strsEven14 ++ (strsEven15 ++ (strsEven16 ++ (strsEven17 ++ (strsEven18 ++ (strsEven19 ++ (strsEven20 ++ (strsEven21 ++ (strsEven22 ++ (strsEven23 ++ (strsEven24 ++ (strsEven25)))))))))))))))))))))))))
def strsAll : Strs := ⟨strsAny, [], strsEven⟩
def admPre : List Nat := [0, 189, 365, 543, 719, 894, 1073, 1250, 1427, 1603, 1779, 1955, 2134, 2310, 2487, 2663, 2838, 3017, 3193, 3369, 3546, 3719, 3898, 4076, 4251, 4428, 4605, 4783, 4960, 5136, 5311, 5488, 5664, 5842, 6018, 6192, 6370, 6546, 6725, 6902]
def tabC0 : List (Nat × PSt) := [
  (23, ⟨9, 2, 443821546832839986570070180315, 9377367375770356872299911960⟩),
  (29, ⟨10, 3, 445010607474932733300153414560, 10566428017863103602383146205⟩),
  (31, ⟨11, 3, 446051190201259476276220011855, 10566428017863103602383146205⟩),
  (37, ⟨12, 4, 446781650391179125655328850424, 11296888207782752981491984774⟩),
  (89, ⟨24, 9, 450322507043644043393624840592, 12830414896095334809511516905⟩),
  (109, ⟨29, 12, 450792589331760494931904042853, 13118893720471089748419725131⟩),
  (116, ⟨30, 13, 450870904000097874523101474132, 13197208388808469339617156410⟩),
  (119, ⟨30, 13, 450870904000097874523101474132, 13197208388808469339617156410⟩),
  (120, ⟨30, 13, 450870904000097874523101474132, 13197208388808469339617156410⟩),
  (132, ⟨32, 13, 450991175786588653378442763862, 13197208388808469339617156410⟩),
  (150, ⟨35, 15, 451141255301694234732265375981, 13295530748487312946946315809⟩),
  (200, ⟨46, 20, 451499600418268035271234293801, 13452650431011593660122936438⟩),
  (300, ⟨62, 28, 451756528468535009276860998086, 13573662347013743997367385772⟩),
  (1435, ⟨227, 111, 452162228868285399256335234929, 13772748916797466985653928878⟩),
  (1546, ⟨243, 115, 452169493260561528668347226554, 13774578157531329295668395644⟩),
  (1674, ⟨263, 125, 452177246421548904354721076782, 13778439349758022054148059582⟩),
  (1822, ⟨280, 135, 452182815029751028542164386994, 13781741226083186971101248007⟩),
  (1993, ⟨301, 145, 452188605007691009357731128978, 13784468608292779212229752883⟩),
  (2000, ⟨303, 146, 452189106009569515775438624162, 13784719359983660551765345707⟩),
  (2030, ⟨308, 148, 452190334626316910118334171030, 13785208068256680595267782791⟩),
  (2069, ⟨312, 150, 452191280980383165250978724364, 13785678930256253488769080500⟩),
  (2187, ⟨327, 158, 452194612651407039301320619003, 13787450592646424052738294904⟩),
  (2191, ⟨327, 158, 452194612651407039301320619003, 13787450592646424052738294904⟩),
  (2196, ⟨327, 158, 452194612651407039301320619003, 13787450592646424052738294904⟩),
  (2240, ⟨333, 161, 452195830227777072258136198532, 13788057340230120317309577331⟩),
  (2368, ⟨350, 170, 452199038085847850090621355741, 13789750817413412700983705690⟩),
  (2377, ⟨352, 171, 452199392956959545879295317207, 13789927804522910554926509474⟩),
  (2420, ⟨359, 175, 452200612252667847083794535162, 13790625216820192593861066009⟩),
  (2473, ⟨366, 178, 452201778998778635638462828900, 13791124937026946429934011634⟩),
  (2481, ⟨367, 179, 452201941983909991060301760800, 13791287922158301851772943534⟩),
  (2522, ⟨369, 180, 452202258946093499449041845930, 13791445267651714504018476142⟩),
  (2577, ⟨375, 182, 452203185328241510876180578474, 13791752121493079934711936589⟩),
  (2624, ⟨381, 186, 452204071854871568759211140268, 13792339341780586826412544432⟩),
  (2677, ⟨388, 189, 452205062631690994472463603900, 13792764777515079953100946218⟩),
  (2730, ⟨398, 193, 452206431447263645220311776445, 13793311101633909353676848758⟩),
  (2785, ⟨404, 197, 452207223181348985210481070638, 13793838146424741184000317996⟩),
  (2819, ⟨410, 200, 452207988515767570315407122233, 13794221990313810930083845510⟩),
  (2841, ⟨412, 202, 452208237358245677840799496375, 13794470832791918455476219652⟩),
  (2898, ⟨419, 205, 452209088569511996606593250124, 13794834667420429210145369664⟩),
  (2955, ⟨425, 208, 452209790095470908150667325841, 13795185039175275409788943355⟩),
  (3015, ⟨432, 211, 452210577622346544486152987723, 13795523885856527244066925500⟩),
  (3098, ⟨442, 216, 452211649418710113071167960941, 13796059537300731024902436334⟩),
  (3136, ⟨445, 218, 452211958332394051357795828191, 13796265656633301154691616395⟩),
  (3199, ⟨452, 221, 452212654671783814036869733560, 13796565677230467653666429779⟩),
  (3263, ⟨461, 227, 452213515715065938658436467495, 13797140478414178623671552248⟩),
  (3328, ⟨468, 229, 452214156719457892363762090052, 13797323358280112439958656592⟩),
  (3395, ⟨478, 233, 452215042909308233585512945125, 13797677080428641720906371785⟩),
  (3422, ⟨480, 234, 452215214906852452237007796597, 13797762927883380581963038918⟩),
  (3463, ⟨485, 238, 452215634366832490438922964292, 13798099001503309284245565222⟩),
  (3508, ⟨489, 239, 452215964392473974948362181014, 13798182099661928877578134607⟩),
  (3532, ⟨493, 241, 452216287043922782038284087140, 13798343241565014164513528212⟩),
  (3603, ⟨503, 246, 452217075980915254298436372234, 13798737589795999610949186005⟩),
  (3675, ⟨513, 250, 452217831886835021336216705443, 13799040355327113335771820731⟩),
  (3748, ⟨522, 255, 452218485698786708253290849523, 13799404941406306331422869941⟩),
  (3823, ⟨531, 260, 452219112211723815566116274338, 13799753395553387330720265581⟩),
  (3900, ⟨539, 265, 452219648687211483960492657591, 13800087859113818869653864499⟩),
  (3978, ⟨549, 267, 452220296386139333095292418112, 13800217815141244804317989409⟩),
  (4057, ⟨560, 273, 452220976596794988543139237254, 13800588826227660945390510809⟩),
  (4138, ⟨569, 277, 452221511019889751811860179999, 13800825995915405045693785240⟩),
  (4221, ⟨578, 282, 452222025837358588592849693406, 13801112054755966813609205566⟩),
  (4306, ⟨590, 289, 452222686873444502102990939531, 13801497219732764805707273934⟩),
  (4392, ⟨598, 293, 452223108802891726317120247439, 13801708225771625777915434163⟩),
  (4480, ⟨607, 298, 452223566540431197454969422711, 13801963598489901574988937166⟩),
  (4569, ⟨619, 304, 452224153534073122488803726658, 13802257443132056162960401034⟩),
  (4661, ⟨630, 309, 452224667905889674672819403468, 13802490479248704957517026161⟩),
  (4754, ⟨640, 313, 452225119377775861138494575071, 13802670496873050730827552330⟩),
  (4849, ⟨650, 318, 452225553933064810125853494707, 13802887279209810136013131168⟩),
  (4946, ⟨661, 324, 452226010879815407269922760128, 13803137097580544590475015336⟩),
  (5000, ⟨669, 328, 452226334178974578985408477369, 13803298842970054412617483750⟩),
  (5045, ⟨675, 330, 452226572495839042672725931366, 13803378365462931229402653948⟩),
  (5146, ⟨685, 334, 452226958587136830247045147961, 13803532579348495246409777741⟩),
  (5248, ⟨697, 340, 452227403275959852117375723492, 13803754236844208081667335322⟩),
  (5353, ⟨708, 346, 452227794144902243619313838581, 13803968468407395826543568268⟩),
  (5461, ⟨721, 353, 452228237238854892510109236909, 13804206881494603679398294880⟩),
  (5570, ⟨735, 358, 452228697602307609840872384176, 13804370697165122529649528704⟩),
  (5681, ⟨747, 364, 452229075954566317922193777947, 13804560083050763489423238892⟩),
  (5795, ⟨760, 371, 452229471656944975860326386684, 13804774179057257720577544377⟩),
  (5911, ⟨777, 380, 452229968294207109508239383062, 13805037195250769607302738736⟩),
  (6029, ⟨786, 383, 452230220588166686997673736378, 13805120879117535553034302941⟩),
  (6149, ⟨801, 391, 452230625324736746697162579131, 13805336599059584074838173685⟩),
  (6272, ⟨816, 398, 452231013320267771406405733899, 13805517353894802158787521501⟩),
  (6398, ⟨834, 408, 452231461312160114812788919862, 13805765895564890857091712079⟩),
  (6526, ⟨843, 414, 452231676671101913068829831861, 13805909281256823106730538236⟩),
  (6656, ⟨857, 421, 452231999797878393296438429233, 13806070702859886316732018850⟩),
  (6789, ⟨873, 430, 452232354683288333774161902463, 13806270251127673033675696458⟩),
  (6925, ⟨890, 437, 452232716602594364110275644149, 13806419513916364683342040346⟩),
  (7064, ⟨907, 444, 452233064142814367167959479050, 13806562643549274696055406520⟩),
  (7205, ⟨919, 450, 452233299970241209358931570768, 13806680580809695652457840742⟩),
  (7349, ⟨936, 459, 452233621663570457557968004720, 13806850309807597769008796911⟩),
  (7496, ⟨949, 467, 452233856760497648560178160155, 13806994867938159647214004136⟩),
  (7646, ⟨970, 477, 452234223599066515998978934185, 13807169870917084948200840084⟩),
  (7799, ⟨987, 487, 452234508991827414461358100956, 13807337585586817890158321620⟩),
  (7955, ⟨1005, 497, 452234798383678836747426988986, 13807498605473286068228700218⟩),
  (8114, ⟨1020, 506, 452235029780224984689533645971, 13807637287653566062067614655⟩),
  (8276, ⟨1038, 514, 452235297308579369954179852471, 13807755843406882705821181299⟩),
  (8442, ⟨1055, 523, 452235540764062151417204371984, 13807884926384278167649226838⟩),
  (8611, ⟨1072, 532, 452235774396547041288603535229, 13808008234791116346784393101⟩),
  (8783, ⟨1095, 544, 452236078267724272291534808062, 13808166835441192408425305544⟩),
  (8959, ⟨1113, 552, 452236307088203900386615099413, 13808268227283839034444837479⟩),
  (9138, ⟨1133, 561, 452236551518033281591213124683, 13808378043223946781677229710⟩),
  (9321, ⟨1153, 572, 452236786377601073250458391042, 13808507373632346084049811347⟩),
  (9507, ⟨1177, 584, 452237057162515808877349192414, 13808642866495597180609097448⟩),
  (9697, ⟨1197, 594, 452237273748290506784613651338, 13808750777533957229358756355⟩),
  (9891, ⟨1220, 603, 452237513169192187786425552552, 13808844730935172777261557544⟩),
  (10089, ⟨1237, 612, 452237683610562007421581685542, 13808935002454737249537515227⟩),
  (10291, ⟨1262, 622, 452237924611993671405122973971, 13809031314408134681975863573⟩),
  (10496, ⟨1283, 634, 452238119175737650676214033058, 13809142664890034270401987937⟩),
  (10706, ⟨1304, 642, 452238306060669385359869275358, 13809214206676270775082814224⟩),
  (10920, ⟨1327, 653, 452238502847454966404129551387, 13809308456282650158794930050⟩),
  (11139, ⟨1349, 663, 452238683501664167097310482699, 13809390723856640528380087515⟩),
  (11362, ⟨1372, 676, 452238865218149516627949957508, 13809493548197116571304963301⟩),
  (11589, ⟨1394, 682, 452239032352169072503846758583, 13809539272710776113741004614⟩),
  (11821, ⟨1417, 698, 452239199958936604802567685905, 13809656189925949714823314159⟩),
  (12057, ⟨1444, 709, 452239389428524519691924687416, 13809733117083207505202580602⟩),
  (12298, ⟨1470, 724, 452239564611140017197617419673, 13809834165047955604971854097⟩),
  (12544, ⟨1498, 739, 452239745737529093567572857997, 13809931331040012341884115678⟩),
  (12795, ⟨1525, 754, 452239914166991912661037482243, 13810025035573636759753421613⟩),
  (13051, ⟨1555, 770, 452240093562090633806571708366, 13810120778748936799860397055⟩),
  (13312, ⟨1580, 780, 452240237375406522285535548372, 13810178139568013878410345070⟩),
  (13578, ⟨1606, 794, 452240381315792602862698850740, 13810255544929801997022888082⟩),
  (13850, ⟨1636, 810, 452240540835694883382538273846, 13810340652624757622308477507⟩),
  (14127, ⟨1663, 822, 452240679096789515692950004825, 13810402156768093490471838847⟩),
  (14409, ⟨1688, 836, 452240801837985161806841487220, 13810470960887573886664346867⟩),
  (14697, ⟨1719, 852, 452240948409322542824060496583, 13810546396716257250978539783⟩),
  (14991, ⟨1754, 865, 452241107541874005071522928367, 13810605560246829058679723051⟩),
  (15291, ⟨1786, 884, 452241246785160506848565137716, 13810688345909521760285172017⟩),
  (15597, ⟨1818, 899, 452241381139642268813669291143, 13810751310249867993426074656⟩),
  (15909, ⟨1854, 916, 452241526308846392572548617007, 13810819769495392424305729459⟩),
  (16227, ⟨1885, 930, 452241646392656569900564674670, 13810873999298496162518222691⟩),
  (16552, ⟨1915, 948, 452241758121018489719344816407, 13810941110546721788230818819⟩),
  (16883, ⟨1947, 960, 452241872736252258913965742845, 13810984334036147081485563154⟩),
  (17220, ⟨1983, 977, 452241996595477402765565064039, 13811042910679599717422362777⟩),
  (17565, ⟨2018, 993, 452242112229584622075132097442, 13811095813971473174675273373⟩),
  (17916, ⟨2053, 1010, 452242223516982326783855774220, 13811150031453115757969536021⟩),
  (18274, ⟨2094, 1034, 452242348741216535439416428079, 13811223299790049714122544675⟩),
  (18640, ⟨2130, 1055, 452242454584818150629278325477, 13811285000135739523341109786⟩),
  (19013, ⟨2161, 1070, 452242542010512617708989468405, 13811327253351696260352360382⟩),
  (19393, ⟨2196, 1088, 452242636844293139259857763088, 13811376024406513436987322649⟩),
  (19781, ⟨2239, 1110, 452242749123407719576191806512, 13811433509835009523111911911⟩),
  (20177, ⟨2283, 1135, 452242859179580166155436662845, 13811496058804195251055203919⟩),
  (20580, ⟨2321, 1154, 452242950647477690815052450392, 13811541841906611318155985864⟩),
  (20992, ⟨2360, 1171, 452243040847563854819611521266, 13811581159723006372516879984⟩),
  (21411, ⟨2404, 1191, 452243138753640082854472685170, 13811625667791846477175782858⟩),
  (21840, ⟨2449, 1214, 452243234965308035456349202434, 13811674849724365132038403350⟩),
  (22276, ⟨2494, 1235, 452243327495117799596573233527, 13811718018042482933657874785⟩),
  (22722, ⟨2539, 1258, 452243416333576576247104226513, 13811763365746679632691005255⟩),
  (23176, ⟨2586, 1280, 452243505522556878038344708636, 13811805126650719845999686680⟩),
  (23640, ⟨2631, 1304, 452243587532828629375107961378, 13811848872453878271911882660⟩),
  (24113, ⟨2685, 1334, 452243682084774056400151115896, 13811901398859923021297343029⟩),
  (24595, ⟨2726, 1355, 452243751204733120977698280292, 13811936839487488280509189482⟩),
  (25087, ⟨2769, 1376, 452243820836686166859600187832, 13811970774131665897198868658⟩),
  (25589, ⟨2818, 1401, 452243897182982294247865409393, 13812009720868168265006820418⟩),
  (26100, ⟨2868, 1427, 452243972101916628168588699047, 13812048682931610595664777174⟩),
  (26622, ⟨2918, 1455, 452244044192942590801252315041, 13812089017260626789166642369⟩),
  (27155, ⟨2976, 1483, 452244124518527059503486892604, 13812127877444508423024101177⟩),
  (27698, ⟨3021, 1506, 452244184298090166042145609110, 13812158399947735867263653058⟩),
  (28252, ⟨3077, 1530, 452244255998198043075100839542, 13812189133845696781051199419⟩),
  (28817, ⟨3139, 1560, 452244332045998381709134991582, 13812225931455862479503402712⟩),
  (29393, ⟨3193, 1584, 452244395732123405960265375435, 13812254293170385228817199332⟩),
  (29981, ⟨3243, 1609, 452244452532543458428975784571, 13812282710198997829132591034⟩),
  (30581, ⟨3301, 1639, 452244515813265659891460806790, 13812315414375179409915508589⟩),
  (31192, ⟨3361, 1671, 452244578635529244808347210431, 13812348970108266999678114707⟩),
  (31816, ⟨3419, 1698, 452244637123974292730666334079, 13812376211292798956435765516⟩),
  (32453, ⟨3483, 1731, 452244698985963821507045537309, 13812408075693427657025235919⟩),
  (33102, ⟨3548, 1763, 452244759472622747535384619573, 13812437821495780488242859202⟩),
  (33764, ⟨3615, 1797, 452244819379575777558684625540, 13812468162974613783075077443⟩),
  (34439, ⟨3679, 1829, 452244874408123863983915252667, 13812495672768873147373413310⟩),
  (35128, ⟨3745, 1857, 452244928984435980153490688945, 13812518819173270721396571567⟩),
  (35830, ⟨3805, 1888, 452244976705112449456074187617, 13812543471929028791895227667⟩),
  (36547, ⟨3874, 1924, 452245029440069757457606949346, 13812570930410555617158277878⟩),
  (37278, ⟨3948, 1960, 452245083810315014322118434202, 13812597330793213519310524052⟩),
  (38023, ⟨4018, 1994, 452245133227454971061314979753, 13812621384551727736926734645⟩),
  (38784, ⟨4087, 2031, 452245179960538975155031322134, 13812646457024806735450497391⟩),
  (39560, ⟨4161, 2066, 452245228192820052075800251912, 13812669270482966136961939560⟩),
  (40351, ⟨4233, 2100, 452245273326331576819958490066, 13812690542587855533944239991⟩),
  (41158, ⟨4306, 2133, 452245317257519542266898643646, 13812710363862864035152187659⟩),
  (41981, ⟨4390, 2176, 452245365868901241619732079199, 13812735254633622662571740137⟩),
  (42821, ⟨4477, 2220, 452245414252488095217944846858, 13812759704174365779329898890⟩),
  (43677, ⟨4551, 2257, 452245453813977193061025823959, 13812779474413728415243793286⟩),
  (44551, ⟨4632, 2301, 452245495414683462661747012337, 13812802077749266661375875438⟩),
  (45442, ⟨4714, 2341, 452245535912553955290453154681, 13812821808709333266842700370⟩),
  (46350, ⟨4793, 2383, 452245573391566290171268357403, 13812841739193027078178723563⟩),
  (47277, ⟨4873, 2420, 452245609924973109811323183661, 13812858593826228666819390775⟩),
  (48223, ⟨4964, 2468, 452245649880258415058531201067, 13812879656717012840237216992⟩),
  (49187, ⟨5055, 2514, 452245688226767087712772241662, 13812899018718584734053451027⟩),
  (50171, ⟨5152, 2557, 452245727514825542585493239753, 13812916445403646133283639705⟩),
  (51175, ⟨5236, 2598, 452245760229646664867052480849, 13812932390303935856581597537⟩),
  (52198, ⟨5337, 2649, 452245798055959497029520025106, 13812951478354110232448914967⟩),
  (53242, ⟨5432, 2703, 452245832205112841140911073206, 13812970884719560859858001239⟩),
  (54307, ⟨5523, 2749, 452245863690934412200347115704, 13812986796662329863869223668⟩),
  (55393, ⟨5625, 2801, 452245897635515630364852144603, 13813004093330181369023403002⟩),
  (56501, ⟨5729, 2856, 452245930852203730875490845166, 13813021649034784810359682079⟩),
  (57631, ⟨5836, 2906, 452245963751141479283557413548, 13813037016830045652961549631⟩),
  (58783, ⟨5946, 2962, 452245996248195029819312202268, 13813053574361530535208268219⟩),
  (59959, ⟨6054, 3016, 452246026902366143473404490178, 13813068910314745601951073936⟩)]
def tabC1 : List (Nat × PSt) := [
  (61158, ⟨6159, 3074, 452246055534828764436293882780, 13813084738487569415944704230⟩),
  (62382, ⟨6265, 3119, 452246083313129020614830352508, 13813096534484095709258337681⟩),
  (63629, ⟨6379, 3175, 452246112003533469731083075951, 13813110623676271180097558210⟩),
  (64902, ⟨6486, 3230, 452246137931053574265324144939, 13813123946869929451407357570⟩),
  (66200, ⟨6608, 3289, 452246166327173408731960377482, 13813137670761950519568880670⟩),
  (67524, ⟨6727, 3356, 452246192912878086054295516241, 13813152640121083232235655957⟩),
  (68874, ⟨6842, 3403, 452246217658926137217982395898, 13813162745971987578159312672⟩),
  (70252, ⟨6964, 3462, 452246242860331660634655142749, 13813174925255280352609079770⟩),
  (71657, ⟨7093, 3531, 452246268475262296788813579830, 13813188632926174292706651601⟩),
  (74552, ⟨7353, 3660, 452246317160926849882177610843, 13813212792552135347293831933⟩),
  (76043, ⟨7488, 3731, 452246340971129925559138798595, 13813225315546785540668876016⟩),
  (79115, ⟨7753, 3856, 452246385030660312313236511526, 13813246076975194976032120923⟩),
  (80697, ⟨7898, 3931, 452246407743224930415224534735, 13813257833739753062013884749⟩),
  (83957, ⟨8187, 4081, 452246450446842135698542284223, 13813279994097748325582754400⟩),
  (85636, ⟨8334, 4153, 452246470892210341688027729340, 13813289999018941964820498800⟩),
  (87349, ⟨8481, 4230, 452246490542447271263964451163, 13813300287086610044301365765⟩),
  (89096, ⟨8630, 4304, 452246509690829799837667711603, 13813309788055909587902038787⟩),
  (90878, ⟨8791, 4380, 452246529585145292553354674091, 13813319190433578749977982994⟩),
  (92696, ⟨8954, 4464, 452246548923165935821460987416, 13813329157047822079577616528⟩),
  (96441, ⟨9286, 4629, 452246586074255259755376407035, 13813347599710840978652170726⟩),
  (98369, ⟨9445, 4706, 452246602844545335706434062209, 13813355722715308136454396852⟩),
  (100337, ⟨9617, 4796, 452246620283429230717345520398, 13813364845445693970339411081⟩),
  (104390, ⟨9968, 4968, 452246653816432035725281382312, 13813381292389788303978761241⟩),
  (106478, ⟨10150, 5053, 452246670187016847400611960855, 13813388932504023230344766549⟩),
  (108608, ⟨10328, 5143, 452246685579056409937255320912, 13813396717186192718129028174⟩),
  (112995, ⟨10700, 5324, 452246715912736794046789253607, 13813411480887375051141943778⟩),
  (115255, ⟨10893, 5427, 452246730743074149370147281578, 13813419391862781328366820975⟩),
  (117560, ⟨11092, 5522, 452246745434722366636807582961, 13813426404581110064093531760⟩),
  (119912, ⟨11292, 5619, 452246759624146145993878744832, 13813433287814713403345241854⟩)]
def tabC2 : List (Nat × PSt) := [
  (124756, ⟨11713, 5829, 452246787777203617948165366128, 13813447315081687592308972072⟩),
  (127251, ⟨11920, 5923, 452246800823309817431334179919, 13813453237344847327165419709⟩),
  (129796, ⟨12146, 6047, 452246814505271851525350132353, 13813460739166782821286048450⟩),
  (132392, ⟨12359, 6146, 452246826898811517940660411353, 13813466497149086443452252300⟩),
  (135040, ⟨12580, 6260, 452246839267067742146967954631, 13813472876928687167046580713⟩),
  (137741, ⟨12820, 6383, 452246852173726734860051133564, 13813479498117399449643378290⟩),
  (143306, ⟨13286, 6621, 452246875788643640797033087435, 13813491552992107100592134194⟩),
  (146172, ⟨13522, 6738, 452246887051050220198014020459, 13813497138648683743734201941⟩),
  (149095, ⟨13767, 6866, 452246898291136007933741495295, 13813503012280438646484188264⟩),
  (158221, ⟨14536, 7250, 452246930927307946411226722812, 13813519304421342983383028362⟩),
  (161385, ⟨14799, 7382, 452246941226200408959059954843, 13813524469961251614782931280⟩),
  (164613, ⟨15066, 7511, 452246951275215038492842695812, 13813529320335964815070304405⟩),
  (167905, ⟨15332, 7644, 452246960894459530634787018288, 13813534130261792252258611605⟩),
  (171263, ⟨15606, 7777, 452246970415703077713258240513, 13813538752005484811289668875⟩),
  (174689, ⟨15892, 7927, 452246979974617244014680695693, 13813543766570152944904273777⟩),
  (178182, ⟨16173, 8070, 452246989001650792927204736095, 13813548362460961784289838842⟩)]
def tabC3 : List (Nat × PSt) := [
  (181746, ⟨16469, 8222, 452246998152636463708006771578, 13813553064078461184625921346⟩),
  (185381, ⟨16779, 8375, 452247007356404276467798802460, 13813557606915367548938289785⟩),
  (189089, ⟨17089, 8524, 452247016203414303895993366087, 13813561860237287130274847351⟩),
  (196728, ⟨17715, 8834, 452247033034772288829449901370, 13813570200758415629724542315⟩),
  (200662, ⟨18035, 9003, 452247041143111038924803572685, 13813574480667892670074406146⟩),
  (204676, ⟨18357, 9169, 452247048983866198247347854818, 13813578521537841990148230091⟩),
  (208769, ⟨18702, 9340, 452247057055390108029258335520, 13813582518433938229574222817⟩),
  (217203, ⟨19378, 9667, 452247071975103189071978327399, 13813589734953136304276427054⟩),
  (225978, ⟨20102, 10033, 452247086728070604335641791503, 13813597189517894693649675316⟩),
  (235108, ⟨20843, 10395, 452247100677114134054823450401, 13813604008939556003823762326⟩)]
def tabC4 : List (Nat × PSt) := [
  (249498, ⟨22003, 10978, 452247120430058760193799326979, 13813613927309703770859602320⟩)]
def tabMy : List (Nat × PSt) :=
  tabC0 ++ (tabC1 ++ (tabC2 ++ (tabC3 ++ (tabC4))))
structure MyIv where
  lo : Nat
  hi : Nat
  p : Prm2
  d : List BkD
def JA75 : MyIv := ⟨1792580, 2101935, ⟨29, 3, 41, 5, 41, 1000, 5, 2000, 271, 1, 0⟩, [⟨2069, 2204039643136⟩, ⟨2522, 4408079286272⟩, ⟨2955, 4408079286272⟩, ⟨3263, 4408079286272⟩, ⟨3603, 4408079286272⟩, ⟨3900, 4408079286272⟩, ⟨4392, 8816158572544⟩, ⟨4849, 8816158572544⟩, ⟨5461, 8816158572544⟩, ⟨6272, 8816158572544⟩, ⟨7064, 8816158572544⟩, ⟨7955, 17632317145088⟩, ⟨8959, 17632317145088⟩, ⟨10089, 17632317145088⟩, ⟨11589, 17632317145088⟩, ⟨13051, 17632317145088⟩, ⟨14991, 17632317145088⟩, ⟨16883, 17632317145088⟩, ⟨19393, 35264634290176⟩, ⟨22276, 35264634290176⟩, ⟨2624, 7080509906034⟩, ⟨2624, 7105273076850⟩, ⟨2677, 7261082106084⟩, ⟨2677, 7302251996047⟩, ⟨3136, 8417370672697⟩, ⟨4306, 11199397553039⟩, ⟨4480, 11661410362255⟩, ⟨4754, 12367914802290⟩, ⟨5045, 13125851094130⟩, ⟨5353, 13940340133433⟩, ⟨5795, 15081375865970⟩, ⟨6272, 16321475976306⟩, ⟨6789, 17679853944832⟩, ⟨7496, 19499529127709⟩, ⟨8276, 21515753604893⟩, ⟨9138, 23753700671488⟩, ⟨10089, 26299473271597⟩, ⟨11589, 30008889617067⟩, ⟨12795, 33456553298079⟩, ⟨24595, 48642454179645⟩, ⟨27155, 53742349357642⟩, ⟨29981, 60135623884800⟩, ⟨33102, 67614663507968⟩, ⟨36547, 76495380807680⟩, ⟨40351, 87022505033728⟩, ⟨41981, 104264206647296⟩, ⟨47277, 117969136910336⟩, ⟨51175, 137832681177088⟩, ⟨55393, 162144737820672⟩, ⟨62382, 184564425162752⟩, ⟨66200, 221992229797888⟩, ⟨71657, 262882130395136⟩, ⟨79115, 306990135902208⟩, ⟨112995, 560385035862016⟩, ⟨117560, 664437748924416⟩]⟩
def JA92 : MyIv := ⟨2101935, 2489321, ⟨29, 3, 41, 5, 41, 1000, 5, 2000, 295, 1, 0⟩, [⟨2240, 2610243305472⟩, ⟨2785, 5220486610944⟩, ⟨3199, 5220486610944⟩, ⟨3532, 5220486610944⟩, ⟨3900, 5220486610944⟩, ⟨4221, 5220486610944⟩, ⟨4754, 10440973221888⟩, ⟨5248, 10440973221888⟩, ⟨5911, 10440973221888⟩, ⟨6789, 10440973221888⟩, ⟨7646, 10440973221888⟩, ⟨8611, 20881946443776⟩, ⟨9697, 20881946443776⟩, ⟨11139, 20881946443776⟩, ⟨12544, 20881946443776⟩, ⟨14127, 20881946443776⟩, ⟨16227, 20881946443776⟩, ⟨18640, 20881946443776⟩, ⟨20992, 41763892887552⟩, ⟨24113, 41763892887552⟩, ⟨27155, 41763892887552⟩, ⟨3136, 9120420608228⟩, ⟨3136, 9152207840143⟩, ⟨3199, 9354370059833⟩, ⟨3199, 9405804110735⟩, ⟨4569, 12943126254934⟩, ⟨4849, 13716890291769⟩, ⟨5045, 14290831394589⟩, ⟨5353, 15160692761487⟩, ⟨5795, 16387262498589⟩, ⟨6149, 17412535120328⟩, ⟨6656, 18843967451592⟩, ⟨7205, 20407075587869⟩, ⟨7955, 22501937323122⟩, ⟨8611, 24418310946816⟩, ⟨9507, 26934924716715⟩, ⟨10706, 30259580356381⟩, ⟨12298, 34604056983780⟩, ⟨13578, 38248039404886⟩, ⟨25589, 55870889132032⟩, ⟨28252, 61882073350144⟩, ⟨31816, 68481816785872⟩, ⟨35128, 76870200590336⟩, ⟨39560, 85261492944896⟩, ⟨41158, 101327136882688⟩, ⟨47277, 112097237139456⟩, ⟨51175, 130350135115776⟩, ⟨55393, 152383602556928⟩, ⟨59959, 178815326224384⟩, ⟨64902, 210890611752960⟩, ⟨70252, 248947427770368⟩, ⟨79115, 284356841046016⟩, ⟨85636, 336963353706496⟩, ⟨115255, 652799830392832⟩, ⟨127251, 761231094841344⟩, ⟨135040, 809800682176512⟩]⟩
def JA110 : MyIv := ⟨2489321, 2977586, ⟨31, 3, 41, 5, 41, 1000, 5, 2000, 322, 1, 0⟩, [⟨2473, 3122226266112⟩, ⟨3015, 6244452532224⟩, ⟨3463, 6244452532224⟩, ⟨3900, 6244452532224⟩, ⟨4306, 6244452532224⟩, ⟨4569, 6244452532224⟩, ⟨5248, 12488905064448⟩, ⟨5795, 12488905064448⟩, ⟨6526, 12488905064448⟩, ⟨7349, 12488905064448⟩, ⟨8276, 12488905064448⟩, ⟨9321, 24977810128896⟩, ⟨10706, 24977810128896⟩, ⟨12057, 24977810128896⟩, ⟨13850, 24977810128896⟩, ⟨15597, 24977810128896⟩, ⟨17916, 24977810128896⟩, ⟨20177, 24977810128896⟩, ⟨23176, 49955620257792⟩, ⟨26100, 49955620257792⟩, ⟨29981, 49955620257792⟩, ⟨3199, 10249393930240⟩, ⟨3199, 10286292271104⟩, ⟨3328, 10692853410475⟩, ⟨3532, 11317841406635⟩, ⟨4946, 15314617630720⟩, ⟨5146, 15940370038784⟩, ⟨5461, 16898225078272⟩, ⟨5795, 17926823433558⟩, ⟨6149, 19027121318571⟩, ⟨6526, 20216558387200⟩, ⟨7064, 21873943030443⟩, ⟨7646, 23683918200832⟩, ⟨8442, 26109090988032⟩, ⟨9138, 28303607463936⟩, ⟨10089, 31239616856064⟩, ⟨11362, 35093705392128⟩, ⟨12795, 39493033975998⟩, ⟨14409, 44341680930816⟩, ⟨27155, 64385938620416⟩, ⟨29981, 71253599715328⟩, ⟨33102, 79403031724032⟩, ⟨37278, 87832626462720⟩, ⟨41158, 99208350662656⟩, ⟨46350, 110516445904896⟩, ⟨49187, 129780867399680⟩, ⟨54307, 148434606620672⟩, ⟨57631, 176295740702720⟩, ⟨64902, 199742227218432⟩, ⟨70252, 234774480289792⟩, ⟨74552, 282012074115072⟩, ⟨80697, 333660398026752⟩, ⟨89096, 388957430874112⟩, ⟨124756, 723920411951104⟩, ⟨135040, 861038719270912⟩, ⟨149095, 1005490045714432⟩, ⟨149095, 1045512430026752⟩]⟩
def JA130 : MyIv := ⟨2977586, 3633209, ⟨31, 3, 41, 5, 41, 1000, 5, 2000, 356, 1, 0⟩, [⟨2730, 3809696808960⟩, ⟨3328, 7619393617920⟩, ⟨3823, 7619393617920⟩, ⟨4306, 7619393617920⟩, ⟨4754, 7619393617920⟩, ⟨5045, 7619393617920⟩, ⟨5795, 15238787235840⟩, ⟨6398, 15238787235840⟩, ⟨7205, 15238787235840⟩, ⟨8114, 15238787235840⟩, ⟨9321, 15238787235840⟩, ⟨10291, 30477574471680⟩, ⟨11821, 30477574471680⟩, ⟨13312, 30477574471680⟩, ⟨15291, 30477574471680⟩, ⟨17220, 30477574471680⟩, ⟨19781, 30477574471680⟩, ⟨22276, 30477574471680⟩, ⟨25589, 60955148943360⟩, ⟨28817, 60955148943360⟩, ⟨33102, 60955148943360⟩, ⟨3532, 12482972803983⟩, ⟨3532, 12523712078735⟩, ⟨3532, 12578031111737⟩, ⟨3900, 13772586134187⟩, ⟨5353, 18337178320896⟩, ⟨5681, 19400734831048⟩, ⟨5911, 20200890185956⟩, ⟨6272, 21422821284978⟩, ⟨6656, 22735772654706⟩, ⟨7064, 24147882264349⟩, ⟨7646, 26118308786632⟩, ⟨8276, 28269855142344⟩, ⟨8959, 30623357789071⟩, ⟨9891, 33766868516864⟩, ⟨10706, 36620433213213⟩, ⟨12057, 41131920414038⟩, ⟨13578, 46277045936458⟩, ⟨15291, 51957562867712⟩, ⟨28817, 75681929101312⟩, ⟨31816, 83855964897280⟩, ⟨35128, 93243354120192⟩, ⟨39560, 102821600952320⟩, ⟨43677, 115846265438208⟩, ⟨48223, 130799487680512⟩, ⟨54307, 146189848674304⟩, ⟨56501, 175510785097728⟩, ⟨62382, 201072769499136⟩, ⟨68874, 231537006084096⟩, ⟨74552, 271877150867456⟩, ⟨80697, 320205968375808⟩, ⟨89096, 372035452665856⟩, ⟨98369, 432339737903104⟩, ⟨132392, 836143192997888⟩, ⟨149095, 956455997931520⟩, ⟨161385, 1138576368599040⟩, ⟨174689, 1327058626019328⟩]⟩
def JA151 : MyIv := ⟨3633209, 4477527, ⟨31, 3, 41, 5, 41, 1000, 5, 5000, 395, 1, 0⟩, [⟨4392, 4695028400128⟩, ⟨4392, 9390056800256⟩, ⟨4392, 9390056800256⟩, ⟨4754, 9390056800256⟩, ⟨5248, 9390056800256⟩, ⟨5681, 9390056800256⟩, ⟨6398, 18780113600512⟩, ⟨7064, 18780113600512⟩, ⟨7955, 18780113600512⟩, ⟨9138, 18780113600512⟩, ⟨10291, 18780113600512⟩, ⟨11589, 37560227201024⟩, ⟨13051, 37560227201024⟩, ⟨14697, 37560227201024⟩, ⟨16883, 37560227201024⟩, ⟨19013, 37560227201024⟩, ⟨21840, 37560227201024⟩, ⟨24595, 37560227201024⟩, ⟨28252, 75120454402048⟩, ⟨32453, 75120454402048⟩, ⟨36547, 75120454402048⟩, ⟨5045, 19242719889181⟩, ⟨5045, 19277986995314⟩, ⟨5045, 19323834233288⟩, ⟨5045, 19383788313714⟩, ⟨5911, 22425944297017⟩, ⟨6149, 23326065674013⟩, ⟨6398, 24283299301149⟩, ⟨6789, 25745239441408⟩, ⟨15597, 45017942982656⟩, ⟨7646, 29003377482866⟩, ⟨8276, 31362540750621⟩, ⟨8783, 33368188125184⟩, ⟨9697, 36746574182628⟩, ⟨10496, 39817841155186⟩, ⟨11589, 43926866406059⟩, ⟨12795, 48482800937643⟩, ⟨14697, 55416120104278⟩, ⟨16227, 61220686878038⟩, ⟨31192, 89801586784484⟩, ⟨33764, 99305012592640⟩, ⟨38023, 109500186863259⟩, ⟨41981, 121726981636096⟩, ⟨46350, 136707282305024⟩, ⟨52198, 151843921461248⟩, ⟨56501, 175010001977344⟩, ⟨62382, 199259353776128⟩, ⟨67524, 231846528942080⟩, ⟨71657, 275596810649600⟩, ⟨79115, 317626739851264⟩, ⟨87349, 367291661287424⟩, ⟨96441, 425882984382464⟩, ⟨104390, 504301285801984⟩, ⟨146172, 940803258056704⟩, ⟨158221, 1115687548354560⟩, ⟨171263, 1325013063958528⟩, ⟨189089, 1547108020649984⟩, ⟨200662, 1748295663747072⟩]⟩
def JA173 : MyIv := ⟨4477527, 5573239, ⟨37, 3, 41, 5, 41, 1000, 5, 5000, 441, 1, 0⟩, [⟨4392, 5843965706240⟩, ⟨4392, 11687931412480⟩, ⟨4754, 11687931412480⟩, ⟨5353, 11687931412480⟩, ⟨5795, 11687931412480⟩, ⟨6272, 11687931412480⟩, ⟨7205, 23375862824960⟩, ⟨7955, 23375862824960⟩, ⟨8959, 23375862824960⟩, ⟨10089, 23375862824960⟩, ⟨11362, 23375862824960⟩, ⟨12795, 46751725649920⟩, ⟨14409, 46751725649920⟩, ⟨16552, 46751725649920⟩, ⟨18640, 46751725649920⟩, ⟨21411, 46751725649920⟩, ⟨24113, 46751725649920⟩, ⟨27698, 46751725649920⟩, ⟨31816, 93503451299840⟩, ⟨35830, 93503451299840⟩, ⟨41158, 93503451299840⟩, ⟨5045, 21680081396623⟩, ⟨5045, 21724165279289⟩, ⟨5045, 21782356004409⟩, ⟨5045, 21856416927289⟩, ⟨15597, 50084595305521⟩, ⟨6789, 28710062522368⟩, ⟨7064, 29878053473849⟩, ⟨7349, 31110218616377⟩, ⟨7799, 33002216197689⟩, ⟨8276, 35028822713231⟩, ⟨8959, 37871641194952⟩, ⟨9507, 40255087181824⟩, ⟨10291, 43579563602376⟩, ⟨11362, 48035335358237⟩, ⟨12298, 52068420099186⟩, ⟨13850, 58461360546703⟩, ⟨15597, 65666119805611⟩, ⟨17220, 72525246627840⟩, ⟨33102, 107285900689408⟩, ⟨36547, 117877927575552⟩, ⟨40351, 130696928559104⟩, ⟨44551, 145414036652032⟩, ⟨50171, 161134092010253⟩, ⟨55393, 181041402740736⟩, ⟨62382, 201647976349696⟩, ⟨67524, 232541541892096⟩, ⟨71657, 274569566879744⟩, ⟨79115, 314872273305600⟩, ⟨87349, 362561165852672⟩, ⟨92696, 433991748419584⟩, ⟨104390, 493351988101120⟩, ⟨112995, 583246576353280⟩, ⟨158221, 1088943911075840⟩, ⟨167905, 1313255121223680⟩, ⟨185381, 1530405261934592⟩, ⟨204676, 1786412928073728⟩, ⟨217203, 2166974528356352⟩, ⟨235108, 2306344220622848⟩]⟩
def JA183 : MyIv := ⟨5573239, 6156319, ⟨37, 3, 41, 5, 41, 1000, 5, 5000, 464, 1, 0⟩, [⟨4392, 6455369400320⟩, ⟨4392, 12910738800640⟩, ⟨5045, 12910738800640⟩, ⟨5570, 12910738800640⟩, ⟨6149, 12910738800640⟩, ⟨6656, 12910738800640⟩, ⟨7496, 25821477601280⟩, ⟨8276, 25821477601280⟩, ⟨9321, 25821477601280⟩, ⟨10706, 25821477601280⟩, ⟨12057, 25821477601280⟩, ⟨13578, 51642955202560⟩, ⟨15291, 51642955202560⟩, ⟨17220, 51642955202560⟩, ⟨19781, 51642955202560⟩, ⟨22276, 51642955202560⟩, ⟨25589, 51642955202560⟩, ⟨29393, 51642955202560⟩, ⟨33102, 103285910405120⟩, ⟨38023, 103285910405120⟩, ⟨42821, 103285910405120⟩, ⟨5045, 22896783305387⟩, ⟨5045, 22946157253974⟩, ⟨5045, 23009638045014⟩, ⟨5146, 23495557425835⟩, ⟨6789, 30193860389547⟩, ⟨7064, 31401354548566⟩, ⟨7349, 32671343487659⟩, ⟨17565, 59225009528442⟩, ⟨8114, 36078020635307⟩, ⟨8611, 38291514763947⟩, ⟨9138, 40669380520619⟩, ⟨9891, 43992009058987⟩, ⟨10706, 47615440147798⟩, ⟨11589, 51575784647339⟩, ⟨12795, 56875579255467⟩, ⟨14127, 62760133241515⟩, ⟨16227, 71718609791659⟩, ⟨17916, 79203748457131⟩, ⟨34439, 116198908637380⟩, ⟨38023, 128242338771140⟩, ⟨41158, 142445895483392⟩, ⟨46350, 156421638374157⟩, ⟨51175, 174848328335360⟩, ⟨57631, 194492699246592⟩, ⟨63629, 219243199070208⟩, ⟨70252, 249063979089920⟩, ⟨74552, 293667919101952⟩, ⟨80697, 342048284606464⟩, ⟨89096, 393948224815104⟩, ⟨98369, 454330297614336⟩, ⟨106478, 535758549024768⟩, ⟨115255, 632707193241600⟩, ⟨164613, 1161035339792384⟩, ⟨178182, 1373780018462720⟩, ⟨196728, 1598434222014464⟩, ⟨208769, 1935126153920512⟩, ⟨225978, 2306020588126208⟩, ⟨249498, 2648302067646464⟩]⟩
def JB73 : MyIv := ⟨1792580, 2060519, ⟨23, 3, 41, 5, 89, 150, 1, 150, 89, 31816, 32⟩, [⟨2069, 2160611819520⟩, ⟨2522, 2160611819520⟩, ⟨2898, 4321223639040⟩, ⟨3263, 4321223639040⟩, ⟨3532, 4321223639040⟩, ⟨3823, 4321223639040⟩, ⟨4392, 8642447278080⟩, ⟨4849, 8642447278080⟩, ⟨5461, 8642447278080⟩, ⟨6149, 8642447278080⟩, ⟨6925, 8642447278080⟩, ⟨7799, 17284894556160⟩, ⟨8783, 17284894556160⟩, ⟨10089, 17284894556160⟩, ⟨11362, 17284894556160⟩, ⟨13051, 17284894556160⟩, ⟨14697, 17284894556160⟩, ⟨16883, 34569789112320⟩, ⟨19013, 34569789112320⟩, ⟨21840, 34569789112320⟩, ⟨25087, 34569789112320⟩, ⟨3675, 9481763116374⟩, ⟨3748, 9674142544328⟩, ⟨3900, 10057716421974⟩, ⟨3978, 10298603864064⟩, ⟨4221, 10882328690688⟩, ⟨4392, 11333926912000⟩, ⟨4661, 12021463442319⟩, ⟨4946, 12759162916409⟩, ⟨5248, 13560637816832⟩, ⟨5681, 14661393856740⟩, ⟨6149, 15870045643663⟩, ⟨6656, 17225989750784⟩, ⟨7349, 18960163464079⟩, ⟨8114, 20924095674596⟩, ⟨8959, 23103302518557⟩, ⟨9891, 25521690378240⟩, ⟨10920, 28264114421760⟩, ⟨12298, 31720536743026⟩, ⟨8959, 27857021652575⟩, ⟨10089, 31378756286306⟩, ⟨17565, 45206130961067⟩, ⟨19781, 50908355989049⟩, ⟨22276, 57332076933576⟩, ⟨25087, 65021287075890⟩, ⟨28252, 73674562816461⟩, ⟨32453, 83844610750001⟩, ⟨36547, 95324248887839⟩, ⟨41158, 108677379925486⟩, ⟨47277, 121765023930977⟩, ⟨51175, 143970617965849⟩, ⟨56501, 167534091323843⟩, ⟨62382, 195323500896739⟩, ⟨68874, 228039525342967⟩, ⟨71657, 264855994939223⟩]⟩
def JB88 : MyIv := ⟨2060519, 2392191, ⟨23, 3, 41, 5, 89, 200, 1, 200, 89, 35830, 33⟩, [⟨2196, 2508395118592⟩, ⟨2730, 2508395118592⟩, ⟨3136, 5016790237184⟩, ⟨3463, 5016790237184⟩, ⟨3823, 5016790237184⟩, ⟨4138, 5016790237184⟩, ⟨4661, 10033580474368⟩, ⟨5146, 10033580474368⟩, ⟨5795, 10033580474368⟩, ⟨6656, 10033580474368⟩, ⟨7496, 10033580474368⟩, ⟨8442, 20067160948736⟩, ⟨9507, 20067160948736⟩, ⟨10920, 20067160948736⟩, ⟨12298, 20067160948736⟩, ⟨13850, 20067160948736⟩, ⟨15909, 20067160948736⟩, ⟨18274, 40134321897472⟩, ⟨20580, 40134321897472⟩, ⟨23640, 40134321897472⟩, ⟨26622, 40134321897472⟩, ⟨3900, 10856724168704⟩, ⟨4057, 11268890820608⟩, ⟨4138, 11503220031488⟩, ⟨4306, 11963387609088⟩, ⟨4480, 12445909254144⟩, ⟨4661, 12957322575872⟩, ⟨4946, 13741699803819⟩, ⟨5248, 14579232931840⟩, ⟨5570, 15484763766784⟩, ⟨6029, 16748791988224⟩, ⟨6526, 18126699582806⟩, ⟨7064, 19631134386859⟩, ⟨7646, 21324607311053⟩, ⟨8442, 23474585032022⟩, ⟨9321, 25916457702742⟩, ⟨10291, 28627809389773⟩, ⟨11362, 31799879244186⟩, ⟨12795, 35568173536598⟩, ⟨14127, 39591617075610⟩, ⟨10496, 35158452509029⟩, ⟨18274, 50683639758848⟩, ⟨20580, 57067419555158⟩, ⟨23176, 64265848007339⟩, ⟨26100, 72949016177028⟩, ⟨29393, 82612931993776⟩, ⟨33764, 93868834327031⟩, ⟨38023, 106676555988011⟩, ⟨42821, 121565686414277⟩, ⟨49187, 136289901631161⟩, ⟨54307, 158315666020484⟩, ⟨61158, 180869649272019⟩, ⟨64902, 218277627394697⟩, ⟨71657, 254678678129462⟩, ⟨79115, 297396415904638⟩, ⟨80697, 316681292943711⟩]⟩
def JB104 : MyIv := ⟨2392191, 2805022, ⟨23, 3, 41, 5, 89, 200, 1, 200, 89, 39560, 35⟩, [⟨2377, 2941279797248⟩, ⟨2955, 2941279797248⟩, ⟨3395, 5882559594496⟩, ⟨3748, 5882559594496⟩, ⟨4138, 5882559594496⟩, ⟨4480, 5882559594496⟩, ⟨5045, 11765119188992⟩, ⟨5570, 11765119188992⟩, ⟨6272, 11765119188992⟩, ⟨7205, 11765119188992⟩, ⟨8114, 11765119188992⟩, ⟨9138, 23530238377984⟩, ⟨10291, 23530238377984⟩, ⟨11821, 23530238377984⟩, ⟨13312, 23530238377984⟩, ⟨14991, 23530238377984⟩, ⟨17220, 23530238377984⟩, ⟨19781, 47060476755968⟩, ⟨22276, 47060476755968⟩, ⟨25589, 47060476755968⟩, ⟨28817, 47060476755968⟩, ⟨4221, 12703713766059⟩, ⟨4306, 12962366226432⟩, ⟨4480, 13470029316096⟩, ⟨4569, 13753282243243⟩, ⟨4754, 14308676293974⟩, ⟨4946, 14903016213709⟩, ⟨5248, 15789032035670⟩, ⟨5570, 16754098132310⟩, ⟨5911, 17787954790400⟩, ⟨6398, 19235321675776⟩, ⟨6789, 20499555627828⟩, ⟨7496, 22535838804651⟩, ⟨8114, 24417886360918⟩, ⟨8959, 26936971580758⟩, ⟨9697, 29363617765786⟩, ⟨10920, 32832238561963⟩, ⟨12057, 36275104033451⟩, ⟨13312, 40211052075418⟩, ⟨9697, 35185251482873⟩, ⟨10920, 39625235373378⟩, ⟨19013, 57180113109616⟩, ⟨21411, 64308320709291⟩, ⟨24113, 72418092690091⟩, ⟨27155, 82582961970182⟩, ⟨30581, 93441657685364⟩, ⟨35128, 106168230240155⟩, ⟨39560, 120567702659704⟩, ⟨45442, 136036668058283⟩, ⟨51175, 154015151775633⟩, ⟨57631, 175586583330709⟩, ⟨64902, 200882793597894⟩, ⟨68874, 241922394635361⟩, ⟨76043, 282145469522508⟩, ⟨83957, 329652446400214⟩, ⟨115255, 597840305005141⟩]⟩
def JB121 : MyIv := ⟨2805022, 3321992, ⟨23, 3, 41, 5, 89, 200, 1, 200, 109, 43677, 38⟩, [⟨2624, 3483362131968⟩, ⟨3199, 3483362131968⟩, ⟨3675, 6966724263936⟩, ⟨4138, 6966724263936⟩, ⟨4480, 6966724263936⟩, ⟨4849, 6966724263936⟩, ⟨5570, 13933448527872⟩, ⟨6149, 13933448527872⟩, ⟨6925, 13933448527872⟩, ⟨7799, 13933448527872⟩, ⟨8783, 13933448527872⟩, ⟨9891, 27866897055744⟩, ⟨11139, 27866897055744⟩, ⟨12795, 27866897055744⟩, ⟨14409, 27866897055744⟩, ⟨16552, 27866897055744⟩, ⟨18640, 27866897055744⟩, ⟨21411, 55733794111488⟩, ⟨24113, 55733794111488⟩, ⟨27698, 55733794111488⟩, ⟨31816, 55733794111488⟩, ⟨4569, 14960502592854⟩, ⟨4661, 15262799830130⟩, ⟨4754, 15575739036104⟩, ⟨4946, 16190749132573⟩, ⟨5146, 16839867076153⟩, ⟨5353, 17522939454351⟩, ⟨5570, 18256250798080⟩, ⟨5911, 19358666253199⟩, ⟨6272, 20546765047581⟩, ⟨6789, 22213535640235⟩, ⟨7205, 23670429581312⟩, ⟨7955, 26015546328861⟩, ⟨8611, 28182518926905⟩, ⟨9321, 30628549440308⟩, ⟨10291, 33716953037028⟩, ⟨11362, 37263228429927⟩, ⟨12544, 41283123727565⟩, ⟨14127, 46237377713494⟩, ⟨15597, 51270625945191⟩, ⟨17565, 57526555071830⟩, ⟨20177, 65844894964850⟩, ⟨22276, 73549479353126⟩, ⟨25087, 82755963766625⟩, ⟨28817, 93996408052850⟩, ⟨32453, 105891439167261⟩, ⟨36547, 121348227148509⟩, ⟨41158, 137662419644358⟩, ⟨47277, 154110600675328⟩, ⟨53242, 175552471168517⟩, ⟨59959, 200469047447359⟩, ⟨68874, 225026417362276⟩, ⟨74552, 266506424703473⟩, ⟨79115, 321785188937887⟩, ⟨89096, 368844492657010⟩, ⟨119912, 692867545822886⟩, ⟨127251, 757051816609750⟩]⟩
def JB139 : MyIv := ⟨3321992, 3973583, ⟨23, 3, 41, 5, 89, 200, 1, 200, 120, 51175, 38⟩, [⟨2841, 4166604816384⟩, ⟨3463, 4166604816384⟩, ⟨4057, 8333209632768⟩, ⟨4480, 8333209632768⟩, ⟨4946, 8333209632768⟩, ⟨5353, 8333209632768⟩, ⟨6029, 16666419265536⟩, ⟨6656, 16666419265536⟩, ⟨7496, 16666419265536⟩, ⟨8611, 16666419265536⟩, ⟨9697, 16666419265536⟩, ⟨10920, 33332838531072⟩, ⟨12298, 33332838531072⟩, ⟨13850, 33332838531072⟩, ⟨15909, 33332838531072⟩, ⟨17916, 33332838531072⟩, ⟨20580, 33332838531072⟩, ⟨23176, 66665677062144⟩, ⟨26622, 66665677062144⟩, ⟨30581, 66665677062144⟩, ⟨34439, 66665677062144⟩, ⟨4946, 17715349043428⟩, ⟨5045, 18068593064164⟩, ⟨5146, 18444182146253⟩, ⟨5353, 19159868710002⟩, ⟨5570, 19925047501711⟩, ⟨5795, 20730529943097⟩, ⟨6029, 21583187032292⟩, ⟨6398, 22888487904143⟩, ⟨6789, 24287816275286⟩, ⟨7205, 25794214421391⟩, ⟨7799, 27898940460601⟩, ⟨8442, 30196728594432⟩, ⟨9138, 32702742746454⟩, ⟨9891, 35504374205645⟩, ⟨10920, 39106968376662⟩, ⟨12057, 43173279607467⟩, ⟨13312, 47685424323698⟩, ⟨14697, 52929334188442⟩, ⟨16552, 59260139587357⟩, ⟨12057, 51943687037323⟩, ⟨20992, 75018640934685⟩, ⟨23640, 84438747359915⟩, ⟨26622, 95073022246912⟩, ⟨29981, 107507131591536⟩, ⟨33764, 121518501500186⟩, ⟨38784, 138197054346582⟩, ⟨43677, 156269833421528⟩, ⟨49187, 177594766366074⟩, ⟨55393, 202313711808993⟩, ⟨63629, 226980643794968⟩, ⟨70252, 263604692284910⟩, ⟨79115, 301395099023707⟩, ⟨85636, 357190174121835⟩, ⟨92696, 424143141503513⟩, ⟨129796, 767414643410753⟩, ⟨143306, 897918788592179⟩, ⟨146172, 940959555396037⟩]⟩
def JB158 : MyIv := ⟨3973583, 4800513, ⟨29, 3, 41, 5, 89, 200, 1, 200, 132, 55393, 43⟩, [⟨3136, 5033703768064⟩, ⟨3823, 5033703768064⟩, ⟨4392, 10067407536128⟩, ⟨4946, 10067407536128⟩, ⟨5461, 10067407536128⟩, ⟨5911, 10067407536128⟩, ⟨6656, 20134815072256⟩, ⟨7349, 20134815072256⟩, ⟨8276, 20134815072256⟩, ⟨9321, 20134815072256⟩, ⟨10706, 20134815072256⟩, ⟨11821, 40269630144512⟩, ⟨13578, 40269630144512⟩, ⟨15291, 40269630144512⟩, ⟨17565, 40269630144512⟩, ⟨19781, 40269630144512⟩, ⟨22722, 40269630144512⟩, ⟨25589, 80539260289024⟩, ⟨29393, 80539260289024⟩, ⟨33102, 80539260289024⟩, ⟨38023, 80539260289024⟩, ⟨5461, 21473151680512⟩, ⟨5570, 21897462065835⟩, ⟨5681, 22340114317312⟩, ⟨5795, 22801327150422⟩, ⟨6029, 23704858350934⟩, ⟨6272, 24656233540267⟩, ⟨6526, 25666632460971⟩, ⟨6789, 26762020231578⟩, ⟨7205, 28364014966102⟩, ⟨7799, 30651321854635⟩, ⟨8276, 32565126059350⟩, ⟨8959, 35239436397227⟩, ⟨9697, 38156597373611⟩, ⟨10496, 41468759008871⟩, ⟨11589, 45610228602198⟩, ⟨12795, 50343009408342⟩, ⟨14127, 55596835493206⟩, ⟨15597, 61537912409293⟩, ⟨17565, 69068697195862⟩, ⟨19393, 76545685140276⟩, ⟨22276, 87407890617686⟩, ⟨25087, 98375190708224⟩, ⟨28252, 110752359776256⟩, ⟨31816, 124712311062528⟩, ⟨35830, 140472639903062⟩, ⟨40351, 160562189117349⟩, ⟨46350, 181353587758422⟩, ⟨52198, 204388239059627⟩, ⟨58783, 231611747084847⟩, ⟨66200, 263848305254858⟩, ⟨74552, 301162533710577⟩, ⟨83957, 344362286082685⟩, ⟨90878, 408063481839793⟩, ⟨98369, 484187203371897⟩, ⟨137741, 876041208443339⟩, ⟨149095, 1044989877277695⟩, ⟨167905, 1194282389216762⟩]⟩
def JB178 : MyIv := ⟨4800513, 5857528, ⟨29, 3, 41, 5, 89, 300, 1, 300, 116, 64902, 45⟩, [⟨3463, 6142064328704⟩, ⟨4221, 6142064328704⟩, ⟨4849, 12284128657408⟩, ⟨5461, 12284128657408⟩, ⟨6029, 12284128657408⟩, ⟨6526, 12284128657408⟩, ⟨7349, 24568257314816⟩, ⟨8114, 24568257314816⟩, ⟨9138, 24568257314816⟩, ⟨10291, 24568257314816⟩, ⟨11821, 24568257314816⟩, ⟨13051, 49136514629632⟩, ⟨14991, 49136514629632⟩, ⟨16883, 49136514629632⟩, ⟨19393, 49136514629632⟩, ⟨21840, 49136514629632⟩, ⟨25087, 49136514629632⟩, ⟨28252, 98273029259264⟩, ⟨32453, 98273029259264⟩, ⟨36547, 98273029259264⟩, ⟨41981, 98273029259264⟩, ⟨6029, 26169395394788⟩, ⟨6029, 26209433871247⟩, ⟨6149, 26733335645753⟩, ⟨6272, 27324641076839⟩, ⟨6526, 28358621557192⟩, ⟨6789, 29492535230464⟩, ⟨7064, 30693134667321⟩, ⟨7349, 31987947064525⟩, ⟨7799, 33899944447545⟩, ⟨8276, 35981165476068⟩, ⟨8959, 38900641023773⟩, ⟨9507, 41422467786343⟩, ⟨10291, 44882884768564⟩, ⟨11362, 49341482430920⟩, ⟨12298, 53561619749274⟩, ⟨13578, 59025891874134⟩, ⟨14991, 65170215228758⟩, ⟨16552, 72144208160359⟩, ⟨18640, 80932546310600⟩, ⟨20580, 89516774785024⟩, ⟨23640, 102398459991382⟩, ⟨26622, 115233758554795⟩, ⟨29393, 128173396741099⟩, ⟨33764, 146070823472697⟩, ⟨38023, 164503782410013⟩, ⟨42821, 186004138262336⟩, ⟨48223, 210819530229963⟩, ⟨54307, 239328871924267⟩, ⟨62382, 269691642970112⟩, ⟨70252, 305036350657340⟩, ⟨79115, 347720547915530⟩, ⟨89096, 397457531765065⟩, ⟨98369, 462260517921913⟩, ⟨108608, 538795263340596⟩, ⟨149095, 991495377790550⟩, ⟨164613, 1158621000772791⟩, ⟨178182, 1381608980388849⟩, ⟨189089, 1579985625855617⟩]⟩
def JB183 : MyIv := ⟨5857528, 6156319, ⟨31, 3, 41, 5, 89, 300, 1, 300, 119, 68874, 44⟩, [⟨3532, 6455369400320⟩, ⟨4306, 6455369400320⟩, ⟨5045, 12910738800640⟩, ⟨5570, 12910738800640⟩, ⟨6149, 12910738800640⟩, ⟨6656, 12910738800640⟩, ⟨7496, 25821477601280⟩, ⟨8276, 25821477601280⟩, ⟨9321, 25821477601280⟩, ⟨10706, 25821477601280⟩, ⟨12057, 25821477601280⟩, ⟨13578, 51642955202560⟩, ⟨15291, 51642955202560⟩, ⟨17220, 51642955202560⟩, ⟨19781, 51642955202560⟩, ⟨22276, 51642955202560⟩, ⟨25589, 51642955202560⟩, ⟨29393, 103285910405120⟩, ⟨33102, 103285910405120⟩, ⟨38023, 103285910405120⟩, ⟨42821, 103285910405120⟩, ⟨49187, 103285910405120⟩, ⟨6149, 27417727519949⟩, ⟨6272, 27984134563431⟩, ⟨6526, 29052790723926⟩, ⟨6656, 29658460454912⟩, ⟨6925, 30842747180374⟩, ⟨7205, 32095992982187⟩, ⟨7496, 33456714363700⟩, ⟨7955, 35446576032427⟩, ⟨8442, 37623544064683⟩, ⟨9138, 40669380520619⟩, ⟨9697, 43251666151015⟩, ⟨10496, 46830229599028⟩, ⟨11589, 51575784647339⟩, ⟨12544, 55902902856363⟩, ⟨13850, 61687916571307⟩, ⟨15291, 68106725796523⟩, ⟨16883, 75233172652032⟩, ⟨18640, 83429769084928⟩, ⟨20992, 93504044094806⟩, ⟨23640, 105998835651544⟩, ⟨26622, 118376684497579⟩, ⟨29981, 133250808283136⟩, ⟨33764, 150784799830248⟩, ⟨38023, 170056267215812⟩, ⟨43677, 193597796428459⟩, ⟨49187, 218127578344107⟩, ⟨55393, 247159960961350⟩, ⟨62382, 281104426551016⟩, ⟨70252, 320087600100799⟩, ⟨80697, 359100256543258⟩, ⟨90878, 410295886871424⟩, ⟨100337, 477247759139706⟩, ⟨108608, 565935273711140⟩, ⟨149095, 1042825263727230⟩, ⟨167905, 1194635281138195⟩, ⟨181746, 1424545200214234⟩, ⟨196728, 1677471485870249⟩]⟩
def myLA : List MyIv := [JA75, JA92, JA110, JA130, JA151, JA173, JA183]
def myLB : List MyIv := [JB73, JB88, JB104, JB121, JB139, JB158, JB178, JB183]
end MComp
end

section
namespace MComp
def myOKA (t : MyIv) : Bool :=
  decide (7 ≤ t.lo) && decide (t.lo ≤ t.hi) && decide (t.hi ≤ 6200000) && prmOK t.p &&
    below t.lo (caseIbQ (lookD tabMy) strsAll t.hi t.p t.d)
def myOKB (t : MyIv) : Bool :=
  decide (7 ≤ t.lo) && decide (t.lo ≤ t.hi) && decide (t.hi ≤ 6200000) && prmOK t.p &&
    below t.lo (caseIIQ (lookD tabMy) admPre strsAll t.hi t.p t.d)
set_option maxRecDepth 100000 in
def joa75 : myOKA JA75 = true := by decide +kernel
set_option maxRecDepth 100000 in
def joa92 : myOKA JA92 = true := by decide +kernel
set_option maxRecDepth 100000 in
def joa110 : myOKA JA110 = true := by decide +kernel
set_option maxRecDepth 100000 in
def joa130 : myOKA JA130 = true := by decide +kernel
set_option maxRecDepth 100000 in
def joa151 : myOKA JA151 = true := by decide +kernel
set_option maxRecDepth 100000 in
def joa173 : myOKA JA173 = true := by decide +kernel
set_option maxRecDepth 100000 in
def joa183 : myOKA JA183 = true := by decide +kernel
set_option maxRecDepth 100000 in
def job73 : myOKB JB73 = true := by decide +kernel
set_option maxRecDepth 100000 in
def job88 : myOKB JB88 = true := by decide +kernel
set_option maxRecDepth 100000 in
def job104 : myOKB JB104 = true := by decide +kernel
set_option maxRecDepth 100000 in
def job121 : myOKB JB121 = true := by decide +kernel
set_option maxRecDepth 100000 in
def job139 : myOKB JB139 = true := by decide +kernel
set_option maxRecDepth 100000 in
def job158 : myOKB JB158 = true := by decide +kernel
set_option maxRecDepth 100000 in
def job178 : myOKB JB178 = true := by decide +kernel
set_option maxRecDepth 100000 in
def job183 : myOKB JB183 = true := by decide +kernel
theorem myLA_ok : myLA.all myOKA = true := by
  simp only [myLA, List.all_cons, List.all_nil, joa75, joa92, joa110, joa130, joa151, joa173, joa183, Bool.and_true]
theorem myLB_ok : myLB.all myOKB = true := by
  simp only [myLB, List.all_cons, List.all_nil, job73, job88, job104, job121, job139, job158, job178, job183, Bool.and_true]
set_option maxRecDepth 100000 in
def dok0 : discC0.all discOK = true := by decide +kernel
set_option maxRecDepth 100000 in
def dok1 : discC1.all discOK = true := by decide +kernel
set_option maxRecDepth 100000 in
def dok2 : discC2.all discOK = true := by decide +kernel
set_option maxRecDepth 100000 in
def dok3 : discC3.all discOK = true := by decide +kernel
set_option maxRecDepth 100000 in
def dok4 : discC4.all discOK = true := by decide +kernel
set_option maxRecDepth 100000 in
def dok5 : discC5.all discOK = true := by decide +kernel
set_option maxRecDepth 100000 in
def dok6 : discC6.all discOK = true := by decide +kernel
set_option maxRecDepth 100000 in
def dok7 : discC7.all discOK = true := by decide +kernel
set_option maxRecDepth 100000 in
def dok8 : discC8.all discOK = true := by decide +kernel
theorem disc_ok : discT.all discOK = true := by
  simp only [discT, List.all_append, dok0, dok1, dok2, dok3, dok4, dok5, dok6, dok7, dok8, Bool.and_self]
set_option maxRecDepth 100000 in
def adm_ok : admPreOK admPre 0 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def tok0 : chainOK 0 zeroSt tabC0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def tok1 : chainOK 59959 ⟨6054, 3016, 452246026902366143473404490178, 13813068910314745601951073936⟩ tabC1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def tok2 : chainOK 119912 ⟨11292, 5619, 452246759624146145993878744832, 13813433287814713403345241854⟩ tabC2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def tok3 : chainOK 178182 ⟨16173, 8070, 452246989001650792927204736095, 13813548362460961784289838842⟩ tabC3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def tok4 : chainOK 235108 ⟨20843, 10395, 452247100677114134054823450401, 13813604008939556003823762326⟩ tabC4 = true := by decide +kernel
def compF (e : Nat) (strs : List StrE) (k : List Nat × Nat) : Bool :=
  strs.any (fun s => Nat.beq s.e e && decide (s.qs = k.1) && Nat.beq s.u k.2)
theorem all_step {α : Type} (l : List α) (f : α → Bool) (n : Nat) (h1 : (l.take n).all f = true)
    (h2 : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl
set_option maxRecDepth 100000 in
def strsAny_sorted : sortedBm strsAny = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsAny_valid : strsAny.all (strValid discT) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsAny_comp0 : completeE 0 0 strsAny = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsAny_comp1 : completeE 0 1 strsAny = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsAny_comp2 : completeE 0 2 strsAny = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsAny_comp3 : completeE 0 3 strsAny = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_sorted : sortedBm strsEven = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_valid : strsEven.all (strValid discT) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_comp0 : completeE 2 0 strsEven = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp1_0 : ((keysOf 2 1).take 150).all (compF 1 strsEven) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp1_1 : (((keysOf 2 1).drop 150).take 150).all (compF 1 strsEven) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp1_2 : ((((keysOf 2 1).drop 150).drop 150).take 150).all (compF 1 strsEven) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp1_3 : ((((keysOf 2 1).drop 150).drop 150).drop 150).all (compF 1 strsEven) = true := by decide +kernel
theorem strsEven_comp1 : completeE 2 1 strsEven = true :=
  (all_step _ _ 150 strsEven_cp1_0 (all_step _ _ 150 strsEven_cp1_1 (all_step _ _ 150 strsEven_cp1_2 strsEven_cp1_3)))
set_option maxRecDepth 100000 in
def strsEven_cp2_0 : ((keysOf 2 2).take 150).all (compF 2 strsEven) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp2_1 : (((keysOf 2 2).drop 150).take 150).all (compF 2 strsEven) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp2_2 : ((((keysOf 2 2).drop 150).drop 150).take 150).all (compF 2 strsEven) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp2_3 : ((((keysOf 2 2).drop 150).drop 150).drop 150).all (compF 2 strsEven) = true := by decide +kernel
theorem strsEven_comp2 : completeE 2 2 strsEven = true :=
  (all_step _ _ 150 strsEven_cp2_0 (all_step _ _ 150 strsEven_cp2_1 (all_step _ _ 150 strsEven_cp2_2 strsEven_cp2_3)))
set_option maxRecDepth 100000 in
def strsEven_cp3_0 : ((keysOf 2 3).take 150).all (compF 3 strsEven) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp3_1 : (((keysOf 2 3).drop 150).take 150).all (compF 3 strsEven) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp3_2 : ((((keysOf 2 3).drop 150).drop 150).take 150).all (compF 3 strsEven) = true := by decide +kernel
set_option maxRecDepth 100000 in
def strsEven_cp3_3 : ((((keysOf 2 3).drop 150).drop 150).drop 150).all (compF 3 strsEven) = true := by decide +kernel
theorem strsEven_comp3 : completeE 2 3 strsEven = true :=
  (all_step _ _ 150 strsEven_cp3_0 (all_step _ _ 150 strsEven_cp3_1 (all_step _ _ 150 strsEven_cp3_2 strsEven_cp3_3)))
end MComp
end

section
namespace M848
open Finset MComp
theorem tv0 : ∀ e ∈ tabC0, e.2 = stAt e.1 :=
  chainOK_sound tabC0 0 zeroSt rfl tok0
set_option maxRecDepth 100000 in
theorem tv1 : ∀ e ∈ tabC1, e.2 = stAt e.1 :=
  chainOK_sound tabC1 59959 _ (tv0 (59959, _) (by simp [tabC0])) tok1
set_option maxRecDepth 100000 in
theorem tv2 : ∀ e ∈ tabC2, e.2 = stAt e.1 :=
  chainOK_sound tabC2 119912 _ (tv1 (119912, _) (by simp [tabC1])) tok2
set_option maxRecDepth 100000 in
theorem tv3 : ∀ e ∈ tabC3, e.2 = stAt e.1 :=
  chainOK_sound tabC3 178182 _ (tv2 (178182, _) (by simp [tabC2])) tok3
set_option maxRecDepth 100000 in
theorem tv4 : ∀ e ∈ tabC4, e.2 = stAt e.1 :=
  chainOK_sound tabC4 235108 _ (tv3 (235108, _) (by simp [tabC3])) tok4
theorem tab_valid : ∀ e ∈ tabMy, e.2 = stAt e.1 := by
  intro e he
  simp only [tabMy, List.mem_append] at he
  rcases he with h | h | h | h | h
  exacts [tv0 e h, tv1 e h, tv2 e h, tv3 e h, tv4 e h]
theorem lk_eq : ∀ x, lookD tabMy x = stAt x := lookD_eq tab_valid
theorem my_dataOK : DataOK strsAll discT where
  any5 := ⟨strsAny_sorted, strsAny_valid, fun e he => by
    interval_cases e
    exacts [strsAny_comp0, strsAny_comp1, strsAny_comp2, strsAny_comp3]⟩
  even := ⟨strsEven_sorted, strsEven_valid, fun e he => by
    interval_cases e
    exacts [strsEven_comp0, strsEven_comp1, strsEven_comp2, strsEven_comp3]⟩
  disc := disc_ok
def myChain : ℕ → ℕ → List MyIv → Bool
  | a, b, [] => a == b
  | a, b, iv :: rest => iv.lo == a && myChain iv.hi b rest
lemma myChain_cover (b N : ℕ) : ∀ (ivs : List MyIv) (a : ℕ), myChain a b ivs = true →
    (∀ iv ∈ ivs, iv.lo ≤ iv.hi) → ivs ≠ [] → a ≤ N → N ≤ b →
    ∃ iv ∈ ivs, iv.lo ≤ N ∧ N ≤ iv.hi := by
  intro ivs
  induction ivs with
  | nil => intro a _ _ h; exact absurd rfl h
  | cons iv rs ih =>
    intro a hc hle _ haN hNb
    simp only [myChain, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hra, hc⟩ := hc
    by_cases hN : N ≤ iv.hi
    · exact ⟨iv, List.mem_cons_self .., hra ▸ haN, hN⟩
    · cases rs with
      | nil => simp [myChain] at hc; omega
      | cons r' rs' =>
        obtain ⟨r'', hmem, h⟩ := ih iv.hi hc (fun x hx => hle x (List.mem_cons_of_mem _ hx))
          (by simp) (by omega) hNb
        exact ⟨r'', List.mem_cons_of_mem _ hmem, h⟩
theorem myLA_chain : myChain 1792580 6156319 myLA = true := by decide +kernel
theorem myLB_chain : myChain 1792580 6156319 myLB = true := by decide +kernel
theorem caseIb_low (N : ℕ) (h1 : 1792580 ≤ N) (h2 : N ≤ 6156319) :
    ∀ b b', Witness N b → b % 25 = 7 → Witness N b' → b' % 25 = 18 →
      badCount N (fun a => a % 25 = 18 ∧ b' ≤ a) b +
        badCount N (fun a => a % 25 = 7 ∧ b ≤ a) b' ≤ c7 N := by
  have hall := List.all_eq_true.mp myLA_ok
  have hle : ∀ iv ∈ myLA, iv.lo ≤ iv.hi := by
    intro iv hiv
    have h := hall iv hiv
    simp only [myOKA, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  obtain ⟨iv, hiv, hlo, hhi⟩ := myChain_cover 6156319 N myLA 1792580 myLA_chain hle
    (List.cons_ne_nil _ _) h1 h2
  have h := hall iv hiv
  simp only [myOKA, Bool.and_eq_true, decide_eq_true_eq] at h
  exact caseIb_of lk_eq my_dataOK h.2 h.1.2 hlo hhi h.1.1.2 h.1.1.1.1
theorem caseII_low (N : ℕ) (h1 : 1792580 ≤ N) (h2 : N ≤ 6156319) :
    ∀ b, Witness N b → IsStar b → b % 2 = 0 →
      badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount2 N b ≤ c7 N := by
  have hall := List.all_eq_true.mp myLB_ok
  have hle : ∀ iv ∈ myLB, iv.lo ≤ iv.hi := by
    intro iv hiv
    have h := hall iv hiv
    simp only [myOKB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  obtain ⟨iv, hiv, hlo, hhi⟩ := myChain_cover 6156319 N myLB 1792580 myLB_chain hle
    (List.cons_ne_nil _ _) h1 h2
  have h := hall iv hiv
  simp only [myOKB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact caseII_of lk_eq adm_ok my_dataOK h.2 h.1.2 hlo hhi h.1.1.2 h.1.1.1.1
theorem caseIbII_low (N : ℕ) (h1 : 1792580 ≤ N) (h2 : N ≤ 6156319) :
    (∀ b b', Witness N b → b % 25 = 7 → Witness N b' → b' % 25 = 18 →
      badCount N (fun a => a % 25 = 18 ∧ b' ≤ a) b +
        badCount N (fun a => a % 25 = 7 ∧ b ≤ a) b' ≤ c7 N) ∧
    (∀ b, Witness N b → IsStar b → b % 2 = 0 →
      badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount2 N b ≤ c7 N) :=
  ⟨caseIb_low N h1 h2, caseII_low N h1 h2⟩
end M848
end

end OMA.E848c

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R3_H2_R1_H2_R1.H1 := by
  intro N h1 h2
  have h := OMA.E848c.M848.caseIbII_low N h1 h2
  refine ⟨?_, ?_⟩
  · intro b b' hb1 hbN hbs hb7 hc1 hcN hcs hc18
    exact h.1 b b' ⟨hb1, hbN, hbs⟩ hb7 ⟨hc1, hcN, hcs⟩ hc18
  · intro b hb1 hbN hbs hstar hbe
    exact h.2 b ⟨hb1, hbN, hbs⟩ hstar hbe
