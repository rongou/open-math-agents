import OMAStatements.S_oeis_a379753

open scoped BigOperators
open Finset
open OMA.S_oeis_a379753
namespace OMA.A379753Work

def value (s : Finset ℕ) (a : ℕ → ℕ) : ℕ := ∏ p ∈ s, p ^ a p

lemma value_pos {s : Finset ℕ} {a : ℕ → ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < value s a :=
  Finset.prod_pos fun p hp => pow_pos (hs p hp).pos _

lemma value_fac {s : Finset ℕ} {a : ℕ → ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (p : ℕ) :
    (value s a).factorization p = if p ∈ s then a p else 0 := by
  classical
  rw [value, Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  have he (q) (hq : q ∈ s) : (q ^ a q).factorization p = if q = p then a q else 0 := by
    rw [Nat.factorization_pow, (hs q hq).factorization]
    by_cases h : q = p
    · subst q; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl he]
  by_cases h : p ∈ s
  · rw [if_pos h, Finset.sum_eq_single_of_mem p h]
    · simp
    · intro q _ hq; simp [hq]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro q hq
    exact if_neg (by rintro rfl; exact h hq)

lemma mem_factors {n p : ℕ} : p ∈ n.primeFactors ↔ 0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  omega

def Good (d e : ℕ) : Prop :=
  1 < Nat.gcd d e ∧ (d.primeFactors \ e.primeFactors) ≠ ∅ ∧ (e.primeFactors \ d.primeFactors) ≠ ∅

instance (d e : ℕ) : Decidable (Good d e) := by unfold Good; infer_instance

lemma good_symm {d e : ℕ} (h : Good d e) : Good e d :=
  ⟨by simpa [Nat.gcd_comm] using h.1, h.2.2, h.2.1⟩

lemma good_ne {d e : ℕ} (h : Good d e) : d ≠ e := by
  intro he
  subst e
  exact h.2.1 (by simp)

lemma complementary {k d : ℕ} (hk : 0 < k) (hd : d ∣ k) :
    0 < d ∧ 0 < k / d ∧ k / d * d = k ∧ k / (k / d) = d ∧ k / d ∣ k := by
  have h := Nat.div_mul_cancel hd
  have hp : 0 < k / d * d := by rwa [h]
  have hd' : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have he : 0 < k/d := Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
  refine ⟨hd', he, h, ?_, ⟨d, h.symm⟩⟩
  calc
    k / (k/d) = (k/d*d) / (k/d) := congrArg (fun x => x / (k/d)) h.symm
    _ = d := Nat.mul_div_cancel_left d he

lemma sdiff_iff {d e : ℕ} (he : e ≠ 0) :
    (d.primeFactors \ e.primeFactors) ≠ ∅ ↔ ¬ (∀ p ∈ d.primeFactors, p ∣ e) := by
  rw [← Finset.nonempty_iff_ne_empty]
  constructor
  · intro h hh
    obtain ⟨p,hp⟩ := h
    obtain ⟨hpd,hpe⟩ := Finset.mem_sdiff.mp hp
    exact hpe (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpd, hh p hpd, he⟩)
  · intro h
    push_neg at h
    obtain ⟨p,hpd,hpe⟩ := h
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hpd, fun hm => hpe (Nat.mem_primeFactors.mp hm).2.1⟩⟩

lemma pair_double {k : ℕ} (hk : 0 < k) :
    2 * cnt k = (k.divisors.filter fun d => Good d (k/d)).card := by
  let S := k.divisors.filter fun d => Good d (k/d)
  let L := S.filter fun d => d < k/d
  let H := S.filter fun d => ¬ d < k/d
  have hL : L.card = cnt k := by
    unfold cnt
    congr 1
    ext d
    simp only [L, S, Finset.mem_filter]
    by_cases hd : d ∈ k.divisors
    · obtain ⟨h1,h2,_,_,_⟩ := complementary hk (Nat.mem_divisors.mp hd).1
      simp only [Good, sdiff_iff h1.ne', sdiff_iff h2.ne']
      tauto
    · simp [hd]
  have hLH : L.card = H.card := by
    apply Finset.card_bij (fun d _ => k/d)
    · intro d hd
      simp only [L, S, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨hdp, hep, heq, hinv, hed⟩ := complementary hk hd.1.1.1
      simp only [H, S, Finset.mem_filter, Nat.mem_divisors, hinv]
      exact ⟨⟨⟨hed, hk.ne'⟩, good_symm hd.1.2⟩, not_lt_of_ge hd.2.le⟩
    · intro d hd e he h
      simp only [L, S, Finset.mem_filter, Nat.mem_divisors] at hd he
      rw [← (complementary hk hd.1.1.1).2.2.2.1, ← (complementary hk he.1.1.1).2.2.2.1, h]
    · intro d hd
      simp only [H, S, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨hdp, hep, heq, hinv, hed⟩ := complementary hk hd.1.1.1
      refine ⟨k/d, ?_, hinv⟩
      simp only [L, S, Finset.mem_filter, Nat.mem_divisors, hinv]
      exact ⟨⟨⟨hed, hk.ne'⟩, good_symm hd.1.2⟩, lt_of_le_of_ne (le_of_not_gt hd.2) (good_ne hd.1.2).symm⟩
  have hc : L.card + H.card = S.card := Finset.card_filter_add_card_filter_not (fun d => d < k / d)
  change 2 * cnt k = S.card
  omega

lemma both_factors {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    1 < Nat.gcd d e ↔ ∃ p, 0 < d.factorization p ∧ 0 < e.factorization p := by
  constructor
  · intro h
    obtain ⟨p, hp, hg⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
    exact ⟨p, mem_factors.mp (Nat.mem_primeFactors.mpr ⟨hp, hg.trans (Nat.gcd_dvd_left d e), hd.ne'⟩),
      mem_factors.mp (Nat.mem_primeFactors.mpr ⟨hp, hg.trans (Nat.gcd_dvd_right d e), he.ne'⟩)⟩
  · rintro ⟨p, hp, hq⟩
    obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp (mem_factors.mpr hp)
    have hpe := (Nat.mem_primeFactors.mp (mem_factors.mpr hq)).2.1
    exact hpr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left e hd) (Nat.dvd_gcd hpd hpe))

abbrev Assign (s : Finset ℕ) (a : ℕ → ℕ) := (p : s) → Fin (a p + 1)

def flags {s : Finset ℕ} {a : ℕ → ℕ} (i : Assign s a) : Prop :=
  (∃ p : s, 0 < (i p).val ∧ (i p).val < a p) ∧ (∃ p : s, (i p).val = a p) ∧ (∃ p : s, (i p).val = 0)

lemma good_flags {s : Finset ℕ} {a : ℕ → ℕ} (ha : ∀ p ∈ s, 0 < a p)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (i : Assign s a)
    (hf : ∀ p, d.factorization p + e.factorization p = if p ∈ s then a p else 0)
    (hi : ∀ p : s, d.factorization p = (i p).val) : Good d e ↔ flags i := by
  unfold Good flags
  rw [both_factors hd he]
  simp only [← Finset.nonempty_iff_ne_empty, Finset.Nonempty, Finset.mem_sdiff, mem_factors]
  have aux (p : s) : (i p).val + e.factorization p = a p := by simpa [p.property, hi p] using hf p
  have out (p : ℕ) (hp : p ∉ s) : d.factorization p = 0 ∧ e.factorization p = 0 := by simpa [hp] using hf p
  have ineq (p : ℕ) (hp : p ∈ s) : d.factorization p = (i ⟨p,hp⟩).val := hi ⟨p,hp⟩
  have sum_eq (p : ℕ) (hp : p ∈ s) : (i ⟨p,hp⟩).val + e.factorization p = a p := aux ⟨p,hp⟩
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · rintro ⟨p, hp, hq⟩
      have hps : p ∈ s := by by_contra hn; have := (out p hn).1; omega
      refine ⟨⟨p,hps⟩, by have := ineq p hps; omega, ?_⟩
      change (i ⟨p,hps⟩).val < a p
      have := sum_eq p hps
      omega
    · rintro ⟨p, hp, hq⟩
      refine ⟨p, ?_, ?_⟩ <;> have := aux p <;> have := hi p <;> omega
  · constructor
    · rintro ⟨p, hp, hq⟩
      have hps : p ∈ s := by by_contra hn; have := (out p hn).1; omega
      refine ⟨⟨p,hps⟩, ?_⟩
      change (i ⟨p,hps⟩).val = a p
      have := sum_eq p hps
      omega
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_, ?_⟩ <;> have := aux p <;> have := hi p <;> have := ha p p.property <;> omega
  · constructor
    · rintro ⟨p, hp, hq⟩
      have hps : p ∈ s := by by_contra hn; have := (out p hn).2; omega
      refine ⟨⟨p,hps⟩, ?_⟩
      have := ineq p hps
      omega
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_, ?_⟩ <;> have := aux p <;> have := hi p <;> have := ha p p.property <;> omega

lemma assignment_card {s : Finset ℕ} {a : ℕ → ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (ha : ∀ p ∈ s, 0 < a p) :
    by classical exact ((value s a).divisors.filter fun d => Good d (value s a/d)).card =
      (Finset.univ.filter fun i : Assign s a => flags i).card := by
  classical
  let k := value s a
  have hk : 0 < k := value_pos hs
  let S := k.divisors.filter fun d => Good d (k/d)
  let T := Finset.univ.filter fun i : Assign s a => flags i
  have hd (d : ℕ) (hd : d ∈ S) : d ∣ k := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hsum (d : ℕ) (hd' : d ∣ k) (p : ℕ) :
      d.factorization p + (k/d).factorization p = if p ∈ s then a p else 0 := by
    obtain ⟨h1,h2,h3,_,_⟩ := complementary hk hd'
    rw [← value_fac hs p]
    change _ = k.factorization p
    calc
      _ = (k/d*d).factorization p := by rw [Nat.factorization_mul h2.ne' h1.ne']; simp [add_comm]
      _ = _ := by rw [h3]
  let f (d : ℕ) (hd' : d ∈ S) : Assign s a := fun p => ⟨d.factorization p, by
    have h := hsum d (hd d hd') p
    rw [if_pos p.property] at h
    omega⟩
  change S.card = T.card
  apply Finset.card_bij f
  · intro d hd'
    obtain ⟨h1,h2,_,_,_⟩ := complementary hk (hd d hd')
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (good_flags ha h1 h2 _ (hsum d (hd d hd')) (fun _ => rfl)).mp (Finset.mem_filter.mp hd').2⟩
  · intro d hd' e he' heq
    apply Nat.factorization_inj (complementary hk (hd d hd')).1.ne' (complementary hk (hd e he')).1.ne'
    ext p
    by_cases hp : p ∈ s
    · exact congrArg (fun i : Assign s a => (i ⟨p,hp⟩).val) heq
    · have h1 := hsum d (hd d hd') p
      have h2 := hsum e (hd e he') p
      simp [hp] at h1 h2
      exact h1.1.trans h2.1.symm
  · intro i hi
    let b (p : ℕ) : ℕ := if hp : p ∈ s then (i ⟨p,hp⟩).val else 0
    let d := value s b
    have hdp : 0 < d := value_pos hs
    have hb (p : s) : d.factorization p = (i p).val := by
      rw [value_fac hs, if_pos p.property]
      simp [b, p.property]
    have hdvd : d ∣ k := by
      apply (Nat.factorization_le_iff_dvd hdp.ne' hk.ne').mp
      intro p
      by_cases hp : p ∈ s
      · rw [hb ⟨p,hp⟩, value_fac hs, if_pos hp]
        exact Nat.le_of_lt_succ (i ⟨p,hp⟩).isLt
      · rw [value_fac hs, if_neg hp]
        exact Nat.zero_le _
    have he := (complementary hk hdvd).2.1
    have hd' : d ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd,hk.ne'⟩,
      (good_flags ha hdp he i (hsum d hdvd) hb).mpr (Finset.mem_filter.mp hi).2⟩
    refine ⟨d, hd', ?_⟩
    funext p
    exact Fin.ext (hb p)

lemma box_card {s : Finset ℕ} {a : ℕ → ℕ} (w : (p : s) → Finset (Fin (a p + 1))) :
    by classical exact (∑ i : Assign s a, if ∀ p : s, i p ∈ w p then (1 : ℤ) else 0) = ∏ p : s, ((w p).card : ℤ) := by
  classical
  rw [Finset.sum_boole (fun i : Assign s a => ∀ p : s, i p ∈ w p) Finset.univ]
  have h : (Finset.univ.filter fun i : Assign s a => ∀ p : s, i p ∈ w p).card = ∏ p : s, (w p).card := by
    let T := Finset.univ.filter fun i : Assign s a => ∀ p : s, i p ∈ w p
    let e : T ≃ ((p : s) → w p) := {
      toFun := fun i p => ⟨i.val p, (Finset.mem_filter.mp i.property).2 p⟩
      invFun := fun i => ⟨fun p => (i p).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p => (i p).property⟩⟩
      left_inv := by intro i; rfl
      right_inv := by intro i; rfl }
    change T.card = _
    rw [← Fintype.card_coe T]
    exact (Fintype.card_congr e).trans (by rw [Fintype.card_pi]; simp only [Fintype.card_coe])
  exact_mod_cast h

lemma prod_subtype {s : Finset ℕ} (f : ℕ → ℤ) : (∏ p : s, f p) = ∏ p ∈ s, f p := by
  simpa only [Finset.univ_eq_attach] using (Finset.prod_attach s f)

lemma flag_formula {s : Finset ℕ} {a : ℕ → ℕ} (hs : s.Nonempty) (ha : ∀ p ∈ s, 0 < a p) :
    by classical exact ((Finset.univ.filter fun i : Assign s a => flags i).card : ℤ) =
    (∏ p ∈ s, (a p + 1 : ℤ)) - (2 : ℤ)^s.card - 2 * (∏ p ∈ s, (a p : ℤ)) + 2 + (∏ p ∈ s, ((a p : ℤ) - 1)) := by
  classical
  let z (p : s) : Fin (a p + 1) := ⟨0, by omega⟩
  let t (p : s) : Fin (a p + 1) := ⟨a p, Nat.lt_succ_self _⟩
  have hzt (p : s) : z p ≠ t p := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = a p at hv
    exact (ha p p.property).ne' hv.symm
  have terms (i : Assign s a) :
    (if flags i then (1 : ℤ) else 0) =
      (if ∀ p : s, i p ∈ (Finset.univ : Finset (Fin (a p + 1))) then 1 else 0) -
      (if ∀ p : s, i p ∈ ({z p,t p} : Finset _) then 1 else 0) -
      (if ∀ p : s, i p ∈ Iio (t p) then 1 else 0) -
      (if ∀ p : s, i p ∈ Ioi (z p) then 1 else 0) +
      (if ∀ p : s, i p ∈ ({z p} : Finset _) then 1 else 0) +
      (if ∀ p : s, i p ∈ ({t p} : Finset _) then 1 else 0) +
      (if ∀ p : s, i p ∈ Ioo (z p) (t p) then 1 else 0) := by
    let I := ∃ p : s, 0 < (i p).val ∧ (i p).val < a p
    let T := ∃ p : s, (i p).val = a p
    let B := ∃ p : s, (i p).val = 0
    have hI : (∀ p : s, i p ∈ ({z p,t p} : Finset _)) ↔ ¬ I := by
      simp only [I, not_exists, mem_insert, mem_singleton, Fin.ext_iff]
      apply forall_congr'
      intro p
      change ((i p).val = 0 ∨ (i p).val = a p) ↔ _
      have := (i p).isLt
      omega
    have hT : (∀ p : s, i p ∈ Iio (t p)) ↔ ¬ T := by
      simp only [T, not_exists, mem_Iio]
      apply forall_congr'
      intro p
      change (i p).val < a p ↔ _
      have := (i p).isLt
      omega
    have hB : (∀ p : s, i p ∈ Ioi (z p)) ↔ ¬ B := by
      simp only [B, not_exists, mem_Ioi]
      apply forall_congr'
      intro p
      change 0 < (i p).val ↔ _
      omega
    have hIT : (∀ p : s, i p ∈ ({z p} : Finset _)) ↔ (¬ I ∧ ¬ T) := by
      rw [← hI, ← hT, ← forall_and]
      apply forall_congr'
      intro p
      simp only [mem_insert, mem_singleton, mem_Iio, Fin.ext_iff]
      change (i p).val = 0 ↔ ((i p).val = 0 ∨ (i p).val = a p) ∧ (i p).val < a p
      have := ha p p.property
      omega
    have hIB : (∀ p : s, i p ∈ ({t p} : Finset _)) ↔ (¬ I ∧ ¬ B) := by
      rw [← hI, ← hB, ← forall_and]
      apply forall_congr'
      intro p
      simp only [mem_insert, mem_singleton, mem_Ioi, Fin.ext_iff]
      change (i p).val = a p ↔ ((i p).val = 0 ∨ (i p).val = a p) ∧ 0 < (i p).val
      have := ha p p.property
      omega
    have hTB : (∀ p : s, i p ∈ Ioo (z p) (t p)) ↔ (¬ T ∧ ¬ B) := by
      rw [← hT, ← hB, ← forall_and]
      simp only [mem_Iio, mem_Ioi, mem_Ioo]
      exact forall_congr' (fun _ => and_comm)
    have hall : I ∨ T ∨ B := by
      obtain ⟨p, hp⟩ := hs
      let q : s := ⟨p,hp⟩
      have hv := (i q).isLt
      by_cases h₁ : (i q).val = 0
      · exact Or.inr (Or.inr ⟨q,h₁⟩)
      by_cases h₂ : (i q).val = a q
      · exact Or.inr (Or.inl ⟨q,h₂⟩)
      exact Or.inl ⟨q, by omega, by omega⟩
    change @ite ℤ (I ∧ T ∧ B) (Classical.propDecidable _) 1 0 = _
    simp only [hI, hT, hB, hIT, hIB, hTB, Finset.mem_univ, implies_true, if_true]
    by_cases h₁ : I <;> by_cases h₂ : T <;> by_cases h₃ : B
    all_goals simp [h₁,h₂,h₃] at hall <;> norm_num [h₁,h₂,h₃]
  rw [← Finset.sum_boole (fun i : Assign s a => flags i) Finset.univ]
  rw [Finset.sum_congr rfl (fun i _ => terms i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [box_card (fun _ => Finset.univ), box_card (fun p => {z p,t p}), box_card (fun p => Iio (t p)),
    box_card (fun p => Ioi (z p)), box_card (fun p => {z p}), box_card (fun p => {t p}), box_card (fun p => Ioo (z p) (t p))]
  have h2 (p : s) : ({z p,t p} : Finset _).card = 2 := by simp [Finset.card_insert_of_notMem, hzt p]
  simp only [h2, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Fin.card_Iio, Fin.card_Ioi, Fin.card_Ioo, Finset.card_singleton, Finset.prod_const_one]
  have ht (p : s) : (t p).val = a p := rfl
  have hz (p : s) : (z p).val = 0 := rfl
  simp only [ht, hz, Nat.add_sub_cancel, Nat.sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [prod_subtype (fun p => (a p : ℤ) + 1), prod_subtype (fun p => (a p : ℤ)),
    prod_subtype (fun p => ((a p - 1 : ℕ) : ℤ))]
  have hsub (p : ℕ) (hp : p ∈ s) : ((a p - 1 : ℕ) : ℤ) = (a p : ℤ) - 1 := by
    rw [Nat.cast_sub (ha p hp)]
    rfl
  rw [Finset.prod_congr rfl hsub]
  ring

structure Profile where
  s : Finset ℕ
  a : ℕ → ℕ
  prime : ∀ p ∈ s, Nat.Prime p
  pos : ∀ p ∈ s, 0 < a p

abbrev Profile.val (P : Profile) := value P.s P.a

lemma Profile.val_pos (P : Profile) : 0 < P.val := value_pos P.prime

lemma Profile.factors (P : Profile) : P.val.primeFactors = P.s := by
  ext p
  rw [mem_factors, value_fac P.prime]
  by_cases h : p ∈ P.s
  · simp [h, P.pos p h]
  · simp [h]

lemma Profile.positive_iff (P : Profile) : 0 < cnt P.val ↔ ∃ i : Assign P.s P.a, flags i := by
  classical
  have hc := (pair_double P.val_pos).trans (assignment_card P.prime P.pos)
  have h : 0 < cnt P.val ↔ 0 < (Finset.univ.filter fun i : Assign P.s P.a => flags i).card := by omega
  rw [h, Finset.card_pos]
  simp [Finset.Nonempty]

lemma Profile.eligible_iff (P : Profile) : InA375055 P.val ↔ 0 < cnt P.val := by
  rw [P.positive_iff]
  unfold InA375055
  rw [P.factors, Nat.squarefree_iff_factorization_le_one P.val_pos.ne']
  constructor
  · rintro ⟨hn, hc⟩
    push_neg at hn
    obtain ⟨p,hp1⟩ := hn
    rw [value_fac P.prime] at hp1
    have hp : p ∈ P.s := by by_contra h; simp [h] at hp1
    rw [if_pos hp] at hp1
    have h1 := Finset.card_erase_of_mem hp
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (P.s.erase p).card by omega)
    have h2 := Finset.card_erase_of_mem hq
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < ((P.s.erase p).erase q).card by omega)
    obtain ⟨hqp,hqs⟩ := Finset.mem_erase.mp hq
    obtain ⟨hrq,hr'⟩ := Finset.mem_erase.mp hr
    obtain ⟨hrp,hrs⟩ := Finset.mem_erase.mp hr'
    let i : Assign P.s P.a := fun x => ⟨if x.val = p then 1 else if x.val = q then P.a x else 0, by
      have hx := P.pos x x.property
      split_ifs <;> omega⟩
    refine ⟨i, ⟨⟨p,hp⟩, by simp [i], by simpa [i] using hp1⟩,
      ⟨⟨q,hqs⟩, by simp [i,hqp]⟩, ⟨⟨r,hrs⟩, by simp [i,hrp,hrq]⟩⟩
  · rintro ⟨i, ⟨r,hr0,hr1⟩, ⟨s,hs1⟩, ⟨t,ht0⟩⟩
    have hrs : r.val ≠ s.val := by
      intro h
      have he : r = s := Subtype.ext h
      cases he
      omega
    have hrt : r.val ≠ t.val := by
      intro h
      have he : r = t := Subtype.ext h
      cases he
      omega
    have hst : s.val ≠ t.val := by
      intro h
      have he : s = t := Subtype.ext h
      cases he
      have := P.pos s.val s.property
      omega
    refine ⟨fun h => ?_, ?_⟩
    · have he := h r
      rw [value_fac P.prime, if_pos r.property] at he
      omega
    · have h1 := Finset.card_erase_of_mem r.property
      have hsm : s.val ∈ P.s.erase r := Finset.mem_erase.mpr ⟨hrs.symm,s.property⟩
      have h2 := Finset.card_erase_of_mem hsm
      have htm : t.val ∈ (P.s.erase r).erase s := Finset.mem_erase.mpr
        ⟨hst.symm, Finset.mem_erase.mpr ⟨hrt.symm,t.property⟩⟩
      have h3 := Finset.card_pos.mpr ⟨_,htm⟩
      omega

structure Stats where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ

def Profile.stats (P : Profile) : Stats :=
  ⟨∏ p ∈ P.s, ((P.a p : ℤ) + 1), ∏ p ∈ P.s, (P.a p : ℤ),
    ∏ p ∈ P.s, ((P.a p : ℤ) - 1), (2 : ℤ)^P.s.card⟩

def Stats.score (D : Stats) : ℤ := D.x - D.w - 2*D.y + 2 + D.z

def Stats.add (D : Stats) (e : ℕ) : Stats :=
  ⟨((e : ℤ) + 1) * D.x, (e : ℤ) * D.y, ((e : ℤ) - 1) * D.z, 2 * D.w⟩

lemma Profile.count (P : Profile) (h : P.s.Nonempty) : 2*(cnt P.val : ℤ) = P.stats.score := by
  have hN := (pair_double P.val_pos).trans (assignment_card P.prime P.pos)
  have hZ := congrArg (fun n : ℕ => (n : ℤ)) hN
  push_cast at hZ
  exact hZ.trans (flag_formula h P.pos)

def Profile.erase (P : Profile) (p : ℕ) : Profile :=
  ⟨P.s.erase p, P.a, fun q hq => P.prime q (Finset.mem_of_mem_erase hq), fun q hq => P.pos q (Finset.mem_of_mem_erase hq)⟩

def Profile.add (P : Profile) (p e : ℕ) (hp : p ∉ P.s) (hpr : Nat.Prime p) (he : 0 < e) : Profile := by
  refine ⟨insert p P.s, Function.update P.a p e, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact hpr
    · exact P.prime q hq'
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · simpa using he
    · have hn : q ≠ p := by intro heq; exact hp (heq ▸ hq')
      simpa [Function.update_of_ne hn] using P.pos q hq'

lemma Profile.erase_not (P : Profile) (p : ℕ) : p ∉ (P.erase p).s := Finset.notMem_erase p P.s

lemma Profile.erase_has (P : Profile) {p q : ℕ} (h : p ≠ q) (hp : p ∈ P.s) : p ∈ (P.erase q).s :=
  Finset.mem_erase.mpr ⟨h,hp⟩

lemma Profile.eq_of_sa {P Q : Profile} (hs : P.s = Q.s) (ha : P.a = Q.a) : P = Q := by
  cases P; cases Q; cases hs; cases ha; rfl

lemma Profile.readd (P : Profile) {p : ℕ} (hp : p ∈ P.s) :
    (P.erase p).add p (P.a p) (P.erase_not p) (P.prime p hp) (P.pos p hp) = P := by
  apply Profile.eq_of_sa
  · exact Finset.insert_erase hp
  · change Function.update P.a p (P.a p) = P.a
    funext q
    by_cases hh : q = p
    · subst q; simp
    · simp [Function.update_of_ne hh]

lemma prod_update_insert {M : Type} [CommMonoid M] {s : Finset ℕ} {p : ℕ} (hp : p ∉ s)
    (a : ℕ → ℕ) (e : ℕ) (f : ℕ → ℕ → M) :
    (∏ q ∈ insert p s, f q (Function.update a p e q)) = f p e * ∏ q ∈ s, f q (a q) := by
  rw [Finset.prod_insert hp, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hn : q ≠ p := by rintro rfl; exact hp hq
  rw [Function.update_of_ne hn]

@[simp] lemma Profile.add_val (P : Profile) {p e : ℕ} (hp : p ∉ P.s) (hpr : Nat.Prime p) (he : 0 < e) :
    (P.add p e hp hpr he).val = p^e * P.val :=
  prod_update_insert hp _ _ (fun q b => q^b)

@[simp] lemma Profile.add_stats (P : Profile) {p e : ℕ} (hp : p ∉ P.s) (hpr : Nat.Prime p) (he : 0 < e) :
    (P.add p e hp hpr he).stats = P.stats.add e := by
  have hx := prod_update_insert hp P.a e (fun _ b => (b : ℤ) + 1)
  have hy := prod_update_insert hp P.a e (fun _ b => (b : ℤ))
  have hz := prod_update_insert hp P.a e (fun _ b => (b : ℤ) - 1)
  have hw : (2 : ℤ)^(insert p P.s).card = 2 * (2 : ℤ)^P.s.card := by
    rw [Finset.card_insert_of_notMem hp, pow_succ']
  unfold Profile.stats Stats.add
  change Stats.mk _ _ _ ((2 : ℤ)^(insert p P.s).card) = _
  rw [hw]
  congr 1

lemma Profile.val_one (P : Profile) {p : ℕ} (hp : p ∈ P.s) : P.val = p^P.a p * (P.erase p).val := by
  simpa only [Profile.add_val] using (congrArg Profile.val (P.readd hp)).symm

lemma Profile.stats_one (P : Profile) {p : ℕ} (hp : p ∈ P.s) : P.stats = (P.erase p).stats.add (P.a p) := by
  simpa only [Profile.add_stats] using (congrArg Profile.stats (P.readd hp)).symm

lemma Profile.val_two (P : Profile) {p t : ℕ} (hp : p ∈ P.s) (ht : t ∈ (P.erase p).s) :
    P.val = p^P.a p * (t^P.a t * ((P.erase p).erase t).val) := by
  rw [P.val_one hp, (P.erase p).val_one ht]
  rfl

lemma Profile.stats_two (P : Profile) {p t : ℕ} (hp : p ∈ P.s) (ht : t ∈ (P.erase p).s) :
    P.stats = (((P.erase p).erase t).stats.add (P.a t)).add (P.a p) := by
  rw [P.stats_one hp, (P.erase p).stats_one ht]
  rfl

lemma Profile.x_ge_z (P : Profile) : P.stats.z ≤ P.stats.x := by
  apply Finset.prod_le_prod
  · intro p hp; have := P.pos p hp; omega
  · intro _ _; omega

lemma Profile.y_ge_z (P : Profile) : P.stats.z ≤ P.stats.y := by
  apply Finset.prod_le_prod
  · intro p hp; have := P.pos p hp; omega
  · intro _ _; omega

lemma Profile.y_ge_w (P : Profile) (h : ∀ p ∈ P.s, 2 ≤ P.a p) : P.stats.w ≤ P.stats.y := by
  change (2 : ℤ)^P.s.card ≤ ∏ p ∈ P.s, (P.a p : ℤ)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro _ _; norm_num
  · intro p hp; exact_mod_cast h p hp

lemma Profile.y_nonneg (P : Profile) : 0 ≤ P.stats.y :=
  Finset.prod_nonneg (fun _ _ => Int.natCast_nonneg _)

lemma score_square (P : Profile) : (P.stats.add 2 |>.add 2).score ≤ (P.stats.add 4 |>.add 1).score := by
  have := P.x_ge_z
  simp only [Stats.add, Stats.score]
  norm_num
  linarith

lemma score_mixed (P : Profile) (h : ∀ p ∈ P.s, 2 ≤ P.a p) {u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hbig : 2 ≤ u ∨ 2 ≤ v) :
    (P.stats.add (v+1) |>.add (u+1)).score ≤ (P.stats.add v |>.add u |>.add 1).score := by
  let D := P.stats
  have hw : D.w ≤ D.y := P.y_ge_w h
  have hz : D.z ≤ D.y := P.y_ge_z
  have hx : D.z ≤ D.x := P.x_ge_z
  have hy : 0 ≤ D.y := P.y_nonneg
  have hm : (2 : ℤ) ≤ (u : ℤ)*(v : ℤ) := by
    rcases hbig with hbig | hbig
    · have h1 : (0 : ℤ) ≤ (v : ℤ)-1 := by omega
      have h2 : (0 : ℤ) ≤ (u : ℤ) := by omega
      nlinarith [mul_nonneg h2 h1]
    · have h1 : (0 : ℤ) ≤ (u : ℤ)-1 := by omega
      have h2 : (0 : ℤ) ≤ (v : ℤ) := by omega
      nlinarith [mul_nonneg h1 h2]
  have hc : (0 : ℤ) ≤ (u : ℤ)+(v : ℤ)+1-3 := by omega
  have htail : 0 ≤ ((u : ℤ)+(v : ℤ)+1)*D.y - 2*D.w-D.z := by nlinarith [mul_nonneg hc hy]
  change (D.add (v+1) |>.add (u+1)).score ≤ (D.add v |>.add u |>.add 1).score
  apply sub_nonneg.mp
  calc
    _ = ((u : ℤ)*(v : ℤ)-2)*(D.x-D.z) + 2*(((u : ℤ)+(v : ℤ)+1)*D.y-2*D.w-D.z) := by
      simp only [Stats.add, Stats.score, Nat.cast_add, Nat.cast_one]
      ring
    _ ≥ 0 := add_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx)) (mul_nonneg (by norm_num) htail)

lemma small_prime {n : ℕ} (h : Nat.Prime n) (hn : n < 5) : n = 2 ∨ n = 3 := by
  have h2 := h.two_le
  by_contra nh
  have he : n = 4 := by omega
  exact (by decide : ¬ Nat.Prime 4) (he ▸ h)

lemma profile_competitor (P : Profile) (hs : P.s.Nonempty)
    (hrec : IsRecord P.val) (Q : Profile) (hq : Q.s.Nonempty)
    (hv : Q.val < P.val) (hle : P.stats.score ≤ Q.stats.score) : False := by
  have hp := P.count hs
  have hq' := Q.count hq
  have hP := P.eligible_iff.mp hrec.1
  have hQ : 0 < cnt Q.val := by omega
  have h := hrec.2 Q.val hv (Q.eligible_iff.mpr hQ)
  omega

lemma powerful_not_record (P : Profile) (hrec : IsRecord P.val)
    (ha : ∀ p ∈ P.s, 2 ≤ P.a p) : False := by
  classical
  have hpos := P.eligible_iff.mp hrec.1
  obtain ⟨i, ⟨r, hr0, hr1⟩, ⟨s, hs1⟩, ⟨t, ht0⟩⟩ := P.positive_iff.mp hpos
  have hrs : r.val ≠ s.val := by
    intro h
    have he : r = s := Subtype.ext h
    cases he
    omega
  have hrt : r.val ≠ t.val := by
    intro h
    have he : r = t := Subtype.ext h
    cases he
    omega
  have hst : s.val ≠ t.val := by
    intro h
    have he : s = t := Subtype.ext h
    cases he
    have := P.pos s.val s.property
    omega
  have hS : P.s.Nonempty := ⟨r.val, r.property⟩
  let p := P.s.max' hS
  have hp : p ∈ P.s := Finset.max'_mem _ _
  have hmax (n : ℕ) (hn : n ∈ P.s) : n ≤ p := Finset.le_max' _ _ hn
  have hp5 : 5 ≤ p := by
    by_contra hh
    have h1 := small_prime (P.prime r.val r.property) (by have := hmax r.val r.property; omega)
    have h2 := small_prime (P.prime s.val s.property) (by have := hmax s.val s.property; omega)
    have h3 := small_prime (P.prime t.val t.property) (by have := hmax t.val t.property; omega)
    omega
  have pp := P.prime p hp
  have htwo : 2 ∈ P.s := by
    by_contra hno
    let R := P.erase p
    have hn : 2 ∉ R.s := fun hm => hno (Finset.mem_of_mem_erase hm)
    let Q := R.add 2 (P.a p) hn Nat.prime_two (P.pos p hp)
    have hQ : Q.s.Nonempty := ⟨2, Finset.mem_insert_self _ _⟩
    have hv : Q.val < P.val := by
      rw [P.val_one hp]
      simp only [Q, Profile.add_val]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (P.pos p hp).ne') R.val_pos
    exact profile_competitor P hS hrec Q hQ hv (by rw [P.stats_one hp]; simp only [Q, Profile.add_stats]; rfl)
  by_cases hbig : ∃ n ∈ P.s, 3 ≤ P.a n
  · obtain ⟨n, hn, hna⟩ := hbig
    have ht : ∃ l ∈ (P.erase p).s, 3 ≤ P.a p ∨ 3 ≤ P.a l := by
      by_cases h : n = p
      · subst n
        exact ⟨2, P.erase_has (by omega) htwo, Or.inl hna⟩
      · exact ⟨n, P.erase_has h hn, Or.inr hna⟩
    obtain ⟨l, hl, hex⟩ := ht
    have hlS : l ∈ P.s := Finset.mem_of_mem_erase hl
    have hlp : l ≠ p := (Finset.mem_erase.mp hl).1
    have pl := P.prime l hlS
    let R := (P.erase p).erase l
    let u := P.a p - 1
    let v := P.a l - 1
    have hu0 := ha p hp
    have hv0 := ha l hlS
    have hu : 0 < u := by dsimp [u]; omega
    have hv : 0 < v := by dsimp [v]; omega
    have heu : P.a p = u+1 := by dsimp [u]; omega
    have hev : P.a l = v+1 := by dsimp [v]; omega
    obtain ⟨q, pq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p pp.ne_zero
    have hqlt : q < p*l := by
      have hqne : q ≠ 2*p := by
        intro heq
        have hd : 2 ∣ q := ⟨p,heq⟩
        rcases (Nat.dvd_prime pq).mp hd with h | h <;> omega
      have hl2 := pl.two_le
      exact (lt_of_le_of_ne hq2 hqne).trans_le (by simpa [mul_comm] using Nat.mul_le_mul_right p hl2)
    have hqS : q ∉ P.s := fun hq => (not_lt_of_ge (hmax q hq)) hpq
    let R1 := R.add l v ((P.erase p).erase_not l) pl hv
    have hpR1 : p ∉ R1.s := by
      change p ∉ insert l ((P.s.erase p).erase l)
      simp [Ne.symm hlp]
    let R2 := R1.add p u hpR1 pp hu
    have hqR2 : q ∉ R2.s := by
      change q ∉ insert p (insert l ((P.s.erase p).erase l))
      simp [hpq.ne', show q ≠ l from fun he => hqS (he ▸ hlS), hqS]
    let Q := R2.add q 1 hqR2 pq (by decide)
    have hQ : Q.s.Nonempty := ⟨q, Finset.mem_insert_self _ _⟩
    have hval : Q.val < P.val := by
      rw [P.val_two hp hl, heu, hev]
      simp only [Q, R2, R1, Profile.add_val, pow_one]
      have hpos' : 0 < p^u * (l^v * R.val) := mul_pos (pow_pos pp.pos _) (mul_pos (pow_pos pl.pos _) R.val_pos)
      calc
        _ < (p*l) * (p^u * (l^v * R.val)) := Nat.mul_lt_mul_of_pos_right hqlt hpos'
        _ = _ := by rw [pow_succ, pow_succ]; ring
    have hscore : P.stats.score ≤ Q.stats.score := by
      rw [P.stats_two hp hl, heu, hev]
      simp only [Q, R2, R1, Profile.add_stats]
      apply score_mixed R (fun k hk => ha k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))) hu hv
      dsimp [u,v]
      omega
    exact profile_competitor P hS hrec Q hQ hval hscore
  · have ha2 (n : ℕ) (hn : n ∈ P.s) : P.a n = 2 := by
      have := ha n hn
      by_contra he
      exact hbig ⟨n, hn, by omega⟩
    have htwo' : 2 ∈ (P.erase p).s := P.erase_has (by omega) htwo
    let R := (P.erase p).erase 2
    let R1 := R.add 2 4 ((P.erase p).erase_not 2) Nat.prime_two (by decide)
    have hpR1 : p ∉ R1.s := by
      change p ∉ insert 2 ((P.s.erase p).erase 2)
      simp [show p ≠ 2 by omega]
    let Q := R1.add p 1 hpR1 pp (by decide)
    have hQ : Q.s.Nonempty := ⟨p, Finset.mem_insert_self _ _⟩
    have hval : Q.val < P.val := by
      rw [P.val_two hp htwo', ha2 p hp, ha2 2 htwo]
      simp only [Q, R1, Profile.add_val]
      calc
        _ = (4*p)*(4*R.val) := by ring
        _ < (p*p)*(4*R.val) := Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right (by omega) pp.pos) (Nat.mul_pos (by decide) R.val_pos)
        _ = _ := by ring
    have hscore : P.stats.score ≤ Q.stats.score := by
      rw [P.stats_two hp htwo', ha2 p hp, ha2 2 htwo]
      simpa only [Q, R1, Profile.add_stats] using score_square R
    exact profile_competitor P hS hrec Q hQ hval hscore

end OMA.A379753Work

open OMA.A379753Work

theorem OMA.solution : type_of% @OMA.S_oeis_a379753.main := by
  intro k hk
  have h0 : k ≠ 0 := by
    rintro rfl
    have h := hk.1.2
    simp at h
  have hpp : ¬ IsPrimePow k := by
    intro h
    have hc := isPrimePow_iff_card_primeFactors_eq_one.mp h
    have h3 := hk.1.2
    omega
  refine ⟨⟨Nat.pos_of_ne_zero h0, hk.1.1, hpp⟩, ?_⟩
  intro hp
  let P : Profile := ⟨k.primeFactors, k.factorization, fun _ => Nat.prime_of_mem_primeFactors, fun _ => mem_factors.mp⟩
  have he : P.val = k := (Nat.prod_primeFactors_pow_factorization h0).symm
  apply powerful_not_record P (he ▸ hk)
  intro p hpm
  exact (Nat.prime_of_mem_primeFactors hpm).pow_dvd_iff_le_factorization h0 |>.mp (hp.1.2 p hpm)
