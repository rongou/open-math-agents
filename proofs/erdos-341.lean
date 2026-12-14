import OMAStatements.S_erdos_341
import Mathlib



/-!
# Kernel-checked prototype for the finite modulus-49 shield

This file is deliberately independent of `Erdos341.lean`.  The finite
certificate is evaluated directly by the kernel with `decide`.  The infinite
controller is abstracted by the three exact
NOR identities used by the paper.
-/


namespace Erdos341Shield

abbrev q0 := Fin 49

def q1 : Finset q0 := {7, 14, 28}
def q2 : Finset q0 := {3, 22, 32, 40, 48}
def q3 : Finset q0 := {1, 2, 5, 13, 27, 36, 47}

def q4 (A q80 : Finset q0) : Finset q0 :=
  A.biUnion fun a => q80.image fun b => a + b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Every non-background, non-controller q10 is covered by one of the
three permitted source types. -/
theorem q5 :
    ∀ r : q0, r ∉ q2 → r ∉ q1 →
      r ∈ q4 q2 q2 ∨
      r ∈ q4 q1 q2 ∨
      r ∈ q4 q3 q2 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- No sum involving a background rail or one finite translator can land in
a selected background or controller q10. -/
theorem q6 :
    Disjoint
      (q4 q2 q2 ∪
       q4 q1 q2 ∪
       q4 q3 q2 ∪
       q4 q3 q1)
      (q2 ∪ q1) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The only controller-controller pairs that return to a selected q10
are the three intended diagonal gates. -/
theorem q7 :
    ∀ a ∈ q1, ∀ b ∈ q1,
      a + b ∈ q2 ∪ q1 →
        (a = 7 ∧ b = 7) ∨
        (a = 14 ∧ b = 14) ∨
        (a = 28 ∧ b = 28) := by
  decide

def q8 : Finset ℕ := {1, 2, 5, 13, 27, 36, 47}

def q9 : Finset ℕ :=
  {1, 2, 3, 5, 7, 13, 22, 27, 28, 32, 36, 40, 47, 48,
   52, 63, 71, 77, 81, 89, 97}

def q10 (n : ℕ) : q0 :=
  ⟨n % 49, Nat.mod_lt n (by omega)⟩

/-- Ordered pair-sum membership.  Equal summands are allowed. -/
def q11 (X : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ a b : ℕ, X a ∧ X b ∧ a + b = n

/-- The exact abstract interface required of the three Leiss rails.  The six
low-value facts are included only to certify the displayed finite prefix. -/
structure Controller where
  y0 : ℕ → Prop
  y1 : ℕ → Prop
  y2 : ℕ → Prop
  gate01 : ∀ n : ℕ, y1 n ↔ ¬ q11 y0 n
  gate12 : ∀ n : ℕ, y2 n ↔ ¬ q11 y1 n
  gate20 : ∀ n : ℕ, y0 (n + 1) ↔ ¬ q11 y2 n
  q61 : y0 0
  y0_one_false : ¬ y0 1
  y1_zero_false : ¬ y1 0
  q62 : y1 1
  q63 : y2 0
  q64 : y2 1

def q12 (C : Controller) (n : ℕ) : Prop :=
  n ∈ q8 ∨
  q10 n ∈ q2 ∨
  (n % 49 = 7 ∧ C.y0 (n / 49)) ∨
  (n % 49 = 14 ∧ C.y1 (n / 49)) ∨
  (n % 49 = 28 ∧ C.y2 (n / 49))

lemma q13 {n : ℕ} (hn : n ∈ q8) : n ≤ 47 := by
  simp only [q8, Finset.mem_insert, Finset.mem_singleton] at hn
  omega

lemma q14 (C : Controller) {n : ℕ} (hn : q12 C n) : 0 < n := by
  rcases hn with hnD | hnB | hn7 | hn14 | hn28
  · simp only [q8, Finset.mem_insert, Finset.mem_singleton] at hnD
    omega
  · have hr : (q10 n).val = 3 ∨ (q10 n).val = 22 ∨
        (q10 n).val = 32 ∨ (q10 n).val = 40 ∨
        (q10 n).val = 48 := by
      simp only [q2, Finset.mem_insert, Finset.mem_singleton] at hnB
      rcases hnB with h | h | h | h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (Or.inl (congrArg Fin.val h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Fin.val h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg Fin.val h))))
    simp only [q10] at hr
    omega
  · omega
  · omega
  · omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The target formula has exactly the advertised prescribed prefix. -/
theorem q15 (C : Controller) :
    ∀ n : ℕ, n ≤ 97 → (q12 C n ↔ n ∈ q9) := by
  intro n hn
  interval_cases n <;>
    simp [q12, q10, q8, q2, q9,
      C.q61, C.y0_one_false, C.y1_zero_false, C.q62,
      C.q63, C.q64]

lemma q16 {a b r : q0} (h : a + b = r) :
    a.val + b.val = 49 * ((a.val + b.val) / 49) + r.val := by
  have hm : (a.val + b.val) % 49 = r.val := by
    have hv := congrArg Fin.val h
    simpa [Fin.add_def] using hv
  nth_rewrite 1 [← Nat.div_add_mod (a.val + b.val) 49]
  omega

lemma q17 (a b : q0) :
    (a.val + b.val) / 49 ≤ 1 := by
  have ha := a.isLt
  have hb := b.isLt
  omega

lemma q18 (n : ℕ) :
    n = 49 * (n / 49) + n % 49 := by
  omega

lemma q19 {a b r : q0} (h : a + b = r) :
    (a.val + b.val) % 49 = r.val := by
  have hv := congrArg Fin.val h
  simpa [Fin.add_def] using hv

lemma q20 (a b : ℕ) :
    q10 (a + b) = q10 a + q10 b := by
  apply Fin.ext
  simp [q10, Fin.add_def, Nat.add_mod]

lemma q21 {A q80 : Finset q0} {r : q0} :
    r ∈ q4 A q80 ↔ ∃ a ∈ A, ∃ b ∈ q80, a + b = r := by
  constructor
  · intro hr
    rw [q4, Finset.mem_biUnion] at hr
    rcases hr with ⟨a, ha, hr⟩
    rw [Finset.mem_image] at hr
    rcases hr with ⟨b, hb, hab⟩
    exact ⟨a, ha, b, hb, hab⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [q4, Finset.mem_biUnion]
    exact ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩

lemma q22 {d : q0} (hd : d ∈ q3) : d.val ∈ q8 := by
  simp only [q3, Finset.mem_insert, Finset.mem_singleton] at hd
  simp only [q8, Finset.mem_insert, Finset.mem_singleton]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma q23 (C : Controller) (q : ℕ) {b : q0}
    (hb : b ∈ q2) : q12 C (49 * q + b.val) := by
  right
  left
  have heq : q10 (49 * q + b.val) = b := by
    apply Fin.ext
    simp [q10]
  simpa [heq] using hb

lemma q24 (C : Controller) (q : ℕ) (hq : C.y0 q) :
    q12 C (49 * q + 7) := by
  right
  right
  left
  constructor
  · omega
  · have hdiv : (49 * q + 7) / 49 = q := by omega
    simpa [hdiv] using hq

lemma q25 (C : Controller) (q : ℕ) (hq : C.y1 q) :
    q12 C (49 * q + 14) := by
  right
  right
  right
  left
  constructor
  · omega
  · have hdiv : (49 * q + 14) / 49 = q := by omega
    simpa [hdiv] using hq

lemma q26 (C : Controller) (q : ℕ) (hq : C.y2 q) :
    q12 C (49 * q + 28) := by
  right
  right
  right
  right
  constructor
  · omega
  · have hdiv : (49 * q + 28) / 49 = q := by omega
    simpa [hdiv] using hq

lemma q27 (C : Controller) {n : ℕ} {a b : q0}
    (hnq : 2 ≤ n / 49) (ha : a ∈ q2) (hb : b ∈ q2)
    (hab : a + b = q10 n) : q11 (q12 C) n := by
  let c := (a.val + b.val) / 49
  let vq := n / 49 - c
  have hc : c ≤ 1 := q17 a b
  have hvq : c ≤ n / 49 := by omega
  have hab' := q16 hab
  have hab'' : a.val + b.val = 49 * c + n % 49 := by
    simpa [c, q10] using hab'
  have hn' := q18 n
  refine ⟨a.val, 49 * vq + b.val, ?_, ?_, ?_⟩
  · simpa using q23 C 0 ha
  · exact q23 C vq hb
  · dsimp [vq, c]
    dsimp [c] at hab''
    omega

lemma q28 (C : Controller) {n : ℕ} {d b : q0}
    (hnq : 2 ≤ n / 49) (hd : d ∈ q3) (hb : b ∈ q2)
    (hdb : d + b = q10 n) : q11 (q12 C) n := by
  let c := (d.val + b.val) / 49
  let vq := n / 49 - c
  have hc : c ≤ 1 := q17 d b
  have hvq : c ≤ n / 49 := by omega
  have hdb' := q16 hdb
  have hdb'' : d.val + b.val = 49 * c + n % 49 := by
    simpa [c, q10] using hdb'
  have hn' := q18 n
  refine ⟨d.val, 49 * vq + b.val, ?_, ?_, ?_⟩
  · exact Or.inl (q22 hd)
  · exact q23 C vq hb
  · dsimp [vq, c]
    dsimp [c] at hdb''
    omega

lemma q29 (C : Controller) {n : ℕ} {p b : q0}
    (hnq : 2 ≤ n / 49) (hp : p ∈ q1) (hb : b ∈ q2)
    (hpb : p + b = q10 n) : q11 (q12 C) n := by
  have hp_cases : p = 7 ∨ p = 14 ∨ p = 28 := by
    simpa [q1] using hp
  rcases hp_cases with rfl | rfl | rfl
  · let c := ((7 : q0).val + b.val) / 49
    let vq := n / 49 - c
    have hc : c ≤ 1 := q17 (7 : q0) b
    have hvq : c ≤ n / 49 := by omega
    have hpb' := q16 hpb
    have hpb'' : (7 : q0).val + b.val = 49 * c + n % 49 := by
      simpa [c, q10] using hpb'
    have hn' := q18 n
    refine ⟨7, 49 * vq + b.val, ?_, q23 C vq hb, ?_⟩
    · simpa using q24 C 0 C.q61
    · dsimp [vq, c]
      dsimp [c] at hpb''
      omega
  · let c := ((14 : q0).val + b.val) / 49
    let vq := n / 49 - 1 - c
    have hc : c ≤ 1 := q17 (14 : q0) b
    have hvq : 1 + c ≤ n / 49 := by omega
    have hpb' := q16 hpb
    have hpb'' : (14 : q0).val + b.val = 49 * c + n % 49 := by
      simpa [c, q10] using hpb'
    have hn' := q18 n
    refine ⟨63, 49 * vq + b.val, ?_, q23 C vq hb, ?_⟩
    · simpa using q25 C 1 C.q62
    · dsimp [vq, c]
      dsimp [c] at hpb''
      omega
  · let c := ((28 : q0).val + b.val) / 49
    let vq := n / 49 - c
    have hc : c ≤ 1 := q17 (28 : q0) b
    have hvq : c ≤ n / 49 := by omega
    have hpb' := q16 hpb
    have hpb'' : (28 : q0).val + b.val = 49 * c + n % 49 := by
      simpa [c, q10] using hpb'
    have hn' := q18 n
    refine ⟨28, 49 * vq + b.val, ?_, q23 C vq hb, ?_⟩
    · simpa using q26 C 0 C.q63
    · dsimp [vq, c]
      dsimp [c] at hpb''
      omega

theorem q30 (C : Controller) {n : ℕ} (hn : 97 < n)
    (hB : q10 n ∉ q2) (hP : q10 n ∉ q1) :
    q11 (q12 C) n := by
  have hnq : 2 ≤ n / 49 := by omega
  rcases q5 (q10 n) hB hP with hBB | hPB | hDB
  · rcases q21.mp hBB with ⟨a, ha, b, hb, hab⟩
    exact q27 C hnq ha hb hab
  · rcases q21.mp hPB with ⟨p, hp, b, hb, hpb⟩
    exact q29 C hnq hp hb hpb
  · rcases q21.mp hDB with ⟨d, hd, b, hb, hdb⟩
    exact q28 C hnq hd hb hdb

lemma q31 {n : ℕ} (hn : n ∈ q8) : q10 n ∈ q3 := by
  simp only [q8, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

lemma q32 {n : ℕ} (hn : n % 49 = 7) :
    q10 n ∈ q1 := by
  have hr : q10 n = (7 : q0) := by
    apply Fin.ext
    simpa [q10] using hn
  rw [hr]
  decide

lemma q33 {n : ℕ} (hn : n % 49 = 14) :
    q10 n ∈ q1 := by
  have hr : q10 n = (14 : q0) := by
    apply Fin.ext
    simpa [q10] using hn
  rw [hr]
  decide

lemma q34 {n : ℕ} (hn : n % 49 = 28) :
    q10 n ∈ q1 := by
  have hr : q10 n = (28 : q0) := by
    apply Fin.ext
    simpa [q10] using hn
  rw [hr]
  decide

lemma q35 (C : Controller) {n : ℕ} (hn : q12 C n) :
    n ∈ q8 ∨ q10 n ∈ q2 ∨ q10 n ∈ q1 := by
  rcases hn with hnD | hnB | hn7 | hn14 | hn28
  · exact Or.inl hnD
  · exact Or.inr (Or.inl hnB)
  · exact Or.inr (Or.inr (q32 hn7.1))
  · exact Or.inr (Or.inr (q33 hn14.1))
  · exact Or.inr (Or.inr (q34 hn28.1))

lemma q36 (C : Controller) {n : ℕ} (hn : 47 < n)
    (hS : q12 C n) : q10 n ∈ q2 ∪ q1 := by
  rcases q35 C hS with hD | hB | hP
  · have := q13 hD
    omega
  · exact Finset.mem_union_left _ hB
  · exact Finset.mem_union_right _ hP

lemma q37 {a b n : ℕ} (hab : a + b = n)
    (htarget : q10 n ∈ q2 ∪ q1)
    (hsource : q10 a + q10 b ∈
      q4 q2 q2 ∪
      q4 q1 q2 ∪
      q4 q3 q2 ∪
      q4 q3 q1) : False := by
  have hrs : q10 a + q10 b = q10 n := by
    rw [← q20, hab]
  rw [hrs] at hsource
  exact (Finset.disjoint_left.mp q6) hsource htarget

lemma q38 {a b n : ℕ} (ha : q10 a ∈ q2)
    (hb : q10 b ∈ q2) (hab : a + b = n)
    (ht : q10 n ∈ q2 ∪ q1) : False := by
  apply q37 hab ht
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl
    (q21.mpr ⟨q10 a, ha, q10 b, hb, rfl⟩)))

lemma q39 {a b n : ℕ} (ha : q10 a ∈ q1)
    (hb : q10 b ∈ q2) (hab : a + b = n)
    (ht : q10 n ∈ q2 ∪ q1) : False := by
  apply q37 hab ht
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inr
    (q21.mpr ⟨q10 a, ha, q10 b, hb, rfl⟩)))

lemma q40 {a b n : ℕ} (ha : q10 a ∈ q3)
    (hb : q10 b ∈ q2) (hab : a + b = n)
    (ht : q10 n ∈ q2 ∪ q1) : False := by
  apply q37 hab ht
  simp only [Finset.mem_union]
  exact Or.inl (Or.inr
    (q21.mpr ⟨q10 a, ha, q10 b, hb, rfl⟩))

lemma q41 {a b n : ℕ} (ha : q10 a ∈ q3)
    (hb : q10 b ∈ q1) (hab : a + b = n)
    (ht : q10 n ∈ q2 ∪ q1) : False := by
  apply q37 hab ht
  simp only [Finset.mem_union]
  exact Or.inr
    (q21.mpr ⟨q10 a, ha, q10 b, hb, rfl⟩)

lemma q42 (C : Controller) {n : ℕ}
    (hS : q12 C n) (hr : q10 n = 7) : C.y0 (n / 49) := by
  have hD : n ∉ q8 := by
    intro h
    have hdr := q31 h
    rw [hr] at hdr
    exact (by decide : (7 : q0) ∉ q3) hdr
  have hB : q10 n ∉ q2 := by
    rw [hr]
    decide
  have hm : n % 49 = 7 := by
    have hv := congrArg Fin.val hr
    simpa [q10] using hv
  rcases hS with h | h | h | h | h
  · exact (hD h).elim
  · exact (hB h).elim
  · exact h.2
  · omega
  · omega

lemma q43 (C : Controller) {n : ℕ}
    (hS : q12 C n) (hr : q10 n = 14) : C.y1 (n / 49) := by
  have hD : n ∉ q8 := by
    intro h
    have hdr := q31 h
    rw [hr] at hdr
    exact (by decide : (14 : q0) ∉ q3) hdr
  have hB : q10 n ∉ q2 := by
    rw [hr]
    decide
  have hm : n % 49 = 14 := by
    have hv := congrArg Fin.val hr
    simpa [q10] using hv
  rcases hS with h | h | h | h | h
  · exact (hD h).elim
  · exact (hB h).elim
  · omega
  · exact h.2
  · omega

lemma q44 (C : Controller) {n : ℕ}
    (hS : q12 C n) (hr : q10 n = 28) : C.y2 (n / 49) := by
  have hD : n ∉ q8 := by
    intro h
    have hdr := q31 h
    rw [hr] at hdr
    exact (by decide : (28 : q0) ∉ q3) hdr
  have hB : q10 n ∉ q2 := by
    rw [hr]
    decide
  have hm : n % 49 = 28 := by
    have hv := congrArg Fin.val hr
    simpa [q10] using hv
  rcases hS with h | h | h | h | h
  · exact (hD h).elim
  · exact (hB h).elim
  · omega
  · omega
  · exact h.2

theorem q45 (C : Controller) {n : ℕ} (hn : 97 < n)
    (hS : q12 C n) : ¬ q11 (q12 C) n := by
  intro hsum
  rcases hsum with ⟨a, b, haS, hbS, hab⟩
  have haPos := q14 C haS
  have hbPos := q14 C hbS
  have haLt : a < n := by omega
  have hbLt : b < n := by omega
  have ht := q36 C (by omega) hS
  rcases q35 C haS with haD | haB | haP
  · rcases q35 C hbS with hbD | hbB | hbP
    · have ha47 := q13 haD
      have hb47 := q13 hbD
      omega
    · exact q40 (q31 haD) hbB hab ht
    · exact q41 (q31 haD) hbP hab ht
  · rcases q35 C hbS with hbD | hbB | hbP
    · exact q40 (q31 hbD) haB (by omega) ht
    · exact q38 haB hbB hab ht
    · exact q39 hbP haB (by omega) ht
  · rcases q35 C hbS with hbD | hbB | hbP
    · exact q41 (q31 hbD) haP (by omega) ht
    · exact q39 haP hbB hab ht
    · have hrs : q10 a + q10 b = q10 n := by
        rw [← q20, hab]
      rcases q7 (q10 a) haP (q10 b) hbP
          (hrs ▸ ht) with h7 | h14 | h28
      · rcases h7 with ⟨ha7, hb7⟩
        have hn14 : q10 n = 14 := by
          rw [← hrs, ha7, hb7]
          decide
        have hya := q42 C haS ha7
        have hyb := q42 C hbS hb7
        have hyn := q43 C hS hn14
        have haDec := q18 a
        have hbDec := q18 b
        have hnDec := q18 n
        have haMod : a % 49 = 7 := by
          have hv := congrArg Fin.val ha7
          simpa [q10] using hv
        have hbMod : b % 49 = 7 := by
          have hv := congrArg Fin.val hb7
          simpa [q10] using hv
        have hnMod : n % 49 = 14 := by
          have hv := congrArg Fin.val hn14
          simpa [q10] using hv
        have hq : a / 49 + b / 49 = n / 49 := by omega
        exact ((C.gate01 (n / 49)).mp hyn) ⟨a / 49, b / 49, hya, hyb, hq⟩
      · rcases h14 with ⟨ha14, hb14⟩
        have hn28 : q10 n = 28 := by
          rw [← hrs, ha14, hb14]
          decide
        have hya := q43 C haS ha14
        have hyb := q43 C hbS hb14
        have hyn := q44 C hS hn28
        have haDec := q18 a
        have hbDec := q18 b
        have hnDec := q18 n
        have haMod : a % 49 = 14 := by
          have hv := congrArg Fin.val ha14
          simpa [q10] using hv
        have hbMod : b % 49 = 14 := by
          have hv := congrArg Fin.val hb14
          simpa [q10] using hv
        have hnMod : n % 49 = 28 := by
          have hv := congrArg Fin.val hn28
          simpa [q10] using hv
        have hq : a / 49 + b / 49 = n / 49 := by omega
        exact ((C.gate12 (n / 49)).mp hyn) ⟨a / 49, b / 49, hya, hyb, hq⟩
      · rcases h28 with ⟨ha28, hb28⟩
        have hn7 : q10 n = 7 := by
          rw [← hrs, ha28, hb28]
          decide
        have hya := q44 C haS ha28
        have hyb := q44 C hbS hb28
        have hyn := q42 C hS hn7
        have haDec := q18 a
        have hbDec := q18 b
        have hnDec := q18 n
        have haMod : a % 49 = 28 := by
          have hv := congrArg Fin.val ha28
          simpa [q10] using hv
        have hbMod : b % 49 = 28 := by
          have hv := congrArg Fin.val hb28
          simpa [q10] using hv
        have hnMod : n % 49 = 7 := by
          have hv := congrArg Fin.val hn7
          simpa [q10] using hv
        have hq : a / 49 + b / 49 + 1 = n / 49 := by omega
        have hps : q11 C.y2 (a / 49 + b / 49) :=
          ⟨a / 49, b / 49, hya, hyb, rfl⟩
        have hyshift : C.y0 (a / 49 + b / 49 + 1) := by
          convert hyn using 1
        have hnot := (C.gate20 (a / 49 + b / 49)).mp hyshift
        exact hnot hps

theorem q46 (C : Controller) {n : ℕ} (hn : 97 < n)
    (hP : q10 n ∈ q1) (hnot : ¬ q12 C n) :
    q11 (q12 C) n := by
  classical
  have hnq : 2 ≤ n / 49 := by omega
  have hp_cases : q10 n = 7 ∨ q10 n = 14 ∨ q10 n = 28 := by
    simpa [q1] using hP
  rcases hp_cases with hr7 | hr14 | hr28
  · have hm : n % 49 = 7 := by
      have hv := congrArg Fin.val hr7
      simpa [q10] using hv
    have hny0 : ¬ C.y0 (n / 49) := by
      intro hy
      apply hnot
      exact Or.inr (Or.inr (Or.inl ⟨hm, hy⟩))
    have hps : q11 C.y2 (n / 49 - 1) := by
      by_contra hno
      apply hny0
      have hg := (C.gate20 (n / 49 - 1)).mpr hno
      convert hg using 1
      omega
    rcases hps with ⟨a, b, ha, hb, hab⟩
    have hnDec := q18 n
    refine ⟨49 * a + 28, 49 * b + 28,
      q26 C a ha, q26 C b hb, ?_⟩
    omega
  · have hm : n % 49 = 14 := by
      have hv := congrArg Fin.val hr14
      simpa [q10] using hv
    have hny1 : ¬ C.y1 (n / 49) := by
      intro hy
      apply hnot
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, hy⟩)))
    have hps : q11 C.y0 (n / 49) := by
      by_contra hno
      exact hny1 ((C.gate01 (n / 49)).mpr hno)
    rcases hps with ⟨a, b, ha, hb, hab⟩
    have hnDec := q18 n
    refine ⟨49 * a + 7, 49 * b + 7,
      q24 C a ha, q24 C b hb, ?_⟩
    omega
  · have hm : n % 49 = 28 := by
      have hv := congrArg Fin.val hr28
      simpa [q10] using hv
    have hny2 : ¬ C.y2 (n / 49) := by
      intro hy
      apply hnot
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, hy⟩)))
    have hps : q11 C.y1 (n / 49) := by
      by_contra hno
      exact hny2 ((C.gate12 (n / 49)).mpr hno)
    rcases hps with ⟨a, b, ha, hb, hab⟩
    have hnDec := q18 n
    refine ⟨49 * a + 14, 49 * b + 14,
      q25 C a ha, q25 C b hb, ?_⟩
    omega

theorem q47 (C : Controller) {n : ℕ} (hn : 97 < n)
    (hnot : ¬ q12 C n) : q11 (q12 C) n := by
  by_cases hB : q10 n ∈ q2
  · exact (hnot (Or.inr (Or.inl hB))).elim
  by_cases hP : q10 n ∈ q1
  · exact q46 C hn hP hnot
  · exact q30 C hn hB hP

/-- The finite shield turns any exact three-gate controller into an exact
greedy fixed point after the prescribed cutoff. -/
theorem q48 (C : Controller) :
    ∀ n : ℕ, 97 < n →
      (q12 C n ↔ ¬ q11 (q12 C) n) := by
  intro n hn
  constructor
  · exact q45 C hn
  · intro hnotSum
    by_contra hnotSelected
    exact hnotSum (q47 C hn hnotSelected)

def q49 (A X : ℕ → Prop) (N : ℕ) : Prop :=
  (∀ n : ℕ, n ≤ N → (X n ↔ A n)) ∧
  (∀ n : ℕ, N < n → (X n ↔ ¬ q11 X n))

theorem q50 (C : Controller) :
    q49 (fun n => n ∈ q9) (q12 C) 97 := by
  exact ⟨q15 C, q48 C⟩



end Erdos341Shield


/-!
# Erdős Problem 341: a fixed aperiodic greedy extension

-/


namespace Erdos341

abbrev q51 (k : ℕ) : ℕ := 8 ^ k

/-- The first state of the scale-eight controller. -/
def q52 (n : ℕ) : Prop :=
  n = 0 ∨ ∃ k : ℕ, 4 * q51 k ≤ n ∧ n < 8 * q51 k

/-- The second state of the scale-eight controller. -/
def q53 (n : ℕ) : Prop :=
  (1 ≤ n ∧ n ≤ 3) ∨
    ∃ k : ℕ, 16 * q51 k ≤ n + 1 ∧ n < 32 * q51 k

/-- The third state of the scale-eight controller. -/
def q54 (n : ℕ) : Prop :=
  n ≤ 1 ∨ (7 ≤ n ∧ n ≤ 15) ∨
    ∃ k : ℕ, 64 * q51 k ≤ n + 1 ∧ n < 128 * q51 k

/-- Ordered pair-sum membership; equal summands are allowed. -/
def q11 (X : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ a b : ℕ, X a ∧ X b ∧ a + b = n

def q55 (n : ℕ) : Prop :=
  n = 0 ∨ ∃ k : ℕ, 4 * q51 k ≤ n ∧ n + 2 ≤ 16 * q51 k

def q56 (n : ℕ) : Prop :=
  (2 ≤ n ∧ n ≤ 6) ∨
    ∃ k : ℕ, 16 * q51 k ≤ n ∧ n + 2 ≤ 64 * q51 k

def q57 (n : ℕ) : Prop :=
  n ≤ 2 ∨ (7 ≤ n ∧ n ≤ 30) ∨
    ∃ k : ℕ, 64 * q51 k ≤ n + 1 ∧ n + 2 ≤ 256 * q51 k

lemma q58 (k : ℕ) : 0 < q51 k := by
  positivity

lemma q59 {i j : ℕ} (hij : i ≤ j) : q51 i ≤ q51 j := by
  exact Nat.pow_le_pow_right (by omega) hij

lemma q60 {i j : ℕ} (hij : i < j) : 8 * q51 i ≤ q51 j := by
  have h := q59 (Nat.succ_le_iff.mpr hij)
  simpa [q51, Nat.pow_succ, mul_comm] using h

lemma q61 : q52 0 := by simp [q52]
lemma q62 : q53 1 := by simp [q53]
lemma q63 : q54 0 := by simp [q54]
lemma q64 : q54 1 := by simp [q54]

lemma q65 : ¬ q52 1 := by
  intro h
  rcases h with h | ⟨k, hk, _⟩
  · omega
  · have hp := q58 k
    omega

lemma q66 : ¬ q53 0 := by
  intro h
  rcases h with h | ⟨k, hk, _⟩
  · omega
  · have hp := q58 k
    omega

lemma q67 {n : ℕ} (hn : 4 ≤ n) :
    ∃ k : ℕ, 4 * q51 k ≤ n ∧ n < 32 * q51 k := by
  let z := n / 4
  have hz : z ≠ 0 := by
    dsimp [z]
    omega
  refine ⟨Nat.log 8 z, ?_, ?_⟩
  · have hlo := Nat.pow_log_le_self 8 hz
    have hfloor : 4 * z ≤ n := by
      dsimp [z]
      omega
    have hm := Nat.mul_le_mul_left 4 hlo
    simpa [q51] using hm.trans hfloor
  · have hhi := Nat.lt_pow_succ_log_self (by omega : 1 < 8) z
    simp only [Nat.pow_succ] at hhi
    have hz8 : z + 1 ≤ 8 * 8 ^ Nat.log 8 z := by
      rw [mul_comm]
      omega
    have hnlt : n < 4 * (z + 1) := by
      dsimp [z]
      omega
    have hm := Nat.mul_le_mul_left 4 hz8
    calc
      n < 4 * (z + 1) := hnlt
      _ ≤ 4 * (8 * 8 ^ Nat.log 8 z) := hm
      _ = 32 * q51 (Nat.log 8 z) := by simp [q51]; ring

lemma q68 {n : ℕ} (hn : 16 ≤ n) :
    ∃ k : ℕ, 16 * q51 k ≤ n ∧ n < 128 * q51 k := by
  let z := n / 16
  have hz : z ≠ 0 := by
    dsimp [z]
    omega
  refine ⟨Nat.log 8 z, ?_, ?_⟩
  · have hlo := Nat.pow_log_le_self 8 hz
    have hfloor : 16 * z ≤ n := by
      dsimp [z]
      omega
    have hm := Nat.mul_le_mul_left 16 hlo
    simpa [q51] using hm.trans hfloor
  · have hhi := Nat.lt_pow_succ_log_self (by omega : 1 < 8) z
    simp only [Nat.pow_succ] at hhi
    have hz8 : z + 1 ≤ 8 * 8 ^ Nat.log 8 z := by
      rw [mul_comm]
      omega
    have hnlt : n < 16 * (z + 1) := by
      dsimp [z]
      omega
    have hm := Nat.mul_le_mul_left 16 hz8
    calc
      n < 16 * (z + 1) := hnlt
      _ ≤ 16 * (8 * 8 ^ Nat.log 8 z) := hm
      _ = 128 * q51 (Nat.log 8 z) := by simp [q51]; ring

lemma q69 {n : ℕ} (hn : 64 ≤ n) :
    ∃ k : ℕ, 64 * q51 k ≤ n ∧ n < 512 * q51 k := by
  let z := n / 64
  have hz : z ≠ 0 := by
    dsimp [z]
    omega
  refine ⟨Nat.log 8 z, ?_, ?_⟩
  · have hlo := Nat.pow_log_le_self 8 hz
    have hfloor : 64 * z ≤ n := by
      dsimp [z]
      omega
    have hm := Nat.mul_le_mul_left 64 hlo
    simpa [q51] using hm.trans hfloor
  · have hhi := Nat.lt_pow_succ_log_self (by omega : 1 < 8) z
    simp only [Nat.pow_succ] at hhi
    have hz8 : z + 1 ≤ 8 * 8 ^ Nat.log 8 z := by
      rw [mul_comm]
      omega
    have hnlt : n < 64 * (z + 1) := by
      dsimp [z]
      omega
    have hm := Nat.mul_le_mul_left 64 hz8
    calc
      n < 64 * (z + 1) := hnlt
      _ ≤ 64 * (8 * 8 ^ Nat.log 8 z) := hm
      _ = 512 * q51 (Nat.log 8 z) := by simp [q51]; ring

/-! ## Exact controller sumsets -/

theorem q70 (n : ℕ) : q11 q52 n ↔ q55 n := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    rcases hx with hx0 | ⟨i, hxi0, hxi1⟩
    · subst x
      rcases hy with hy0 | ⟨j, hyj0, hyj1⟩
      · subst y
        exact Or.inl rfl
      · right
        refine ⟨j, ?_, ?_⟩
        · simpa using hyj0
        · have hj := q58 j
          omega
    · rcases hy with hy0 | ⟨j, hyj0, hyj1⟩
      · subst y
        right
        refine ⟨i, ?_, ?_⟩
        · simpa using hxi0
        · have hi := q58 i
          omega
      · right
        rcases le_total i j with hij | hji
        · refine ⟨j, ?_, ?_⟩
          · omega
          · have hp := q59 hij
            omega
        · refine ⟨i, ?_, ?_⟩
          · omega
          · have hp := q59 hji
            omega
  · intro hn
    rcases hn with hn0 | ⟨k, hk0, hk1⟩
    · subst n
      exact ⟨0, 0, q61, q61, rfl⟩
    · have hk := q58 k
      by_cases h8 : n < 8 * q51 k
      · exact ⟨0, n, q61, Or.inr ⟨k, hk0, h8⟩, by omega⟩
      · by_cases h12 : n < 12 * q51 k
        · refine ⟨4 * q51 k, n - 4 * q51 k, ?_, ?_, ?_⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · omega
        · refine ⟨8 * q51 k - 1, n - (8 * q51 k - 1), ?_, ?_, ?_⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · omega

theorem q71 (n : ℕ) : q11 q53 n ↔ q56 n := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    rcases hx with hxsmall | ⟨i, hxi0, hxi1⟩
    · rcases hy with hysmall | ⟨j, hyj0, hyj1⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · right
        refine ⟨j, ?_, ?_⟩
        · omega
        · have hj := q58 j
          omega
    · rcases hy with hysmall | ⟨j, hyj0, hyj1⟩
      · right
        refine ⟨i, ?_, ?_⟩
        · omega
        · have hi := q58 i
          omega
      · right
        rcases le_total i j with hij | hji
        · refine ⟨j, ?_, ?_⟩
          · have hi := q58 i
            omega
          · have hp := q59 hij
            omega
        · refine ⟨i, ?_, ?_⟩
          · have hj := q58 j
            omega
          · have hp := q59 hji
            omega
  · intro hn
    rcases hn with hsmall | ⟨k, hk0, hk1⟩
    · by_cases h4 : n ≤ 4
      · refine ⟨1, n - 1, ?_, ?_, ?_⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · omega
      · refine ⟨n - 3, 3, ?_, ?_, ?_⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · omega
    · have hk := q58 k
      by_cases htop : n ≤ 32 * q51 k + 2
      · by_cases hmid : n < 32 * q51 k + 1
        · refine ⟨1, n - 1, ?_, ?_, ?_⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · omega
        · refine ⟨n - (32 * q51 k - 1), 32 * q51 k - 1, ?_, ?_, ?_⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · omega
      · by_cases h48 : n < 48 * q51 k - 1
        · refine ⟨16 * q51 k - 1, n - (16 * q51 k - 1), ?_, ?_, ?_⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · omega
        · refine ⟨32 * q51 k - 1, n - (32 * q51 k - 1), ?_, ?_, ?_⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · exact Or.inr ⟨k, by omega, by omega⟩
          · omega

theorem q72 (n : ℕ) : q11 q54 n ↔ q57 n := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    rcases hx with hx01 | hx7 | ⟨i, hxi0, hxi1⟩
    · rcases hy with hy01 | hy7 | ⟨j, hyj0, hyj1⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, by have hj := q58 j; omega⟩)
    · rcases hy with hy01 | hy7 | ⟨j, hyj0, hyj1⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, by have hj := q58 j; omega⟩)
    · rcases hy with hy01 | hy7 | ⟨j, hyj0, hyj1⟩
      · exact Or.inr (Or.inr ⟨i, by omega, by have hi := q58 i; omega⟩)
      · exact Or.inr (Or.inr ⟨i, by omega, by have hi := q58 i; omega⟩)
      · right
        right
        rcases le_total i j with hij | hji
        · refine ⟨j, ?_, ?_⟩
          · have hi := q58 i
            omega
          · have hp := q59 hij
            omega
        · refine ⟨i, ?_, ?_⟩
          · have hj := q58 j
            omega
          · have hp := q59 hji
            omega
  · intro hn
    rcases hn with h02 | h730 | ⟨k, hk0, hk1⟩
    · by_cases h1 : n ≤ 1
      · exact ⟨0, n, Or.inl (by omega), Or.inl h1, by omega⟩
      · exact ⟨1, 1, Or.inl (by omega), Or.inl (by omega), by omega⟩
    · by_cases h15 : n ≤ 15
      · exact ⟨0, n, Or.inl (by omega), Or.inr (Or.inl ⟨by omega, h15⟩), by omega⟩
      · by_cases h16 : n ≤ 16
        · exact ⟨1, 15, Or.inl (by omega), Or.inr (Or.inl ⟨by omega, by omega⟩), by omega⟩
        · by_cases h22 : n ≤ 22
          · refine ⟨7, n - 7, ?_, ?_, ?_⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · omega
          · refine ⟨15, n - 15, ?_, ?_, ?_⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · omega
    · have hk := q58 k
      by_cases h128 : n < 128 * q51 k
      · exact ⟨0, n, Or.inl (by omega), Or.inr (Or.inr ⟨k, hk0, h128⟩), by omega⟩
      · by_cases h128eq : n ≤ 128 * q51 k
        · refine ⟨1, 128 * q51 k - 1, Or.inl (by omega), ?_, by omega⟩
          exact Or.inr (Or.inr ⟨k, by omega, by omega⟩)
        · by_cases h192 : n < 192 * q51 k - 1
          · refine ⟨64 * q51 k - 1, n - (64 * q51 k - 1), ?_, ?_, ?_⟩
            · exact Or.inr (Or.inr ⟨k, by omega, by omega⟩)
            · exact Or.inr (Or.inr ⟨k, by omega, by omega⟩)
            · omega
          · refine ⟨128 * q51 k - 1, n - (128 * q51 k - 1), ?_, ?_, ?_⟩
            · exact Or.inr (Or.inr ⟨k, by omega, by omega⟩)
            · exact Or.inr (Or.inr ⟨k, by omega, by omega⟩)
            · omega

theorem q73 (n : ℕ) : q53 n ↔ ¬ q55 n := by
  constructor
  · intro hy hf
    rcases hy with hsmall | ⟨i, hi0, hi1⟩
    · rcases hf with rfl | ⟨j, hj0, hj1⟩
      · omega
      · have hj := q58 j
        omega
    · rcases hf with hf0 | ⟨j, hj0, hj1⟩
      · subst n
        have hi := q58 i
        omega
      · rcases lt_trichotomy i j with hij | hij | hij
        · have hp := q60 hij
          omega
        · subst j
          omega
        · have hp := q60 hij
          omega
  · intro hnf
    by_cases h4 : n < 4
    · left
      have hn0 : n ≠ 0 := by
        intro hn
        apply hnf
        exact Or.inl hn
      constructor <;> omega
    · obtain ⟨k, hk0, hk1⟩ := q67 (by omega : 4 ≤ n)
      right
      refine ⟨k, ?_, hk1⟩
      by_contra hbad
      apply hnf
      right
      exact ⟨k, hk0, by omega⟩

theorem q74 (n : ℕ) : q54 n ↔ ¬ q56 n := by
  constructor
  · intro hy hf
    rcases hy with h01 | h715 | ⟨i, hi0, hi1⟩
    · rcases hf with h26 | ⟨j, hj0, hj1⟩
      · omega
      · have hj := q58 j
        omega
    · rcases hf with h26 | ⟨j, hj0, hj1⟩
      · omega
      · have hj := q58 j
        omega
    · rcases hf with h26 | ⟨j, hj0, hj1⟩
      · have hi := q58 i
        omega
      · rcases lt_trichotomy i j with hij | hij | hij
        · have hp := q60 hij
          omega
        · subst j
          omega
        · have hp := q60 hij
          omega
  · intro hnf
    by_cases h16 : n < 16
    · by_cases h2 : n ≤ 1
      · exact Or.inl h2
      · right
        left
        have hn7 : 7 ≤ n := by
          by_contra hn
          apply hnf
          exact Or.inl ⟨by omega, by omega⟩
        exact ⟨hn7, by omega⟩
    · obtain ⟨k, hk0, hk1⟩ := q68 (by omega : 16 ≤ n)
      right
      right
      refine ⟨k, ?_, hk1⟩
      by_contra hbad
      apply hnf
      right
      exact ⟨k, hk0, by omega⟩

theorem q75 (n : ℕ) : q52 (n + 1) ↔ ¬ q57 n := by
  constructor
  · intro hy hf
    rcases hy with hzero | ⟨k, hk0, hk1⟩
    · omega
    · rcases k with _ | k
      · have hq0 : 4 ≤ n + 1 ∧ n + 1 < 8 := by
          simpa [q51] using And.intro hk0 hk1
        rcases hf with h02 | h730 | ⟨j, hj0, hj1⟩
        · omega
        · omega
        · have hj := q58 j
          omega
      · rcases k with _ | j
        · have hq1 : 32 ≤ n + 1 ∧ n + 1 < 64 := by
            simpa [q51] using And.intro hk0 hk1
          rcases hf with h02 | h730 | ⟨j, hj0, hj1⟩
          · omega
          · omega
          · have hj := q58 j
            omega
        · have hp : q51 (Nat.succ (Nat.succ j)) = 64 * q51 j := by
            simp [q51, Nat.pow_succ]
            ring
          rw [hp] at hk0 hk1
          rcases hf with h02 | h730 | ⟨i, hi0, hi1⟩
          · have hj := q58 j
            omega
          · have hj := q58 j
            omega
          · rcases le_or_gt i j with hij | hji
            · have hpij := q59 hij
              omega
            · have hpij := q60 hji
              omega
  · intro hnf
    by_cases h63 : n < 63
    · by_cases h2 : n ≤ 2
      · exact (hnf (Or.inl h2)).elim
      · by_cases h6 : n ≤ 6
        · right
          refine ⟨0, ?_, ?_⟩ <;> norm_num [q51] <;> omega
        · by_cases h30 : n ≤ 30
          · exact (hnf (Or.inr (Or.inl ⟨by omega, h30⟩))).elim
          · right
            refine ⟨1, ?_, ?_⟩ <;> norm_num [q51] <;> omega
    · obtain ⟨k, hk0, hk1⟩ := q69 (by omega : 64 ≤ n + 1)
      have hk256 : 256 * q51 k ≤ n + 1 := by
        by_contra hbad
        apply hnf
        right
        right
        exact ⟨k, hk0, by omega⟩
      right
      refine ⟨k + 2, ?_, ?_⟩
      · have hp : q51 (k + 2) = 64 * q51 k := by
          simp [q51, pow_add]
          ring
        rw [hp]
        omega
      · have hp : q51 (k + 2) = 64 * q51 k := by
          simp [q51, pow_add]
          ring
        rw [hp]
        omega

theorem q76 (n : ℕ) : q53 n ↔ ¬ q11 q52 n := by
  rw [q70, q73]

theorem q77 (n : ℕ) : q54 n ↔ ¬ q11 q53 n := by
  rw [q71, q74]

theorem q78 (n : ℕ) : q52 (n + 1) ↔ ¬ q11 q54 n := by
  rw [q72, q75]

/-! ## The modulus-49 shield and the infinite selected set -/

def q79 (r : Fin 49) : Prop := r.1 = 7 ∨ r.1 = 14 ∨ r.1 = 28
def q80 (r : Fin 49) : Prop :=
  r.1 = 3 ∨ r.1 = 22 ∨ r.1 = 32 ∨ r.1 = 40 ∨ r.1 = 48
def q81 (r : Fin 49) : Prop :=
  r.1 = 1 ∨ r.1 = 2 ∨ r.1 = 5 ∨ r.1 = 13 ∨ r.1 = 27 ∨ r.1 = 36 ∨ r.1 = 47
def q82 (r : Fin 49) : Prop := q80 r ∨ q79 r

def q83 (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 13 ∨ n = 27 ∨ n = 36 ∨ n = 47

def q84 (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 13 ∨
  n = 22 ∨ n = 27 ∨ n = 28 ∨ n = 32 ∨ n = 36 ∨ n = 40 ∨
  n = 47 ∨ n = 48 ∨ n = 52 ∨ n = 63 ∨ n = 71 ∨ n = 77 ∨
  n = 81 ∨ n = 89 ∨ n = 97

def q10 (n : ℕ) : Fin 49 := ⟨n % 49, Nat.mod_lt _ (by omega)⟩

def q85 (n : ℕ) : Prop :=
  q83 n ∨ q80 (q10 n) ∨
    (n % 49 = 7 ∧ q52 (n / 49)) ∨
    (n % 49 = 14 ∧ q53 (n / 49)) ∨
    (n % 49 = 28 ∧ q54 (n / 49))

def q86 {α : Type} (f : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → f (n + p) = f n

def q49 (A X : ℕ → Prop) (N : ℕ) : Prop :=
  (∀ n : ℕ, n ≤ N → (X n ↔ A n)) ∧
  (∀ n : ℕ, N < n → (X n ↔ ¬ q11 X n))

theorem q15 : ∀ n : ℕ, n ≤ 97 → (q85 n ↔ q84 n) := by
  intro n hn
  interval_cases n <;>
    norm_num [q85, q83, q80, q10, q84, q61, q62, q63, q64,
      q65, q66]

def q87 : Erdos341Shield.Controller where
  y0 := q52
  y1 := q53
  y2 := q54
  gate01 := q76
  gate12 := q77
  gate20 := q78
  q61 := q61
  y0_one_false := q65
  y1_zero_false := q66
  q62 := q62
  q63 := q63
  q64 := q64

lemma q88 (n : ℕ) :
    q85 n ↔ Erdos341Shield.q12 q87 n := by
  simp [q85, Erdos341Shield.q12, q83, Erdos341Shield.q8, q80,
    Erdos341Shield.q2, q10, Erdos341Shield.q10,
    q87, Fin.ext_iff]

theorem q48 : ∀ n : ℕ, 97 < n → (q85 n ↔ ¬ q11 q85 n) := by
  intro n hn
  simpa [q11, Erdos341Shield.q11, q88] using
    (Erdos341Shield.q48 q87 n hn)

theorem q89 : q49 q84 q85 97 := by
  exact ⟨q15, q48⟩

lemma q90 (q : ℕ) : q85 (49 * q + 3) := by
  right
  left
  simp [q80, q10]

theorem q91 : {n : ℕ | q85 n}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun q : ℕ ↦ 49 * q + 3)
  · intro q r h
    dsimp at h
    omega
  · exact q90

theorem q92 : ¬ q86 q52 := by
  rintro ⟨N, p, hp, hperiod⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (N + p) (by norm_num : (1 : ℕ) < 8)
  let a : ℕ := q51 k
  let n : ℕ := 4 * a - p
  have ha : 0 < a := q58 k
  have hlarge : N + p < a := by simpa [a] using hk
  have hp_a : p < a := by omega
  have hp_four_a : p ≤ 4 * a := by omega
  have hn_add : n + p = 4 * a := by
    dsimp [n]
    exact Nat.sub_add_cancel hp_four_a
  have hn_lower : a ≤ n := by
    dsimp [n]
    omega
  have hn_upper : n < 4 * a := by
    dsimp [n]
    omega
  have hnN : N ≤ n := by omega
  have hy_at_endpoint : q52 (4 * a) := by
    right
    refine ⟨k, ?_, ?_⟩
    · simp [a]
    · dsimp [a]
      omega
  have hy_before : ¬ q52 n := by
    rintro (hn0 | ⟨j, hj0, hj1⟩)
    · omega
    · by_cases hkj : k ≤ j
      · have hpowers : q51 k ≤ q51 j := q59 hkj
        omega
      · have hjk' : j + 1 ≤ k := by omega
        have hpowers : q51 (j + 1) ≤ q51 k := q59 hjk'
        have hrewrite : q51 (j + 1) = 8 * q51 j := by
          simp [q51, pow_succ, Nat.mul_comm]
        rw [hrewrite] at hpowers
        omega
  apply hy_before
  rw [← hperiod n hnN, hn_add]
  exact hy_at_endpoint

lemma q93 (q : ℕ) : q85 (49 * q + 7) ↔ q52 q := by
  have hform : 49 * q + 7 = 7 + 49 * q := by omega
  have hmod : (49 * q + 7) % 49 = 7 := by
    rw [hform, Nat.add_mul_mod_self_left]
  have hdiv : (49 * q + 7) / 49 = q := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hD : ¬ q83 (49 * q + 7) := by
    simp only [q83]
    omega
  have hres : q10 (49 * q + 7) = (⟨7, by omega⟩ : Fin 49) := by
    apply Fin.ext
    exact hmod
  simp [q85, hD, hres, hmod, hdiv, q80]

lemma q94 {α : Type} {f : ℕ → α} {N p : ℕ}
    (h : ∀ n : ℕ, N ≤ n → f (n + p) = f n) :
    ∀ k n : ℕ, N ≤ n → f (n + k * p) = f n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      intro n hn
      calc
        f (n + (k + 1) * p) = f ((n + k * p) + p) := by
          congr 1
          simp [Nat.succ_mul, Nat.add_assoc]
        _ = f (n + k * p) := h _ (by omega)
        _ = f n := ih n hn

theorem q95 : ¬ q86 q85 := by
  intro hS
  apply q92
  rcases hS with ⟨N, p, hp, hperiod⟩
  refine ⟨N, p, hp, ?_⟩
  intro q hq
  rw [← q93 (q + p), ← q93 q]
  have hiter := q94 hperiod 49 (49 * q + 7) (by omega)
  have harg : 49 * (q + p) + 7 = (49 * q + 7) + 49 * p := by omega
  rw [harg]
  exact hiter

noncomputable def q96 (X : ℕ → Prop) (n : ℕ) : ℕ := Nat.nth X n
noncomputable def q97 (X : ℕ → Prop) (n : ℕ) : ℕ :=
  q96 X (n + 1) - q96 X n

noncomputable def q98 (n : ℕ) : ℕ := q96 q85 n
noncomputable def q99 (n : ℕ) : ℕ := q97 q85 n

theorem q100 : StrictMono q98 := by
  exact Nat.nth_strictMono q91

theorem q101 : Set.range q98 = {n : ℕ | q85 n} := by
  exact Nat.range_nth_of_infinite q91

/-- A candidate is obstructed by two terms already present in the indicated
finite q98 prefix.  Equal indices are deliberately allowed. -/
def q102 (a : ℕ → ℕ) (i t : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ i ∧ ∃ k : ℕ, k ≤ i ∧ a j + a k = t

/-- The next enumerated term is exactly the least admissible integer above the
current one, in the original statement of the problem. -/
def q103 (a : ℕ → ℕ) (i : ℕ) : Prop :=
  a i < a (i + 1) ∧
  ¬ q102 a i (a (i + 1)) ∧
  ∀ t : ℕ, a i < t → t < a (i + 1) → q102 a i t

lemma q104 {n : ℕ} (hn : q85 n) : 0 < n := by
  exact Erdos341Shield.q14 q87
    ((q88 n).mp hn)

theorem q105 (i : ℕ) (hi : 97 ≤ q98 i) :
    q103 q98 i := by
  have hstrict := q100
  have hnext : q98 i < q98 (i + 1) :=
    hstrict (by omega)
  refine ⟨hnext, ?_, ?_⟩
  · intro hprefix
    rcases hprefix with ⟨j, hj, k, hk, hsum⟩
    have hSj : q85 (q98 j) := by
      simpa [q98, q96] using Nat.nth_mem_of_infinite q91 j
    have hSk : q85 (q98 k) := by
      simpa [q98, q96] using Nat.nth_mem_of_infinite q91 k
    have hSnext : q85 (q98 (i + 1)) := by
      simpa [q98, q96] using Nat.nth_mem_of_infinite q91 (i + 1)
    have hpair : q11 q85 (q98 (i + 1)) :=
      ⟨q98 j, q98 k, hSj, hSk, hsum⟩
    exact ((q48 _ (by omega)).mp hSnext) hpair
  · intro t hit hti
    have hnotS : ¬ q85 t := by
      intro hSt
      have htRange : t ∈ Set.range q98 := by
        rw [q101]
        exact hSt
      rcases htRange with ⟨j, hj⟩
      have hij : i < j := by
        apply (hstrict.lt_iff_lt).mp
        simpa [hj] using hit
      have hji : j < i + 1 := by
        apply (hstrict.lt_iff_lt).mp
        simpa [hj] using hti
      omega
    have hpair : q11 q85 t := by
      by_contra hnotPair
      exact hnotS ((q48 t (by omega)).mpr hnotPair)
    rcases hpair with ⟨u, v, huS, hvS, huv⟩
    have huPos := q104 huS
    have hvPos := q104 hvS
    have huRange : u ∈ Set.range q98 := by
      rw [q101]
      exact huS
    have hvRange : v ∈ Set.range q98 := by
      rw [q101]
      exact hvS
    rcases huRange with ⟨j, hj⟩
    rcases hvRange with ⟨k, hk⟩
    have hju : j ≤ i := by
      have : q98 j < q98 (i + 1) := by
        rw [hj]
        omega
      exact Nat.lt_succ_iff.mp ((hstrict.lt_iff_lt).mp this)
    have hkv : k ≤ i := by
      have : q98 k < q98 (i + 1) := by
        rw [hk]
        omega
      exact Nat.lt_succ_iff.mp ((hstrict.lt_iff_lt).mp this)
    exact ⟨j, hju, k, hkv, by simpa [hj, hk] using huv⟩

theorem q106 : ∃ i : ℕ, q98 i = 97 := by
  have hSeed97 : q84 97 := by simp [q84]
  have hS97 : q85 97 := (q15 97 (by omega)).mpr hSeed97
  have : 97 ∈ Set.range q98 := by
    rw [q101]
    exact hS97
  simpa using this

theorem q107 :
    ∃ i : ℕ, q98 i = 97 ∧
      ∀ j : ℕ, i ≤ j → q103 q98 j := by
  rcases q106 with ⟨i, hi⟩
  refine ⟨i, hi, ?_⟩
  intro j hij
  apply q105
  have hmono := q100.monotone hij
  simpa [hi] using hmono

lemma q108 (X : ℕ → Prop) (hX : {n : ℕ | X n}.Infinite) (n : ℕ) :
    q96 X (n + 1) = q96 X n + q97 X n := by
  have hmono : q96 X n ≤ q96 X (n + 1) :=
    (Nat.nth_strictMono hX).monotone (Nat.le_succ n)
  dsimp [q97]
  omega

theorem q109
    (X : ℕ → Prop) (hX : {n : ℕ | X n}.Infinite)
    (hg : q86 (q97 X)) : q86 X := by
  rcases hg with ⟨M, p, hp, hgap⟩
  let a : ℕ → ℕ := q96 X
  let t : ℕ := a (M + p) - a M
  have ha_strict : StrictMono a := by
    change StrictMono (Nat.nth X)
    exact Nat.nth_strictMono hX
  have ht : 0 < t := by
    have hlt : a M < a (M + p) := ha_strict (by omega)
    dsimp [t]
    omega
  have hshift : ∀ n : ℕ, M ≤ n → a (n + p) = a n + t := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        have hle : a M ≤ a (M + p) := (ha_strict (by omega)).le
        dsimp [t]
        omega
    | succ n hn ih =>
        have hstep_n : a (n + 1) = a n + q97 X n := by
          simpa [a] using q108 X hX n
        have hstep_np : a (n + p + 1) = a (n + p) + q97 X (n + p) := by
          simpa [a, Nat.add_assoc] using q108 X hX (n + p)
        have hgp : q97 X (n + p) = q97 X n := hgap n hn
        calc
          a (n + 1 + p) = a (n + p + 1) := by congr 1; omega
          _ = a (n + p) + q97 X (n + p) := hstep_np
          _ = (a n + t) + q97 X n := by rw [ih, hgp]
          _ = a (n + 1) + t := by omega
  refine ⟨a M, t, ht, ?_⟩
  intro x hx
  apply propext
  constructor
  · intro hxt
    have hrange : Set.range a = {n : ℕ | X n} := by
      change Set.range (Nat.nth X) = {n : ℕ | X n}
      exact Nat.range_nth_of_infinite hX
    have hxr : x + t ∈ Set.range a := by
      rw [hrange]
      exact hxt
    rcases hxr with ⟨j, hj⟩
    have hbase : a (M + p) = a M + t := hshift M (by omega)
    have hindex : M + p ≤ j := by
      apply (ha_strict.le_iff_le).mp
      rw [hj, hbase]
      omega
    let i : ℕ := j - p
    have hi : M ≤ i := by
      dsimp [i]
      omega
    have hip : i + p = j := by
      dsimp [i]
      omega
    have hxi : a i = x := by
      have hs := hshift i hi
      rw [hip, hj] at hs
      omega
    have hmem : X (a i) := by
      simpa [a, q96] using Nat.nth_mem_of_infinite hX i
    simpa [hxi] using hmem
  · intro hxx
    have hrange : Set.range a = {n : ℕ | X n} := by
      change Set.range (Nat.nth X) = {n : ℕ | X n}
      exact Nat.range_nth_of_infinite hX
    have hxr : x ∈ Set.range a := by
      rw [hrange]
      exact hxx
    rcases hxr with ⟨i, hi⟩
    have hindex : M ≤ i := by
      apply (ha_strict.le_iff_le).mp
      rw [hi]
      exact hx
    have hmem : X (a (i + p)) := by
      simpa [a, q96] using Nat.nth_mem_of_infinite hX (i + p)
    have hs := hshift i hindex
    rw [hi] at hs
    simpa [hs] using hmem

theorem q110 : ¬ q86 q99 := by
  intro hg
  exact q95
    (q109 q85 q91 hg)

/-- Final kernel-checked negative resolution of Erdős Problem 341. -/
theorem q111 :
    q49 q84 q85 97 ∧
    (∃ i : ℕ, q98 i = 97 ∧
      ∀ j : ℕ, i ≤ j → q103 q98 j) ∧
    ¬ q86 q99 := by
  exact ⟨q89, q107,
    q110⟩


end Erdos341

namespace Erdos341

theorem q112 :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∃ k : ℕ, ∀ n : ℕ, k ≤ n →
        (¬ ∃ i ≤ n, ∃ j ≤ n, a i + a j = a (n + 1)) ∧
        ∀ t : ℕ, a n < t → t < a (n + 1) →
          ∃ i ≤ n, ∃ j ≤ n, a i + a j = t) ∧
      ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n →
        a (n + p + 1) - a (n + p) = a (n + 1) - a n := by
  refine ⟨q98, q100, ?_, ?_, ?_⟩
  · intro n
    apply q104
    simpa [q98, q96] using Nat.nth_mem_of_infinite q91 n
  · obtain ⟨k, _, hk⟩ := q107
    exact ⟨k, fun n hn => (hk n hn).2⟩
  · change ¬ q86 q99
    exact q110

end Erdos341


/-- Formal disproof of the contest statement: the counterexample sequence constructed above
satisfies the contest's greedy least-successor recurrence, but its gaps are not eventually
periodic. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_341.main) := by
  intro hmain
  rcases Erdos341.q112 with ⟨a, ha_strict, ha_pos, ⟨k, hkrec⟩, hnonper⟩
  have hinit : ∀ i, i + 1 < k + 1 → a i < a (i + 1) := by
    intro i hi
    exact ha_strict (Nat.lt_succ_self i)
  have hrec : ∀ n, k + 1 ≤ n + 1 →
      IsLeast {m : ℕ | a n < m ∧ ∀ i ≤ n, ∀ j ≤ n, m ≠ a i + a j} (a (n + 1)) := by
    intro n hn
    have hn' : k ≤ n := by omega
    rcases hkrec n hn' with ⟨hnsum, hmin⟩
    constructor
    · constructor
      · exact ha_strict (Nat.lt_succ_self n)
      · intro i hi j hj heq
        exact hnsum ⟨i, hi, j, hj, heq.symm⟩
    · intro t ht
      by_cases hlt : t < a (n + 1)
      · obtain ⟨i, hi, j, hj, hsum⟩ := hmin t ht.1 hlt
        exact False.elim (ht.2 i hi j hj hsum.symm)
      · omega
  have hout := hmain (k + 1) a (by omega) (ha_pos 0) hinit hrec
  rcases hout with ⟨p, hp, N, hper⟩
  exact hnonper ⟨N, p, hp, fun n hn => hper n hn⟩
