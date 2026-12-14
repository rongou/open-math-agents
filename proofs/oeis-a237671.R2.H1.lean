-- Proof builds on reductions/oeis-a237671.R2.lean (lefttosolve main, PR #147741), including its H1 hand-proof notes.
import OMAReductions.R_oeis_a237671_R2


/-! ===== inlined from digit_toolkit_t3.lean ===== -/


                                                                                                  

namespace OMA

open OMA.S_oeis_a237671

variable {B : ℕ}

set_option maxHeartbeats 8000000 in
private lemma sdeq (hB : 2 ≤ B) (x : ℕ) :
    Nat.digitsAppend B (Nat.digits B x).length (sortDigits B x)
      = List.insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B x) := by
  let L := List.insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B x)
  have hlen : L.length = (Nat.digits B x).length := List.length_insertionSort _ _
  have hlt : ∀ d ∈ L, d < B := by
    intro d hd
    exact Nat.digits_lt_base (by omega : 1 < B) ((List.mem_insertionSort (r := fun a b : ℕ => b ≤ a)).1 hd)
  have h1 : Set.LeftInvOn (Nat.digitsAppend B (Nat.digits B x).length) (Nat.ofDigits B)
      {L | L.length = (Nat.digits B x).length ∧ ∀ x ∈ L, x < B} :=
    (Nat.setInvOn_digitsAppend_ofDigits (by omega : 1 < B) (Nat.digits B x).length).1
  have h := h1 ⟨hlen, hlt⟩
  simpa [L, sortDigits] using h

set_option maxHeartbeats 8000000 in
lemma sortDigits_digits_perm (hB : 2 ≤ B) (x : ℕ) :
    Multiset.filter (· ≠ 0) (↑(Nat.digits B (sortDigits B x)) : Multiset ℕ) =
      Multiset.filter (· ≠ 0) (↑(Nat.digits B x) : Multiset ℕ) := by
  let S := List.insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B x)
  have h := sdeq hB x
  have hperm : S.Perm (Nat.digits B x) := List.perm_insertionSort _ _
  have hm : (↑S : Multiset ℕ) = ↑(Nat.digits B x) := Multiset.coe_eq_coe.mpr hperm
  have hS : S = Nat.digits B (sortDigits B x) ++ List.replicate ((Nat.digits B x).length - (Nat.digits B (sortDigits B x)).length) 0 := by
    simpa [S, Nat.digitsAppend] using h.symm
  have hSM : (↑(Nat.digits B (sortDigits B x)) : Multiset ℕ) +
      (↑(List.replicate ((Nat.digits B x).length - (Nat.digits B (sortDigits B x)).length) 0) : Multiset ℕ) = ↑S := by
    calc
      (↑(Nat.digits B (sortDigits B x)) : Multiset ℕ) +
          (↑(List.replicate ((Nat.digits B x).length - (Nat.digits B (sortDigits B x)).length) 0) : Multiset ℕ)
          = ↑(Nat.digits B (sortDigits B x) ++ List.replicate ((Nat.digits B x).length - (Nat.digits B (sortDigits B x)).length) 0 : List ℕ) :=
            (Multiset.coe_add _ _).symm
      _ = ↑S := congrArg (fun l : List ℕ => (↑l : Multiset ℕ)) hS.symm
  have hfilter : Multiset.filter (· ≠ 0) (↑(Nat.digits B (sortDigits B x)) : Multiset ℕ) =
      Multiset.filter (· ≠ 0) (↑S : Multiset ℕ) := by
    rw [← hSM]
    simp [Multiset.filter_add]
  rw [hfilter, hm]

end OMA

namespace OMA
open OMA.S_oeis_a237671

variable {B : ℕ}

set_option maxHeartbeats 8000000 in
private lemma ofDigits_orderedInsert_le (hB : 1 ≤ B) {a : ℕ} {M : List ℕ}
    (hM : M.Pairwise (fun x y : ℕ => y ≤ x)) :
    Nat.ofDigits B (M.orderedInsert (fun x y : ℕ => y ≤ x) a) ≤ Nat.ofDigits B (a :: M) := by
  induction M with
  | nil => simp
  | cons b l ih =>
    rw [List.orderedInsert_cons]
    by_cases h : (fun x y : ℕ => y ≤ x) a b
    · simp [h]
    · rw [if_neg h]
      have hle : a ≤ b := by omega
      have hMl : l.Pairwise (fun x y : ℕ => y ≤ x) := hM.of_cons
      have ih' := ih hMl
      simp only [Nat.ofDigits_cons] at ih' ⊢
      have h1 : (↑b : ℤ) + (B : ℤ) * (↑(Nat.ofDigits B (l.orderedInsert (fun x y : ℕ => y ≤ x) a)) : ℤ)
          ≤ (↑b : ℤ) + (B : ℤ) * ((↑a : ℤ) + (B : ℤ) * (↑(Nat.ofDigits B l) : ℤ)) := by
        have hthis : (↑(Nat.ofDigits B (l.orderedInsert (fun x y : ℕ => y ≤ x) a)) : ℤ) ≤
            (↑a : ℤ) + (B : ℤ) * (↑(Nat.ofDigits B l) : ℤ) := by
          exact_mod_cast ih'
        have hBz : (0:ℤ) ≤ (B:ℤ) := by positivity
        nlinarith
      have h2 : (↑b : ℤ) + (B : ℤ) * ((↑a : ℤ) + (B : ℤ) * (↑(Nat.ofDigits B l) : ℤ))
          ≤ (↑a : ℤ) + (B : ℤ) * ((↑b : ℤ) + (B : ℤ) * (↑(Nat.ofDigits B l) : ℤ)) := by
        have hab : (↑a : ℤ) ≤ (↑b : ℤ) := by exact_mod_cast hle
        have hBz : (1:ℤ) ≤ (B:ℤ) := by exact_mod_cast hB
        nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ (B:ℤ)-1) (by linarith : (0:ℤ) ≤ (↑b:ℤ)-(↑a:ℤ))]
      exact_mod_cast (le_trans h1 h2)

set_option maxHeartbeats 8000000 in
private lemma ofDigits_insertionSort_le (hB : 1 ≤ B) (L : List ℕ) :
    Nat.ofDigits B (L.insertionSort (fun a b : ℕ => b ≤ a)) ≤ Nat.ofDigits B L := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.insertionSort_cons]
    have hp : (l.insertionSort (fun a b : ℕ => b ≤ a)).Pairwise (fun x y : ℕ => y ≤ x) :=
      List.pairwise_insertionSort _ _
    calc
      Nat.ofDigits B ((l.insertionSort (fun a b : ℕ => b ≤ a)).orderedInsert (fun x y : ℕ => y ≤ x) a)
          ≤ Nat.ofDigits B (a :: l.insertionSort (fun a b : ℕ => b ≤ a)) :=
            ofDigits_orderedInsert_le hB hp
      _ = a + B * Nat.ofDigits B (l.insertionSort (fun a b : ℕ => b ≤ a)) := rfl
      _ ≤ a + B * Nat.ofDigits B l := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_left B ih) a
      _ = Nat.ofDigits B (a :: l) := rfl

set_option maxHeartbeats 8000000 in
lemma sortDigits_le (hB : 2 ≤ B) (x : ℕ) : sortDigits B x ≤ x := by
  have h := ofDigits_insertionSort_le (B := B) (by omega) (Nat.digits B x)
  simpa [sortDigits, Nat.ofDigits_digits] using h

end OMA

namespace OMA
open OMA.S_oeis_a237671

variable {B : ℕ}

set_option maxHeartbeats 8000000 in
private lemma sortDigits_ofDigits_pairwise (hB : 2 ≤ B) {L : List ℕ}
    (hpair : L.Pairwise (fun x y : ℕ => y ≤ x))
    (hlt : ∀ d ∈ L, d < B) :
    sortDigits B (Nat.ofDigits B L) = Nat.ofDigits B L := by
  let y := Nat.ofDigits B L
  have hlen : L.length = L.length := rfl
  have h1 : Set.LeftInvOn (Nat.digitsAppend B L.length) (Nat.ofDigits B)
      {M | M.length = L.length ∧ ∀ x ∈ M, x < B} :=
    (Nat.setInvOn_digitsAppend_ofDigits (by omega : 1 < B) L.length).1
  have hda : Nat.digitsAppend B L.length y = L := h1 ⟨hlen, hlt⟩
  have hsplit : Nat.digits B y ++ List.replicate (L.length - (Nat.digits B y).length) 0 = L := by
    simpa [y, Nat.digitsAppend] using hda
  have hpair' : (Nat.digits B y ++ List.replicate (L.length - (Nat.digits B y).length) 0).Pairwise (fun x z : ℕ => z ≤ x) := by
    rw [hsplit]; exact hpair
  have hpdig : (Nat.digits B y).Pairwise (fun x z : ℕ => z ≤ x) := (List.pairwise_append.mp hpair').1
  have hs : (Nat.digits B y).insertionSort (fun a b : ℕ => b ≤ a) = Nat.digits B y :=
    List.Pairwise.insertionSort_eq hpdig
  show sortDigits B y = y
  rw [sortDigits, hs]
  exact Nat.ofDigits_digits B y

set_option maxHeartbeats 8000000 in
lemma sortDigits_fixed (hB : 2 ≤ B) (x : ℕ) : sortDigits B (sortDigits B x) = sortDigits B x := by
  let L := (Nat.digits B x).insertionSort (fun a b : ℕ => b ≤ a)
  have hpair : L.Pairwise (fun x y : ℕ => y ≤ x) := List.pairwise_insertionSort _ _
  have hlt : ∀ d ∈ L, d < B := by
    intro d hd
    exact Nat.digits_lt_base (by omega : 1 < B) ((List.mem_insertionSort (r := fun a b : ℕ => b ≤ a)).1 hd)
  have h := sortDigits_ofDigits_pairwise hB hpair hlt
  simpa [L, sortDigits] using h

set_option maxHeartbeats 8000000 in
lemma b_fixed (hB : 2 ≤ B) (k : ℕ) : sortDigits B (b B k) = b B k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [S_oeis_a237671.b, sortDigits, Nat.digits_zero]
    | 1 =>
      have h1 : Nat.digits B 1 = [1] := Nat.digits_of_lt B 1 (by norm_num) (by omega : 1 < B)
      simp [S_oeis_a237671.b, sortDigits, h1]
    | (k + 2) =>
      have := sortDigits_fixed hB (b B (k + 1) + b B k)
      simpa [S_oeis_a237671.b] using this

end OMA

namespace OMA
open OMA.S_oeis_a237671

variable {B : ℕ}

set_option maxHeartbeats 8000000 in
lemma word_nonincr (hB : 2 ≤ B) {n x : ℕ} (hfix : sortDigits B x = x) (_hx : x < B ^ n) :
    List.Pairwise (fun a b : ℕ => b ≤ a) (Nat.digitsAppend B n x) := by
  have hda : Nat.digitsAppend B (Nat.digits B x).length x =
      List.insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B x) := by
    simpa [hfix] using sdeq hB x
  have hdx : Nat.digits B x = List.insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B x) := by
    simpa [Nat.digitsAppend] using hda
  have hp : (Nat.digits B x).Pairwise (fun a b : ℕ => b ≤ a) := by
    rw [hdx]
    exact List.pairwise_insertionSort _ _
  rw [Nat.digitsAppend]
  refine List.pairwise_append.mpr ⟨hp, ?_, ?_⟩
  · exact List.pairwise_replicate.mpr (by simp)
  · intro a _ c hc
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc
    exact Nat.zero_le _

end OMA

namespace OMA
open OMA.S_oeis_a237671

variable {B : ℕ}

end OMA

namespace OMA
open OMA.S_oeis_a237671

variable {B : ℕ}

set_option maxHeartbeats 8000000 in
private lemma digits_sortDigits_count_zero (hB : 2 ≤ B) (x : ℕ) :
    (Nat.digits B (sortDigits B x)).count 0 = 0 := by
  let S := List.insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B x)
  let y := sortDigits B x
  have hthis := sdeq hB x
  have hS : S = Nat.digits B y ++ List.replicate ((Nat.digits B x).length - (Nat.digits B y).length) 0 := by
    simpa [S, y, Nat.digitsAppend] using hthis.symm
  have hpS : S.Pairwise (fun a b : ℕ => b ≤ a) := List.pairwise_insertionSort _ _
  have hpdig : (Nat.digits B y).Pairwise (fun a b : ℕ => b ≤ a) := by
    have h := hpS
    rw [hS] at h
    exact (List.pairwise_append.mp h).1
  rw [List.count_eq_zero]
  intro hmem
  have hne : (Nat.digits B y) ≠ [] := List.ne_nil_of_mem hmem
  have : Std.Refl (fun a b : ℕ => b ≤ a) := ⟨fun _ => le_rfl⟩
  have hgl : (Nat.digits B y).getLast hne ≤ 0 := by
    have := hpdig.rel_getLast hmem
    simpa using this
  have hgl0 : (Nat.digits B y).getLast hne = 0 := le_antisymm hgl (Nat.zero_le _)
  have hy0 : y ≠ 0 := by
    intro h
    have h' : sortDigits B x = 0 := h
    rw [h', Nat.digits_zero] at hmem
    exact List.not_mem_nil hmem
  have hne' : (Nat.digits B y) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hy0
  have hproof : hne = hne' := Subsingleton.elim _ _
  have hlastne := Nat.getLast_digit_ne_zero B hy0
  rw [hproof] at hgl0
  exact hlastne hgl0

set_option maxHeartbeats 8000000 in
private lemma length_digits_sortDigits (hB : 2 ≤ B) (x : ℕ) :
    (Nat.digits B (sortDigits B x)).length =
      (Nat.digits B x).length - (Nat.digits B x).count 0 := by
  let S := List.insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B x)
  let y := sortDigits B x
  have hthis := sdeq hB x
  have hS : S = Nat.digits B y ++ List.replicate ((Nat.digits B x).length - (Nat.digits B y).length) 0 := by
    simpa [S, y, Nat.digitsAppend] using hthis.symm
  have hlenS : S.length = (Nat.digits B x).length := List.length_insertionSort _ _
  have hcountS : S.count 0 = (Nat.digits B x).count 0 := (List.perm_insertionSort _ _).count_eq 0
  have hcountSplit : S.count 0 = (Nat.digits B y).count 0 +
      ((Nat.digits B x).length - (Nat.digits B y).length) := by
    rw [hS, List.count_append, List.count_replicate]
    simp
  have hzero : (Nat.digits B y).count 0 = 0 := digits_sortDigits_count_zero hB x
  have hlenSplit : S.length = (Nat.digits B y).length +
      ((Nat.digits B x).length - (Nat.digits B y).length) := by
    rw [hS, List.length_append, List.length_replicate]
  have hc : ((Nat.digits B x).length - (Nat.digits B y).length) = (Nat.digits B x).count 0 := by
    omega
  have hleny : (Nat.digits B y).length = (Nat.digits B x).length - (Nat.digits B x).count 0 := by
    omega
  simpa [y] using hleny

end OMA

namespace OMA
open OMA.S_oeis_a237671

variable {B : ℕ}

set_option maxHeartbeats 8000000 in
lemma sortDigits_lt_pow_iff (hB : 2 ≤ B) {M x : ℕ} :
    sortDigits B x < B ^ M ↔
      x = 0 ∨ (Nat.digits B x).count 0 + M ≥ (Nat.digits B x).length := by
  let y := sortDigits B x
  let n := (Nat.digits B x).length
  let z := (Nat.digits B x).count 0
  have hlen : (Nat.digits B y).length = n - z := by
    simpa [y, n, z] using length_digits_sortDigits hB x
  have hiff : (Nat.digits B y).length ≤ M ↔ y < B ^ M :=
    Nat.digits_length_le_iff (b := B) (k := M) (by omega) y
  have hzle : z ≤ n := by
    simpa [n, z] using List.count_le_length (a := 0) (l := Nat.digits B x)
  constructor
  · intro hlt
    rw [← hiff, hlen] at hlt
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      omega
  · rintro (hx0 | hcond)
    · subst x
      simp only [sortDigits, Nat.digits_zero, List.insertionSort_nil, Nat.ofDigits_nil]
      exact pow_pos (by omega : 0 < B) M
    · rw [← hiff, hlen]
      omega

set_option maxHeartbeats 8000000 in
lemma sortDigits_digits_perm_card (hB : 2 ≤ B) (x : ℕ) :
    (Multiset.filter (· ≠ 0) (↑(Nat.digits B (sortDigits B x)) : Multiset ℕ)).card =
      (Multiset.filter (· ≠ 0) (↑(Nat.digits B x) : Multiset ℕ)).card := by
  rw [sortDigits_digits_perm hB x]

                                                            
set_option maxHeartbeats 8000000 in
lemma sortDigits_lt_pow (hB : 2 ≤ B) {M x : ℕ} (hx : x < B ^ M) :
    sortDigits B x < B ^ M :=
  lt_of_le_of_lt (sortDigits_le hB x) hx



end OMA

/-! ===== inlined from H1_replemmas.lean ===== -/


namespace OMA.T3
open OMA.S_oeis_a237671

variable {B : ℕ}

set_option maxHeartbeats 8000000 in
private lemma count_zero_add_filter_ne_zero (l : List ℕ) :
    l.count 0 + (l.filter (fun x => !decide (x = 0))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a = 0
    · subst a
      simp [List.count_cons]
      omega
    · simp [List.count_cons, ha]
      omega

set_option maxHeartbeats 8000000 in
private lemma filter_ne_zero_eq_replicate (l : List ℕ) {d : ℕ} (hd : d ≠ 0)
    (h : ∀ a ∈ l, a = 0 ∨ a = d) :
    l.filter (fun x => !decide (x = 0)) = List.replicate (l.count d) d := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a = 0 ∨ a = d := h a (by simp)
    have ht : ∀ b ∈ t, b = 0 ∨ b = d := by
      intro b hb
      exact h b (by simp [hb])
    rcases ha with rfl | rfl
    · simp [List.count_cons, ih ht, Ne.symm hd]
    · simp [List.count_cons, hd, ih ht, List.replicate_succ]

set_option maxHeartbeats 8000000 in
lemma rep_succ_front (B n : ℕ) :
    Nat.ofDigits B (List.replicate (n + 1) 1) =
      1 + B * Nat.ofDigits B (List.replicate n 1) := by
  simp [List.replicate_succ, Nat.ofDigits_cons]

set_option maxHeartbeats 8000000 in
lemma rep_succ_back (B n : ℕ) :
    Nat.ofDigits B (List.replicate (n + 1) 1) =
      Nat.ofDigits B (List.replicate n 1) + B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      Nat.ofDigits B (List.replicate (n + 1 + 1) 1)
          = 1 + B * Nat.ofDigits B (List.replicate (n + 1) 1) :=
            rep_succ_front B (n + 1)
      _ = 1 + B * (Nat.ofDigits B (List.replicate n 1) + B ^ n) := by rw [ih]
      _ = Nat.ofDigits B (List.replicate (n + 1) 1) + B ^ (n + 1) := by
            rw [rep_succ_front B n, pow_succ]
            ring

set_option maxHeartbeats 8000000 in
lemma rep_add (B m n : ℕ) :
    Nat.ofDigits B (List.replicate (m + n) 1) =
      Nat.ofDigits B (List.replicate m 1) +
        B ^ m * Nat.ofDigits B (List.replicate n 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, rep_succ_back, ih,
      rep_succ_back, pow_add]
    ring

set_option maxHeartbeats 8000000 in
lemma ofDigits_replicate (B n d : ℕ) :
    Nat.ofDigits B (List.replicate n d) = d * Nat.ofDigits B (List.replicate n 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih]
    calc
      d + B * (d * Nat.ofDigits B (List.replicate n 1))
          = d * (1 + B * Nat.ofDigits B (List.replicate n 1)) := by ring
      _ = d * Nat.ofDigits B (List.replicate (n + 1) 1) := by
            rw [rep_succ_front B n]

set_option maxHeartbeats 8000000 in
lemma ofDigits_zero_hole (B j t : ℕ) :
    Nat.ofDigits B (List.replicate j 1 ++ 0 :: List.replicate t 1) + B ^ j =
      Nat.ofDigits B (List.replicate (j + t + 1) 1) := by
  rw [Nat.ofDigits_append]
  simp only [List.length_replicate, Nat.ofDigits_cons, zero_add, zero_mul, mul_zero]
  calc
    Nat.ofDigits B (List.replicate j 1) +
          B ^ j * (B * Nat.ofDigits B (List.replicate t 1)) + B ^ j
        = (Nat.ofDigits B (List.replicate j 1) + B ^ j) +
            B ^ (j + 1) * Nat.ofDigits B (List.replicate t 1) := by
              rw [pow_succ]
              ring
    _ = Nat.ofDigits B (List.replicate (j + 1) 1) +
            B ^ (j + 1) * Nat.ofDigits B (List.replicate t 1) := by
              rw [rep_succ_back]
    _ = Nat.ofDigits B (List.replicate (j + 1 + t) 1) := (rep_add B (j + 1) t).symm
    _ = Nat.ofDigits B (List.replicate (j + t + 1) 1) := by
          congr 2
          omega

set_option maxHeartbeats 8000000 in
private lemma eq_replicate_of_count_zero_eq_zero {l : List ℕ} {d : ℕ}
    (h : ∀ a ∈ l, a = 0 ∨ a = d) (hz : l.count 0 = 0) :
    l = List.replicate l.length d := by
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, ?_⟩
  intro a ha
  rcases h a ha with h0 | hd
  · have hz' : 0 ∉ l := List.count_eq_zero.mp hz
    subst a
    exact (hz' ha).elim
  · exact hd

set_option maxHeartbeats 8000000 in
private lemma list_decomp_one_zero {l : List ℕ} {d : ℕ} (hd : d ≠ 0)
    (h : ∀ a ∈ l, a = 0 ∨ a = d) (hz : l.count 0 = 1) :
    ∃ j t, j + t + 1 = l.length ∧
      l = List.replicate j d ++ 0 :: List.replicate t d := by
  induction l with
  | nil => simp at hz
  | cons a t ih =>
    have ha : a = 0 ∨ a = d := h a (by simp)
    have ht : ∀ b ∈ t, b = 0 ∨ b = d := by
      intro b hb
      exact h b (by simp [hb])
    rcases ha with rfl | rfl
    · have hz0 : t.count 0 = 0 := by
        simpa [List.count_cons] using hz
      have ht' : t = List.replicate t.length d :=
        eq_replicate_of_count_zero_eq_zero ht hz0
      refine ⟨0, t.length, by simp, ?_⟩
      simpa only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and] using ht' 
    · have hz' : t.count 0 = 1 := by
        simpa [List.count_cons, hd] using hz
      obtain ⟨j, u, hju, ht'⟩ := ih ht hz'
      refine ⟨j + 1, u, by simp at *; omega, ?_⟩
      simp [ht', List.replicate_succ]

set_option maxHeartbeats 8000000 in
private lemma list_char_of_filter_ne_zero_eq_replicate {l : List ℕ} {M d : ℕ}
    (hd : d ≠ 0) (hlenle : l.length ≤ M + 1)
    (hf : Multiset.filter (· ≠ 0) (↑l : Multiset ℕ) = Multiset.replicate M d) :
    (l.length = M ∧ l = List.replicate M d) ∨
      (l.length = M + 1 ∧ ∃ j ≤ M,
        l = List.replicate j d ++ 0 :: List.replicate (M - j) d) := by
  have hmem : ∀ a ∈ l, a = 0 ∨ a = d := by
    intro a ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have hm : a ∈ Multiset.filter (· ≠ 0) (↑l : Multiset ℕ) := by
        exact Multiset.mem_filter.mpr ⟨ha, ha0⟩
      rw [hf] at hm
      exact (Multiset.mem_replicate.mp hm).2
  have hcard : (l.filter (fun x => !decide (x = 0))).length = M := by
    have hc := congrArg Multiset.card hf
    simpa using hc
  have hcount : l.count d = M := by
    rw [← hcard, filter_ne_zero_eq_replicate l hd hmem]
    simp
  have hlen : l.count 0 + M = l.length := by
    rw [← hcard]
    exact count_zero_add_filter_ne_zero l
  by_cases hz : l.count 0 = 0
  · left
    have hzlen : l.length = M := by omega
    refine ⟨hzlen, ?_⟩
    rw [← hzlen]
    exact eq_replicate_of_count_zero_eq_zero hmem hz
  · right
    have hz1 : l.count 0 = 1 := by
      have hcle : l.count 0 ≤ l.length := List.count_le_length
      have hpos : 0 < l.count 0 := Nat.pos_of_ne_zero hz
      omega
    have hlen1 : l.length = M + 1 := by omega
    obtain ⟨j, t, hjt, hdecomp⟩ := list_decomp_one_zero hd hmem hz1
    have hjM : j ≤ M := by omega
    refine ⟨hlen1, j, hjM, ?_⟩
    have hEq : M - j = t := by omega
    rw [hdecomp, hEq]

set_option maxHeartbeats 8000000 in
lemma digits_ofDigits_replicate (hB : 2 ≤ B) {M d : ℕ}
    (hM : 0 < M) (hd : 0 < d) (hdB : d < B) :
    Nat.digits B (Nat.ofDigits B (List.replicate M d)) = List.replicate M d := by
  let y := Nat.ofDigits B (List.replicate M d)
  have hlt : ∀ x ∈ List.replicate M d, x < B := by
    intro x hx
    have hxd : x = d := (List.mem_replicate.mp hx).2
    simpa [hxd] using hdB
  have hda : Nat.digitsAppend B M y = List.replicate M d := by
    apply (Nat.setInvOn_digitsAppend_ofDigits (b := B) (by omega) M).1
    exact ⟨by simp [y], hlt⟩
  have hy : y < B ^ M := by
    simpa [y] using Nat.ofDigits_lt_base_pow_length (b := B)
      (l := List.replicate M d) (by omega) hlt
  have hlenle : (Nat.digits B y).length ≤ M :=
    (Nat.digits_length_le_iff (b := B) (k := M) (by omega) y).2 hy
  have hc := congrArg (fun l : List ℕ => l.count 0) hda
  simp [Nat.digitsAppend, List.count_append, List.count_replicate,
    show d ≠ 0 by omega] at hc
  have hlen : (Nat.digits B y).length = M := by omega
  have hda' := hda
  rw [Nat.digitsAppend, hlen] at hda'
  simpa using hda'


set_option maxHeartbeats 8000000 in
lemma sortDigits_rep_cases (hB : 2 ≤ B) {M s d : ℕ}
    (hM : 0 < M) (hd : 0 < d) (hdB : d < B) (hs : s < 2 * B ^ M)
    (hsort : sortDigits B s = Nat.ofDigits B (List.replicate M d)) :
    s = Nat.ofDigits B (List.replicate M d) ∨
      (d = 1 ∧ ∃ j < M,
        s + B ^ j = Nat.ofDigits B (List.replicate (M + 1) 1)) := by
  have hd0 : d ≠ 0 := by omega
  have hpow : 0 < B ^ M := pow_pos (by omega) M
  have hs' : s < B ^ (M + 1) := by
    rw [pow_succ]
    nlinarith
  have hlenle : (Nat.digits B s).length ≤ M + 1 :=
    (Nat.digits_length_le_iff (b := B) (k := M + 1) (by omega) s).2 hs'
  have hp := sortDigits_digits_perm hB s
  rw [hsort, digits_ofDigits_replicate hB hM hd hdB] at hp
  have hp' : Multiset.filter (· ≠ 0) (↑(Nat.digits B s) : Multiset ℕ) =
      Multiset.replicate M d := by
    rw [← hp]
    simp [hd0, Multiset.coe_replicate]
  rcases list_char_of_filter_ne_zero_eq_replicate hd0 hlenle hp' with
    ⟨hlen, hlist⟩ | ⟨hlen, j, hjM, hlist⟩
  · left
    rw [← Nat.ofDigits_digits B s, hlist]
  · right
    have hs0 : s ≠ 0 := by
      intro h
      subst s
      simp [Nat.digits_zero] at hlen
    have hne : Nat.digits B s ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hs0
    have hlast_ne := Nat.getLast_digit_ne_zero B hs0
    have hjlt : j < M := by
      by_contra hnot
      have hjeq : j = M := by omega
      have hzlast : (Nat.digits B s).getLast hne = 0 := by
        calc
          (Nat.digits B s).getLast hne =
              (List.replicate M d ++ [0]).getLast (by simp) := by
            apply List.getLast_congr
            simpa [hjeq] using hlist
          _ = 0 := by simp
      exact hlast_ne hzlast
    have hprefix_len : (List.replicate j d ++ 0 ::
        List.replicate (M - j - 1) d).length = M := by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    have hsplit : List.replicate j d ++ 0 :: List.replicate (M - j) d =
        (List.replicate j d ++ 0 :: List.replicate (M - j - 1) d) ++ [d] := by
      rw [show M - j = (M - j - 1) + 1 by omega, List.replicate_add]
      simp
    have hlast_formula : (Nat.digits B s).getLast hne = d := by
      calc
        (Nat.digits B s).getLast hne =
            (List.replicate j d ++ 0 :: List.replicate (M - j) d).getLast (by simp) := by
          apply List.getLast_congr
          exact hlist
        _ = ((List.replicate j d ++ 0 :: List.replicate (M - j - 1) d) ++ [d]).getLast
              (by simp) := by
          apply List.getLast_congr
          exact hsplit
        _ = d := by simp
    have hs_eq : s = Nat.ofDigits B (List.replicate j d ++
        0 :: List.replicate (M - j - 1) d) + B ^ M * d := by
      conv_lhs => rw [← Nat.ofDigits_digits B s]
      rw [hlist, hsplit, Nat.ofDigits_append]
      simp [hprefix_len]
    have hs_ge : B ^ M * d ≤ s := by
      rw [hs_eq]
      omega
    have hd1 : d = 1 := by
      by_contra hne1
      have hd2 : 2 ≤ d := by omega
      nlinarith
    refine ⟨hd1, j, hjlt, ?_⟩
    rw [hd1] at hlist
    rw [← Nat.ofDigits_digits B s, hlist]
    have h := ofDigits_zero_hole B j (M - j)
    rw [show j + (M - j) + 1 = M + 1 by omega] at h
    exact h

end OMA.T3

/-! ===== inlined from H1_base4_helper.lean ===== -/


   
                                                                            

                                                                                
                                                                              
  

namespace OMA

open OMA.S_oeis_a237671


set_option maxHeartbeats 8000000 in
private theorem rep_one_succ_t3 (B n : ℕ) :
    Nat.ofDigits B (List.replicate (n + 1) 1) = B ^ n + Nat.ofDigits B (List.replicate n 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.replicate_succ, Nat.ofDigits_cons] at *
      rw [pow_succ, ih]
      linear_combination ih

set_option maxHeartbeats 8000000 in
private theorem rep_one_le_succ_t3 (B n : ℕ) :
    Nat.ofDigits B (List.replicate n 1) ≤ Nat.ofDigits B (List.replicate (n + 1) 1) := by
  rw [rep_one_succ_t3]
  exact Nat.le_add_left _ _

                                         
set_option maxHeartbeats 8000000 in
private theorem b_step2_t3 (B a c : ℕ)
    (h1 : b B (a+1) = b B (c+1)) (h0 : b B a = b B c) :
    b B (a+2) = b B (c+2) := by
  rw [show b B (a+2) = sortDigits B (b B (a+1) + b B a) from rfl,
      show b B (c+2) = sortDigits B (b B (c+1) + b B c) from rfl, h1, h0]

                                                        
set_option maxHeartbeats 8000000 in
private theorem b_rep_tail_t3 (B k0 p : ℕ)
    (h0 : b B (k0+p) = b B k0) (h1 : b B (k0+p+1) = b B (k0+1)) :
    ∀ t, b B (k0+p+t) = b B (k0+t) := by
  intro t
  induction t using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more t ih ih' =>
      have h1' : b B (k0+t+1) = b B (k0+p+t+1) := by
        rw [show k0+(t+1) = k0+t+1 by omega,
            show k0+p+(t+1) = k0+p+t+1 by omega] at ih'
        exact ih'.symm
      have h := b_step2_t3 B (k0+t) (k0+p+t) h1' ih.symm
      rw [show k0+p+(t+1+1) = k0+p+t+1+1 by omega,
          show k0+(t+1+1) = k0+t+1+1 by omega]
      exact h.symm

                                                           
set_option maxHeartbeats 8000000 in
private theorem b4_period_from_one_t3 (k : ℕ) : b 4 (k+1+16) = b 4 (k+1) := by
  have a : b 4 (1+16) = b 4 1 := by decide
  have a' : b 4 (1+16+1) = b 4 (1+1) := by decide
  have h := b_rep_tail_t3 4 1 16 a a' k
  convert h using 1 <;> congr 1 <;> omega

                                                    
set_option maxHeartbeats 8000000 in
theorem b4_le_t3 (k : ℕ) : b 4 k ≤ 11 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk : k < 17
      · interval_cases k <;> decide
      · have h := b4_period_from_one_t3 (k - 17)
        rw [show k - 17 + 1 + 16 = k by omega,
            show k - 17 + 1 = k - 16 by omega] at h
        rw [h]
        exact ih (k - 16) (by omega)


set_option maxHeartbeats 8000000 in
private theorem rep_scale_t3 (B n d : ℕ) :
    Nat.ofDigits B (List.replicate n d) = d * Nat.ofDigits B (List.replicate n 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.replicate_succ, Nat.ofDigits_cons]
      rw [ih]
      ring

set_option maxHeartbeats 8000000 in
private theorem rep_one_le_of_le_t3 (B : ℕ) {i j : ℕ} (h : i ≤ j) :
    Nat.ofDigits B (List.replicate i 1) ≤ Nat.ofDigits B (List.replicate j 1) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (rep_one_le_succ_t3 B _)

                                                                                       
set_option maxHeartbeats 8000000 in
theorem no_consecutive_four_t3 (M : ℕ) (hM : 3 ≤ M) (k : ℕ)
    (d e : ℕ) (hd1 : 1 ≤ d) (_hd : d < 4) (he1 : 1 ≤ e) (_he : e < 4)
    (hxk : b 4 k = Nat.ofDigits 4 (List.replicate M d))
    (_hyk : b 4 (k + 1) = Nat.ofDigits 4 (List.replicate M e)) : False := by
  have hU3 : Nat.ofDigits 4 (List.replicate 3 1) = 21 := by decide
  have hmono : Nat.ofDigits 4 (List.replicate 3 1) ≤
      Nat.ofDigits 4 (List.replicate M 1) := rep_one_le_of_le_t3 4 hM
  have hlow : 21 ≤ b 4 k := by
    rw [hxk, rep_scale_t3]
    calc 21 = 1 * 21 := by norm_num
      _ ≤ d * Nat.ofDigits 4 (List.replicate M 1) := Nat.mul_le_mul hd1 (by omega)
  have := b4_le_t3 k
  omega

end OMA

/-! ===== inlined from H1_nopair_lead.lean ===== -/


namespace OMA.T3

open OMA.S_oeis_a237671


set_option maxHeartbeats 8000000 in
lemma rep_one_pos (B n : ℕ) (hB : 0 < B) (hn : 0 < n) :
    0 < Nat.ofDigits B (List.replicate n 1) := by
  cases n with
  | zero => simp at hn
  | succ n => rw [rep_succ_back]; positivity

set_option maxHeartbeats 8000000 in
lemma rep_pos (B n d : ℕ) (hB : 0 < B) (hn : 0 < n) (hd : 0 < d) :
    0 < Nat.ofDigits B (List.replicate n d) := by
  rw [ofDigits_replicate]
  exact Nat.mul_pos hd (rep_one_pos B n hB hn)

set_option maxHeartbeats 8000000 in
lemma pow_two_le_rep (B n : ℕ) (hB : 2 ≤ B) (hn : 3 ≤ n) :
    B ^ 2 ≤ Nat.ofDigits B (List.replicate n 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [rep_add]
  have h3 : B ^ 2 ≤ Nat.ofDigits B (List.replicate 3 1) := by
    simp [rep_succ_back, Nat.ofDigits_cons]
    nlinarith [Nat.zero_le B]
  have h0 : 0 ≤ B ^ 3 * Nat.ofDigits B (List.replicate t 1) := Nat.zero_le _
  omega

set_option maxHeartbeats 8000000 in
lemma rep_lt_pow (hB : 2 ≤ B) {n d : ℕ} (hd : d < B) :
    Nat.ofDigits B (List.replicate n d) < B ^ n := by
  simpa using Nat.ofDigits_lt_base_pow_length (b := B)
    (l := List.replicate n d) (by omega) (by simp [hd])

set_option maxHeartbeats 8000000 in
lemma b_le_four (B : ℕ) (hB : 5 ≤ B) : ∀ k ≤ 4, b B k ≤ k := by
  have h1 : Nat.digits B 1 = [1] := Nat.digits_of_lt B 1 (by norm_num) (by omega)
  have h2 : Nat.digits B 2 = [2] := Nat.digits_of_lt B 2 (by norm_num) (by omega)
  have h3 : Nat.digits B 3 = [3] := Nat.digits_of_lt B 3 (by norm_num) (by omega)
  intro k hk
  interval_cases k <;> norm_num [b, sortDigits, h1, h2, h3]


set_option maxHeartbeats 8000000 in
lemma b_le_three (B : ℕ) (hB : 3 ≤ B) : ∀ k ≤ 3, b B k ≤ k := by
  have h1 : Nat.digits B 1 = [1] := Nat.digits_of_lt B 1 (by norm_num) (by omega)
  have h2 : Nat.digits B 2 = [2] := Nat.digits_of_lt B 2 (by norm_num) (by omega)
  intro k hk
  interval_cases k <;> norm_num [b, sortDigits, h1, h2]

set_option maxHeartbeats 8000000 in
lemma sortDigits_pos (hB : 2 ≤ B) {x : ℕ} (hx : 0 < x) : 0 < sortDigits B x := by
  have hne : Nat.digits B x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hmem : (Nat.digits B x).getLast hne ∈ Nat.digits B x := List.getLast_mem hne
  have hlast : (Nat.digits B x).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero B (by omega)
  have hc : (Nat.digits B x).count 0 < (Nat.digits B x).length :=
    List.count_lt_length_iff.mpr ⟨_, hmem, hlast⟩
  have hnot : ¬ sortDigits B x < B ^ 0 := by
    rw [sortDigits_lt_pow_iff hB]
    omega
  have hle := Nat.le_of_not_gt hnot
  simp only [pow_zero] at hle
  omega

set_option maxHeartbeats 8000000 in
lemma b_pos (hB : 2 ≤ B) : ∀ n : ℕ, 0 < n → 0 < b B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      rcases n with _ | _ | n
      · simp at hn
      · simp [b]
      · have hrec : b B (n + 2) = sortDigits B (b B (n + 1) + b B n) := rfl
        rw [hrec]
        exact sortDigits_pos hB (Nat.add_pos_left (ih (n + 1) (by omega) (by omega)) _)

end OMA.T3

/-! ===== inlined from H1_q0_sum_base.lean ===== -/


namespace OMA

open OMA.S_oeis_a237671


set_option maxHeartbeats 8000000 in
lemma pred_mul_rep_aux (B n : ℕ) (hB : 2 ≤ B) :
    (B - 1) * Nat.ofDigits B (List.replicate n 1) + 1 = B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [OMA.T3.rep_succ_front, pow_succ]
      calc
        (B - 1) * (1 + B * Nat.ofDigits B (List.replicate n 1)) + 1 =
            B * ((B - 1) * Nat.ofDigits B (List.replicate n 1) + 1) := by
          simp only [Nat.mul_add, Nat.mul_one]
          have hcomm : (B - 1) * (B * Nat.ofDigits B (List.replicate n 1)) =
              B * ((B - 1) * Nat.ofDigits B (List.replicate n 1)) := by ring
          rw [hcomm]
          have hB1 : B - 1 + 1 = B := by omega
          generalize B * ((B - 1) * Nat.ofDigits B (List.replicate n 1)) = X
          omega
        _ = B * B ^ n := by rw [ih]
        _ = B ^ n * B := Nat.mul_comm _ _


set_option maxHeartbeats 8000000 in
lemma digitsAppend_succ_eq (B n x : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ n) (hx : x < B ^ n) :
    Nat.digitsAppend B n x = x % B :: Nat.digitsAppend B (n - 1) (x / B) := by
  have htail : x / B < B ^ (n - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B)]
    calc
      x < B ^ n := hx
      _ = B ^ (n - 1) * B := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
  have hlen : (Nat.digits B (x / B)).length ≤ n - 1 :=
    (Nat.digits_length_le_iff (by omega : 1 < B) _).2 htail
  cases x with
  | zero =>
      cases n with
      | zero => omega
      | succ n => simp [Nat.digitsAppend, List.replicate_succ]
  | succ x =>
      rw [Nat.digitsAppend, Nat.digitsAppend, Nat.digits_def' hB (Nat.succ_pos x)]
      simp only [List.cons_append, List.cons.injEq, true_and, List.length_cons,
        Nat.succ_eq_add_one]
      have hlen' := hlen
      congr 1
      rw [← Nat.sub_sub, Nat.sub_sub n 1, Nat.add_comm 1, Nat.sub_sub]

set_option maxHeartbeats 8000000 in
lemma fixed_of_pairwise_digitsAppend (B m x : ℕ) (hB : 2 ≤ B) (hx : x < B ^ m)
    (hp : List.Pairwise (fun a b : ℕ => b ≤ a) (Nat.digitsAppend B m x)) :
    sortDigits B x = x := by
  have hdle : (Nat.digits B x).length ≤ m :=
    (Nat.digits_length_le_iff (by omega : 1 < B) x).2 hx
  have hp' : List.Pairwise (fun a b : ℕ => b ≤ a) (Nat.digits B x) := by
    rw [Nat.digitsAppend] at hp
    exact (List.pairwise_append.mp hp).1
  unfold sortDigits
  rw [hp'.insertionSort_eq, Nat.ofDigits_digits]

set_option maxHeartbeats 8000000 in
lemma fixed_div_base (B n x : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ n) (hx : x < B ^ n)
    (hfix : sortDigits B x = x) :
    sortDigits B (x / B) = x / B ∧ x / B < B ^ (n - 1) ∧
      ∀ d ∈ Nat.digitsAppend B (n - 1) (x / B), d ≤ x % B := by
  have htail : x / B < B ^ (n - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B)]
    calc
      x < B ^ n := hx
      _ = B ^ (n - 1) * B := by rw [← pow_succ, show n - 1 + 1 = n by omega]
  have hp := word_nonincr hB hfix hx
  rw [digitsAppend_succ_eq B n x hB hn hx] at hp
  have hp' := (List.pairwise_cons.mp hp).2
  have hb := (List.pairwise_cons.mp hp).1
  exact ⟨fixed_of_pairwise_digitsAppend B (n - 1) (x / B) hB htail hp', htail, hb⟩

set_option maxHeartbeats 8000000 in
lemma mod_mem_digitsAppend (B m x : ℕ) (hB : 2 ≤ B) (hm : 1 ≤ m) (hx : x < B ^ m) :
    x % B ∈ Nat.digitsAppend B m x := by
  rw [digitsAppend_succ_eq B m x hB hm hx]
  exact List.mem_cons_self

set_option maxHeartbeats 8000000 in
lemma fixed_mod_div_le (B n x : ℕ) (hB : 2 ≤ B) (hn : 2 ≤ n) (hx : x < B ^ n)
    (hfix : sortDigits B x = x) : (x / B) % B ≤ x % B := by
  have h := fixed_div_base B n x hB (by omega) hx hfix
  exact h.2.2 _ (mod_mem_digitsAppend B (n - 1) (x / B) hB (by omega) h.2.1)

set_option maxHeartbeats 8000000 in
lemma fixed_eq_zero_of_mod_eq_zero (B n x : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ n) (hx : x < B ^ n)
    (hfix : sortDigits B x = x) (hmod : x % B = 0) : x = 0 := by
  have hp := word_nonincr hB hfix hx
  rw [digitsAppend_succ_eq B n x hB hn hx, hmod] at hp
  have hz : ∀ a ∈ Nat.digitsAppend B n x, a = 0 := by
    intro a ha
    rw [digitsAppend_succ_eq B n x hB hn hx, hmod] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · have := (List.pairwise_cons.mp hp).1 a ha
      omega
  have hda : Nat.digitsAppend B n x = List.replicate n 0 := by
    apply List.eq_replicate_iff.mpr
    exact ⟨Nat.length_digitsAppend (by omega : 1 < B) n hx, hz⟩
  have hinv := (Nat.setInvOn_digitsAppend_ofDigits (b := B) (by omega : 1 < B) n).2 hx
  rw [hda] at hinv
  simpa using hinv.symm

set_option maxHeartbeats 8000000 in
lemma sortDigits_cons_tail (B x y a : ℕ) (hB : 2 ≤ B)
    (hxy : Nat.digits B x = a :: Nat.digits B y) (haB : a < B)
    (hmax : ∀ d ∈ Nat.digits B y, d ≤ a) :
    sortDigits B x = a + B * sortDigits B y := by
  unfold sortDigits
  rw [hxy, List.insertionSort_cons]
  let r : ℕ → ℕ → Prop := fun a b => b ≤ a
  let S := List.insertionSort r (Nat.digits B y)
  change Nat.ofDigits B (List.orderedInsert r a S) = a + B * Nat.ofDigits B S
  have hperm : S.Perm (Nat.digits B y) := List.perm_insertionSort r _
  cases hS : S with
  | nil => simp [hS, Nat.ofDigits_cons]
  | cons b l =>
      have hbS : b ∈ S := by rw [hS]; exact List.mem_cons_self
      have hby : b ∈ Nat.digits B y := hperm.mem_iff.mp hbS
      have hba : r a b := hmax b hby
      rw [List.orderedInsert_cons_of_le _ _ hba]
      simp [Nat.ofDigits_cons]

set_option maxHeartbeats 8000000 in
lemma rep_pred_eq (B n : ℕ) (hB : 2 ≤ B) (hn : 1 ≤ n) :
    B ^ (n - 1) - 1 = Nat.ofDigits B (List.replicate (n - 1) (B - 1)) := by
  rw [OMA.T3.ofDigits_replicate]
  have h := pred_mul_rep_aux B (n - 1) hB
  rw [← h, Nat.add_sub_cancel]

set_option maxHeartbeats 8000000 in
lemma digit_eq_pred_of_sort_rep (B n x a : ℕ) (hB : 3 ≤ B) (hn : 2 ≤ n)
    (hs : sortDigits B x = B ^ (n - 1) - 1)
    (ha : a ∈ Nat.digits B x) (ha0 : a ≠ 0) : a = B - 1 := by
  have hw : B ^ (n - 1) - 1 = Nat.ofDigits B (List.replicate (n - 1) (B - 1)) :=
    rep_pred_eq B n (by omega) (by omega)
  have hperm := OMA.sortDigits_digits_perm (B := B) (by omega : 2 ≤ B) x
  rw [hs, hw, OMA.T3.digits_ofDigits_replicate (by omega) (by omega) (by omega) (by omega)] at hperm
  have hm : a ∈ Multiset.filter (fun x => x ≠ 0) (↑(Nat.digits B x) : Multiset ℕ) := by
    exact Multiset.mem_filter.mpr ⟨by simpa using ha, by simpa using ha0⟩
  rw [← hperm] at hm
  have hm' := (Multiset.mem_filter.mp hm).1
  simp only [Multiset.mem_coe, List.mem_replicate] at hm'
  exact hm'.2

set_option maxHeartbeats 8000000 in
lemma pow_pred_identity (B n : ℕ) (hB : 2 ≤ B) (hn : 2 ≤ n) :
    B ^ (n - 1) - 1 = (B - 1) + B * (B ^ (n - 2) - 1) := by
  have hpow : B ^ (n - 1) = B * B ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    ring
  have hW : 1 ≤ B ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
  have hle : B ≤ B * B ^ (n - 2) := by
    simpa using Nat.mul_le_mul_left B hW
  rw [hpow, Nat.mul_sub_left_distrib]
  simp only [Nat.mul_one]
  omega

set_option maxHeartbeats 8000000 in
lemma sortDigits_eq_zero (B x : ℕ) (hB : 2 ≤ B) (h : sortDigits B x = 0) : x = 0 := by
  by_contra hx
  have hlt : (Nat.digits B x).count 0 < (Nat.digits B x).length := by
    apply List.count_lt_length_iff.mpr
    have hne : Nat.digits B x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx
    exact ⟨(Nat.digits B x).getLast hne, List.getLast_mem hne, Nat.getLast_digit_ne_zero B hx⟩
  have hi := (OMA.sortDigits_lt_pow_iff (B := B) hB (M := 0) (x := x)).mp (by rw [h]; exact Nat.one_pos)
  rcases hi with rfl | hi
  · exact hx rfl
  · simp only [Nat.add_zero] at hi
    omega

set_option maxHeartbeats 8000000 in
lemma one_mem_digits_of_ge_pow (B : ℕ) (hB : 2 ≤ B) :
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ, B ^ n ≤ x → x < 2 * B ^ n → 1 ∈ Nat.digits B x := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
      intro hn x hx hx2
      by_cases hn0 : n = 0
      · subst n
        have hxdiv : x / B = 1 := by
          apply Nat.div_eq_of_lt_le (k := 1) (n := B) (m := x)
          · simpa using hx
          · simpa [two_mul, pow_succ] using hx2
        rw [Nat.digits_def' hB (by omega : 0 < x), hxdiv,
          Nat.digits_of_lt B 1 (by omega) (by omega)]
        simp
      · have hn1 : 1 ≤ n := by omega
        have hdivlo : B ^ n ≤ x / B := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < B)]
          simpa [pow_succ, Nat.mul_comm] using hx
        have hdivhi : x / B < 2 * B ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B)]
          calc
            x < 2 * B ^ (n + 1) := hx2
            _ = 2 * B ^ n * B := by rw [pow_succ]; ring
        have hmem := ih hn1 (x / B) hdivlo hdivhi
        rw [Nat.digits_def' hB (by omega : 0 < x)]
        exact List.mem_cons_of_mem _ hmem

set_option maxHeartbeats 8000000 in
private lemma count_zero_add_filter_ne_zero_local (l : List ℕ) :
    l.count 0 + (l.filter (fun x => !decide (x = 0))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      by_cases ha : a = 0
      · subst a
        simp [List.count_cons]
        omega
      · simp [List.count_cons, ha]
        omega

set_option maxHeartbeats 8000000 in
lemma fixed_sum_lt_pow (B n u v : ℕ) (hB : 3 ≤ B) (hn : 1 ≤ n)
    (hu : u < B ^ n) (hv : v < B ^ n)
    (hs : sortDigits B (u + v) = B ^ (n - 1) - 1) : u + v < B ^ n := by
  by_contra h
  have hge : B ^ n ≤ u + v := by omega
  have hx2 : u + v < 2 * B ^ n := by omega
  by_cases hn1 : n = 1
  · subst n
    have hz : u + v = 0 := sortDigits_eq_zero B (u + v) (by omega) (by simpa using hs)
    have hB1 : B ^ 1 ≤ u + v := by simpa using hge
    omega
  · have hn2 : 2 ≤ n := by omega
    have hmem := one_mem_digits_of_ge_pow B (by omega) n (by omega) (u + v) hge hx2
    have hp := digit_eq_pred_of_sort_rep B n (u + v) 1 hB hn2 hs hmem (by omega)
    omega

set_option maxHeartbeats 8000000 in
lemma count_zero_digits_eq_one (B n x : ℕ) (hB : 3 ≤ B) (hn : 3 ≤ n)
    (hxlt : x < B ^ n) (hxgt : B ^ (n - 1) - 1 < x)
    (hs : sortDigits B x = B ^ (n - 1) - 1) :
    (Nat.digits B x).count 0 = 1 := by
  have hB2 : 2 ≤ B := by omega
  have hpow : 1 < B ^ (n - 1) := Nat.one_lt_pow (by omega) (by omega)
  have hwrep : B ^ (n - 1) - 1 = Nat.ofDigits B (List.replicate (n - 1) (B - 1)) :=
    rep_pred_eq B n (by omega) (by omega)
  have hdigw : Nat.digits B (B ^ (n - 1) - 1) = List.replicate (n - 1) (B - 1) := by
    rw [hwrep, OMA.T3.digits_ofDigits_replicate hB2 (by omega) (by omega) (by omega)]
  have hperm := OMA.sortDigits_digits_perm (B := B) hB2 x
  rw [hs, hdigw] at hperm
  have hB1 : B - 1 ≠ 0 := by omega
  have hperm' : Multiset.filter (fun x => x ≠ 0) (↑(Nat.digits B x) : Multiset ℕ) =
      ↑(List.replicate (n - 1) (B - 1)) := by
    rw [← hperm]
    simp [hB1]
  have hfilterlen : (List.filter (fun x => !decide (x = 0)) (Nat.digits B x)).length = n - 1 := by
    have hcard := congrArg Multiset.card hperm'
    rw [Multiset.filter_coe] at hcard
    have hp : (fun x : ℕ => decide (x ≠ 0)) = (fun x => !decide (x = 0)) := by
      funext x
      by_cases h : x = 0 <;> simp [h]
    rw [hp] at hcard
    simpa using hcard
  have hlenx : (Nat.digits B x).length ≤ n :=
    (Nat.digits_length_le_iff (by omega : 1 < B) x).2 hxlt
  have hcountlen := count_zero_add_filter_ne_zero_local (Nat.digits B x)
  have hcount_le : (Nat.digits B x).count 0 ≤ 1 := by omega
  have hcount_ne : (Nat.digits B x).count 0 ≠ 0 := by
    intro hc
    have hlen_eq : (Nat.digits B x).length = n - 1 := by omega
    have hxlt' : x < B ^ (n - 1) :=
      (Nat.digits_length_le_iff (by omega : 1 < B) x).1 (by omega)
    omega
  omega



set_option maxHeartbeats 8000000 in
lemma fixed_sum_of_low_lt (B : ℕ) (hB : 3 ≤ B) :
    ∀ n : ℕ, 1 ≤ n → ∀ u v : ℕ, u < B ^ n → v < B ^ n →
      sortDigits B u = u → sortDigits B v = v →
      u % B + v % B < B →
      sortDigits B (u + v) = B ^ (n - 1) - 1 →
      u + v = B ^ (n - 1) - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn u v hu hv hfu hfv hlow hs
      by_cases hn1 : n = 1
      · subst n
        have hz : u + v = 0 := sortDigits_eq_zero B (u + v) (by omega) (by simpa using hs)
        simpa using hz
      have hn2 : 2 ≤ n := by omega
      have hxlt : u + v < B ^ n := fixed_sum_lt_pow B n u v hB hn hu hv hs
      have htu := fixed_div_base B n u (by omega) (by omega) hu hfu
      have htv := fixed_div_base B n v (by omega) (by omega) hv hfv
      let a := u % B
      let c := v % B
      have hmod : (u + v) % B = a + c := by
        dsimp [a, c]
        calc
          (u + v) % B = (u % B + v % B) % B := Nat.add_mod _ _ _
          _ = u % B + v % B := Nat.mod_eq_of_lt hlow
      have hne : a + c ≠ 0 := by
        intro hz
        have ha0 : u % B = 0 := by dsimp [a, c] at hz; omega
        have hc0 : v % B = 0 := by dsimp [a, c] at hz; omega
        have hu0 := fixed_eq_zero_of_mod_eq_zero B n u (by omega) (by omega) hu hfu ha0
        have hv0 := fixed_eq_zero_of_mod_eq_zero B n v (by omega) (by omega) hv hfv hc0
        have hwpos : 0 < B ^ (n - 1) - 1 := by
          have hp : 1 < B ^ (n - 1) := Nat.one_lt_pow (by omega) (by omega)
          omega
        have hs0 : sortDigits B 0 = 0 := by
          have hz := OMA.sortDigits_le (B := B) (by omega : 2 ≤ B) 0
          omega
        rw [hu0, hv0] at hs
        simp only [Nat.add_zero, hs0] at hs
        omega
      have hval : a + c = B - 1 := by
        by_contra h
        have hlt : a + c < B - 1 := by omega
        have hxpos : 0 < u + v := by
          have hu' := Nat.mod_le u B
          have hv' := Nat.mod_le v B
          dsimp [a, c] at hne
          omega
        have hmem : a + c ∈ Nat.digits B (u + v) := by
          rw [Nat.digits_def' (by omega : 1 < B) hxpos, hmod]
          exact List.mem_cons_self
        have hp := digit_eq_pred_of_sort_rep B n (u + v) (a + c) hB hn2 hs hmem (by omega)
        omega
      have hsum : u + v = (B - 1) + B * (u / B + v / B) := by
        have hu' := Nat.mod_add_div u B
        have hv' := Nat.mod_add_div v B
        dsimp [a, c] at hval
        calc
          u + v = (u % B + B * (u / B)) + (v % B + B * (v / B)) := by rw [hu', hv']
          _ = (u % B + v % B) + B * (u / B + v / B) := by ring
          _ = (B - 1) + B * (u / B + v / B) := by rw [hval]
      have hcons : Nat.digits B (u + v) = (B - 1) :: Nat.digits B (u / B + v / B) := by
        rw [hsum, Nat.digits_add B (by omega) (B - 1) (u / B + v / B) (by omega)
          (Or.inl (by omega))]
      have hmax : ∀ d ∈ Nat.digits B (u / B + v / B), d ≤ B - 1 := by
        intro d hd
        have hlt := Nat.digits_lt_base (b := B) (m := u / B + v / B) (by omega : 1 < B) hd
        omega
      have hscons := sortDigits_cons_tail B (u + v) (u / B + v / B) (B - 1) (by omega) hcons (by omega) hmax
      rw [hscons, pow_pred_identity B n (by omega) hn2] at hs
      have htail_sort : sortDigits B (u / B + v / B) = B ^ (n - 2) - 1 :=
        Nat.mul_left_cancel (by omega : 0 < B) (Nat.add_left_cancel hs)
      have htail_low : (u / B) % B + (v / B) % B < B := by
        have hu1 := fixed_mod_div_le B n u (by omega) hn2 hu hfu
        have hv1 := fixed_mod_div_le B n v (by omega) hn2 hv hfv
        omega
      have htail_sort' : sortDigits B (u / B + v / B) = B ^ (n - 1 - 1) - 1 := by
        simpa [show n - 1 - 1 = n - 2 by omega] using htail_sort
      have htail := ih (n - 1) (by omega) (by omega) (u / B) (v / B)
        htu.2.1 htv.2.1 htu.1 htv.1 htail_low htail_sort'
      rw [hsum, htail, show n - 1 - 1 = n - 2 by omega]
      exact (pow_pred_identity B n (by omega) hn2).symm


set_option maxHeartbeats 8000000 in
lemma fixed_add_rep (B n u v : ℕ) (hB : 3 ≤ B) (hn : 3 ≤ n)
    (hu : u < B ^ n) (hv : v < B ^ n)
    (hfu : sortDigits B u = u) (hfv : sortDigits B v = v)
    (hs : sortDigits B (u + v) = B ^ (n - 1) - 1) :
    u + v = B ^ (n - 1) - 1 := by
  have hn1 : 1 ≤ n := by omega
  have hxlt : u + v < B ^ n := fixed_sum_lt_pow B n u v hB hn1 hu hv hs
  by_cases hlow : u % B + v % B < B
  · exact fixed_sum_of_low_lt B hB n hn1 u v hu hv hfu hfv hlow hs
  by_cases heq : u % B + v % B = B
  · have hxpos : 0 < u + v := by
      have hu' := Nat.mod_le u B
      have hv' := Nat.mod_le v B
      omega
    have hxmod0 : (u + v) % B = 0 := by
      calc
        (u + v) % B = (u % B + v % B) % B := Nat.add_mod _ _ _
        _ = B % B := by rw [heq]
        _ = 0 := Nat.mod_self B
    have hwm : (B ^ (n - 1) - 1) % B = B - 1 := by
      have hW : B ^ (n - 1) % B = 0 := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_mod_left]
      have hW1 : 1 ≤ B ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
      have hmod := Nat.add_mod (B ^ (n - 1) - 1) 1 B
      rw [Nat.sub_add_cancel hW1, hW, Nat.mod_eq_of_lt (by omega : 1 < B)] at hmod
      have hwlt := Nat.mod_lt (B ^ (n - 1) - 1) (by omega : 0 < B)
      by_cases h : (B ^ (n - 1) - 1) % B = B - 1
      · exact h
      · have hle : (B ^ (n - 1) - 1) % B + 1 < B := by omega
        rw [Nat.mod_eq_of_lt hle] at hmod
        omega
    have hxgt : B ^ (n - 1) - 1 < u + v := by
      have hle := OMA.sortDigits_le (B := B) (by omega : 2 ≤ B) (u + v)
      rw [hs] at hle
      have hne : u + v ≠ B ^ (n - 1) - 1 := by
        intro h
        have hmod := congrArg (fun t => t % B) h
        rw [hxmod0, hwm] at hmod
        omega
      omega
    have hcount := count_zero_digits_eq_one B n (u + v) hB hn hxlt hxgt hs
    have hxB2 : B ^ 2 ≤ u + v := by
      have hpow : B ^ 2 ≤ B ^ (n - 1) := Nat.pow_le_pow_right (by omega : 0 < B) (by omega)
      omega
    have hdivpos : 0 < (u + v) / B := Nat.div_pos (by
      have hpow : B ^ 1 ≤ B ^ (n - 1) := Nat.pow_le_pow_right (by omega : 0 < B) (by omega)
      simp only [Nat.pow_one] at hpow
      omega) (by omega)
    have hdig : Nat.digits B (u + v) = 0 :: Nat.digits B ((u + v) / B) := by
      rw [Nat.digits_def' (by omega : 1 < B) hxpos, hxmod0]
    have htailcount : (Nat.digits B ((u + v) / B)).count 0 = 0 := by
      rw [hdig] at hcount
      simpa using hcount
    have hnz_tail : ∀ d ∈ Nat.digits B ((u + v) / B), d ≠ 0 := by
      intro d hd hz
      subst d
      exact (List.count_eq_zero.mp htailcount) hd
    have hmem1 : ((u + v) / B) % B ∈ Nat.digits B ((u + v) / B) := by
      rw [Nat.digits_def' (by omega : 1 < B) hdivpos]
      exact List.mem_cons_self
    have hd1x : ((u + v) / B) % B = B - 1 := by
      apply digit_eq_pred_of_sort_rep B n (u + v) _ hB (by omega) hs
      · rw [hdig]
        exact List.mem_cons_of_mem _ hmem1
      · exact hnz_tail _ hmem1
    have hdiv2pos : 0 < (u + v) / B / B := by
      apply Nat.div_pos _ (by omega)
      exact (Nat.le_div_iff_mul_le (by omega : 0 < B)).2 (by simpa [pow_two] using hxB2)
    have hmem2 : ((u + v) / B / B) % B ∈ Nat.digits B ((u + v) / B) := by
      rw [Nat.digits_def' (by omega : 1 < B) hdivpos]
      apply List.mem_cons_of_mem
      rw [Nat.digits_def' (by omega : 1 < B) hdiv2pos]
      exact List.mem_cons_self
    have hd2x : ((u + v) / B / B) % B = B - 1 := by
      apply digit_eq_pred_of_sort_rep B n (u + v) _ hB (by omega) hs
      · rw [hdig]
        exact List.mem_cons_of_mem _ hmem2
      · exact hnz_tail _ hmem2
    let a := u % B
    let c := v % B
    let a1 := (u / B) % B
    let c1 := (v / B) % B
    let S := (u / B / B) + (v / B / B)
    have hY : (u + v) / B = (a1 + c1 + 1) + B * S := by
      have hu0 := Nat.mod_add_div u B
      have hv0 := Nat.mod_add_div v B
      have hu1 := Nat.mod_add_div (u / B) B
      have hv1 := Nat.mod_add_div (v / B) B
      have hxe : u + v = B * ((u / B + v / B) + 1) := by
        calc
          u + v = (a + B * (u / B)) + (c + B * (v / B)) := by rw [hu0, hv0]
          _ = (a + c) + B * (u / B + v / B) := by ring
          _ = B * ((u / B + v / B) + 1) := by rw [heq]; ring
      rw [hxe, Nat.mul_div_cancel_left _ (by omega : 0 < B)]
      dsimp [a1, c1, S]
      calc
        u / B + v / B + 1 = ((u / B) % B + B * (u / B / B)) +
            ((v / B) % B + B * (v / B / B)) + 1 := by rw [hu1, hv1]
        _ = ((u / B) % B + (v / B) % B + 1) + B * (u / B / B + v / B / B) := by ring
    have hd1' : (a1 + c1 + 1) % B = B - 1 := by
      rw [hY, Nat.add_mul_mod_self_left] at hd1x
      exact hd1x
    have ha1c1_le : a1 + c1 ≤ B := by
      have ha1 : a1 ≤ a := fixed_mod_div_le B n u (by omega) (by omega) hu hfu
      have hc1 : c1 ≤ c := fixed_mod_div_le B n v (by omega) (by omega) hv hfv
      omega
    have ha1c1 : a1 + c1 = B - 2 := by
      by_cases hlt : a1 + c1 + 1 < B
      · rw [Nat.mod_eq_of_lt hlt] at hd1'
        omega
      by_cases heq' : a1 + c1 + 1 = B
      · rw [heq', Nat.mod_self] at hd1'
        omega
      · have heq2 : a1 + c1 + 1 = B + 1 := by omega
        have hmodB1 : (B + 1) % B = 1 := by
          rw [Nat.add_mod, Nat.mod_self]
          simp [Nat.mod_eq_of_lt (by omega : 1 < B)]
        rw [heq2, hmodB1] at hd1'
        omega
    have hthird_le : (u / B / B) % B + (v / B / B) % B ≤ B - 2 := by
      have htu := fixed_div_base B n u (by omega) (by omega) hu hfu
      have htv := fixed_div_base B n v (by omega) (by omega) hv hfv
      have ha2 : (u / B / B) % B ≤ a1 :=
        fixed_mod_div_le B (n - 1) (u / B) (by omega) (by omega) htu.2.1 htu.1
      have hc2 : (v / B / B) % B ≤ c1 :=
        fixed_mod_div_le B (n - 1) (v / B) (by omega) (by omega) htv.2.1 htv.1
      omega
    have hdiv2expr : (u + v) / B / B = S := by
      rw [hY]
      have hsum_eq : a1 + c1 + 1 = B - 1 := by omega
      rw [hsum_eq]
      rw [show B - 1 + B * S = B * S + (B - 1) by ring,
        Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt (by omega : B - 1 < B)]
      simp
    have hd2' : S % B = B - 1 := by
      rw [← hdiv2expr]
      exact hd2x
    have hSmod : S % B = (u / B / B) % B + (v / B / B) % B := by
      dsimp [S]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : (u / B / B) % B + (v / B / B) % B < B)]
    omega
  · have hgt : B < u % B + v % B := by omega
    have hmod : (u + v) % B = u % B + v % B - B := by
      calc
        (u + v) % B = (u % B + v % B) % B := Nat.add_mod _ _ _
        _ = (u % B + v % B - B) % B := Nat.mod_eq_sub_mod (by omega)
        _ = u % B + v % B - B := by
          apply Nat.mod_eq_of_lt
          have hu' := Nat.mod_lt u (by omega : 0 < B)
          have hv' := Nat.mod_lt v (by omega : 0 < B)
          omega
    have hxpos : 0 < u + v := by
      have hu' := Nat.mod_le u B
      have hv' := Nat.mod_le v B
      omega
    have hmem : u % B + v % B - B ∈ Nat.digits B (u + v) := by
      rw [Nat.digits_def' (by omega : 1 < B) hxpos, hmod]
      exact List.mem_cons_self
    have hp := digit_eq_pred_of_sort_rep B n (u + v) (u % B + v % B - B) hB (by omega) hs hmem (by omega)
    have hu' := Nat.mod_lt u (by omega : 0 < B)
    have hv' := Nat.mod_lt v (by omega : 0 < B)
    omega

end OMA

/-! ===== inlined from H1_top_lemmas.lean ===== -/


namespace OMA.T3

open OMA.S_oeis_a237671


set_option maxHeartbeats 8000000 in
lemma digits_qR_sub_one (B t q : ℕ) (hB : 2 ≤ B) (ht : 1 ≤ t) (hq : 1 ≤ q)
    (hqB : q < B) (hedge : ¬ (q = 1 ∧ t = 1)) :
    Nat.digits B (q * Nat.ofDigits B (List.replicate t 1) - 1) =
      (q - 1) :: List.replicate (t - 1) q := by
  cases t with
  | zero => omega
  | succ s =>
    cases s with
    | zero =>
        have hq1 : q ≠ 1 := by
          intro h
          exact hedge ⟨h, rfl⟩
        have hdig : Nat.digits B (q - 1) = [q - 1] :=
          Nat.digits_of_lt B (q - 1) (by omega) (by omega)
        simpa [Nat.ofDigits] using hdig
    | succ s =>
        have hpos : 0 < q * Nat.ofDigits B (List.replicate (s + 1) 1) :=
          Nat.mul_pos (by omega) (rep_one_pos B (s + 1) (by omega) (by omega))
        have hexpr : q * Nat.ofDigits B (List.replicate (s + 1 + 1) 1) - 1 =
            (q - 1) + B * (q * Nat.ofDigits B (List.replicate (s + 1) 1)) := by
          rw [rep_succ_front]
          simp only [Nat.mul_add, Nat.mul_one]
          rw [show B * (q * Nat.ofDigits B (List.replicate (s + 1) 1)) =
            q * (B * Nat.ofDigits B (List.replicate (s + 1) 1)) by
              simp [Nat.mul_comm, Nat.mul_left_comm]]
          omega
        rw [hexpr, Nat.digits_add B (by omega) _ _ (by omega) (Or.inr (by omega))]
        have hq0 : 0 < q := by omega
        have hdig : Nat.digits B (q * Nat.ofDigits B (List.replicate (s + 1) 1)) =
            List.replicate (s + 1) q := by
          rw [← ofDigits_replicate, digits_ofDigits_replicate hB (by omega) hq0 hqB]
        rw [hdig]
        simp

set_option maxHeartbeats 8000000 in
lemma w_q_nonfixed (B n q : ℕ) (hB : 3 ≤ B) (hn : 3 ≤ n) (hq : 1 ≤ q)
    (hqB : q + 1 < B) :
    sortDigits B (q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1) ≠
      q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1 := by
  set t := n - 2 with htdef
  have ht : 1 ≤ t := by omega
  have hRn : Nat.ofDigits B (List.replicate n 1) =
      Nat.ofDigits B (List.replicate t 1) + B ^ t + B ^ (t + 1) := by
    calc
      Nat.ofDigits B (List.replicate n 1) =
          Nat.ofDigits B (List.replicate (t + 1 + 1) 1) := by congr 2 <;> omega
      _ = Nat.ofDigits B (List.replicate (t + 1) 1) + B ^ (t + 1) := rep_succ_back _ _
      _ = Nat.ofDigits B (List.replicate t 1) + B ^ t + B ^ (t + 1) := by
        rw [rep_succ_back]
  have hadd : q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) =
      q * Nat.ofDigits B (List.replicate t 1) +
        B ^ t * (q + B * (q + 1)) := by
    rw [hRn, show n - 1 = t + 1 by omega, pow_succ]
    ring
  have hweq : q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1 =
      (q * Nat.ofDigits B (List.replicate t 1) - 1) +
        B ^ t * (q + B * (q + 1)) := by
    have hpos : 0 < q * Nat.ofDigits B (List.replicate t 1) :=
      Nat.mul_pos (by omega) (rep_one_pos B t (by omega) ht)
    omega
  have hqB' : q < B := by omega
  have hlt : q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1 < B ^ n := by
    have h1q : (q + 1) * Nat.ofDigits B (List.replicate n 1) < B ^ n := by
      rw [← ofDigits_replicate]
      exact rep_lt_pow (B := B) (n := n) (d := q + 1) (by omega) hqB
    have hpow0 := rep_succ_back B (n - 1)
    have heq : n - 1 + 1 = n := by omega
    rw [heq] at hpow0
    have hpow : B ^ (n - 1) ≤ Nat.ofDigits B (List.replicate n 1) := by
      rw [hpow0]
      omega
    have h3 : 0 < q * Nat.ofDigits B (List.replicate n 1) :=
      Nat.mul_pos (by omega) (rep_one_pos B n (by omega) (by omega))
    rw [Nat.add_mul, one_mul] at h1q
    omega
  intro hfix
  have hp := OMA.word_nonincr (B := B) (n := n)
    (x := q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1)
    (by omega) hfix hlt
  by_cases hedge : q = 1 ∧ t = 1
  · have hn3 : n = 3 := by omega
    have hdig : Nat.digits B
        (q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1) = [0, 1, 2] := by
      have h2B : 2 < B := by omega
      have he : q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1 =
          0 + B * (1 + B * 2) := by
        rw [hn3]
        simp only [hedge.1, one_mul]
        rw [show Nat.ofDigits B (List.replicate 3 1) =
          1 + B + B ^ 2 by
            rw [rep_succ_back, rep_succ_back]
            simp [pow_succ]]
        have hB0 : 0 < B ^ 2 := by positivity
        norm_num only [Nat.reduceSub, Nat.reduceAdd]
        ring_nf
        omega
      rw [he, Nat.digits_add B (by omega) 0 _ (by omega) (Or.inr (by omega)),
        Nat.digits_add B (by omega) 1 2 (by omega) (Or.inr (by omega)),
        Nat.digits_of_lt B 2 (by omega) h2B]
    have hlen3 : (Nat.digits B
        (q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1)).length = 3 := by
      rw [hdig]
      rfl
    have hda : Nat.digitsAppend B n
        (q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1) =
        Nat.digits B (q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1) := by
      simp only [Nat.digitsAppend, hdig, List.length_cons, List.length_nil]
      rw [hn3]
      rfl
    rw [hda, hdig] at hp
    have h01 := (List.pairwise_cons.mp hp).1 1 (by simp)
    simp at h01
  · have hlow : Nat.digits B (q * Nat.ofDigits B (List.replicate t 1) - 1) =
        (q - 1) :: List.replicate (t - 1) q :=
      digits_qR_sub_one B t q (by omega) ht hq hqB' hedge
    have hlen : (Nat.digits B (q * Nat.ofDigits B (List.replicate t 1) - 1)).length = t := by
      rw [hlow]
      simp only [List.length_cons, List.length_replicate]
      omega
    have hhigh : Nat.digits B (q + B * (q + 1)) = [q, q + 1] := by
      rw [Nat.digits_add B (by omega) q (q + 1) hqB' (Or.inr (by omega)),
        Nat.digits_of_lt B (q + 1) (by omega) hqB]
    have hdig : Nat.digits B
        (q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1) =
        ((q - 1) :: List.replicate (t - 1) q) ++ [q, q + 1] := by
      rw [hweq]
      have happ := Nat.digits_append_digits (b := B)
        (m := q + B * (q + 1)) (n := q * Nat.ofDigits B (List.replicate t 1) - 1)
        (by omega : 0 < B)
      rw [hlen] at happ
      rw [← happ, hlow, hhigh]
    have hlenw : (Nat.digits B
        (q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1)).length = n := by
      rw [hdig]
      simp only [List.length_append, List.length_cons, List.length_replicate,
        List.length_nil]
      omega
    have hda : Nat.digitsAppend B n
        (q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1) =
        Nat.digits B (q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1) := by
      simp [Nat.digitsAppend, hlenw]
    rw [hda, hdig] at hp
    have hcross := (List.pairwise_append.mp hp).2.2 (q - 1) (by simp) q (by simp)
    have hcross' : q ≤ q - 1 := hcross
    omega

set_option maxHeartbeats 8000000 in
lemma pred_mul_rep (B n : ℕ) (hB : 2 ≤ B) :
    (B - 1) * Nat.ofDigits B (List.replicate n 1) + 1 = B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [rep_succ_front, pow_succ]
      calc
        (B - 1) * (1 + B * Nat.ofDigits B (List.replicate n 1)) + 1 =
            B * ((B - 1) * Nat.ofDigits B (List.replicate n 1) + 1) := by
          simp only [Nat.mul_add, Nat.mul_one]
          have hcomm : (B - 1) * (B * Nat.ofDigits B (List.replicate n 1)) =
              B * ((B - 1) * Nat.ofDigits B (List.replicate n 1)) := by ring
          rw [hcomm]
          have hB1 : B - 1 + 1 = B := by omega
          generalize B * ((B - 1) * Nat.ofDigits B (List.replicate n 1)) = X
          omega
        _ = B * B ^ n := by rw [ih]
        _ = B ^ n * B := Nat.mul_comm _ _

set_option maxHeartbeats 8000000 in
lemma pred_mul_pow_nonfixed (B n : ℕ) (hB : 2 ≤ B) (hn : 2 ≤ n) :
    sortDigits B ((B - 1) * B ^ (n - 1)) ≠ (B - 1) * B ^ (n - 1) := by
  have hBpos : 0 < B := by omega
  have hpow : 0 < B ^ (n - 1) := pow_pos hBpos _
  have hlt : (B - 1) * B ^ (n - 1) < B ^ n := by
    have hmul : (B - 1) * B ^ (n - 1) < B * B ^ (n - 1) :=
      (Nat.mul_lt_mul_right hpow).2 (by omega)
    calc
      (B - 1) * B ^ (n - 1) < B * B ^ (n - 1) := hmul
      _ = B ^ n := by
        rw [Nat.mul_comm, ← pow_succ]
        congr 1
        omega
  have hdig : Nat.digits B ((B - 1) * B ^ (n - 1)) =
      List.replicate (n - 1) 0 ++ [B - 1] := by
    rw [Nat.mul_comm, Nat.digits_base_pow_mul hB (by omega : 0 < B - 1),
      Nat.digits_of_lt B (B - 1) (by omega) (by omega)]
  intro hfix
  have hp := OMA.word_nonincr (B := B) (n := n)
    (x := (B - 1) * B ^ (n - 1)) hB hfix hlt
  rw [Nat.digitsAppend, hdig] at hp
  have hp1 := (List.pairwise_append.mp hp).1
  have hcross := (List.pairwise_append.mp hp1).2.2
  have hn1 : n - 1 ≠ 0 := by omega
  have hzmem : (0 : ℕ) ∈ List.replicate (n - 1) 0 := by
    simp [List.mem_replicate, hn1]
  have h := hcross 0 hzmem (B - 1) (by simp)
  omega

                                                                          
                                                                           
set_option maxHeartbeats 8000000 in
lemma overflow_top_residual_closed (B n k d : ℕ) (hB : 3 ≤ B) (hn : 3 ≤ n)
    (hk : 4 ≤ k) (hd : 0 < d) (hdB : d < B)
    (hpre : ∀ j ≤ k + 1, b B j < B ^ n)
    (hx : b B k = Nat.ofDigits B (List.replicate n d))
    (hy : b B (k + 1) = Nat.ofDigits B (List.replicate n 1))
    (hov : Nat.ofDigits B (List.replicate n d) + b B (k - 1) + B ^ (n - 1) =
      Nat.ofDigits B (List.replicate (n + 1) 1)) : False := by
  have hB2 : 2 ≤ B := by omega
  have hBpos : 0 < B := by omega
  let z := b B (k - 1)
  let w := b B (k - 2)
  have hzpre : z < B ^ n := hpre (k - 1) (by omega)
  have hwpre : w < B ^ n := hpre (k - 2) (by omega)
  have hzfix : sortDigits B z = z := OMA.b_fixed hB2 (k - 1)
  have hwfix : sortDigits B w = w := OMA.b_fixed hB2 (k - 2)
  have hzover : z + B ^ (n - 1) =
      (B - d) * Nat.ofDigits B (List.replicate n 1) + 1 := by
    have hdrep : Nat.ofDigits B (List.replicate n d) =
        d * Nat.ofDigits B (List.replicate n 1) := ofDigits_replicate B n d
    have hone : Nat.ofDigits B (List.replicate (n + 1) 1) =
        1 + B * Nat.ofDigits B (List.replicate n 1) := rep_succ_front B n
    rw [hdrep, hone] at hov
    have hsplit : d * Nat.ofDigits B (List.replicate n 1) +
        (B - d) * Nat.ofDigits B (List.replicate n 1) =
        B * Nat.ofDigits B (List.replicate n 1) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    generalize d * Nat.ofDigits B (List.replicate n 1) = X at hov hsplit
    generalize (B - d) * Nat.ofDigits B (List.replicate n 1) = Y at hsplit ⊢
    generalize B * Nat.ofDigits B (List.replicate n 1) = W at hov hsplit
    dsimp [z]
    omega
  have hAR : (B - d) * Nat.ofDigits B (List.replicate n 1) < B ^ n := by
    rw [← ofDigits_replicate]
    exact rep_lt_pow (B := B) (n := n) (d := B - d) hB2 (by omega)
  have hzlt : z < B ^ n := by
    have hpow : 0 < B ^ (n - 1) := pow_pos hBpos _
    generalize (B - d) * Nat.ofDigits B (List.replicate n 1) = X at hAR hzover
    omega
  by_cases hd1 : d = 1
  · have hzexpr : z = (B - 1) * B ^ (n - 1) := by
      have hid := pred_mul_rep B n hB2
      have hz' : z + B ^ (n - 1) = B ^ n := by
        rw [← hid]
        rw [hd1] at hzover
        simpa using hzover
      have hpoweq : (B - 1) * B ^ (n - 1) + B ^ (n - 1) = B ^ n := by
        calc
          (B - 1) * B ^ (n - 1) + B ^ (n - 1) = B * B ^ (n - 1) := by
            have hB1 : B - 1 + 1 = B := by omega
            calc
              (B - 1) * B ^ (n - 1) + B ^ (n - 1) =
                  ((B - 1) + 1) * B ^ (n - 1) := by ring
              _ = B * B ^ (n - 1) := by rw [hB1]
          _ = B ^ n := by
            rw [Nat.mul_comm, ← pow_succ]
            congr 1
            omega
      have hpow : 0 < B ^ (n - 1) := pow_pos hBpos _
      omega
    have hnon := pred_mul_pow_nonfixed B n hB2 (by omega)
    rw [← hzexpr] at hnon
    exact hnon hzfix
  · have hd2 : 2 ≤ d := by omega
    have hrec : b B k = sortDigits B (z + w) := by
      have h := show b B ((k - 2) + 2) =
          sortDigits B (b B ((k - 2) + 1) + b B (k - 2)) from rfl
      rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h
      exact h
    have hsort : sortDigits B (z + w) = Nat.ofDigits B (List.replicate n d) := by
      rw [← hrec]
      exact hx
    have hsum : z + w < 2 * B ^ n := by omega
    have hwz : w + z = d * Nat.ofDigits B (List.replicate n 1) := by
      rcases sortDigits_rep_cases hB2 (by omega) hd hdB hsum hsort with hsmall | hover
      · rw [ofDigits_replicate] at hsmall
        omega
      · rcases hover with ⟨hd1', _⟩
        omega
    have hwid : w + 1 + B * Nat.ofDigits B (List.replicate n 1) =
        2 * d * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) := by
      have hsplit : d * Nat.ofDigits B (List.replicate n 1) +
          (B - d) * Nat.ofDigits B (List.replicate n 1) =
          B * Nat.ofDigits B (List.replicate n 1) := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have hzover' := hzover
      have hwz' := hwz
      have htwo : 2 * d * Nat.ofDigits B (List.replicate n 1) =
          2 * (d * Nat.ofDigits B (List.replicate n 1)) := by ring
      rw [htwo]
      generalize d * Nat.ofDigits B (List.replicate n 1) = X at hwz' hsplit
      generalize (B - d) * Nat.ofDigits B (List.replicate n 1) = Y at hzover' hsplit
      generalize B * Nat.ofDigits B (List.replicate n 1) = W at hsplit ⊢
      omega
    let q := 2 * d - B
    by_cases hdl : 2 * d < B
    · have hfac : 0 < B - 2 * d := by omega
      have hRgt : B ^ (n - 1) < Nat.ofDigits B (List.replicate n 1) := by
        have hrec := rep_succ_back B (n - 1)
        have heq : n - 1 + 1 = n := by omega
        rw [heq] at hrec
        have hpos := rep_one_pos B (n - 1) hBpos (by omega)
        rw [hrec]
        omega
      have hmul : Nat.ofDigits B (List.replicate n 1) ≤
          (B - 2 * d) * Nat.ofDigits B (List.replicate n 1) := by
        calc
          Nat.ofDigits B (List.replicate n 1) =
              1 * Nat.ofDigits B (List.replicate n 1) := by simp
          _ ≤ (B - 2 * d) * Nat.ofDigits B (List.replicate n 1) :=
            Nat.mul_le_mul_right _ (by omega)
      have hsplit2 : (B - 2 * d) * Nat.ofDigits B (List.replicate n 1) +
          2 * d * Nat.ofDigits B (List.replicate n 1) =
          B * Nat.ofDigits B (List.replicate n 1) := by
        rw [← Nat.add_mul]
        congr 1
        omega
      generalize B * Nat.ofDigits B (List.replicate n 1) = X at hwid hsplit2
      generalize 2 * d * Nat.ofDigits B (List.replicate n 1) = Y at hwid hsplit2
      generalize (B - 2 * d) * Nat.ofDigits B (List.replicate n 1) = Z at hsplit2 hmul
      generalize Nat.ofDigits B (List.replicate n 1) = W at hmul hRgt
      have hpow : 0 < B ^ (n - 1) := pow_pos hBpos _
      omega
    · by_cases hdB : 2 * d = B
      · have hurec : sortDigits B (b B (k - 4) + b B (k - 3)) = w := by
          have h := show b B ((k - 4) + 2) =
              sortDigits B (b B ((k - 4) + 1) + b B (k - 4)) from rfl
          rw [show k - 4 + 2 = k - 2 by omega,
            show k - 4 + 1 = k - 3 by omega] at h
          simpa [w, Nat.add_comm] using h.symm
        have hvrec : sortDigits B (b B (k - 3) + b B (k - 2)) = z := by
          have h := show b B ((k - 3) + 2) =
              sortDigits B (b B ((k - 3) + 1) + b B (k - 3)) from rfl
          rw [show k - 3 + 2 = k - 1 by omega,
            show k - 3 + 1 = k - 2 by omega] at h
          simpa [z, Nat.add_comm] using h.symm
        have hpre4 : b B (k - 4) < B ^ n := hpre (k - 4) (by omega)
        have hpre3 : b B (k - 3) < B ^ n := hpre (k - 3) (by omega)
        have hfix4 : sortDigits B (b B (k - 4)) = b B (k - 4) :=
          OMA.b_fixed hB2 (k - 4)
        have hfix3 : sortDigits B (b B (k - 3)) = b B (k - 3) :=
          OMA.b_fixed hB2 (k - 3)
        have hw0 : w = B ^ (n - 1) - 1 := by
          have hP : 0 < B ^ (n - 1) := pow_pos hBpos _
          have hwid' := hwid
          rw [hdB] at hwid'
          omega
        by_cases hB4 : B = 4
        · rw [hB4] at hx hy
          exact OMA.no_consecutive_four_t3 n hn k d 1 (by omega) (by omega)
            (by omega) (by omega) hx hy
        · have hd3 : 3 ≤ d := by omega
          have hR : Nat.ofDigits B (List.replicate n 1) =
              B ^ (n - 1) + Nat.ofDigits B (List.replicate (n - 1) 1) := by
            have h := rep_succ_back B (n - 1)
            rw [show n - 1 + 1 = n by omega] at h
            simpa [Nat.add_comm] using h
          have hBd : B - d = d := by omega
          have hzexpr : z = (d - 1) * B ^ (n - 1) +
              d * Nat.ofDigits B (List.replicate (n - 1) 1) + 1 := by
            have hz' := hzover
            rw [hBd, hR, Nat.mul_add] at hz'
            have hdm : (d - 1) * B ^ (n - 1) + B ^ (n - 1) = d * B ^ (n - 1) := by
              calc
                (d - 1) * B ^ (n - 1) + B ^ (n - 1) = (d - 1) * B ^ (n - 1) + 1 * B ^ (n - 1) := by rw [Nat.one_mul]
                _ = ((d - 1) + 1) * B ^ (n - 1) := by rw [Nat.add_mul]
                _ = d * B ^ (n - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
            omega
          have hdelta : B ^ (n - 1) ≤ (d - 2) * B ^ (n - 1) +
              d * Nat.ofDigits B (List.replicate (n - 1) 1) + 2 := by
            have hmul : B ^ (n - 1) ≤ (d - 2) * B ^ (n - 1) := by
              calc
                B ^ (n - 1) = 1 * B ^ (n - 1) := by simp
                _ ≤ (d - 2) * B ^ (n - 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          have hzw : z = w + ((d - 2) * B ^ (n - 1) +
              d * Nat.ofDigits B (List.replicate (n - 1) 1) + 2) := by
            have hP : 1 ≤ B ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
            have hdm : (d - 1) * B ^ (n - 1) = (d - 2) * B ^ (n - 1) + B ^ (n - 1) := by
              rw [show d - 1 = (d - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
            rw [hzexpr, hw0, hdm]
            omega
          have hzle : z ≤ b B (k - 3) + w := by
            have hle := OMA.sortDigits_le (B := B) hB2 (b B (k - 3) + b B (k - 2))
            rw [hvrec] at hle
            exact hle
          have hurec' : sortDigits B (b B (k - 4) + b B (k - 3)) = B ^ (n - 1) - 1 := by
            rw [← hw0]
            exact hurec
          have hsum : b B (k - 4) + b B (k - 3) = B ^ (n - 1) - 1 :=
            OMA.fixed_add_rep B n _ _ hB hn hpre4 hpre3 hfix4 hfix3 hurec'
          have hv_ge : B ^ (n - 1) ≤ b B (k - 3) := by
            rw [hzw] at hzle
            omega
          have hP : 0 < B ^ (n - 1) := pow_pos hBpos _
          omega
      · have hdg : B < 2 * d := by omega
        have hqpos : 0 < q := by dsimp [q]; omega
        have hqB : q + 1 < B := by dsimp [q]; omega
        have hwexpr : w = q * Nat.ofDigits B (List.replicate n 1) + B ^ (n - 1) - 1 := by
          have hsplitq : B * Nat.ofDigits B (List.replicate n 1) +
              q * Nat.ofDigits B (List.replicate n 1) =
              2 * d * Nat.ofDigits B (List.replicate n 1) := by
            rw [← Nat.add_mul]
            congr 1
            dsimp [q]
            omega
          have hqRpos : 0 < q * Nat.ofDigits B (List.replicate n 1) :=
            Nat.mul_pos hqpos (rep_one_pos B n hBpos (by omega))
          generalize B * Nat.ofDigits B (List.replicate n 1) = X at hwid hsplitq
          generalize q * Nat.ofDigits B (List.replicate n 1) = Y at hsplitq hqRpos ⊢
          generalize 2 * d * Nat.ofDigits B (List.replicate n 1) = Z at hwid hsplitq
          omega
        have hwnon := w_q_nonfixed B n q hB hn hqpos hqB
        rw [← hwexpr] at hwnon
        exact hwnon hwfix

end OMA.T3

/-! ===== inlined from H1_middle_lemmas.lean ===== -/


namespace OMA.T3

open OMA.S_oeis_a237671


                                                                    
                                                                               
set_option maxHeartbeats 8000000 in
lemma overflow_middle_residual_closed (B n j d z : ℕ) (hB : 3 ≤ B) (hn : 3 ≤ n)
    (hd : 0 < d) (hdB : d < B) (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hz : z + B ^ j = (B - d) * Nat.ofDigits B (List.replicate n 1) + 1) :
    sortDigits B z ≠ z := by
  have hB2 : 2 ≤ B := by omega
  have hBpos : 0 < B := by omega
  by_cases hd1 : d = 1
  · subst d
    let C := (B - 1) * Nat.ofDigits B (List.replicate (n - j) 1)
    have hnj : 2 ≤ n - j := by omega
    have hCpos : 0 < C := by
      dsimp [C]
      exact Nat.mul_pos (by omega) (rep_one_pos B (n - j) (by omega) (by omega))
    have hsplitR : Nat.ofDigits B (List.replicate n 1) =
        Nat.ofDigits B (List.replicate j 1) +
          B ^ j * Nat.ofDigits B (List.replicate (n - j) 1) := by
      calc
        Nat.ofDigits B (List.replicate n 1) =
            Nat.ofDigits B (List.replicate (j + (n - j)) 1) := by congr 2 <;> omega
        _ = _ := rep_add B j (n - j)
    have hzexpr : z = B ^ j * C := by
      have hz' : z + B ^ j = B ^ j + B ^ j * C := by
        calc
          z + B ^ j = (B - 1) * Nat.ofDigits B (List.replicate n 1) + 1 := hz
          _ = (B - 1) * (Nat.ofDigits B (List.replicate j 1) +
                B ^ j * Nat.ofDigits B (List.replicate (n - j) 1)) + 1 := by
              rw [← hsplitR]
          _ = ((B - 1) * Nat.ofDigits B (List.replicate j 1) + 1) + B ^ j * C := by
              dsimp [C]
              ring
          _ = B ^ j + B ^ j * C := by rw [pred_mul_rep B j hB2]
      omega
    have hAR : (B - 1) * Nat.ofDigits B (List.replicate n 1) < B ^ n := by
      rw [← ofDigits_replicate]
      exact rep_lt_pow (B := B) (n := n) (d := B - 1) hB2 (by omega)
    have hzlt : z < B ^ n := by
      have hpowj : 0 < B ^ j := pow_pos hBpos j
      generalize (B - 1) * Nat.ofDigits B (List.replicate n 1) = X at hAR hz
      omega
    have hdig : Nat.digits B z =
        List.replicate j 0 ++ Nat.digits B C := by
      rw [hzexpr, Nat.digits_base_pow_mul hB2 hCpos]
    intro hfix
    have hp := OMA.word_nonincr (B := B) (n := n) (x := z) hB2 hfix hzlt
    rw [Nat.digitsAppend, hdig] at hp
    have hp1 := (List.pairwise_append.mp hp).1
    have hcross := (List.pairwise_append.mp hp1).2.2
    have hj0 : j ≠ 0 := by omega
    have hzmem : (0 : ℕ) ∈ List.replicate j 0 := by
      simp [List.mem_replicate, hj0]
    have hall : ∀ a ∈ Nat.digits B C, a = 0 := by
      intro a ha
      have h := hcross 0 hzmem a ha
      exact Nat.eq_zero_of_le_zero h
    have hlist : Nat.digits B C = List.replicate (Nat.digits B C).length 0 :=
      List.eq_replicate_length.mpr hall
    have hC0 : Nat.ofDigits B (Nat.digits B C) = 0 := by
      rw [hlist]
      simp
    rw [Nat.ofDigits_digits] at hC0
    omega
  · let A := B - d
    let m := n - j - 2
    let R := fun t => Nat.ofDigits B (List.replicate t 1)
    let low := A * R j + 1
    let H := A - 1 + B * A + B ^ 2 * (A * R m)
    have hA : 1 ≤ A := by dsimp [A]; omega
    have hA2 : A + 1 ≤ B - 1 := by dsimp [A]; omega
    have hAB : A < B := by dsimp [A]; omega
    have hnm : j + 2 + m = n := by dsimp [m]; omega
    have hR : R n = R j + B ^ j + B ^ (j + 1) + B ^ (j + 2) * R m := by
      calc
        R n = R (j + 2 + m) := by dsimp [R]; congr 2 <;> omega
        _ = R (j + 2) + B ^ (j + 2) * R m := rep_add B (j + 2) m
        _ = R j + B ^ j + B ^ (j + 1) + B ^ (j + 2) * R m := by
          dsimp [R]
          rw [rep_succ_back, rep_succ_back]
    have hA1 : A - 1 + 1 = A := by omega
    have hzexpr : z = low + B ^ j * H := by
      have heq : low + B ^ j * H + B ^ j = A * R n + 1 := by
        calc
          low + B ^ j * H + B ^ j =
              A * R j + 1 + B ^ j * ((A - 1) + 1) +
                B ^ j * (B * A + B ^ 2 * (A * R m)) := by
            dsimp [low, H]
            ring
          _ = A * R j + 1 + B ^ j * A +
                B ^ j * (B * A + B ^ 2 * (A * R m)) := by rw [hA1]
          _ = A * R n + 1 := by rw [hR]; ring
      change z + B ^ j = A * R n + 1 at hz
      omega
    have hmul : (A + 1) * R j ≤ (B - 1) * R j :=
      Nat.mul_le_mul_right (R j) hA2
    have hid := pred_mul_rep B j hB2
    have hRj : 0 < R j := rep_one_pos B j (by omega) (by omega)
    have hlow : low < B ^ j := by
      have hmul' : A * R j + R j ≤ (B - 1) * R j := by
        simpa [Nat.add_mul] using hmul
      dsimp [low]
      generalize A * R j = X at hmul' ⊢
      generalize (B - 1) * R j = Y at hmul' hid
      omega
    have hAR : A * R n < B ^ n := by
      dsimp [R]
      rw [← ofDigits_replicate]
      exact rep_lt_pow (B := B) (n := n) (d := A) hB2 hAB
    have hzlt : z < B ^ n := by
      have hpowj : 0 < B ^ j := pow_pos hBpos j
      change z + B ^ j = A * R n + 1 at hz
      generalize A * R n = X at hAR hz
      omega
    have hH : 0 < H := by
      have hBA : 0 < B * A := Nat.mul_pos hBpos (by omega)
      dsimp [H]
      positivity
    have hhigh : Nat.digits B H =
        (A - 1) :: A :: Nat.digits B (A * R m) := by
      dsimp [H]
      rw [show A - 1 + B * A + B ^ 2 * (A * R m) =
        (A - 1) + B * (A + B * (A * R m)) by ring]
      rw [Nat.digits_add B hB2 (A - 1) (A + B * (A * R m)) (by omega)
        (Or.inr (by positivity))]
      rw [Nat.digits_add B hB2 A (A * R m) hAB (Or.inl (by omega))]
    have hlenle : (Nat.digits B low).length ≤ j :=
      (Nat.digits_length_le_iff (b := B) (k := j) hB2 low).2 hlow
    let l := (Nat.digits B low).length
    have hlpow : B ^ l * B ^ (j - l) = B ^ j := by
      rw [← pow_add]
      congr 1
      dsimp [l]
      omega
    have hsplit : z = low + B ^ l * (B ^ (j - l) * H) := by
      calc
        z = low + B ^ j * H := hzexpr
        _ = low + B ^ l * (B ^ (j - l) * H) := by rw [← hlpow]; ring
    have hdig : Nat.digits B z =
        Nat.digits B low ++ List.replicate (j - l) 0 ++
          ((A - 1) :: A :: Nat.digits B (A * R m)) := by
      rw [hsplit, ← Nat.digits_append_digits hBpos,
        Nat.digits_base_pow_mul hB2 hH, hhigh]
      simp only [List.append_assoc]
    intro hfix
    have hp := OMA.word_nonincr (B := B) (n := n) (x := z) hB2 hfix hzlt
    rw [Nat.digitsAppend, hdig] at hp
    have hp1 := (List.pairwise_append.mp hp).1
    have hp2 := (List.pairwise_append.mp hp1).2.1
    have hAle := (List.pairwise_cons.mp hp2).1 A (by simp)
    omega

end OMA.T3

/-! ===== inlined from H1_nopair_assembly.lean ===== -/


namespace OMA.T3

open OMA.S_oeis_a237671


                                                                    
                                                  
set_option maxHeartbeats 8000000 in
lemma overflow_middle_residual (B n j d z : ℕ) (hB : 3 ≤ B) (hn : 3 ≤ n)
    (hd : 0 < d) (hdB : d < B) (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hz : z + B ^ j = (B - d) * Nat.ofDigits B (List.replicate n 1) + 1) :
    sortDigits B z ≠ z := by
  exact overflow_middle_residual_closed B n j d z hB hn hd hdB hj1 hjn hz

                                                             
                                                     
set_option maxHeartbeats 8000000 in
lemma overflow_top_residual (B n k d : ℕ) (hB : 3 ≤ B) (hn : 3 ≤ n)
    (hk : 4 ≤ k) (hd : 0 < d) (hdB : d < B)
    (hpre : ∀ j ≤ k + 1, b B j < B ^ n)
    (hx : b B k = Nat.ofDigits B (List.replicate n d))
    (hy : b B (k + 1) = Nat.ofDigits B (List.replicate n 1))
    (hov : Nat.ofDigits B (List.replicate n d) + b B (k - 1) + B ^ (n - 1) =
      Nat.ofDigits B (List.replicate (n + 1) 1)) : False := by
  exact OMA.T3.overflow_top_residual_closed B n k d hB hn hk hd hdB hpre hx hy hov

                                                                 
set_option maxHeartbeats 8000000 in
theorem no_repdigit_pair (B n k : ℕ) (hB : 3 ≤ B) (hn : 3 ≤ n)
    (hpre : ∀ j ≤ k + 1, b B j < B ^ n)
    (d e : ℕ) (hd : 0 < d) (he : 0 < e) (hdB : d < B) (heB : e < B)
    (hx : b B k = Nat.ofDigits B (List.replicate n d))
    (hy : b B (k + 1) = Nat.ofDigits B (List.replicate n e)) : False := by
  induction k using Nat.strong_induction_on generalizing d e with
  | h k ih =>
      have hB2 : 2 ≤ B := by omega
      have hnpos : 0 < n := by omega
      have hRpos : 0 < Nat.ofDigits B (List.replicate n 1) :=
        rep_one_pos B n (by omega) hnpos
      have hRge : B ^ 2 ≤ Nat.ofDigits B (List.replicate n 1) :=
        pow_two_le_rep B n hB2 (by omega)
      have hrep_ge : B ^ 2 ≤ Nat.ofDigits B (List.replicate n d) := by
        rw [ofDigits_replicate]
        calc B ^ 2 = 1 * B ^ 2 := by simp
          _ ≤ d * Nat.ofDigits B (List.replicate n 1) := Nat.mul_le_mul hd hRge
      have hk4 : 4 ≤ k := by
        by_contra h
        have hk3 : k ≤ 3 := by omega
        have hsmall := b_le_three B hB k hk3
        have hge : B ^ 2 ≤ b B k := by rw [hx]; exact hrep_ge
        have hBsq : 9 ≤ B ^ 2 := by nlinarith
        omega
      have hrec : b B (k + 1) = sortDigits B (b B k + b B (k - 1)) := by
        have h := show b B ((k - 1) + 2) =
            sortDigits B (b B ((k - 1) + 1) + b B (k - 1)) from rfl
        rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h
        exact h
      have hzpre : b B (k - 1) < B ^ n := hpre (k - 1) (by omega)
      have hzfixed : sortDigits B (b B (k - 1)) = b B (k - 1) :=
        OMA.b_fixed hB2 (k - 1)
      have hsum : Nat.ofDigits B (List.replicate n d) + b B (k - 1) < 2 * B ^ n := by
        have h1 := rep_lt_pow hB2 hdB (n := n)
        omega
      have hsort : sortDigits B (Nat.ofDigits B (List.replicate n d) + b B (k - 1)) =
          Nat.ofDigits B (List.replicate n e) := by
        calc
          sortDigits B (Nat.ofDigits B (List.replicate n d) + b B (k - 1))
              = sortDigits B (b B k + b B (k - 1)) := by rw [hx]
          _ = b B (k + 1) := hrec.symm
          _ = Nat.ofDigits B (List.replicate n e) := hy
      rcases sortDigits_rep_cases hB2 hnpos he heB hsum hsort with hsmall | hover
      · rw [ofDigits_replicate B n d, ofDigits_replicate B n e] at hsmall
        have hsmall' : d * Nat.ofDigits B (List.replicate n 1) + b B (k - 1) =
            e * Nat.ofDigits B (List.replicate n 1) := hsmall
        have hdle : d ≤ e := by
          by_contra h
          have he_d : e ≤ d := by omega
          have hm := Nat.mul_le_mul_right (Nat.ofDigits B (List.replicate n 1)) he_d
          have hzpos := b_pos hB2 (k - 1) (by omega)
          nlinarith
        have hz_eq : b B (k - 1) =
            (e - d) * Nat.ofDigits B (List.replicate n 1) := by
          have hm : d * Nat.ofDigits B (List.replicate n 1) ≤
              e * Nat.ofDigits B (List.replicate n 1) := Nat.mul_le_mul_right _ hdle
          rw [Nat.mul_sub_right_distrib]
          omega
        have hzrep : b B (k - 1) = Nat.ofDigits B (List.replicate n (e - d)) := by
          rw [ofDigits_replicate B n (e - d), hz_eq]
        have hepos : 0 < e - d := by
          by_contra h
          have hz : e - d = 0 := by omega
          rw [hz] at hzrep
          simp at hzrep
          have := b_pos hB2 (k - 1) (by omega)
          omega
        have hxk' : b B (k - 1 + 1) = Nat.ofDigits B (List.replicate n d) := by
          rw [show k - 1 + 1 = k by omega]
          exact hx
        exact ih (k - 1) (by omega) (fun j hj => hpre j (by omega))
          (e - d) d hepos hd (by omega) hdB hzrep hxk'
      · rcases hover with ⟨rfl, j, hjn, hov⟩
        obtain ⟨A, hA⟩ : ∃ A, B = d + A := ⟨B - d, by omega⟩
        have hBd : B - d = A := by omega
        subst A
        have hz : b B (k - 1) + B ^ j =
            (B - d) * Nat.ofDigits B (List.replicate n 1) + 1 := by
          rw [ofDigits_replicate B n d, rep_succ_front] at hov
          have hBR : B * Nat.ofDigits B (List.replicate n 1) =
              d * Nat.ofDigits B (List.replicate n 1) +
                (B - d) * Nat.ofDigits B (List.replicate n 1) := by
            calc
              B * Nat.ofDigits B (List.replicate n 1) =
                  (d + (B - d)) * Nat.ofDigits B (List.replicate n 1) := by rw [← hA]
              _ = _ := by rw [Nat.add_mul]
          rw [hBR] at hov
          omega
        by_cases hj0 : j = 0
        · subst j
          have hzrep : b B (k - 1) = Nat.ofDigits B (List.replicate n (B - d)) := by
            rw [ofDigits_replicate B n (B - d)]
            simp only [pow_zero] at hz
            omega
          have hxk' : b B (k - 1 + 1) = Nat.ofDigits B (List.replicate n d) := by
            rw [show k - 1 + 1 = k by omega]
            exact hx
          exact ih (k - 1) (by omega) (fun j hj => hpre j (by omega))
            (B - d) d (by omega) hd (by omega) hdB hzrep hxk'
        · by_cases hjtop : j = n - 1
          · subst j
            exact overflow_top_residual B n k d hB hn hk4 hd hdB hpre hx hy hov
          · have hj1 : 1 ≤ j := by omega
            have hjmid : j ≤ n - 2 := by omega
            exact (overflow_middle_residual B n j d (b B (k - 1)) hB hn hd hdB
              hj1 hjmid hz) hzfixed

                                                                              
set_option maxHeartbeats 8000000 in
theorem H1_t3 : ∀ B : ℕ, 3 ≤ B → ∃ m₀ : ℕ, ∀ m ≥ m₀,
  ∀ k ≤ ((B + m).choose (m + 1)) ^ 2 + 1,
    (∀ j ≤ k+1, OMA.S_oeis_a237671.b B j < B^(m+1)) → ∀ d < B, ∀ e < B,
    OMA.S_oeis_a237671.b B k = Nat.ofDigits B (List.replicate (m+1) d) →
    OMA.S_oeis_a237671.b B (k+1) = Nat.ofDigits B (List.replicate (m+1) e) → d+e ≤ B := by
  intro B hB
  refine ⟨2, ?_⟩
  intro m hm k hk hpre d hdB e heB hx hy
  by_cases hd0 : d = 0
  · omega
  by_cases he0 : e = 0
  · omega
  exact False.elim (no_repdigit_pair B (m + 1) k hB (by omega) hpre d e
    (by omega) (by omega) hdB heB hx hy)

end OMA.T3

/-- The exact R2.H1 target, proved at threshold `m₀ = 2`. -/

theorem OMA.solution : OMA.R_oeis_a237671_R2.H1 := OMA.T3.H1_t3
