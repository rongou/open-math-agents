import OMAReductions.R_grid_prime_labeling_R1_H1_R1

-- Step grid-prime-labeling.R1.H1.R1.H2 of reduction grid-prime-labeling.R1.H1.R1.
-- The body below is the ACCEPTED step proof proofs/grid-prime-labeling.R1.H1.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_step_grid_prime_labeling_R1_H1); all credit for that proof goes to its author(s).
-- The step is proved in the tail from that proof's own lemmas.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
Constructive proof of the Prime Ladder Conjecture (Ghorbani and Kamali, arXiv:1610.08849v3),
proving OMA.R_grid_prime_labeling_R1.H1: every 2 x n grid graph admits a prime labeling.
-/

namespace GridPrimeLadder

open OMA.S_grid_prime_labeling

/-! ### Module A: Cross-Condition Lists to Prime Labelings -/

def CrossPair (p q : ℕ × ℕ) : Prop :=
  Nat.Coprime p.1 q.2 ∧ Nat.Coprime p.2 q.1

lemma crossPair_symm {p q : ℕ × ℕ} (h : CrossPair p q) : CrossPair q p :=
  ⟨h.2.symm, h.1.symm⟩

def flatPairs (L : List (ℕ × ℕ)) : List ℕ :=
  L.flatMap (fun p => [p.1, p.2])

@[simp] lemma flatPairs_nil : flatPairs [] = [] := rfl

@[simp] lemma flatPairs_cons (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    flatPairs (p :: L) = p.1 :: p.2 :: flatPairs L := rfl

lemma flatPairs_append (L1 L2 : List (ℕ × ℕ)) :
    flatPairs (L1 ++ L2) = flatPairs L1 ++ flatPairs L2 := by
  simp [flatPairs, List.flatMap_append]

lemma flatPairs_flatMap {α : Type*} (L : List α) (f : α → List (ℕ × ℕ)) :
    flatPairs (L.flatMap f) = L.flatMap (fun x => flatPairs (f x)) := by
  induction L with
  | nil => simp
  | cons x L ih => simp [flatPairs_append, ih]

lemma flatPairs_length (L : List (ℕ × ℕ)) :
    (flatPairs L).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]; omega

lemma flatPairs_reverse (L : List (ℕ × ℕ)) :
    (flatPairs L.reverse).Perm (flatPairs L) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.reverse_cons, flatPairs_append, flatPairs_cons, flatPairs_cons, flatPairs_nil]
    have h1 : (flatPairs L.reverse ++ [p.1, p.2]).Perm ([p.1, p.2] ++ flatPairs L.reverse) :=
      List.perm_append_comm
    exact h1.trans (List.Perm.append_left [p.1, p.2] ih)

lemma flatPairs_getElem_even (L : List (ℕ × ℕ)) (j : ℕ) (hj : j < L.length) :
    (flatPairs L)[2 * j]'(by rw [flatPairs_length]; omega) = L[j].1 := by
  induction L generalizing j with
  | nil => simp at hj
  | cons p L ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at hj
      have h1 : 2 * (j + 1) = (2 * j) + 2 := by omega
      simp only [flatPairs_cons, List.getElem_cons_succ, h1]
      exact ih j (by omega)

lemma flatPairs_getElem_odd (L : List (ℕ × ℕ)) (j : ℕ) (hj : j < L.length) :
    (flatPairs L)[2 * j + 1]'(by rw [flatPairs_length]; omega) = L[j].2 := by
  induction L generalizing j with
  | nil => simp at hj
  | cons p L ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at hj
      have h1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      simp only [flatPairs_cons, List.getElem_cons_succ, h1]
      exact ih j (by omega)

structure ValidCrossList (n : ℕ) (L : List (ℕ × ℕ)) : Prop where
  perm : (flatPairs L).Perm ((List.range (2 * n)).map (· + 1))
  vert : ∀ p ∈ L, Nat.Coprime p.1 p.2
  cross : L.IsChain CrossPair

lemma validCrossList_imp_H1 (n : ℕ) (L : List (ℕ × ℕ)) (h : ValidCrossList n L) :
    ∃ f : Fin 2 × Fin n ≃ Fin (2 * n),
      ∀ p q : Fin 2 × Fin n, gridAdj 2 n p q → Nat.Coprime ((f p : ℕ) + 1) ((f q : ℕ) + 1) := by
  have hlen_flat : (flatPairs L).length = 2 * n := by
    have := h.perm.length_eq
    simpa [List.length_map, List.length_range] using this
  have hlen : L.length = n := by
    have := flatPairs_length L
    omega
  have hnodup : (flatPairs L).Nodup := by
    rw [h.perm.nodup_iff]
    exact (List.nodup_range).map (fun a b hab => by omega)
  let rawVal (r : Fin 2) (j : Fin n) : ℕ :=
    if (r.1 + j.1) % 2 = 0 then (L[j.1]'(hlen ▸ j.2)).1 else (L[j.1]'(hlen ▸ j.2)).2
  let flatIdx (r : Fin 2) (j : Fin n) : Fin (flatPairs L).length :=
    ⟨2 * j.1 + if (r.1 + j.1) % 2 = 0 then 0 else 1, by
      rw [hlen_flat]
      split_ifs <;> omega⟩
  have hraw_eq : ∀ r j, rawVal r j = (flatPairs L)[(flatIdx r j).1]'(flatIdx r j).2 := by
    intro r j
    dsimp [rawVal, flatIdx]
    split_ifs with hpar
    · simp only [Nat.add_zero]
      exact (flatPairs_getElem_even L j.1 (hlen ▸ j.2)).symm
    · exact (flatPairs_getElem_odd L j.1 (hlen ▸ j.2)).symm
  have hflatIdx_inj : Function.Injective (fun p : Fin 2 × Fin n => flatIdx p.1 p.2) := by
    intro p q hpq
    have hv : (flatIdx p.1 p.2).1 = (flatIdx q.1 q.2).1 := congrArg Fin.val hpq
    dsimp [flatIdx] at hv
    have hj : p.2.1 = q.2.1 := by split_ifs at hv <;> omega
    have hpar_eq : (if (p.1.1 + p.2.1) % 2 = 0 then 0 else 1) =
        (if (q.1.1 + q.2.1) % 2 = 0 then 0 else 1) := by omega
    have hr : p.1.1 = q.1.1 := by
      have hp1 := p.1.2
      have hq1 := q.1.2
      split_ifs at hpar_eq <;> omega
    exact Prod.ext (Fin.ext hr) (Fin.ext hj)
  have hraw_inj : Function.Injective (fun p : Fin 2 × Fin n => rawVal p.1 p.2) := by
    intro p q hpq
    dsimp only at hpq
    rw [hraw_eq p.1 p.2, hraw_eq q.1 q.2] at hpq
    have heq_idx : flatIdx p.1 p.2 = flatIdx q.1 q.2 := by
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hnodup).mp hpq
    exact hflatIdx_inj heq_idx
  have hraw_bounds : ∀ p : Fin 2 × Fin n, 1 ≤ rawVal p.1 p.2 ∧ rawVal p.1 p.2 ≤ 2 * n := by
    intro p
    have hmem : rawVal p.1 p.2 ∈ flatPairs L := by
      rw [hraw_eq p.1 p.2]
      exact List.getElem_mem _
    rw [h.perm.mem_iff, List.mem_map] at hmem
    rcases hmem with ⟨k, hk_range, hk_eq⟩
    rw [List.mem_range] at hk_range
    omega
  let g : Fin 2 × Fin n → Fin (2 * n) := fun p =>
    ⟨rawVal p.1 p.2 - 1, by have := hraw_bounds p; omega⟩
  have hg_inj : Function.Injective g := by
    intro p q hpq
    have hv : (g p).1 = (g q).1 := congrArg Fin.val hpq
    dsimp [g] at hv
    have hp1 := (hraw_bounds p).1
    have hq1 := (hraw_bounds q).1
    have hrv : rawVal p.1 p.2 = rawVal q.1 q.2 := by omega
    exact hraw_inj hrv
  have hcard : Fintype.card (Fin 2 × Fin n) = Fintype.card (Fin (2 * n)) := by
    simp
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩
  refine ⟨Equiv.ofBijective g hg_bij, ?_⟩
  intro p q hpq
  have hfp : (Equiv.ofBijective g hg_bij p : ℕ) + 1 = rawVal p.1 p.2 := by
    change rawVal p.1 p.2 - 1 + 1 = rawVal p.1 p.2
    have := (hraw_bounds p).1
    omega
  have hfq : (Equiv.ofBijective g hg_bij q : ℕ) + 1 = rawVal q.1 q.2 := by
    change rawVal q.1 q.2 - 1 + 1 = rawVal q.1 q.2
    have := (hraw_bounds q).1
    omega
  rw [hfp, hfq]
  rcases hpq with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
  · have hchain := List.isChain_iff_getElem.mp h.cross
    rcases hcol with hcol | hcol
    · have hj : p.2.1 + 1 < L.length := by rw [hlen]; omega
      have hc := hchain p.2.1 hj
      have hq2 : q.2.1 = p.2.1 + 1 := hcol.symm
      dsimp [rawVal]
      simp only [hrow, hq2]
      split_ifs with h1 h2 h2
      · omega
      · simpa [hq2] using hc.1
      · simpa [hq2] using hc.2
      · omega
    · have hj : q.2.1 + 1 < L.length := by rw [hlen]; omega
      have hc := hchain q.2.1 hj
      have hp2 : p.2.1 = q.2.1 + 1 := hcol.symm
      dsimp [rawVal]
      simp only [hrow, hp2]
      split_ifs with h1 h2 h2
      · omega
      · simpa [hp2] using hc.2.symm
      · simpa [hp2] using hc.1.symm
      · omega
  · have hv := h.vert (L[p.2.1]'(hlen ▸ p.2.2)) (List.getElem_mem _)
    have hq2 : q.2 = p.2 := hcol.symm
    dsimp [rawVal]
    simp only [hq2]
    rcases hrow with hrow | hrow
    · split_ifs with h1 h2 h2
      · omega
      · exact hv
      · exact hv.symm
      · omega
    · split_ifs with h1 h2 h2
      · omega
      · exact hv
      · exact hv.symm
      · omega

/-! ### Module B: Elementary Coprimality and 11-Chain Toolkit -/

lemma coprime_succ_right (a : ℕ) : Nat.Coprime a (a + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)

lemma coprime_succ_left (a : ℕ) : Nat.Coprime (a + 1) a :=
  (coprime_succ_right a).symm

lemma coprime_of_mod_coprime {a d : ℕ} (h : Nat.Coprime (a % d) d) : Nat.Coprime a d := by
  rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
  rw [Nat.gcd_comm, Nat.gcd_rec]
  exact h

lemma coprime_add_right_of_mod {a d : ℕ} (h : Nat.Coprime (a % d) d) : Nat.Coprime a (a + d) :=
  Nat.coprime_self_add_right.mpr (coprime_of_mod_coprime h)

lemma coprime_add_left_of_mod {a d : ℕ} (h : Nat.Coprime (a % d) d) : Nat.Coprime (a + d) a :=
  (coprime_add_right_of_mod h).symm

lemma isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ a b, R a b → R b a) {L : List α} (h : L.IsChain R) :
    L.reverse.IsChain R := by
  rw [List.isChain_reverse]
  exact h.imp (fun a b hab => hsymm a b hab)

def aChainAux (N cur fuel : ℕ) : List (ℕ × ℕ) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if cur < N then (cur, cur - 1) :: aChainAux N (11 * cur) fuel'
    else []

def aChain (N m : ℕ) : List (ℕ × ℕ) :=
  aChainAux N (11 * m) N

def bChainAux (N cur fuel : ℕ) : List (ℕ × ℕ) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if cur < N then (cur + 1, cur) :: bChainAux N (11 * cur) fuel'
    else []

def bChain (N m : ℕ) : List (ℕ × ℕ) :=
  bChainAux N (11 * m) N

lemma aChainAux_mem {N cur fuel : ℕ} (hcur : 1 ≤ cur) (hodd : Odd cur) (hdvd : 11 ∣ cur)
    {p : ℕ × ℕ} (hp : p ∈ aChainAux N cur fuel) :
    11 ∣ p.1 ∧ p.1 < N ∧ Odd p.1 ∧ p.2 = p.1 - 1 ∧ Nat.Coprime p.1 p.2 := by
  induction fuel generalizing cur with
  | zero => simp [aChainAux] at hp
  | succ f ih =>
    simp only [aChainAux] at hp
    split_ifs at hp with hlt
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨hdvd, hlt, hodd, rfl, ?_⟩
        have hc : cur = (cur - 1) + 1 := by omega
        rw [hc]
        exact coprime_succ_left (cur - 1)
      · exact ih (by omega) (by obtain ⟨k, hk⟩ := hodd; exact ⟨11 * k + 5, by omega⟩)
          (dvd_mul_of_dvd_right hdvd 11) hp
    · simp at hp

lemma aChainAux_chain {N cur fuel : ℕ} (hcur : 1 ≤ cur) (hdvd : 11 ∣ cur) :
    (aChainAux N cur fuel).IsChain CrossPair := by
  induction fuel generalizing cur with
  | zero => simp [aChainAux]
  | succ f ih =>
    simp only [aChainAux]
    split_ifs with hlt
    · cases f with
      | zero => simp [aChainAux]
      | succ f' =>
        by_cases hlt2 : 11 * cur < N
        · simp only [aChainAux, hlt2, ↓reduceIte, List.isChain_cons_cons]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · dsimp only
            have hc : 11 * cur - 1 = (cur - 1) + cur * 10 := by omega
            rw [hc, Nat.coprime_add_mul_left_right]
            have hc2 : cur = (cur - 1) + 1 := by omega
            rw [hc2, Nat.add_sub_cancel]
            exact coprime_succ_left (cur - 1)
          · dsimp only
            have hc : 11 * cur = (cur - 1) * 11 + 11 := by omega
            have h11 : 11 ≤ cur := Nat.le_of_dvd hcur hdvd
            have hcop11 : Nat.Coprime 11 (cur - 1) := by
              obtain ⟨t, ht⟩ := hdvd
              have hne : ¬ (11 ∣ cur - 1) := by omega
              exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hne
            rw [hc, Nat.coprime_mul_left_add_right]
            exact hcop11.symm
          · simpa [aChainAux, hlt2] using ih (by omega) (dvd_mul_of_dvd_right hdvd 11)
        · simp [aChainAux, hlt2]
    · simp

lemma bChainAux_mem {N cur fuel : ℕ} (heven : Even cur) (hcur : 2 ≤ cur) (hdvd : 11 ∣ cur)
    {p : ℕ × ℕ} (hp : p ∈ bChainAux N cur fuel) :
    11 ∣ p.2 ∧ p.2 < N ∧ Even p.2 ∧ p.1 = p.2 + 1 ∧ Nat.Coprime p.1 p.2 := by
  induction fuel generalizing cur with
  | zero => simp [bChainAux] at hp
  | succ f ih =>
    simp only [bChainAux] at hp
    split_ifs at hp with hlt
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hdvd, hlt, heven, rfl, coprime_succ_left cur⟩
      · exact ih (by obtain ⟨k, hk⟩ := heven; exact ⟨11 * k, by omega⟩)
          (by omega) (dvd_mul_of_dvd_right hdvd 11) hp
    · simp at hp

lemma bChainAux_chain {N cur fuel : ℕ} (hcur : 2 ≤ cur) (hdvd : 11 ∣ cur) :
    (bChainAux N cur fuel).IsChain CrossPair := by
  induction fuel generalizing cur with
  | zero => simp [bChainAux]
  | succ f ih =>
    simp only [bChainAux]
    split_ifs with hlt
    · cases f with
      | zero => simp [bChainAux]
      | succ f' =>
        by_cases hlt2 : 11 * cur < N
        · simp only [bChainAux, hlt2, ↓reduceIte, List.isChain_cons_cons]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · dsimp only
            have h11 : 11 ≤ cur := Nat.le_of_dvd (by omega) hdvd
            have hcop11 : Nat.Coprime (cur + 1) 11 := by
              obtain ⟨t, ht⟩ := hdvd
              have hne : ¬ (11 ∣ cur + 1) := by omega
              exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hne).symm
            exact Nat.Coprime.mul_right hcop11 (coprime_succ_left cur)
          · dsimp only
            have hc : 11 * cur + 1 = 1 + cur * 11 := by omega
            rw [hc, Nat.coprime_add_mul_left_right]
            exact Nat.coprime_one_right cur
          · simpa [bChainAux, hlt2] using ih (by omega) (dvd_mul_of_dvd_right hdvd 11)
        · simp [bChainAux, hlt2]
    · simp

lemma aChainAux_head_last {N cur fuel m : ℕ}
    (hcur : 1 ≤ cur) (hlt : cur < N) (hfuel : N ≤ cur + fuel)
    (hm : m ∣ cur) (h11 : 11 ∣ cur) :
    ∃ cur' t, aChainAux N cur fuel = (cur, cur - 1) :: t ∧
      (aChainAux N cur fuel).getLast? = some (cur', cur' - 1) ∧
      m ∣ cur' ∧ 11 ∣ cur' ∧ cur ≤ cur' ∧ cur' < N ∧ N ≤ 11 * cur' ∧
      (∀ d : ℕ, Nat.Coprime cur d → Nat.Coprime 11 d → Nat.Coprime cur' d) := by
  induction fuel generalizing cur with
  | zero => omega
  | succ f ih =>
    simp only [aChainAux, hlt, ↓reduceIte]
    by_cases hlt2 : 11 * cur < N
    · have hf2 : N ≤ 11 * cur + f := by omega
      obtain ⟨cur', t', ht', hlast, hm', h11', hle', hlt', htop', hcop'⟩ :=
        ih (by omega) hlt2 hf2 (dvd_mul_of_dvd_right hm 11) (dvd_mul_of_dvd_right h11 11)
      refine ⟨cur', aChainAux N (11 * cur) f, rfl, ?_, hm', h11', by omega, hlt', htop', ?_⟩
      · rw [ht'] at hlast ⊢
        simp only [List.getLast?_cons_cons] at hlast ⊢
        exact hlast
      · intro d hd h11d
        exact hcop' d (Nat.Coprime.mul_left h11d hd) h11d
    · have hnil : aChainAux N (11 * cur) f = [] := by
        cases f with
        | zero => rfl
        | succ f' => simp [aChainAux, hlt2]
      refine ⟨cur, [], by simp [hnil], by simp [hnil], hm, h11, le_rfl, hlt, by omega,
        fun _ h _ => h⟩

lemma bChainAux_head_last {N cur fuel m : ℕ}
    (hcur : 1 ≤ cur) (hlt : cur < N) (hfuel : N ≤ cur + fuel)
    (hm : m ∣ cur) (h11 : 11 ∣ cur) :
    ∃ cur' t, bChainAux N cur fuel = (cur + 1, cur) :: t ∧
      (bChainAux N cur fuel).getLast? = some (cur' + 1, cur') ∧
      m ∣ cur' ∧ 11 ∣ cur' ∧ cur ≤ cur' ∧ cur' < N ∧ N ≤ 11 * cur' ∧
      (∀ d : ℕ, Nat.Coprime cur d → Nat.Coprime 11 d → Nat.Coprime cur' d) := by
  induction fuel generalizing cur with
  | zero => omega
  | succ f ih =>
    simp only [bChainAux, hlt, ↓reduceIte]
    by_cases hlt2 : 11 * cur < N
    · have hf2 : N ≤ 11 * cur + f := by omega
      obtain ⟨cur', t', ht', hlast, hm', h11', hle', hlt', htop', hcop'⟩ :=
        ih (by omega) hlt2 hf2 (dvd_mul_of_dvd_right hm 11) (dvd_mul_of_dvd_right h11 11)
      refine ⟨cur', bChainAux N (11 * cur) f, rfl, ?_, hm', h11', by omega, hlt', htop', ?_⟩
      · rw [ht'] at hlast ⊢
        simp only [List.getLast?_cons_cons] at hlast ⊢
        exact hlast
      · intro d hd h11d
        exact hcop' d (Nat.Coprime.mul_left h11d hd) h11d
    · have hnil : bChainAux N (11 * cur) f = [] := by
        cases f with
        | zero => rfl
        | succ f' => simp [bChainAux, hlt2]
      refine ⟨cur, [], by simp [hnil], by simp [hnil], hm, h11, le_rfl, hlt, by omega,
        fun _ h _ => h⟩

/-! ### Module C: Stateless Block-Emission Construction -/

def cond1 (l : ℕ) : Bool :=
  ((l + 3) % 5 == 0 && (l + 1) % 7 == 0) || (l % 5 == 0 && (l + 3) % 7 == 0)

def cond2 (l : ℕ) : Bool :=
  ((l + 1) % 5 == 0) ||
  ((l + 3) % 5 == 0 && (l + 1) % 7 != 0) ||
  ((l + 3) % 7 == 0 && l % 5 != 0 && (l + 2) % 5 != 0)

def rightOfA (N k : ℕ) : Option ℕ :=
  if cond1 k && 6 * k - 5 < N then some (6 * k - 5)
  else if 2 ≤ k && !cond1 (k + 1) && cond2 k && 6 * k + 1 < N then some (6 * k + 1)
  else none

def leftOfB (N k : ℕ) : Option ℕ :=
  if 2 ≤ k && !cond1 (k + 1) && !cond2 k && 6 * k + 1 < N then some (6 * k + 1)
  else none

def aSpecial (N q : ℕ) : List (ℕ × ℕ) :=
  let m := 210 * q - 105
  if N < m - 1 then []
  else if N < m + 1 then [(m - 2, m - 1)]
  else if N < m + 7 then
    if 11 ∣ m then [(m - 2, m + 1)] else [(m - 2, m - 1), (m, m + 1)]
  else if N < m + 11 then
    if 11 ∣ m then [(m - 2, m + 1), (m + 6, m + 7)]
    else [(m - 2, m - 1), (m, m + 1), (1, 2), (m + 6, m + 7)]
  else if 11 ∣ m then [(m - 2, m + 1), (m + 6, m + 7), (m + 10, m + 11)]
  else if N < 11 * m then [(m - 2, m - 1), (m, m + 1), (m + 6, m + 11), (m + 10, m + 7)]
  else if ¬ (11 ∣ m - 1) then
    [(m - 2, m - 1)] ++ aChain N m ++ [(m, m + 11), (m + 6, m + 1), (m + 10, m + 7)]
  else
    [(m + 6, m - 1), (m, m + 11)] ++ (aChain N m).reverse ++ [(m - 2, m + 1), (m + 10, m + 7)]

def bSpecial (N q : ℕ) : List (ℕ × ℕ) :=
  let m := 210 * q
  if N < m - 10 then []
  else if N < m - 6 then [(m - 11, m - 10)]
  else if N < m then [(m - 7, m - 6), (m - 11, m - 10)]
  else if N = m then
    if 11 ∣ m then [(m - 1, m), (1, 2), (m - 7, m - 6), (m - 11, m - 10)]
    else [(m - 1, m), (m - 11, m - 6), (m - 7, m - 10)]
  else if 11 ∣ m then [(m - 1, m + 2), (m - 7, m - 6), (m - 11, m - 10)]
  else if N ≤ 11 * m then [(m + 1, m + 2), (m - 1, m), (m - 11, m - 6), (m - 7, m - 10)]
  else if ¬ (11 ∣ m + 1) then
    [(m + 1, m + 2)] ++ bChain N m ++ [(m - 11, m), (m - 1, m - 6), (m - 7, m - 10)]
  else
    [(m + 1, m - 6), (m - 11, m)] ++ (bChain N m).reverse ++ [(m - 1, m + 2), (m - 7, m - 10)]

def aUnitInit (N k : ℕ) : List (ℕ × ℕ) :=
  (if 6 * k - 3 < N then [(6 * k - 3, 6 * k - 2)] else []) ++
    (match rightOfA N k with | some x => [(x, x + 1)] | none => [])

def bUnitInit (N k : ℕ) : List (ℕ × ℕ) :=
  (match leftOfB N k with | some x => [(x, x + 1)] | none => []) ++
    (if 6 * k - 1 < N then [(6 * k - 1, 6 * k)] else [])

def aUnit (N k : ℕ) : List (ℕ × ℕ) :=
  if k % 35 == 17 then
    if 6 * k - 3 < N then [(6 * k - 3, 6 * k - 2)] else []
  else if k % 35 == 18 then
    aSpecial N ((k + 17) / 35)
  else if k % 35 == 19 then
    []
  else
    aUnitInit N k

def bUnit (N k : ℕ) : List (ℕ × ℕ) :=
  if k % 35 == 0 then
    bSpecial N (k / 35)
  else if k % 35 == 34 then
    []
  else if k % 35 == 33 then
    if 6 * k - 1 < N then [(6 * k - 1, 6 * k)] else []
  else
    bUnitInit N k

def used12 (N : ℕ) : Bool :=
  (N % 2310 == 0) ||
  ((N % 210 == 112 || N % 210 == 114) && ((N - N % 210 + 105) % 11 != 0))

def blockCount (N : ℕ) : ℕ := N / 210 + 2

def aList (N : ℕ) : List (ℕ × ℕ) :=
  ((List.range (35 * blockCount N)).map (· + 1)).flatMap (aUnit N)

def bList (N : ℕ) : List (ℕ × ℕ) :=
  (((List.range (35 * blockCount N)).map (· + 1)).reverse).flatMap (bUnit N)

def aListInit (N : ℕ) : List (ℕ × ℕ) :=
  ((List.range (35 * blockCount N)).map (· + 1)).flatMap (aUnitInit N)

def bListInit (N : ℕ) : List (ℕ × ℕ) :=
  (((List.range (35 * blockCount N)).map (· + 1)).reverse).flatMap (bUnitInit N)

def fullList (n : ℕ) : List (ℕ × ℕ) :=
  (if used12 (2 * n) then [] else [(1, 2)]) ++ bList (2 * n) ++ [(7, 8)] ++ aList (2 * n)

def ladderList (n : ℕ) : List (ℕ × ℕ) :=
  match n with
  | 0 => []
  | 1 => [(1, 2)]
  | 2 => [(1, 2), (3, 4)]
  | 3 => [(5, 6), (1, 2), (3, 4)]
  | _ => fullList n

/-! ### Module D: Permutation Proof via Multiset Conservation -/

lemma perm_flatMap {α β : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) (f : α → List β) :
    (L₁.flatMap f).Perm (L₂.flatMap f) := by
  induction h with
  | nil => simp
  | cons x _ ih => exact List.Perm.append_left (f x) ih
  | swap x y L =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right (L.flatMap f) List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma perm_flatPairs_of_perm {L₁ L₂ : List (ℕ × ℕ)} (h : L₁.Perm L₂) :
    (flatPairs L₁).Perm (flatPairs L₂) :=
  perm_flatMap h (fun p => [p.1, p.2])

lemma cond1_one : cond1 1 = false := by decide
lemma cond1_two : cond1 2 = false := by decide

lemma rightOfA_prop {N k x : ℕ} (hk : 1 ≤ k) (h : rightOfA N k = some x) :
    x < N ∧ x % 6 = 1 ∧ 13 ≤ x ∧
    ((cond1 k = true ∧ x = 6 * k - 5) ∨
     (2 ≤ k ∧ cond1 (k + 1) = false ∧ cond2 k = true ∧ x = 6 * k + 1)) := by
  dsimp [rightOfA] at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have hk25 : 3 ≤ k := by
      rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
      · simp [cond1_one] at h1
      · simp [cond1_two] at h1
      · exact hk3
    refine ⟨by omega, by omega, by omega, Or.inl ⟨h1.1, h.symm⟩⟩
  · simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    refine ⟨by omega, by omega, by omega, Or.inr ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h.symm⟩⟩

lemma leftOfB_prop {N k x : ℕ} (h : leftOfB N k = some x) :
    x < N ∧ x % 6 = 1 ∧ 13 ≤ x ∧ 2 ≤ k ∧ cond1 (k + 1) = false ∧ cond2 k = false ∧
    x = 6 * k + 1 := by
  dsimp [leftOfB] at h
  split_ifs at h with h1
  simp only [Option.some.injEq] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  exact ⟨by omega, by omega, by omega, h1.1.1.1, h1.1.1.2, h1.1.2, h.symm⟩

lemma aUnitInit_mem {N k : ℕ} {p : ℕ × ℕ} :
    p ∈ aUnitInit N k ↔
      (p = (6 * k - 3, 6 * k - 2) ∧ 6 * k - 3 < N) ∨
      (∃ x, rightOfA N k = some x ∧ p = (x, x + 1)) := by
  dsimp [aUnitInit]
  cases hr : rightOfA N k <;> split_ifs with hlt <;> simp [hlt]

lemma bUnitInit_mem {N k : ℕ} {p : ℕ × ℕ} :
    p ∈ bUnitInit N k ↔
      (∃ x, leftOfB N k = some x ∧ p = (x, x + 1)) ∨
      (p = (6 * k - 1, 6 * k) ∧ 6 * k - 1 < N) := by
  dsimp [bUnitInit]
  cases hl : leftOfB N k <;> split_ifs with hlt <;> simp [hlt]

lemma aUnitInit_nodup {N k : ℕ} (hk : 1 ≤ k) : (aUnitInit N k).Nodup := by
  dsimp [aUnitInit]
  cases hr : rightOfA N k with
  | none =>
    split_ifs <;> simp
  | some x =>
    have hx := rightOfA_prop hk hr
    split_ifs with hlt
    · simp only [List.singleton_append, List.nodup_cons, List.mem_singleton, Prod.ext_iff,
        List.nodup_nil]
      refine ⟨?_, ?_, trivial⟩
      · intro ⟨h1, _⟩; omega
      · exact List.not_mem_nil
    · simp

lemma bUnitInit_nodup {N k : ℕ} : (bUnitInit N k).Nodup := by
  dsimp [bUnitInit]
  cases hl : leftOfB N k with
  | none =>
    split_ifs <;> simp
  | some x =>
    have hx := leftOfB_prop hl
    split_ifs with hlt
    · simp only [List.singleton_append, List.nodup_cons, List.mem_singleton, Prod.ext_iff,
        List.nodup_nil]
      refine ⟨?_, ?_, trivial⟩
      · intro ⟨h1, _⟩; omega
      · exact List.not_mem_nil
    · simp

lemma aListInit_nodup (N : ℕ) : (aListInit N).Nodup := by
  dsimp [aListInit]
  rw [List.nodup_flatMap]
  have hnodup_idx : ((List.range (35 * blockCount N)).map (· + 1)).Nodup :=
    List.nodup_range.map (fun a b hab => by omega)
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨k0, _, rfl⟩
    exact aUnitInit_nodup (by omega)
  · have hp_mem : ((List.range (35 * blockCount N)).map (· + 1)).Pairwise
        (fun k₁ k₂ => 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ ≠ k₂) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_map, List.getElem_range]
      omega
    refine hp_mem.imp ?_
    intro k₁ k₂ ⟨hk1, hk2, hne⟩
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro p hp1 hp2
    rw [aUnitInit_mem] at hp1 hp2
    rcases hp1 with ⟨rfl, _⟩ | ⟨x1, hx1, rfl⟩
    · rcases hp2 with ⟨h2, _⟩ | ⟨x2, hx2, h2⟩
      · simp only [Prod.ext_iff] at h2; omega
      · have := rightOfA_prop hk2 hx2
        simp only [Prod.ext_iff] at h2; omega
    · have h1p := rightOfA_prop hk1 hx1
      rcases hp2 with ⟨h2, _⟩ | ⟨x2, hx2, h2⟩
      · simp only [Prod.ext_iff] at h2; omega
      · have h2p := rightOfA_prop hk2 hx2
        simp only [Prod.ext_iff] at h2
        rcases h1p.2.2.2 with ⟨hc1, rfl⟩ | ⟨_, hc1, _, rfl⟩ <;>
          rcases h2p.2.2.2 with ⟨hc2, hx⟩ | ⟨_, hc2, _, hx⟩
        · omega
        · have : k₁ = k₂ + 1 := by omega
          subst this; simp [hc1] at hc2
        · have : k₂ = k₁ + 1 := by omega
          subst this; simp [hc2] at hc1
        · omega

lemma bListInit_nodup (N : ℕ) : (bListInit N).Nodup := by
  dsimp [bListInit]
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro k hk
    exact bUnitInit_nodup
  · have hp_mem : (((List.range (35 * blockCount N)).map (· + 1)).reverse).Pairwise
        (fun k₁ k₂ => 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ ≠ k₂) := by
      have hnd : (((List.range (35 * blockCount N)).map (· + 1)).reverse).Nodup :=
        List.nodup_reverse.mpr (List.nodup_range.map (fun a b hab => by omega))
      rw [List.nodup_iff_pairwise_ne] at hnd
      have hge : ∀ k ∈ (((List.range (35 * blockCount N)).map (· + 1)).reverse), 1 ≤ k := by
        intro k hk
        rw [List.mem_reverse, List.mem_map] at hk
        rcases hk with ⟨k0, _, rfl⟩; omega
      rw [List.pairwise_iff_getElem] at hnd ⊢
      intro i j hi hj hij
      exact ⟨hge _ (List.getElem_mem _), hge _ (List.getElem_mem _), hnd i j hi hj hij⟩
    refine hp_mem.imp ?_
    intro k₁ k₂ ⟨hk1, hk2, hne⟩
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro p hp1 hp2
    rw [bUnitInit_mem] at hp1 hp2
    rcases hp1 with ⟨x1, hx1, rfl⟩ | ⟨rfl, _⟩
    · have h1p := leftOfB_prop hx1
      rcases hp2 with ⟨x2, hx2, h2⟩ | ⟨h2, _⟩
      · have h2p := leftOfB_prop hx2
        simp only [Prod.ext_iff] at h2; omega
      · simp only [Prod.ext_iff] at h2; omega
    · rcases hp2 with ⟨x2, hx2, h2⟩ | ⟨h2, _⟩
      · have h2p := leftOfB_prop hx2
        simp only [Prod.ext_iff] at h2; omega
      · simp only [Prod.ext_iff] at h2; omega

lemma cond1_not_cond2 (l : ℕ) : ¬ (cond1 l = true ∧ cond2 l = true) := by
  dsimp [cond1, cond2]
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  omega

def initList (N : ℕ) : List (ℕ × ℕ) :=
  bListInit N ++ [(7, 8)] ++ aListInit N

lemma initList_mem {n : ℕ} (hn : 4 ≤ n) {p : ℕ × ℕ} :
    p ∈ initList (2 * n) ↔
      p.2 = p.1 + 1 ∧ Odd p.1 ∧ 3 ≤ p.1 ∧ p.1 < 2 * n := by
  let N := 2 * n
  change p ∈ bListInit N ++ [(7, 8)] ++ aListInit N ↔ _
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · intro hp
    rcases hp with (hp | rfl) | hp
    · dsimp [bListInit] at hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨k, hk, hp⟩
      rw [List.mem_reverse, List.mem_map] at hk
      rcases hk with ⟨k0, _, rfl⟩
      rw [bUnitInit_mem] at hp
      rcases hp with ⟨x, hx, rfl⟩ | ⟨rfl, hlt⟩
      · have hxp := leftOfB_prop hx
        exact ⟨rfl, ⟨3 * (k0 + 1), by omega⟩, by omega, hxp.1⟩
      · exact ⟨rfl, ⟨3 * (k0 + 1) - 1, by omega⟩, by omega, hlt⟩
    · exact ⟨rfl, ⟨3, by omega⟩, by omega, by omega⟩
    · dsimp [aListInit] at hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨k, hk, hp⟩
      rw [List.mem_map] at hk
      rcases hk with ⟨k0, _, rfl⟩
      rw [aUnitInit_mem] at hp
      rcases hp with ⟨rfl, hlt⟩ | ⟨x, hx, rfl⟩
      · exact ⟨rfl, ⟨3 * (k0 + 1) - 2, by omega⟩, by omega, hlt⟩
      · have hxp := rightOfA_prop (by omega) hx
        exact ⟨rfl, ⟨x / 2, by omega⟩, by omega, hxp.1⟩
  · rintro ⟨hp2, ⟨t, hodd⟩, hge3, hltN⟩
    change p.1 < N at hltN
    have hK : 6 * (35 * blockCount N) - 5 > N := by
      dsimp [blockCount]
      omega
    have hmod : p.1 % 6 = 1 ∨ p.1 % 6 = 3 ∨ p.1 % 6 = 5 := by omega
    rcases hmod with hm1 | hm3 | hm5
    · by_cases h7 : p.1 = 7
      · left; right; exact Prod.ext h7 (by omega)
      · have hp13 : 13 ≤ p.1 := by omega
        let m := (p.1 - 1) / 6
        have hm_ge : 2 ≤ m := by omega
        have hm_eq : p.1 = 6 * m + 1 := by omega
        have hm_le : m + 1 ≤ 35 * blockCount N := by
          dsimp [blockCount]; omega
        by_cases hc1 : cond1 (m + 1) = true
        · right
          dsimp [aListInit]
          rw [List.mem_flatMap]
          refine ⟨m + 1, ?_, ?_⟩
          · rw [List.mem_map]; refine ⟨m, ?_, rfl⟩; rw [List.mem_range]; omega
          · rw [aUnitInit_mem]
            right; refine ⟨p.1, ?_, Prod.ext rfl hp2⟩
            dsimp [rightOfA]
            have h6 : 6 * (m + 1) - 5 = p.1 := by omega
            simp only [hc1, h6, hltN, decide_true, Bool.and_true, ↓reduceIte]
        · have hc1f : cond1 (m + 1) = false := Bool.eq_false_iff.mpr hc1
          by_cases hc2 : cond2 m = true
          · right
            dsimp [aListInit]
            rw [List.mem_flatMap]
            refine ⟨m, ?_, ?_⟩
            · rw [List.mem_map]; refine ⟨m - 1, ?_, by omega⟩; rw [List.mem_range]; omega
            · rw [aUnitInit_mem]
              right; refine ⟨p.1, ?_, Prod.ext rfl hp2⟩
              dsimp [rightOfA]
              have hc1m : cond1 m = false := by
                cases hcm : cond1 m with
                | false => rfl
                | true => exact False.elim (cond1_not_cond2 m ⟨hcm, hc2⟩)
              simp only [hc1m, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                hm_ge, hc1f, Bool.not_false, hc2, ← hm_eq, hltN, decide_true, Bool.and_true]
          · have hc2f : cond2 m = false := Bool.eq_false_iff.mpr hc2
            left; left
            dsimp [bListInit]
            rw [List.mem_flatMap]
            refine ⟨m, ?_, ?_⟩
            · rw [List.mem_reverse, List.mem_map]; refine ⟨m - 1, ?_, by omega⟩
              rw [List.mem_range]; omega
            · rw [bUnitInit_mem]
              left; refine ⟨p.1, ?_, Prod.ext rfl hp2⟩
              dsimp [leftOfB]
              simp only [hm_ge, hc1f, Bool.not_false, hc2f, ← hm_eq, hltN, decide_true,
                Bool.and_true, ↓reduceIte]
    · right
      let k := (p.1 + 3) / 6
      dsimp [aListInit]
      rw [List.mem_flatMap]
      refine ⟨k, ?_, ?_⟩
      · rw [List.mem_map]; refine ⟨k - 1, ?_, by omega⟩
        rw [List.mem_range]; dsimp [blockCount]; omega
      · rw [aUnitInit_mem]
        left; exact ⟨Prod.ext (by omega) (by omega), by omega⟩
    · left; left
      let k := (p.1 + 1) / 6
      dsimp [bListInit]
      rw [List.mem_flatMap]
      refine ⟨k, ?_, ?_⟩
      · rw [List.mem_reverse, List.mem_map]; refine ⟨k - 1, ?_, by omega⟩
        rw [List.mem_range]; dsimp [blockCount]; omega
      · rw [bUnitInit_mem]
        right; exact ⟨Prod.ext (by omega) (by omega), by omega⟩

lemma initList_nodup (N : ℕ) : (initList N).Nodup := by
  dsimp [initList]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨bListInit_nodup N, by simp, ?_⟩
    intro p hp q hq hpq
    simp only [List.mem_singleton] at hq
    subst hq hpq
    dsimp [bListInit] at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨k, hk, hp⟩
    rw [bUnitInit_mem] at hp
    rcases hp with ⟨x, hx, h7⟩ | ⟨h7, _⟩
    · have := leftOfB_prop hx
      simp only [Prod.ext_iff] at h7; omega
    · simp only [Prod.ext_iff] at h7; omega
  · exact aListInit_nodup N
  · intro p hp1 q hp2 hpq
    subst hpq
    simp only [List.mem_append, List.mem_singleton] at hp1
    dsimp [aListInit] at hp2
    rw [List.mem_flatMap] at hp2
    rcases hp2 with ⟨k2, hk2, hp2⟩
    rw [List.mem_map] at hk2
    rcases hk2 with ⟨k20, _, rfl⟩
    rw [aUnitInit_mem] at hp2
    rcases hp1 with hp1 | rfl
    · dsimp [bListInit] at hp1
      rw [List.mem_flatMap] at hp1
      rcases hp1 with ⟨k1, hk1, hp1⟩
      rw [bUnitInit_mem] at hp1
      rcases hp1 with ⟨x1, hx1, rfl⟩ | ⟨rfl, _⟩
      · have h1 := leftOfB_prop hx1
        rcases hp2 with ⟨h2, _⟩ | ⟨x2, hx2, h2⟩
        · simp only [Prod.ext_iff] at h2; omega
        · have h2p := rightOfA_prop (by omega) hx2
          simp only [Prod.ext_iff] at h2
          rcases h2p.2.2.2 with ⟨hc1, hx⟩ | ⟨_, hc1, hc2, hx⟩
          · have : k20 + 1 = k1 + 1 := by omega
            rw [this] at hc1; simp [h1.2.2.2.2.1] at hc1
          · have : k20 + 1 = k1 := by omega
            rw [this] at hc2; simp [h1.2.2.2.2.2.1] at hc2
      · rcases hp2 with ⟨h2, _⟩ | ⟨x2, hx2, h2⟩
        · simp only [Prod.ext_iff] at h2; omega
        · have h2p := rightOfA_prop (by omega) hx2
          simp only [Prod.ext_iff] at h2; omega
    · rcases hp2 with ⟨h2, _⟩ | ⟨x2, hx2, h2⟩
      · simp only [Prod.ext_iff] at h2; omega
      · have h2p := rightOfA_prop (by omega) hx2
        simp only [Prod.ext_iff] at h2; omega

lemma flatPairs_range_pairs (m : ℕ) :
    flatPairs ((List.range m).map (fun j => (2 * j + 3, 2 * j + 4))) =
    (List.range (2 * m)).map (· + 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [List.range_succ, List.map_append, List.map_singleton, flatPairs_append, ih]
    rw [h1, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.map_singleton, List.map_singleton, List.append_assoc]
    simp [flatPairs]

lemma flatPairs_initList_perm (n : ℕ) (hn : 4 ≤ n) :
    (flatPairs (initList (2 * n))).Perm ((List.range (2 * (n - 1))).map (· + 3)) := by
  rw [← flatPairs_range_pairs (n - 1)]
  apply perm_flatPairs_of_perm
  rw [List.perm_ext_iff_of_nodup (initList_nodup (2 * n))]
  · intro p
    rw [initList_mem hn, List.mem_map]
    constructor
    · rintro ⟨hp2, ⟨t, hodd⟩, hge3, hltN⟩
      refine ⟨t - 1, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · exact Prod.ext (by omega) (by omega)
    · rintro ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      exact ⟨rfl, ⟨j + 1, by omega⟩, by omega, by omega⟩
  · exact List.nodup_range.map (fun a b hab => by
      simp only [Prod.ext_iff] at hab; omega)

/-! ### Module D2: 35-Block Conservation, 11-adic Bijection, and fullList_perm -/

lemma cond1_mod_35 (l : ℕ) : cond1 l = cond1 (l % 35) := by
  dsimp [cond1]
  have h1 : (l + 3) % 5 = (l % 35 + 3) % 5 := by omega
  have h2 : (l + 1) % 7 = (l % 35 + 1) % 7 := by omega
  have h3 : l % 5 = (l % 35) % 5 := by omega
  have h4 : (l + 3) % 7 = (l % 35 + 3) % 7 := by omega
  rw [h1, h2, h3, h4]

lemma cond2_mod_35 (l : ℕ) : cond2 l = cond2 (l % 35) := by
  dsimp [cond2]
  have h1 : (l + 1) % 5 = (l % 35 + 1) % 5 := by omega
  have h2 : (l + 3) % 5 = (l % 35 + 3) % 5 := by omega
  have h3 : (l + 1) % 7 = (l % 35 + 1) % 7 := by omega
  have h4 : (l + 3) % 7 = (l % 35 + 3) % 7 := by omega
  have h5 : l % 5 = (l % 35) % 5 := by omega
  have h6 : (l + 2) % 5 = (l % 35 + 2) % 5 := by omega
  rw [h1, h2, h3, h4, h5, h6]

lemma flatMap_35_blocks {α : Type*} (Q : ℕ) (f : ℕ → List α) :
    ((List.range (35 * Q)).map (· + 1)).flatMap f =
    (List.range Q).flatMap (fun q0 => ((List.range 35).map (fun r => 35 * q0 + r + 1)).flatMap f) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hmul : 35 * (Q + 1) = 35 * Q + 35 := by omega
    have hQ : List.range (Q + 1) = List.range Q ++ [Q] := List.range_succ
    rw [hmul, List.range_add, List.map_append, List.flatMap_append, ih,
      hQ, List.flatMap_append, List.flatMap_singleton]
    simp only [List.map_map, Function.comp_def]

lemma range35_split_a :
    List.range 35 = List.range 16 ++ [16, 17, 18] ++ (List.range 16).map (· + 19) := by
  decide

lemma range35_split_b :
    List.range 35 = List.range 32 ++ [32, 33, 34] := by
  decide

def aBlockRem (N q : ℕ) : List (ℕ × ℕ) :=
  let m := 210 * q - 105
  if m + 1 ≤ N ∧ 11 ∣ m then [(m, m - 1)] else []

def aBlockChain (N q : ℕ) : List (ℕ × ℕ) :=
  let m := 210 * q - 105
  if ¬ (11 ∣ m) ∧ 11 * m ≤ N then aChain N m else []

def aBlockUsed12 (N q : ℕ) : List (ℕ × ℕ) :=
  let m := 210 * q - 105
  if m + 7 ≤ N ∧ N < m + 11 ∧ ¬ (11 ∣ m) then [(1, 2)] else []

def bBlockRem (N q : ℕ) : List (ℕ × ℕ) :=
  let m := 210 * q
  if m + 2 ≤ N ∧ 11 ∣ m then [(m + 1, m)] else []

def bBlockChain (N q : ℕ) : List (ℕ × ℕ) :=
  let m := 210 * q
  if ¬ (11 ∣ m) ∧ 11 * m < N then bChain N m else []

def bBlockUsed12 (N q : ℕ) : List (ℕ × ℕ) :=
  let m := 210 * q
  if N = m ∧ 11 ∣ m then [(1, 2)] else []

lemma aUnit_eq_aUnitInit_of_mod {N k : ℕ}
    (h17 : k % 35 ≠ 17) (h18 : k % 35 ≠ 18) (h19 : k % 35 ≠ 19) :
    aUnit N k = aUnitInit N k := by
  dsimp [aUnit]
  simp only [beq_iff_eq, h17, h18, h19, ↓reduceIte]

lemma bUnit_eq_bUnitInit_of_mod {N k : ℕ}
    (h0 : k % 35 ≠ 0) (h34 : k % 35 ≠ 34) (h33 : k % 35 ≠ 33) :
    bUnit N k = bUnitInit N k := by
  dsimp [bUnit]
  simp only [beq_iff_eq, h0, h34, h33, ↓reduceIte]

lemma aBlock_perm (N q0 : ℕ) (hN : Even N) :
    let q := q0 + 1
    let idx := (List.range 35).map (fun r => 35 * q0 + r + 1)
    (flatPairs (idx.flatMap (aUnit N)) ++ flatPairs (aBlockRem N q)).Perm
      (flatPairs (idx.flatMap (aUnitInit N)) ++ flatPairs (aBlockChain N q) ++
        flatPairs (aBlockUsed12 N q)) := by
  intro q idx
  have hsplit : idx = ((List.range 16).map (fun r => 35 * q0 + r + 1)) ++
      [35 * q0 + 17, 35 * q0 + 18, 35 * q0 + 19] ++
      (((List.range 16).map (· + 19)).map (fun r => 35 * q0 + r + 1)) := by
    dsimp [idx]
    conv_lhs => rw [range35_split_a]
    simp [List.map_append]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    flatPairs_append, flatPairs_append, flatPairs_append, flatPairs_append]
  have heq1 : ((List.range 16).map (fun r => 35 * q0 + r + 1)).flatMap (aUnit N) =
      ((List.range 16).map (fun r => 35 * q0 + r + 1)).flatMap (aUnitInit N) := by
    apply List.flatMap_congr
    intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨r, hr, rfl⟩
    rw [List.mem_range] at hr
    exact aUnit_eq_aUnitInit_of_mod (by omega) (by omega) (by omega)
  have heq3 : (((List.range 16).map (· + 19)).map (fun r => 35 * q0 + r + 1)).flatMap (aUnit N) =
      (((List.range 16).map (· + 19)).map (fun r => 35 * q0 + r + 1)).flatMap (aUnitInit N) := by
    apply List.flatMap_congr
    intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨r, hr, rfl⟩
    rw [List.mem_map] at hr
    rcases hr with ⟨r', hr', rfl⟩
    rw [List.mem_range] at hr'
    exact aUnit_eq_aUnitInit_of_mod (by omega) (by omega) (by omega)
  rw [heq1, heq3]
  -- Now cancel the identical prefix and suffix flatPairs!
  set P1 := flatPairs (((List.range 16).map (fun r => 35 * q0 + r + 1)).flatMap (aUnitInit N))
  set P3 := flatPairs ((((List.range 16).map (· + 19)).map (fun r => 35 * q0 + r + 1)).flatMap (aUnitInit N))
  set M_new := flatPairs ([35 * q0 + 17, 35 * q0 + 18, 35 * q0 + 19].flatMap (aUnit N))
  set M_old := flatPairs ([35 * q0 + 17, 35 * q0 + 18, 35 * q0 + 19].flatMap (aUnitInit N))
  suffices hmid : (M_new ++ flatPairs (aBlockRem N q)).Perm
      (M_old ++ flatPairs (aBlockChain N q) ++ flatPairs (aBlockUsed12 N q)) by
    have hmid' : (M_new : Multiset ℕ) + ↑(flatPairs (aBlockRem N q)) =
        ↑M_old + ↑(flatPairs (aBlockChain N q)) + ↑(flatPairs (aBlockUsed12 N q)) :=
      Multiset.coe_eq_coe.mpr hmid
    rw [← Multiset.coe_eq_coe]
    calc (P1 : Multiset ℕ) + M_new + P3 + ↑(flatPairs (aBlockRem N q))
        = (P1 : Multiset ℕ) + P3 + (M_new + ↑(flatPairs (aBlockRem N q))) := by ac_rfl
      _ = (P1 : Multiset ℕ) + P3 +
            (M_old + ↑(flatPairs (aBlockChain N q)) + ↑(flatPairs (aBlockUsed12 N q))) := by
          rw [hmid']
      _ = (P1 : Multiset ℕ) + M_old + P3 +
            ↑(flatPairs (aBlockChain N q)) + ↑(flatPairs (aBlockUsed12 N q)) := by ac_rfl
  -- Now prove hmid!
  dsimp [M_new, M_old]
  have h17 : (35 * q0 + 17) % 35 = 17 := by omega
  have h18 : (35 * q0 + 18) % 35 = 18 := by omega
  have h19 : (35 * q0 + 19) % 35 = 19 := by omega
  have ha17 : aUnit N (35 * q0 + 17) =
      if 6 * (35 * q0 + 17) - 3 < N then [(6 * (35 * q0 + 17) - 3, 6 * (35 * q0 + 17) - 2)] else [] := by
    dsimp [aUnit]; simp [h17]
  have ha18 : aUnit N (35 * q0 + 18) = aSpecial N q := by
    dsimp [aUnit]
    have hq : (35 * q0 + 18 + 17) / 35 = q := by dsimp [q]; omega
    simp [h18, hq]
  have ha19 : aUnit N (35 * q0 + 19) = [] := by
    dsimp [aUnit]; simp [h19]
  -- Evaluate rightOfA on 35*q0+17, 35*q0+18, 35*q0+19:
  have hr17 : rightOfA N (35 * q0 + 17) =
      if 210 * q - 107 < N then some (210 * q - 107) else none := by
    dsimp [rightOfA]
    have hc1 : cond1 (35 * q0 + 17) = false := by
      rw [cond1_mod_35, h17]; decide
    have hc1n : cond1 (35 * q0 + 17 + 1) = false := by
      rw [cond1_mod_35, show (35 * q0 + 17 + 1) % 35 = 18 by omega]; decide
    have hc2 : cond2 (35 * q0 + 17) = true := by
      rw [cond2_mod_35, h17]; decide
    have hge : 2 ≤ 35 * q0 + 17 := by omega
    have hval : 6 * (35 * q0 + 17) + 1 = 210 * q - 107 := by dsimp [q]; omega
    simp [hc1, hc1n, hc2, hge, hval]
  have hr18 : rightOfA N (35 * q0 + 18) = none := by
    dsimp [rightOfA]
    have hc1 : cond1 (35 * q0 + 18) = false := by
      rw [cond1_mod_35, h18]; decide
    have hc1n : cond1 (35 * q0 + 18 + 1) = false := by
      rw [cond1_mod_35, show (35 * q0 + 18 + 1) % 35 = 19 by omega]; decide
    have hc2 : cond2 (35 * q0 + 18) = false := by
      rw [cond2_mod_35, h18]; decide
    simp [hc1, hc1n, hc2]
  have hr19 : rightOfA N (35 * q0 + 19) =
      if 210 * q - 95 < N then some (210 * q - 95) else none := by
    dsimp [rightOfA]
    have hc1 : cond1 (35 * q0 + 19) = false := by
      rw [cond1_mod_35, h19]; decide
    have hc1n : cond1 (35 * q0 + 19 + 1) = false := by
      rw [cond1_mod_35, show (35 * q0 + 19 + 1) % 35 = 20 by omega]; decide
    have hc2 : cond2 (35 * q0 + 19) = true := by
      rw [cond2_mod_35, h19]; decide
    have hge : 2 ≤ 35 * q0 + 19 := by omega
    have hval : 6 * (35 * q0 + 19) + 1 = 210 * q - 95 := by dsimp [q]; omega
    simp [hc1, hc1n, hc2, hge, hval]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ha17, ha18, ha19]
  -- Cancel the leading (6*(35*q0+17)-3, 6*(35*q0+17)-2) term!
  dsimp [aUnitInit]
  rw [hr17, hr18, hr19]
  simp only [flatPairs_append, List.append_assoc]
  apply List.Perm.append_left
  -- Now compare aSpecial N q ++ aBlockRem vs (rest of old) ++ aBlockChain ++ aBlockUsed12!
  set m := 210 * q - 105
  have hm_ge : 105 ≤ m := by dsimp [m, q]; omega
  have hm_odd : Odd m := by dsimp [m, q]; exact ⟨105 * (q0 + 1) - 53, by omega⟩
  have h17_val : 210 * q - 107 = m - 2 := by dsimp [m]; omega
  have h18_val : 6 * (35 * q0 + 18) - 3 = m := by dsimp [m, q]; omega
  have h19_val : 6 * (35 * q0 + 19) - 3 = m + 6 := by dsimp [m, q]; omega
  have h19r_val : 210 * q - 95 = m + 10 := by dsimp [m]; omega
  rw [h17_val, h18_val, h19_val, h19r_val]
  have h17_add : m - 2 + 1 = m - 1 := by omega
  have h19r_add : m + 10 + 1 = m + 11 := by omega
  have h18_sub : 6 * (35 * q0 + 18) - 2 = m + 1 := by dsimp [m, q]; omega
  have h19_sub : 6 * (35 * q0 + 19) - 2 = m + 7 := by dsimp [m, q]; omega
  rw [h18_sub, h19_sub]
  dsimp [aSpecial, aBlockRem, aBlockChain, aBlockUsed12]
  have hm_rfl : 210 * q - 105 = m := rfl
  simp only [hm_rfl]
  obtain ⟨kN, hkN⟩ := hN
  -- Case split on N relative to m-1, m+1, m+7, m+11, 11*m and 11∣m, 11∣m-1!
  by_cases hNm1 : N < m - 1
  · have hm2 : ¬ (m - 2 < N) := by omega
    have hm0 : ¬ (m < N) := by omega
    have hm6 : ¬ (m + 6 < N) := by omega
    have hm10 : ¬ (m + 10 < N) := by omega
    have hm1le : ¬ (m + 1 ≤ N) := by omega
    have hm11 : ¬ (11 * m ≤ N) := by omega
    have hm7 : ¬ (m + 7 ≤ N) := by omega
    simp [hNm1, hm2, hm0, hm6, hm10, hm1le, hm11, hm7]
  · by_cases hNp1 : N < m + 1
    · have hm2 : m - 2 < N := by omega
      have hm0 : ¬ (m < N) := by omega
      have hm6 : ¬ (m + 6 < N) := by omega
      have hm10 : ¬ (m + 10 < N) := by omega
      have hm1le : ¬ (m + 1 ≤ N) := by omega
      have hm11 : ¬ (11 * m ≤ N) := by omega
      have hm7 : ¬ (m + 7 ≤ N) := by omega
      simp [hNm1, hNp1, hm2, hm0, hm6, hm10, hm1le, hm11, hm7, h17_add]
    · have hm2 : m - 2 < N := by omega
      have hm0 : m < N := by omega
      have hm1le : m + 1 ≤ N := by omega
      by_cases hNp7 : N < m + 7
      · have hm6 : ¬ (m + 6 < N) := by omega
        have hm10 : ¬ (m + 10 < N) := by omega
        have hm11 : ¬ (11 * m ≤ N) := by omega
        have hm7 : ¬ (m + 7 ≤ N) := by omega
        by_cases h11 : 11 ∣ m
        · simp [hNm1, hNp1, hNp7, h11, hm2, hm0, hm6, hm10, hm1le, hm11, hm7, h17_add]
          rw [← Multiset.coe_eq_coe]
          simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
          ac_rfl
        · simp [hNm1, hNp1, hNp7, h11, hm2, hm0, hm6, hm10, hm1le, hm11, hm7, h17_add]
      · have hm6 : m + 6 < N := by omega
        have hm7 : m + 7 ≤ N := by omega
        by_cases hNp11 : N < m + 11
        · have hm10 : ¬ (m + 10 < N) := by omega
          have hm11 : ¬ (11 * m ≤ N) := by omega
          by_cases h11 : 11 ∣ m
          · simp [hNm1, hNp1, hNp7, hNp11, h11, hm2, hm0, hm6, hm10, hm1le, hm11, hm7, h17_add]
            rw [← Multiset.coe_eq_coe]
            simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
            ac_rfl
          · simp [hNm1, hNp1, hNp7, hNp11, h11, hm2, hm0, hm6, hm10, hm1le, hm11, hm7, h17_add]
            rw [← Multiset.coe_eq_coe]
            simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
            ac_rfl
        · have hm10 : m + 10 < N := by omega
          by_cases h11 : 11 ∣ m
          · simp [hNm1, hNp1, hNp7, hNp11, h11, hm2, hm0, hm6, hm10, hm1le, h17_add, h19r_add]
            rw [← Multiset.coe_eq_coe]
            simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
            ac_rfl
          · by_cases hN11m : N < 11 * m
            · have h11le : ¬ (11 * m ≤ N) := by omega
              simp [hNm1, hNp1, hNp7, hNp11, h11, hN11m, h11le, hm2, hm0, hm6, hm10, hm1le,
                h17_add, h19r_add]
              rw [← Multiset.coe_eq_coe]
              simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
              ac_rfl
            · have h11le : 11 * m ≤ N := by omega
              by_cases h11m1 : 11 ∣ m - 1
              · simp [hNm1, hNp1, hNp7, hNp11, h11, hN11m, h11le, h11m1, hm2, hm0, hm6, hm10,
                  hm1le, h17_add, h19r_add, flatPairs_append]
                have hrev : (↑(flatPairs (aChain N m).reverse) : Multiset ℕ) =
                    ↑(flatPairs (aChain N m)) :=
                  Multiset.coe_eq_coe.mpr (flatPairs_reverse (aChain N m))
                rw [← Multiset.coe_eq_coe]
                simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, hrev]
                ac_rfl
              · simp [hNm1, hNp1, hNp7, hNp11, h11, hN11m, h11le, h11m1, hm2, hm0, hm6, hm10,
                  hm1le, h17_add, h19r_add, flatPairs_append]
                rw [← Multiset.coe_eq_coe]
                simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
                ac_rfl

lemma bBlock_perm (N q0 : ℕ) (hN : Even N) :
    let q := q0 + 1
    let idx := (List.range 35).map (fun r => 35 * q0 + r + 1)
    (flatPairs (idx.flatMap (bUnit N)) ++ flatPairs (bBlockRem N q)).Perm
      (flatPairs (idx.flatMap (bUnitInit N)) ++ flatPairs (bBlockChain N q) ++
        flatPairs (bBlockUsed12 N q)) := by
  intro q idx
  have hsplit : idx = ((List.range 32).map (fun r => 35 * q0 + r + 1)) ++
      [35 * q0 + 33, 35 * q0 + 34, 35 * q0 + 35] := by
    dsimp [idx]
    conv_lhs => rw [range35_split_b]
    simp [List.map_append]
  rw [hsplit, List.flatMap_append, List.flatMap_append, flatPairs_append, flatPairs_append]
  have heq1 : ((List.range 32).map (fun r => 35 * q0 + r + 1)).flatMap (bUnit N) =
      ((List.range 32).map (fun r => 35 * q0 + r + 1)).flatMap (bUnitInit N) := by
    apply List.flatMap_congr
    intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨r, hr, rfl⟩
    rw [List.mem_range] at hr
    exact bUnit_eq_bUnitInit_of_mod (by omega) (by omega) (by omega)
  rw [heq1]
  set P1 := flatPairs (((List.range 32).map (fun r => 35 * q0 + r + 1)).flatMap (bUnitInit N))
  set M_new := flatPairs ([35 * q0 + 33, 35 * q0 + 34, 35 * q0 + 35].flatMap (bUnit N))
  set M_old := flatPairs ([35 * q0 + 33, 35 * q0 + 34, 35 * q0 + 35].flatMap (bUnitInit N))
  suffices hmid : (M_new ++ flatPairs (bBlockRem N q)).Perm
      (M_old ++ flatPairs (bBlockChain N q) ++ flatPairs (bBlockUsed12 N q)) by
    have hmid' : (M_new : Multiset ℕ) + ↑(flatPairs (bBlockRem N q)) =
        ↑M_old + ↑(flatPairs (bBlockChain N q)) + ↑(flatPairs (bBlockUsed12 N q)) :=
      Multiset.coe_eq_coe.mpr hmid
    rw [← Multiset.coe_eq_coe]
    calc (P1 : Multiset ℕ) + M_new + ↑(flatPairs (bBlockRem N q))
        = (P1 : Multiset ℕ) + (M_new + ↑(flatPairs (bBlockRem N q))) := by ac_rfl
      _ = (P1 : Multiset ℕ) +
            (M_old + ↑(flatPairs (bBlockChain N q)) + ↑(flatPairs (bBlockUsed12 N q))) := by
          rw [hmid']
      _ = (P1 : Multiset ℕ) + M_old +
            ↑(flatPairs (bBlockChain N q)) + ↑(flatPairs (bBlockUsed12 N q)) := by ac_rfl
  dsimp [M_new, M_old]
  have h33 : (35 * q0 + 33) % 35 = 33 := by omega
  have h34 : (35 * q0 + 34) % 35 = 34 := by omega
  have h35 : (35 * q0 + 35) % 35 = 0 := by omega
  have hb33 : bUnit N (35 * q0 + 33) =
      if 6 * (35 * q0 + 33) - 1 < N then [(6 * (35 * q0 + 33) - 1, 6 * (35 * q0 + 33))] else [] := by
    dsimp [bUnit]; simp [h33]
  have hb34 : bUnit N (35 * q0 + 34) = [] := by
    dsimp [bUnit]; simp [h34]
  have hb35 : bUnit N (35 * q0 + 35) = bSpecial N q := by
    dsimp [bUnit]
    have hq : (35 * q0 + 35) / 35 = q := by dsimp [q]; omega
    simp [h35, hq]
  have hl33 : leftOfB N (35 * q0 + 33) =
      if 210 * q - 11 < N then some (210 * q - 11) else none := by
    dsimp [leftOfB]
    have hc1 : cond1 (35 * q0 + 33 + 1) = false := by
      rw [cond1_mod_35, show (35 * q0 + 33 + 1) % 35 = 34 by omega]; decide
    have hc2 : cond2 (35 * q0 + 33) = false := by
      rw [cond2_mod_35, h33]; decide
    have hge : 2 ≤ 35 * q0 + 33 := by omega
    have hval : 6 * (35 * q0 + 33) + 1 = 210 * q - 11 := by dsimp [q]; omega
    simp [hc1, hc2, hge, hval]
  have hl34 : leftOfB N (35 * q0 + 34) = none := by
    dsimp [leftOfB]
    have hc1 : cond1 (35 * q0 + 34 + 1) = false := by
      rw [cond1_mod_35, show (35 * q0 + 34 + 1) % 35 = 0 by omega]; decide
    have hc2 : cond2 (35 * q0 + 34) = true := by
      rw [cond2_mod_35, h34]; decide
    simp [hc1, hc2]
  have hl35 : leftOfB N (35 * q0 + 35) =
      if 210 * q + 1 < N then some (210 * q + 1) else none := by
    dsimp [leftOfB]
    have hc1 : cond1 (35 * q0 + 35 + 1) = false := by
      rw [cond1_mod_35, show (35 * q0 + 35 + 1) % 35 = 1 by omega]; decide
    have hc2 : cond2 (35 * q0 + 35) = false := by
      rw [cond2_mod_35, h35]; decide
    have hge : 2 ≤ 35 * q0 + 35 := by omega
    have hval : 6 * (35 * q0 + 35) + 1 = 210 * q + 1 := by dsimp [q]; omega
    simp [hc1, hc2, hge, hval]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hb33, hb34, hb35]
  dsimp [bUnitInit]
  rw [hl33, hl34, hl35]
  set m := 210 * q
  have hm_ge : 210 ≤ m := by dsimp [m, q]; omega
  have h33_val : 6 * (35 * q0 + 33) - 1 = m - 13 := by dsimp [m, q]; omega
  have h33_top : 6 * (35 * q0 + 33) = m - 12 := by dsimp [m, q]; omega
  have hl33_val : m - 11 = m - 11 := rfl
  have h34_val : 6 * (35 * q0 + 34) - 1 = m - 7 := by dsimp [m, q]; omega
  have h34_top : 6 * (35 * q0 + 34) = m - 6 := by dsimp [m, q]; omega
  have hl35_val : m + 1 = m + 1 := rfl
  have h35_val : 6 * (35 * q0 + 35) - 1 = m - 1 := by dsimp [m, q]; omega
  have h35_top : 6 * (35 * q0 + 35) = m := by dsimp [m, q]; omega
  rw [h33_val, h33_top, h34_val, h34_top, h35_val, h35_top]
  have hm11_add : m - 11 + 1 = m - 10 := by omega
  have hm1_add : m - 1 + 1 = m := by omega
  have hm1_sub : m + 1 + 1 = m + 2 := by omega
  -- Cancel the trailing (m-13, m-12) term? Wait: on LHS it is BEFORE bSpecial, on RHS it is AFTER hl33!
  -- Using Multiset handles everything cleanly without cancelling first!
  dsimp [bSpecial, bBlockRem, bBlockChain, bBlockUsed12]
  have hm_rfl : 210 * q = m := rfl
  simp only [hm_rfl]
  obtain ⟨kN, hkN⟩ := hN
  by_cases hNm10 : N < m - 10
  · have hm11 : ¬ (m - 11 < N) := by omega
    have hm7 : ¬ (m - 7 < N) := by omega
    have hm1 : ¬ (m + 1 < N) := by omega
    have hm_1 : ¬ (m - 1 < N) := by omega
    have hNeq : N ≠ m := by omega
    have hm2 : ¬ (m + 2 ≤ N) := by omega
    have h11m : ¬ (11 * m < N) := by omega
    simp [hNm10, hm11, hm7, hm1, hm_1, hNeq, hm2, h11m]
  · by_cases hNm6 : N < m - 6
    · have hm11 : m - 11 < N := by omega
      have hm7 : ¬ (m - 7 < N) := by omega
      have hm1 : ¬ (m + 1 < N) := by omega
      have hm_1 : ¬ (m - 1 < N) := by omega
      have hNeq : N ≠ m := by omega
      have hm2 : ¬ (m + 2 ≤ N) := by omega
      have h11m : ¬ (11 * m < N) := by omega
      simp [hNm10, hNm6, hm11, hm7, hm1, hm_1, hNeq, hm2, h11m, hm11_add, flatPairs_append]
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      ac_rfl
    · have hm11 : m - 11 < N := by omega
      have hm7 : m - 7 < N := by omega
      by_cases hNm : N < m
      · have hm1 : ¬ (m + 1 < N) := by omega
        have hm_1 : ¬ (m - 1 < N) := by omega
        have hNeq : N ≠ m := by omega
        have hm2 : ¬ (m + 2 ≤ N) := by omega
        have h11m : ¬ (11 * m < N) := by omega
        simp [hNm10, hNm6, hNm, hm11, hm7, hm1, hm_1, hNeq, hm2, h11m, hm11_add, flatPairs_append]
        rw [← Multiset.coe_eq_coe]
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        ac_rfl
      · by_cases hNeqm : N = m
        · have hm_1 : m - 1 < N := by omega
          have hm1 : ¬ (m + 1 < N) := by omega
          have hm2 : ¬ (m + 2 ≤ N) := by omega
          have h11m : ¬ (11 * m < N) := by omega
          by_cases h11 : 11 ∣ m
          · simp [hNm10, hNm6, hNm, if_pos hNeqm, h11, hm11, hm7, hm1, hm_1, hm2, h11m,
              hm11_add, flatPairs_append]
            rw [← Multiset.coe_eq_coe]
            simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
            ac_rfl
          · simp [hNm10, hNm6, hNm, if_pos hNeqm, h11, hm11, hm7, hm1, hm_1, hm2, h11m,
              hm11_add, flatPairs_append]
            rw [← Multiset.coe_eq_coe]
            simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
            ac_rfl
        · have hm_1 : m - 1 < N := by omega
          have hm1 : m + 1 < N := by omega
          have hm2 : m + 2 ≤ N := by omega
          by_cases h11 : 11 ∣ m
          · simp [hNm10, hNm6, hNm, hNeqm, h11, hm11, hm7, hm1, hm_1, hm2, hm11_add, hm1_sub,
              flatPairs_append]
            rw [← Multiset.coe_eq_coe]
            simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
            ac_rfl
          · by_cases hN11m : N ≤ 11 * m
            · have h11lt : ¬ (11 * m < N) := by omega
              simp [hNm10, hNm6, hNm, hNeqm, h11, hN11m, h11lt, hm11, hm7, hm1, hm_1, hm2,
                hm11_add, hm1_sub, flatPairs_append]
              rw [← Multiset.coe_eq_coe]
              simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
              ac_rfl
            · have h11lt : 11 * m < N := by omega
              by_cases h11m1 : 11 ∣ m + 1
              · simp [hNm10, hNm6, hNm, hNeqm, h11, hN11m, h11lt, h11m1, hm11, hm7, hm1, hm_1,
                  hm2, hm11_add, hm1_sub, flatPairs_append]
                have hrev : (↑(flatPairs (bChain N m).reverse) : Multiset ℕ) =
                    ↑(flatPairs (bChain N m)) :=
                  Multiset.coe_eq_coe.mpr (flatPairs_reverse (bChain N m))
                rw [← Multiset.coe_eq_coe]
                simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, hrev]
                ac_rfl
              · simp [hNm10, hNm6, hNm, hNeqm, h11, hN11m, h11lt, h11m1, hm11, hm7, hm1, hm_1,
                  hm2, hm11_add, hm1_sub, flatPairs_append]
                rw [← Multiset.coe_eq_coe]
                simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
                ac_rfl

def strip11Aux (fuel c : ℕ) : ℕ :=
  match fuel with
  | 0 => c
  | f + 1 => if 11 ∣ c then strip11Aux f (c / 11) else c

def strip11 (c : ℕ) : ℕ := strip11Aux c c

lemma strip11Aux_fuel_ge {f1 f2 c : ℕ} (hc : 1 ≤ c) (h1 : c ≤ f1) (h2 : c ≤ f2) :
    strip11Aux f1 c = strip11Aux f2 c := by
  induction f1 generalizing f2 c with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [strip11Aux]
      split_ifs with h11
      · have hdiv : 1 ≤ c / 11 := Nat.div_pos (Nat.le_of_dvd hc h11) (by decide)
        have hlt : c / 11 < c := Nat.div_lt_self hc (by decide)
        exact ih hdiv (by omega) (by omega)
      · rfl

lemma strip11_mul_eleven {c : ℕ} (hc : 1 ≤ c) : strip11 (11 * c) = strip11 c := by
  dsimp [strip11]
  have h1 : 11 * c = (11 * c - 1) + 1 := by omega
  conv_lhs => arg 1; rw [h1]
  rw [strip11Aux]
  have hdvd : 11 ∣ 11 * c := dvd_mul_right 11 c
  rw [if_pos hdvd]
  have hdiv : (11 * c) / 11 = c := Nat.mul_div_right c (by decide)
  rw [hdiv]
  exact strip11Aux_fuel_ge hc (by omega) (le_rfl)

lemma strip11Aux_props {fuel c : ℕ} (hc : 1 ≤ c) (hf : c ≤ fuel) :
    1 ≤ strip11Aux fuel c ∧ ¬ (11 ∣ strip11Aux fuel c) ∧
    (∃ j : ℕ, c = 11 ^ j * strip11Aux fuel c) := by
  induction fuel generalizing c with
  | zero => omega
  | succ f ih =>
    simp only [strip11Aux]
    split_ifs with h11
    · have hdiv : 1 ≤ c / 11 := Nat.div_pos (Nat.le_of_dvd hc h11) (by decide)
      have hlt : c / 11 < c := Nat.div_lt_self hc (by decide)
      obtain ⟨hp, hnd, j, hj⟩ := ih hdiv (by omega)
      refine ⟨hp, hnd, j + 1, ?_⟩
      have hmul : 11 * (c / 11) = c := Nat.mul_div_cancel' h11
      calc c = 11 * (c / 11) := hmul.symm
        _ = 11 * (11 ^ j * strip11Aux f (c / 11)) := by conv_lhs => rw [hj]
        _ = 11 ^ (j + 1) * strip11Aux f (c / 11) := by ring
    · exact ⟨hc, h11, 0, by ring⟩

lemma strip11_props {c : ℕ} (hc : 1 ≤ c) :
    1 ≤ strip11 c ∧ ¬ (11 ∣ strip11 c) ∧ (∃ j : ℕ, c = 11 ^ j * strip11 c) :=
  strip11Aux_props hc le_rfl

lemma strip11_of_not_dvd {c : ℕ} (h : ¬ (11 ∣ c)) : strip11 c = c := by
  cases c with
  | zero => simp at h
  | succ c' => simp [strip11, strip11Aux, h]

lemma mod210_mul11_105 (x : ℕ) : (11 * x) % 210 = 105 ↔ x % 210 = 105 := by
  have hcop : Nat.Coprime 210 11 := by decide
  have hiff1 : (11 * x) % 210 = 105 ↔ 210 ∣ 11 * x + 105 := by omega
  have hiff2 : x % 210 = 105 ↔ 210 ∣ x + 105 := by omega
  rw [hiff1, hiff2]
  have heq : 11 * (x + 105) = (11 * x + 105) + 5 * 210 := by omega
  constructor
  · intro h
    have hd : 210 ∣ 11 * (x + 105) := by
      rw [heq]; exact dvd_add h (dvd_mul_left 210 5)
    exact hcop.dvd_of_dvd_mul_left hd
  · intro h
    have hd : 210 ∣ (11 * x + 105) + 5 * 210 := by
      rw [← heq]; exact dvd_mul_of_dvd_right h 11
    exact (Nat.dvd_add_left (dvd_mul_left 210 5)).mp hd

lemma mod210_mul11_0 (x : ℕ) : (11 * x) % 210 = 0 ↔ x % 210 = 0 := by
  have hcop : Nat.Coprime 210 11 := by decide
  constructor
  · intro h
    have hd : 210 ∣ 11 * x := Nat.dvd_of_mod_eq_zero h
    exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hd)
  · intro h
    have hd : 210 ∣ x := Nat.dvd_of_mod_eq_zero h
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd 11)

lemma strip11_mod210_105 {c : ℕ} (hc : 1 ≤ c) (hmod : c % 210 = 105) :
    (strip11 c) % 210 = 105 := by
  obtain ⟨_, _, j, hj⟩ := strip11_props hc
  rw [hj] at hmod
  clear hj
  induction j with
  | zero => simpa using hmod
  | succ j ih =>
    apply ih
    rw [pow_succ', mul_assoc, mod210_mul11_105] at hmod
    exact hmod

lemma strip11_mod210_0 {c : ℕ} (hc : 1 ≤ c) (hmod : c % 210 = 0) :
    (strip11 c) % 210 = 0 := by
  obtain ⟨_, _, j, hj⟩ := strip11_props hc
  rw [hj] at hmod
  clear hj
  induction j with
  | zero => simpa using hmod
  | succ j ih =>
    apply ih
    rw [pow_succ', mul_assoc, mod210_mul11_0] at hmod
    exact hmod

lemma aChainAux_mem_props {N cur fuel : ℕ} (hcur : 1 ≤ cur) (hdvd : 11 ∣ cur)
    {p : ℕ × ℕ} (hp : p ∈ aChainAux N cur fuel) :
    strip11 p.1 = strip11 cur ∧ cur ≤ p.1 ∧ p.1 < N ∧ p.2 = p.1 - 1 ∧ 11 ∣ p.1 := by
  induction fuel generalizing cur with
  | zero => simp [aChainAux] at hp
  | succ f ih =>
    simp only [aChainAux] at hp
    split_ifs at hp with hlt
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨rfl, le_rfl, hlt, rfl, hdvd⟩
      · obtain ⟨hs, hle, hlt', hp2, hp11⟩ := ih (by omega) (dvd_mul_of_dvd_right hdvd 11) hp
        rw [strip11_mul_eleven hcur] at hs
        exact ⟨hs, by omega, hlt', hp2, hp11⟩
    · simp at hp

lemma bChainAux_mem_props {N cur fuel : ℕ} (hcur : 1 ≤ cur) (hdvd : 11 ∣ cur)
    {p : ℕ × ℕ} (hp : p ∈ bChainAux N cur fuel) :
    strip11 p.2 = strip11 cur ∧ cur ≤ p.2 ∧ p.2 < N ∧ p.1 = p.2 + 1 ∧ 11 ∣ p.2 := by
  induction fuel generalizing cur with
  | zero => simp [bChainAux] at hp
  | succ f ih =>
    simp only [bChainAux] at hp
    split_ifs at hp with hlt
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨rfl, le_rfl, hlt, rfl, hdvd⟩
      · obtain ⟨hs, hle, hlt', hp1, hp11⟩ := ih (by omega) (dvd_mul_of_dvd_right hdvd 11) hp
        rw [strip11_mul_eleven hcur] at hs
        exact ⟨hs, by omega, hlt', hp1, hp11⟩
    · simp at hp

lemma aChainAux_nodup {N cur fuel : ℕ} (hcur : 1 ≤ cur) (hdvd : 11 ∣ cur) :
    (aChainAux N cur fuel).Nodup := by
  induction fuel generalizing cur with
  | zero => simp [aChainAux]
  | succ f ih =>
    simp only [aChainAux]
    split_ifs with hlt
    · rw [List.nodup_cons]
      refine ⟨?_, ih (by omega) (dvd_mul_of_dvd_right hdvd 11)⟩
      intro hmem
      have hpr := aChainAux_mem_props (by omega) (dvd_mul_of_dvd_right hdvd 11) hmem
      omega
    · simp

lemma bChainAux_nodup {N cur fuel : ℕ} (hcur : 1 ≤ cur) (hdvd : 11 ∣ cur) :
    (bChainAux N cur fuel).Nodup := by
  induction fuel generalizing cur with
  | zero => simp [bChainAux]
  | succ f ih =>
    simp only [bChainAux]
    split_ifs with hlt
    · rw [List.nodup_cons]
      refine ⟨?_, ih (by omega) (dvd_mul_of_dvd_right hdvd 11)⟩
      intro hmem
      have hpr := bChainAux_mem_props (by omega) (dvd_mul_of_dvd_right hdvd 11) hmem
      omega
    · simp

lemma mem_aChainAux_of_pow {j N cur fuel : ℕ}
    (hcur : 1 ≤ cur) (hlt : 11 ^ j * cur < N) (hf : N ≤ cur + fuel) :
    (11 ^ j * cur, 11 ^ j * cur - 1) ∈ aChainAux N cur fuel := by
  induction j generalizing cur fuel with
  | zero =>
    have hlt0 : cur < N := by simpa using hlt
    cases fuel with
    | zero => omega
    | succ f => simp [aChainAux, hlt0]
  | succ j ih =>
    have hlt0 : cur < N := by
      have : cur ≤ 11 ^ (j + 1) * cur := Nat.le_mul_of_pos_left cur (by positivity)
      omega
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [aChainAux, hlt0, ↓reduceIte, List.mem_cons]
      right
      have heq : 11 ^ (j + 1) * cur = 11 ^ j * (11 * cur) := by ring
      rw [heq]
      exact ih (by omega) (by rw [← heq]; exact hlt) (by omega)

lemma mem_bChainAux_of_pow {j N cur fuel : ℕ}
    (hcur : 1 ≤ cur) (hlt : 11 ^ j * cur < N) (hf : N ≤ cur + fuel) :
    (11 ^ j * cur + 1, 11 ^ j * cur) ∈ bChainAux N cur fuel := by
  induction j generalizing cur fuel with
  | zero =>
    have hlt0 : cur < N := by simpa using hlt
    cases fuel with
    | zero => omega
    | succ f => simp [bChainAux, hlt0]
  | succ j ih =>
    have hlt0 : cur < N := by
      have : cur ≤ 11 ^ (j + 1) * cur := Nat.le_mul_of_pos_left cur (by positivity)
      omega
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [bChainAux, hlt0, ↓reduceIte, List.mem_cons]
      right
      have heq : 11 ^ (j + 1) * cur = 11 ^ j * (11 * cur) := by ring
      rw [heq]
      exact ih (by omega) (by rw [← heq]; exact hlt) (by omega)

lemma aRemPairs_perm_aChainPairs (N : ℕ) (hN : Even N) :
    (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockRem N)).Perm
      (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockChain N)) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro p
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨q, ⟨q0, hq0, rfl⟩, hp⟩
      dsimp [aBlockRem] at hp
      split_ifs at hp with hcond
      · simp only [List.mem_singleton] at hp
        subst hp
        set m := 210 * (q0 + 1) - 105
        have hm_ge : 105 ≤ m := by dsimp [m]; omega
        have hmod : m % 210 = 105 := by dsimp [m]; omega
        obtain ⟨hm0_ge, hm0_ndvd, j, hj⟩ := strip11_props (by omega : 1 ≤ m)
        set m0 := strip11 m
        have hm0_mod : m0 % 210 = 105 := strip11_mod210_105 (by omega) hmod
        have hj_pos : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj1
          · simp only [pow_zero, one_mul] at hj
            rw [hj] at hcond
            exact False.elim (hm0_ndvd hcond.2)
          · exact hj1
        let q0' := (m0 + 105) / 210 - 1
        have hm0_eq : 210 * (q0' + 1) - 105 = m0 := by omega
        have hq0'_lt : q0' < blockCount N := by
          have hm0_le : m0 ≤ m := by
            rw [hj]; exact Nat.le_mul_of_pos_left m0 (by positivity)
          dsimp [blockCount]; omega
        refine ⟨q0' + 1, ⟨q0', hq0'_lt, rfl⟩, ?_⟩
        dsimp [aBlockChain]
        rw [hm0_eq]
        have h11m0 : 11 * m0 ≤ N := by
          have hpow : 11 ^ 1 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) hj_pos
          have hle : 11 * m0 ≤ 11 ^ j * m0 := Nat.mul_le_mul_right m0 (by simpa using hpow)
          omega
        rw [if_pos ⟨hm0_ndvd, h11m0⟩]
        dsimp [aChain]
        have heq_p : (m, m - 1) = (11 ^ (j - 1) * (11 * m0), 11 ^ (j - 1) * (11 * m0) - 1) := by
          have hpow : 11 ^ j = 11 ^ (j - 1) * 11 := by
            conv_lhs => rw [show j = j - 1 + 1 by omega, pow_succ]
          rw [hj, hpow, mul_assoc]
        rw [heq_p]
        refine mem_aChainAux_of_pow (by omega) ?_ (by omega)
        have hpow : 11 ^ (j - 1) * (11 * m0) = m := by
          have hp' : 11 ^ j = 11 ^ (j - 1) * 11 := by
            conv_lhs => rw [show j = j - 1 + 1 by omega, pow_succ]
          rw [← mul_assoc, ← hp', ← hj]
        rw [hpow]
        omega
      · simp at hp
    · rintro ⟨q, ⟨q0, hq0, rfl⟩, hp⟩
      dsimp [aBlockChain] at hp
      split_ifs at hp with hcond
      · set m0 := 210 * (q0 + 1) - 105
        have hm0_ge : 105 ≤ m0 := by dsimp [m0]; omega
        have hpr := aChainAux_mem_props (by omega) (dvd_mul_right 11 m0) hp
        have hs11 : strip11 p.1 = m0 := by
          rw [hpr.1, strip11_mul_eleven (by omega), strip11_of_not_dvd hcond.1]
        have hp1_mod : p.1 % 210 = 105 := by
          obtain ⟨_, _, j, hj⟩ := strip11_props (by omega : 1 ≤ p.1)
          rw [hs11] at hj
          rw [hj]
          have hm0_mod : m0 % 210 = 105 := by dsimp [m0]; omega
          have hpow_mod : ∀ k, (11 ^ k * m0) % 210 = 105 := by
            intro k
            induction k with
            | zero => simpa using hm0_mod
            | succ k ih =>
              rw [pow_succ', mul_assoc, mod210_mul11_105]
              exact ih
          exact hpow_mod j
        let qp0 := (p.1 + 105) / 210 - 1
        have hp_eq : 210 * (qp0 + 1) - 105 = p.1 := by omega
        have hqp0_lt : qp0 < blockCount N := by
          have := hpr.2.2.1
          dsimp [blockCount]; omega
        refine ⟨qp0 + 1, ⟨qp0, hqp0_lt, rfl⟩, ?_⟩
        dsimp [aBlockRem]
        rw [hp_eq]
        have hplt : p.1 + 1 ≤ N := by
          have := hpr.2.2.1
          have hp_odd : Odd p.1 := by
            have : p.1 % 2 = 1 := by omega
            exact Nat.odd_iff.mpr this
          obtain ⟨kN, hkN⟩ := hN
          obtain ⟨kp, hkp⟩ := hp_odd
          omega
        rw [if_pos ⟨hplt, hpr.2.2.2.2⟩, List.mem_singleton]
        exact Prod.ext rfl hpr.2.2.2.1
      · simp at hp
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro q _
      dsimp [aBlockRem]
      split_ifs <;> simp
    · have hp : ((List.range (blockCount N)).map (· + 1)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_map, List.getElem_range]; omega
      refine hp.imp ?_
      intro q₁ q₂ hlt
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro p hp1 hp2
      dsimp [aBlockRem] at hp1 hp2
      split_ifs at hp1 <;> split_ifs at hp2 <;> simp only [List.mem_singleton, List.not_mem_nil] at hp1 hp2
      subst hp1
      simp only [Prod.ext_iff] at hp2
      omega
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨q0, _, rfl⟩
      dsimp [aBlockChain]
      split_ifs with hcond
      · exact aChainAux_nodup (by omega) (dvd_mul_right 11 (210 * (q0 + 1) - 105))
      · simp
    · have hp : ((List.range (blockCount N)).map (· + 1)).Pairwise
          (fun q₁ q₂ => 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ q₁ ≠ q₂) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_map, List.getElem_range]; omega
      refine hp.imp ?_
      intro q₁ q₂ ⟨hq1, hq2, hne⟩
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro p hp1 hp2
      dsimp [aBlockChain] at hp1 hp2
      split_ifs at hp1 with hc1
      · split_ifs at hp2 with hc2
        · have h1 := aChainAux_mem_props (by omega) (dvd_mul_right 11 (210 * q₁ - 105)) hp1
          have h2 := aChainAux_mem_props (by omega) (dvd_mul_right 11 (210 * q₂ - 105)) hp2
          rw [strip11_mul_eleven (by omega), strip11_of_not_dvd hc1.1] at h1
          rw [strip11_mul_eleven (by omega), strip11_of_not_dvd hc2.1] at h2
          omega
        · simp at hp2
      · simp at hp1

lemma bRemPairs_perm_bChainPairs (N : ℕ) (hN : Even N) :
    (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockRem N)).Perm
      (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockChain N)) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro p
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨q, ⟨q0, hq0, rfl⟩, hp⟩
      dsimp [bBlockRem] at hp
      split_ifs at hp with hcond
      · simp only [List.mem_singleton] at hp
        subst hp
        set m := 210 * (q0 + 1)
        have hm_ge : 210 ≤ m := by dsimp [m]; omega
        have hmod : m % 210 = 0 := by dsimp [m]; omega
        obtain ⟨hm0_ge, hm0_ndvd, j, hj⟩ := strip11_props (by omega : 1 ≤ m)
        set m0 := strip11 m
        have hm0_mod : m0 % 210 = 0 := strip11_mod210_0 (by omega) hmod
        have hj_pos : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj1
          · simp only [pow_zero, one_mul] at hj
            rw [hj] at hcond
            exact False.elim (hm0_ndvd hcond.2)
          · exact hj1
        let q0' := m0 / 210 - 1
        have hm0_eq : 210 * (q0' + 1) = m0 := by omega
        have hq0'_lt : q0' < blockCount N := by
          have hm0_le : m0 ≤ m := by
            rw [hj]; exact Nat.le_mul_of_pos_left m0 (by positivity)
          dsimp [blockCount]; omega
        refine ⟨q0' + 1, ⟨q0', hq0'_lt, rfl⟩, ?_⟩
        dsimp [bBlockChain]
        rw [hm0_eq]
        have h11m0 : 11 * m0 < N := by
          have hpow : 11 ^ 1 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) hj_pos
          have hle : 11 * m0 ≤ 11 ^ j * m0 := Nat.mul_le_mul_right m0 (by simpa using hpow)
          omega
        rw [if_pos ⟨hm0_ndvd, h11m0⟩]
        dsimp [bChain]
        have heq_p : (m + 1, m) =
            (11 ^ (j - 1) * (11 * m0) + 1, 11 ^ (j - 1) * (11 * m0)) := by
          have hpow : 11 ^ j = 11 ^ (j - 1) * 11 := by
            conv_lhs => rw [show j = j - 1 + 1 by omega, pow_succ]
          rw [hj, hpow, mul_assoc]
        rw [heq_p]
        refine mem_bChainAux_of_pow (by omega) ?_ (by omega)
        have hpow : 11 ^ (j - 1) * (11 * m0) = m := by
          have hp' : 11 ^ j = 11 ^ (j - 1) * 11 := by
            conv_lhs => rw [show j = j - 1 + 1 by omega, pow_succ]
          rw [← mul_assoc, ← hp', ← hj]
        rw [hpow]
        omega
      · simp at hp
    · rintro ⟨q, ⟨q0, hq0, rfl⟩, hp⟩
      dsimp [bBlockChain] at hp
      split_ifs at hp with hcond
      · set m0 := 210 * (q0 + 1)
        have hm0_ge : 210 ≤ m0 := by dsimp [m0]; omega
        have hpr := bChainAux_mem_props (by omega) (dvd_mul_right 11 m0) hp
        have hs11 : strip11 p.2 = m0 := by
          rw [hpr.1, strip11_mul_eleven (by omega), strip11_of_not_dvd hcond.1]
        have hp2_mod : p.2 % 210 = 0 := by
          obtain ⟨_, _, j, hj⟩ := strip11_props (by omega : 1 ≤ p.2)
          rw [hs11] at hj
          rw [hj]
          have hm0_mod : m0 % 210 = 0 := by dsimp [m0]; omega
          have hpow_mod : ∀ k, (11 ^ k * m0) % 210 = 0 := by
            intro k
            induction k with
            | zero => simpa using hm0_mod
            | succ k ih =>
              rw [pow_succ', mul_assoc, mod210_mul11_0]
              exact ih
          exact hpow_mod j
        let qp0 := p.2 / 210 - 1
        have hp_eq : 210 * (qp0 + 1) = p.2 := by omega
        have hqp0_lt : qp0 < blockCount N := by
          have := hpr.2.2.1
          dsimp [blockCount]; omega
        refine ⟨qp0 + 1, ⟨qp0, hqp0_lt, rfl⟩, ?_⟩
        dsimp [bBlockRem]
        rw [hp_eq]
        have hplt : p.2 + 2 ≤ N := by
          have := hpr.2.2.1
          have hp_even : p.2 % 2 = 0 := by omega
          obtain ⟨kN, hkN⟩ := hN
          omega
        rw [if_pos ⟨hplt, hpr.2.2.2.2⟩, List.mem_singleton]
        exact Prod.ext hpr.2.2.2.1 rfl
      · simp at hp
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro q _
      dsimp [bBlockRem]
      split_ifs <;> simp
    · have hp : ((List.range (blockCount N)).map (· + 1)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_map, List.getElem_range]; omega
      refine hp.imp ?_
      intro q₁ q₂ hlt
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro p hp1 hp2
      dsimp [bBlockRem] at hp1 hp2
      split_ifs at hp1 <;> split_ifs at hp2 <;> simp only [List.mem_singleton, List.not_mem_nil] at hp1 hp2
      subst hp1
      simp only [Prod.ext_iff] at hp2
      omega
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨q0, _, rfl⟩
      dsimp [bBlockChain]
      split_ifs with hcond
      · exact bChainAux_nodup (by omega) (dvd_mul_right 11 (210 * (q0 + 1)))
      · simp
    · have hp : ((List.range (blockCount N)).map (· + 1)).Pairwise
          (fun q₁ q₂ => 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ q₁ ≠ q₂) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_map, List.getElem_range]; omega
      refine hp.imp ?_
      intro q₁ q₂ ⟨hq1, hq2, hne⟩
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro p hp1 hp2
      dsimp [bBlockChain] at hp1 hp2
      split_ifs at hp1 with hc1
      · split_ifs at hp2 with hc2
        · have h1 := bChainAux_mem_props (by omega) (dvd_mul_right 11 (210 * q₁)) hp1
          have h2 := bChainAux_mem_props (by omega) (dvd_mul_right 11 (210 * q₂)) hp2
          rw [strip11_mul_eleven (by omega), strip11_of_not_dvd hc1.1] at h1
          rw [strip11_mul_eleven (by omega), strip11_of_not_dvd hc2.1] at h2
          omega
        · simp at hp2
      · simp at hp1

lemma used12_conservation (N : ℕ) (hN : Even N) (h8 : 8 ≤ N) :
    (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockUsed12 N) ++
      ((List.range (blockCount N)).map (· + 1)).flatMap (bBlockUsed12 N)).Perm
      (if used12 N then [(1, 2)] else []) := by
  have h1 : (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockUsed12 N)).Perm
      (if (N % 210 = 112 ∨ N % 210 = 114) ∧ ¬ (11 ∣ N - N % 210 + 105) then [(1, 2)] else []) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro p
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨q, ⟨q0, hq0, rfl⟩, hp⟩
        dsimp [aBlockUsed12] at hp
        split_ifs at hp with hcond
        · simp only [List.mem_singleton] at hp
          subst hp
          obtain ⟨kN, hkN⟩ := hN
          have hmod : N % 210 = 112 ∨ N % 210 = 114 := by omega
          have hm_eq : N - N % 210 + 105 = 210 * (q0 + 1) - 105 := by omega
          rw [if_pos ⟨hmod, by rw [hm_eq]; exact hcond.2.2⟩]
          simp
        · simp at hp
      · intro hp
        split_ifs at hp with hcond
        · simp only [List.mem_singleton] at hp
          subst hp
          let q0 := N / 210
          have hq0 : q0 < blockCount N := by dsimp [blockCount, q0]; omega
          refine ⟨q0 + 1, ⟨q0, hq0, rfl⟩, ?_⟩
          dsimp [aBlockUsed12]
          have hm_eq : 210 * (q0 + 1) - 105 = N - N % 210 + 105 := by dsimp [q0]; omega
          rw [hm_eq, if_pos ⟨by omega, by omega, hcond.2⟩]
          simp
        · simp at hp
    · rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro q _; dsimp [aBlockUsed12]; split_ifs <;> simp
      · have hp : ((List.range (blockCount N)).map (· + 1)).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.getElem_map, List.getElem_range]; omega
        refine hp.imp ?_
        intro q₁ q₂ hlt
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro p hp1 hp2
        dsimp [aBlockUsed12] at hp1 hp2
        split_ifs at hp1 with c1 <;> split_ifs at hp2 with c2 <;> simp at hp1 hp2
        omega
    · split_ifs <;> simp
  have h2 : (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockUsed12 N)).Perm
      (if N % 2310 = 0 then [(1, 2)] else []) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro p
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨q, ⟨q0, hq0, rfl⟩, hp⟩
        dsimp [bBlockUsed12] at hp
        split_ifs at hp with hcond
        · simp only [List.mem_singleton] at hp
          subst hp
          have hd : N % 2310 = 0 := by
            have h210 : 210 ∣ N := by rw [hcond.1]; exact dvd_mul_right 210 _
            have h11 : 11 ∣ N := by rw [hcond.1]; exact hcond.2
            have hcop : Nat.Coprime 210 11 := by decide
            exact Nat.mod_eq_zero_of_dvd (hcop.mul_dvd_of_dvd_of_dvd h210 h11)
          rw [if_pos hd]; simp
        · simp at hp
      · intro hp
        split_ifs at hp with hcond
        · simp only [List.mem_singleton] at hp
          subst hp
          let q0 := N / 210 - 1
          have hq0 : q0 < blockCount N := by dsimp [blockCount, q0]; omega
          refine ⟨q0 + 1, ⟨q0, hq0, rfl⟩, ?_⟩
          dsimp [bBlockUsed12]
          have hm_eq : 210 * (q0 + 1) = N := by dsimp [q0]; omega
          have h11 : 11 ∣ N := Nat.dvd_of_mod_eq_zero (by omega)
          rw [hm_eq, if_pos ⟨rfl, h11⟩]
          simp
        · simp at hp
    · rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro q _; dsimp [bBlockUsed12]; split_ifs <;> simp
      · have hp : ((List.range (blockCount N)).map (· + 1)).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.getElem_map, List.getElem_range]; omega
        refine hp.imp ?_
        intro q₁ q₂ hlt
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro p hp1 hp2
        dsimp [bBlockUsed12] at hp1 hp2
        split_ifs at hp1 with c1 <;> split_ifs at hp2 with c2 <;> simp at hp1 hp2
        omega
    · split_ifs <;> simp
  have hu : used12 N = true ↔
      N % 2310 = 0 ∨ ((N % 210 = 112 ∨ N % 210 = 114) ∧ ¬ (11 ∣ N - N % 210 + 105)) := by
    dsimp [used12]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    omega
  refine (List.Perm.append h1 h2).trans ?_
  by_cases hb : N % 2310 = 0
  · have ha : ¬ ((N % 210 = 112 ∨ N % 210 = 114) ∧ ¬ (11 ∣ N - N % 210 + 105)) := by omega
    have hu_t : used12 N = true := hu.mpr (Or.inl hb)
    rw [if_neg ha, if_pos hb, if_pos hu_t]; simp
  · by_cases ha : (N % 210 = 112 ∨ N % 210 = 114) ∧ ¬ (11 ∣ N - N % 210 + 105)
    · have hu_t : used12 N = true := hu.mpr (Or.inr ha)
      rw [if_pos ha, if_neg hb, if_pos hu_t]; simp
    · have hu_f : used12 N = false := by
        cases huf : used12 N with
        | false => rfl
        | true => rcases hu.mp huf with h | h <;> contradiction
      rw [if_neg ha, if_neg hb, if_neg (by simp [hu_f])]; simp

lemma perm_flatMap_conservation {α : Type*} (L : List α)
    (f1 f2 f3 f4 f5 : α → List ℕ)
    (h : ∀ x ∈ L, (f1 x ++ f2 x).Perm (f3 x ++ f4 x ++ f5 x)) :
    (L.flatMap f1 ++ L.flatMap f2).Perm (L.flatMap f3 ++ L.flatMap f4 ++ L.flatMap f5) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    rw [← Multiset.coe_eq_coe] at hx ih' ⊢
    simp only [List.flatMap_cons, ← Multiset.coe_add] at hx ih' ⊢
    calc (f1 x : Multiset ℕ) + ↑(L.flatMap f1) + (↑(f2 x) + ↑(L.flatMap f2))
        = ((f1 x : Multiset ℕ) + ↑(f2 x)) + (↑(L.flatMap f1) + ↑(L.flatMap f2)) := by ac_rfl
      _ = ((f3 x : Multiset ℕ) + ↑(f4 x) + ↑(f5 x)) +
            (↑(L.flatMap f3) + ↑(L.flatMap f4) + ↑(L.flatMap f5)) := by rw [hx, ih']
      _ = (↑(f3 x) + ↑(L.flatMap f3)) + (↑(f4 x) + ↑(L.flatMap f4)) +
            (↑(f5 x) + ↑(L.flatMap f5)) := by ac_rfl

lemma fullList_perm (n : ℕ) (hn : 4 ≤ n) :
    (flatPairs (fullList n)).Perm ((List.range (2 * n)).map (· + 1)) := by
  let N := 2 * n
  have hN : Even N := ⟨n, by omega⟩
  have h8 : 8 ≤ N := by omega
  have hinit := flatPairs_initList_perm n hn
  have hrange : [1, 2] ++ (List.range (2 * (n - 1))).map (· + 3) =
      (List.range (2 * n)).map (· + 1) := by
    have h2n : 2 * n = 2 + 2 * (n - 1) := by omega
    rw [h2n, List.range_add, List.map_append]
    have h2 : (List.range 2).map (· + 1) = [1, 2] := by decide
    rw [h2]
    congr 1
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro k _
    omega
  rw [← hrange]
  have ha_blocks :
      (flatPairs (aList N) ++
        flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockRem N))).Perm
      (flatPairs (aListInit N) ++
        flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockChain N)) ++
        flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockUsed12 N))) := by
    dsimp [aList, aListInit]
    rw [flatMap_35_blocks, flatMap_35_blocks]
    simp only [flatPairs_flatMap, List.flatMap_map]
    exact perm_flatMap_conservation (List.range (blockCount N)) _ _ _ _ _
      (fun q0 _ => by simpa only [flatPairs_flatMap, List.flatMap_map] using aBlock_perm N q0 hN)
  have hb_blocks :
      (flatPairs (bList N) ++
        flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockRem N))).Perm
      (flatPairs (bListInit N) ++
        flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockChain N)) ++
        flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockUsed12 N))) := by
    have hrev1 : (flatPairs (bList N)).Perm
        (flatPairs (((List.range (35 * blockCount N)).map (· + 1)).flatMap (bUnit N))) :=
      perm_flatPairs_of_perm (perm_flatMap (List.reverse_perm _) (bUnit N))
    have hrev2 : (flatPairs (bListInit N)).Perm
        (flatPairs (((List.range (35 * blockCount N)).map (· + 1)).flatMap (bUnitInit N))) :=
      perm_flatPairs_of_perm (perm_flatMap (List.reverse_perm _) (bUnitInit N))
    refine (List.Perm.append_right _ hrev1).trans ?_
    refine List.Perm.trans ?_ (List.Perm.append_right _ (List.Perm.append_right _ hrev2.symm))
    rw [flatMap_35_blocks, flatMap_35_blocks]
    simp only [flatPairs_flatMap, List.flatMap_map]
    exact perm_flatMap_conservation (List.range (blockCount N)) _ _ _ _ _
      (fun q0 _ => by simpa only [flatPairs_flatMap, List.flatMap_map] using bBlock_perm N q0 hN)
  have har := perm_flatPairs_of_perm (aRemPairs_perm_aChainPairs N hN)
  have hbr := perm_flatPairs_of_perm (bRemPairs_perm_bChainPairs N hN)
  have hu12 := perm_flatPairs_of_perm (used12_conservation N hN h8)
  have ha_cancel : (flatPairs (aList N) : Multiset ℕ) =
      ↑(flatPairs (aListInit N)) +
      ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockUsed12 N))) := by
    have h1 := Multiset.coe_eq_coe.mpr ha_blocks
    have h2 := Multiset.coe_eq_coe.mpr har
    simp only [← Multiset.coe_add] at h1
    rw [h2] at h1
    have h1' : (flatPairs (aList N) : Multiset ℕ) +
          ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockChain N))) =
        (↑(flatPairs (aListInit N)) +
          ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockUsed12 N)))) +
          ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockChain N))) := by
      rw [h1]
      ac_rfl
    exact add_right_cancel h1'
  have hb_cancel : (flatPairs (bList N) : Multiset ℕ) =
      ↑(flatPairs (bListInit N)) +
      ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockUsed12 N))) := by
    have h1 := Multiset.coe_eq_coe.mpr hb_blocks
    have h2 := Multiset.coe_eq_coe.mpr hbr
    simp only [← Multiset.coe_add] at h1
    rw [h2] at h1
    have h1' : (flatPairs (bList N) : Multiset ℕ) +
          ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockChain N))) =
        (↑(flatPairs (bListInit N)) +
          ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockUsed12 N)))) +
          ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockChain N))) := by
      rw [h1]
      ac_rfl
    exact add_right_cancel h1'
  have hu12_m : (flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockUsed12 N)) : Multiset ℕ) +
      ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockUsed12 N))) =
      ↑(flatPairs (if used12 N then [(1, 2)] else [])) := by
    have h := Multiset.coe_eq_coe.mpr hu12
    simpa [flatPairs_append, ← Multiset.coe_add] using h
  have hinit_m := Multiset.coe_eq_coe.mpr hinit
  dsimp [initList] at hinit_m
  simp only [flatPairs_append] at hinit_m
  rw [← Multiset.coe_eq_coe]
  dsimp [fullList]
  have hgoal_lhs : (flatPairs ((if used12 N then [] else [(1, 2)]) ++ bList N ++ [(7, 8)] ++ aList N) : Multiset ℕ) =
      ↑(flatPairs (if used12 N then [] else [(1, 2)])) + ↑(flatPairs (bList N)) +
      ↑(flatPairs [(7, 8)]) + ↑(flatPairs (aList N)) := by
    simp only [flatPairs_append, ← Multiset.coe_add]
  have hgoal_rhs : (([1, 2] ++ (List.range (2 * (n - 1))).map (· + 3) : List ℕ) : Multiset ℕ) =
      ↑([1, 2] : List ℕ) + ↑((List.range (2 * (n - 1))).map (· + 3)) := by
    rw [← Multiset.coe_add]
  change (flatPairs ((if used12 N then [] else [(1, 2)]) ++ bList N ++ [(7, 8)] ++ aList N) : Multiset ℕ) =
    (([1, 2] ++ (List.range (2 * (n - 1))).map (· + 3) : List ℕ) : Multiset ℕ)
  rw [hgoal_lhs, hgoal_rhs, ha_cancel, hb_cancel]
  simp only [← Multiset.coe_add] at hinit_m
  have h12_split : (flatPairs (if used12 N then [] else [(1, 2)]) : Multiset ℕ) +
      ↑(flatPairs (if used12 N then [(1, 2)] else [])) = ↑([1, 2] : List ℕ) := by
    cases used12 N <;> simp [flatPairs]
  calc (flatPairs (if used12 N then [] else [(1, 2)]) : Multiset ℕ) +
        (↑(flatPairs (bListInit N)) + ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockUsed12 N)))) +
        ↑(flatPairs [(7, 8)]) +
        (↑(flatPairs (aListInit N)) + ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockUsed12 N))))
      = (↑(flatPairs (if used12 N then [] else [(1, 2)])) +
          (↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (aBlockUsed12 N))) +
           ↑(flatPairs (((List.range (blockCount N)).map (· + 1)).flatMap (bBlockUsed12 N))))) +
        (↑(flatPairs (bListInit N)) + ↑(flatPairs [(7, 8)]) + ↑(flatPairs (aListInit N))) := by ac_rfl
    _ = (↑(flatPairs (if used12 N then [] else [(1, 2)])) + ↑(flatPairs (if used12 N then [(1, 2)] else []))) +
        ↑((List.range (2 * (n - 1))).map (· + 3)) := by rw [hu12_m, hinit_m]
    _ = ↑([1, 2] : List ℕ) + ↑((List.range (2 * (n - 1))).map (· + 3)) := by rw [h12_split]

/-! ### Module E: Vertical Coprimality, IsChain CrossPair, and OMA.solution -/

lemma coprime_of_dvd_pred {m x : ℕ} (hx : 1 ≤ x) (hd : m ∣ x) : Nat.Coprime (x - 1) m := by
  have hx1 : x = (x - 1) + 1 := by omega
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd (x - 1) m ∣ x - 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (x - 1) m ∣ x := dvd_trans (Nat.gcd_dvd_right _ _) hd
  exact (Nat.dvd_add_right h1).mp (by rw [← hx1]; exact h2)

lemma coprime_of_dvd_succ {m x : ℕ} (hd : m ∣ x) : Nat.Coprime (x + 1) m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd (x + 1) m ∣ x := dvd_trans (Nat.gcd_dvd_right _ _) hd
  have h2 : Nat.gcd (x + 1) m ∣ x + 1 := Nat.gcd_dvd_left _ _
  exact (Nat.dvd_add_right h1).mp h2

lemma coprime_11_mul_sub1_of_mod21 {m : ℕ} (hm1 : 2 ≤ m) (hm : m % 21 = 0) :
    Nat.Coprime (11 * m - 1) (m - 2) := by
  rw [Nat.coprime_comm]
  have heq : 11 * m - 1 = (m - 2) * 11 + 21 := by omega
  rw [heq, Nat.coprime_mul_left_add_right]
  apply coprime_of_mod_coprime
  rw [show (m - 2) % 21 = 19 by omega]
  decide

lemma coprime_11_mul_add1_of_mod21 {m : ℕ} (hm : m % 21 = 0) :
    Nat.Coprime (11 * m + 1) (m + 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd (11 * m + 1) (m + 2) ∣ 11 * m + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (11 * m + 1) (m + 2) ∣ (m + 2) * 11 :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) 11
  have h21 : Nat.gcd (11 * m + 1) (m + 2) ∣ 21 :=
    (Nat.dvd_add_right h1).mp (by rw [show (11 * m + 1) + 21 = (m + 2) * 11 by omega]; exact h2)
  have hm2 : Nat.gcd (11 * m + 1) (m + 2) ∣ m + 2 := Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime (m + 2) 21 := by
    apply coprime_of_mod_coprime
    rw [show (m + 2) % 21 = 2 by omega]
    decide
  have hd : Nat.gcd (11 * m + 1) (m + 2) ∣ Nat.gcd (m + 2) 21 := Nat.dvd_gcd hm2 h21
  simpa [Nat.coprime_iff_gcd_eq_one.mp hcop] using hd

lemma coprime_two_of_odd {a : ℕ} (ha : Odd a) : Nat.Coprime 2 a :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun ⟨k, hk⟩ => by
    obtain ⟨t, ht⟩ := ha; omega

lemma aSpecial_vert {N q : ℕ} (hq : 1 ≤ q) {p : ℕ × ℕ} (hp : p ∈ aSpecial N q) :
    Nat.Coprime p.1 p.2 ∧ Odd p.1 := by
  dsimp [aSpecial] at hp
  set m := 210 * q - 105
  have hm_ge : 105 ≤ m := by dsimp [m]; omega
  have hm_mod : m % 210 = 105 := by dsimp [m]; omega
  have hm_odd : Odd m := ⟨105 * q - 53, by dsimp [m]; omega⟩
  split_ifs at hp with h1 h2 h3 h11 h4 h11b h11c h11m hm1
  · simp at hp
  · simp only [List.mem_singleton] at hp; subst hp
    refine ⟨?_, ⟨105 * q - 54, by omega⟩⟩
    rw [show m - 1 = (m - 2) + 1 by omega]; exact coprime_succ_right (m - 2)
  · simp only [List.mem_singleton] at hp; subst hp
    refine ⟨?_, ⟨105 * q - 54, by omega⟩⟩
    rw [show m + 1 = (m - 2) + 3 by omega]
    exact coprime_add_right_of_mod (by rw [show (m - 2) % 3 = 1 by omega]; decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, ⟨105 * q - 54, by omega⟩⟩
      rw [show m - 1 = (m - 2) + 1 by omega]; exact coprime_succ_right (m - 2)
    · exact ⟨coprime_succ_right m, hm_odd⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, ⟨105 * q - 54, by omega⟩⟩
      rw [show m + 1 = (m - 2) + 3 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 2) % 3 = 1 by omega]; decide)
    · exact ⟨coprime_succ_right (m + 6), ⟨105 * q - 50, by omega⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨?_, ⟨105 * q - 54, by omega⟩⟩
      rw [show m - 1 = (m - 2) + 1 by omega]; exact coprime_succ_right (m - 2)
    · exact ⟨coprime_succ_right m, hm_odd⟩
    · exact ⟨by decide, ⟨0, rfl⟩⟩
    · exact ⟨coprime_succ_right (m + 6), ⟨105 * q - 50, by omega⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨?_, ⟨105 * q - 54, by omega⟩⟩
      rw [show m + 1 = (m - 2) + 3 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 2) % 3 = 1 by omega]; decide)
    · exact ⟨coprime_succ_right (m + 6), ⟨105 * q - 50, by omega⟩⟩
    · exact ⟨coprime_succ_right (m + 10), ⟨105 * q - 48, by omega⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨?_, ⟨105 * q - 54, by omega⟩⟩
      rw [show m - 1 = (m - 2) + 1 by omega]; exact coprime_succ_right (m - 2)
    · exact ⟨coprime_succ_right m, hm_odd⟩
    · refine ⟨?_, ⟨105 * q - 50, by omega⟩⟩
      rw [show m + 11 = (m + 6) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m + 6) % 5 = 1 by omega]; decide)
    · refine ⟨?_, ⟨105 * q - 48, by omega⟩⟩
      rw [show m + 10 = (m + 7) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m + 7) % 3 = 1 by omega]; decide)
  · simp only [List.mem_cons, List.mem_append, List.mem_reverse,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | hp | rfl | rfl
    · refine ⟨?_, ⟨105 * q - 50, by omega⟩⟩
      rw [show m + 6 = (m - 1) + 7 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 1) % 7 = 6 by omega]; decide)
    · refine ⟨?_, hm_odd⟩
      exact Nat.coprime_self_add_right.mpr
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h11c).symm
    · have hch := aChainAux_mem (by omega)
        (by obtain ⟨k, hk⟩ := hm_odd; exact ⟨11 * k + 5, by omega⟩) (dvd_mul_right 11 m) hp
      exact ⟨hch.2.2.2.2, hch.2.2.1⟩
    · refine ⟨?_, ⟨105 * q - 54, by omega⟩⟩
      rw [show m + 1 = (m - 2) + 3 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 2) % 3 = 1 by omega]; decide)
    · refine ⟨?_, ⟨105 * q - 48, by omega⟩⟩
      rw [show m + 10 = (m + 7) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m + 7) % 3 = 1 by omega]; decide)
  · simp only [List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp | rfl | rfl | rfl
    · refine ⟨?_, ⟨105 * q - 54, by omega⟩⟩
      rw [show m - 1 = (m - 2) + 1 by omega]; exact coprime_succ_right (m - 2)
    · have hch := aChainAux_mem (by omega)
        (by obtain ⟨k, hk⟩ := hm_odd; exact ⟨11 * k + 5, by omega⟩) (dvd_mul_right 11 m) hp
      exact ⟨hch.2.2.2.2, hch.2.2.1⟩
    · refine ⟨?_, hm_odd⟩
      exact Nat.coprime_self_add_right.mpr
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h11c).symm
    · refine ⟨?_, ⟨105 * q - 50, by omega⟩⟩
      rw [show m + 6 = (m + 1) + 5 by omega]
      exact coprime_add_left_of_mod (by rw [show (m + 1) % 5 = 1 by omega]; decide)
    · refine ⟨?_, ⟨105 * q - 48, by omega⟩⟩
      rw [show m + 10 = (m + 7) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m + 7) % 3 = 1 by omega]; decide)

lemma bSpecial_vert {N q : ℕ} (hq : 1 ≤ q) {p : ℕ × ℕ} (hp : p ∈ bSpecial N q) :
    Nat.Coprime p.1 p.2 ∧ Odd p.1 := by
  dsimp [bSpecial] at hp
  set m := 210 * q
  have hm_ge : 210 ≤ m := by dsimp [m]; omega
  have hm_mod : m % 210 = 0 := by dsimp [m]; omega
  have hm_even : Even m := ⟨105 * q, by dsimp [m]; omega⟩
  split_ifs at hp with h1 h2 h3 h4 h11 h11b h5 h11m1
  · simp at hp
  · simp only [List.mem_singleton] at hp; subst hp
    refine ⟨?_, ⟨105 * q - 6, by omega⟩⟩
    rw [show m - 10 = (m - 11) + 1 by omega]; exact coprime_succ_right (m - 11)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, ⟨105 * q - 4, by omega⟩⟩
      rw [show m - 6 = (m - 7) + 1 by omega]; exact coprime_succ_right (m - 7)
    · refine ⟨?_, ⟨105 * q - 6, by omega⟩⟩
      rw [show m - 10 = (m - 11) + 1 by omega]; exact coprime_succ_right (m - 11)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨?_, ⟨105 * q - 1, by omega⟩⟩
      rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_right (m - 1)
    · exact ⟨by decide, ⟨0, rfl⟩⟩
    · refine ⟨?_, ⟨105 * q - 4, by omega⟩⟩
      rw [show m - 6 = (m - 7) + 1 by omega]; exact coprime_succ_right (m - 7)
    · refine ⟨?_, ⟨105 * q - 6, by omega⟩⟩
      rw [show m - 10 = (m - 11) + 1 by omega]; exact coprime_succ_right (m - 11)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨?_, ⟨105 * q - 1, by omega⟩⟩
      rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_right (m - 1)
    · refine ⟨?_, ⟨105 * q - 6, by omega⟩⟩
      rw [show m - 6 = (m - 11) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 11) % 5 = 4 by omega]; decide)
    · refine ⟨?_, ⟨105 * q - 4, by omega⟩⟩
      rw [show m - 7 = (m - 10) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 10) % 3 = 2 by omega]; decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨?_, ⟨105 * q - 1, by omega⟩⟩
      rw [show m + 2 = (m - 1) + 3 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 1) % 3 = 2 by omega]; decide)
    · refine ⟨?_, ⟨105 * q - 4, by omega⟩⟩
      rw [show m - 6 = (m - 7) + 1 by omega]; exact coprime_succ_right (m - 7)
    · refine ⟨?_, ⟨105 * q - 6, by omega⟩⟩
      rw [show m - 10 = (m - 11) + 1 by omega]; exact coprime_succ_right (m - 11)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨coprime_succ_right (m + 1), ⟨105 * q, by omega⟩⟩
    · refine ⟨?_, ⟨105 * q - 1, by omega⟩⟩
      rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_right (m - 1)
    · refine ⟨?_, ⟨105 * q - 6, by omega⟩⟩
      rw [show m - 6 = (m - 11) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 11) % 5 = 4 by omega]; decide)
    · refine ⟨?_, ⟨105 * q - 4, by omega⟩⟩
      rw [show m - 7 = (m - 10) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 10) % 3 = 2 by omega]; decide)
  · simp only [List.mem_cons, List.mem_append, List.mem_reverse,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | hp | rfl | rfl
    · refine ⟨?_, ⟨105 * q, by omega⟩⟩
      rw [show m + 1 = (m - 6) + 7 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 6) % 7 = 1 by omega]; decide)
    · refine ⟨?_, ⟨105 * q - 6, by omega⟩⟩
      have hnd : ¬ (11 ∣ m - 11) := by
        intro hd; exact h11b (by rw [show m = (m - 11) + 11 by omega]; exact dvd_add hd dvd_rfl)
      rw [show m = (m - 11) + 11 by omega]
      exact Nat.coprime_self_add_right.mpr
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd).symm
    · have hch := bChainAux_mem (by obtain ⟨k, hk⟩ := hm_even; exact ⟨11 * k, by omega⟩)
        (by omega) (dvd_mul_right 11 m) hp
      exact ⟨hch.2.2.2.2, by obtain ⟨k, hk⟩ := hch.2.2.1; exact ⟨k, by omega⟩⟩
    · refine ⟨?_, ⟨105 * q - 1, by omega⟩⟩
      rw [show m + 2 = (m - 1) + 3 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 1) % 3 = 2 by omega]; decide)
    · refine ⟨?_, ⟨105 * q - 4, by omega⟩⟩
      rw [show m - 7 = (m - 10) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 10) % 3 = 2 by omega]; decide)
  · simp only [List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp | rfl | rfl | rfl
    · exact ⟨coprime_succ_right (m + 1), ⟨105 * q, by omega⟩⟩
    · have hch := bChainAux_mem (by obtain ⟨k, hk⟩ := hm_even; exact ⟨11 * k, by omega⟩)
        (by omega) (dvd_mul_right 11 m) hp
      exact ⟨hch.2.2.2.2, by obtain ⟨k, hk⟩ := hch.2.2.1; exact ⟨k, by omega⟩⟩
    · refine ⟨?_, ⟨105 * q - 6, by omega⟩⟩
      have hnd : ¬ (11 ∣ m - 11) := by
        intro hd; exact h11b (by rw [show m = (m - 11) + 11 by omega]; exact dvd_add hd dvd_rfl)
      rw [show m = (m - 11) + 11 by omega]
      exact Nat.coprime_self_add_right.mpr
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd).symm
    · refine ⟨?_, ⟨105 * q - 1, by omega⟩⟩
      rw [show m - 1 = (m - 6) + 5 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 6) % 5 = 4 by omega]; decide)
    · refine ⟨?_, ⟨105 * q - 4, by omega⟩⟩
      rw [show m - 7 = (m - 10) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 10) % 3 = 2 by omega]; decide)

lemma aUnitInit_vert {N k : ℕ} (hk : 1 ≤ k) {p : ℕ × ℕ} (hp : p ∈ aUnitInit N k) :
    Nat.Coprime p.1 p.2 ∧ Odd p.1 := by
  rw [aUnitInit_mem] at hp
  rcases hp with ⟨rfl, _⟩ | ⟨x, hx, rfl⟩
  · refine ⟨?_, ⟨3 * k - 2, by omega⟩⟩
    rw [show 6 * k - 2 = (6 * k - 3) + 1 by omega]; exact coprime_succ_right (6 * k - 3)
  · have hxp := rightOfA_prop hk hx
    exact ⟨coprime_succ_right x, ⟨x / 2, by omega⟩⟩

lemma bUnitInit_vert {N k : ℕ} (hk : 1 ≤ k) {p : ℕ × ℕ} (hp : p ∈ bUnitInit N k) :
    Nat.Coprime p.1 p.2 ∧ Odd p.1 := by
  rw [bUnitInit_mem] at hp
  rcases hp with ⟨x, hx, rfl⟩ | ⟨rfl, _⟩
  · have hxp := leftOfB_prop hx
    exact ⟨coprime_succ_right x, ⟨x / 2, by omega⟩⟩
  · refine ⟨?_, ⟨3 * k - 1, by omega⟩⟩
    rw [show 6 * k = (6 * k - 1) + 1 by omega]; exact coprime_succ_right (6 * k - 1)

lemma fullList_vert (n : ℕ) (_hn : 4 ≤ n) :
    ∀ p ∈ fullList n, Nat.Coprime p.1 p.2 ∧ Odd p.1 := by
  intro p hp
  dsimp [fullList] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with ((hp | hp) | rfl) | hp
  · split_ifs at hp with hu
    · simp at hp
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨by decide, ⟨0, rfl⟩⟩
  · dsimp [bList] at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨k, hk, hp⟩
    rw [List.mem_reverse, List.mem_map] at hk
    rcases hk with ⟨k0, _, rfl⟩
    dsimp [bUnit] at hp
    by_cases h0 : (k0 + 1) % 35 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte] at hp
      have hk35 : 1 ≤ (k0 + 1) / 35 := by omega
      exact bSpecial_vert hk35 hp
    · have h0' : ((k0 + 1) % 35 == 0) = false := beq_false_of_ne h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hp
      by_cases h34 : (k0 + 1) % 35 = 34
      · simp [h34] at hp
      · have h34' : ((k0 + 1) % 35 == 34) = false := beq_false_of_ne h34
        simp only [h34', Bool.false_eq_true, ↓reduceIte] at hp
        by_cases h33 : (k0 + 1) % 35 = 33
        · simp only [h33, beq_self_eq_true, ↓reduceIte] at hp
          split_ifs at hp with hlt
          · simp only [List.mem_singleton] at hp; subst hp
            refine ⟨?_, ⟨3 * (k0 + 1) - 1, by omega⟩⟩
            rw [show 6 * (k0 + 1) = (6 * (k0 + 1) - 1) + 1 by omega]
            exact coprime_succ_right _
          · simp at hp
        · have h33' : ((k0 + 1) % 35 == 33) = false := beq_false_of_ne h33
          simp only [h33', Bool.false_eq_true, ↓reduceIte] at hp
          exact bUnitInit_vert (by omega) hp
  · exact ⟨by decide, ⟨3, rfl⟩⟩
  · dsimp [aList] at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨k, hk, hp⟩
    rw [List.mem_map] at hk
    rcases hk with ⟨k0, _, rfl⟩
    dsimp [aUnit] at hp
    by_cases h17 : (k0 + 1) % 35 = 17
    · simp only [h17, beq_self_eq_true, ↓reduceIte] at hp
      split_ifs at hp with hlt
      · simp only [List.mem_singleton] at hp; subst hp
        refine ⟨?_, ⟨3 * (k0 + 1) - 2, by omega⟩⟩
        rw [show 6 * (k0 + 1) - 2 = (6 * (k0 + 1) - 3) + 1 by omega]
        exact coprime_succ_right _
      · simp at hp
    · have h17' : ((k0 + 1) % 35 == 17) = false := beq_false_of_ne h17
      simp only [h17', Bool.false_eq_true, ↓reduceIte] at hp
      by_cases h18 : (k0 + 1) % 35 = 18
      · simp only [h18, beq_self_eq_true, ↓reduceIte] at hp
        have hk35 : 1 ≤ (k0 + 1 + 17) / 35 := by omega
        exact aSpecial_vert hk35 hp
      · have h18' : ((k0 + 1) % 35 == 18) = false := beq_false_of_ne h18
        simp only [h18', Bool.false_eq_true, ↓reduceIte] at hp
        by_cases h19 : (k0 + 1) % 35 = 19
        · simp [h19] at hp
        · have h19' : ((k0 + 1) % 35 == 19) = false := beq_false_of_ne h19
          simp only [h19', Bool.false_eq_true, ↓reduceIte] at hp
          exact aUnitInit_vert (by omega) hp

lemma flatMap_filter_nonempty {α β : Type*} (L : List α) (f : α → List β) :
    L.flatMap f = (L.filter (fun a => !(f a).isEmpty)).flatMap f := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : f a = []
    · simp [h, ih]
    · have hb : (!(f a).isEmpty) = true := by simp [h]
      simp [hb, ih]

lemma isChain_flatMap_of_ne_nil {α β : Type*} (R : β → β → Prop)
    (L : List α) (f : α → List β)
    (hne : ∀ a ∈ L, f a ≠ [])
    (hunit : ∀ a ∈ L, (f a).IsChain R)
    (hadj : L.IsChain (fun a b => ∀ x ∈ (f a).getLast?, ∀ y ∈ (f b).head?, R x y)) :
    (L.flatMap f).IsChain R := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.isChain_append]
    refine ⟨hunit a (by simp), ih (fun b hb => hne b (by simp [hb]))
      (fun b hb => hunit b (by simp [hb])) hadj.tail, ?_⟩
    intro x hx y hy
    cases L with
    | nil => simp at hy
    | cons b L' =>
      have hne_b : f b ≠ [] := hne b (by simp)
      have hrel := (List.isChain_cons.mp hadj).1 b (by simp)
      rw [List.flatMap_cons] at hy
      have hy' : y ∈ (f b).head? := by
        rcases List.exists_cons_of_ne_nil hne_b with ⟨z, zs, hz⟩
        rw [hz] at hy ⊢
        simpa using hy
      exact hrel x hx y hy'

lemma isChain_filter_succ_head {a b : ℕ} {p : ℕ → Bool} {L : List ℕ}
    (hc : (a :: L).IsChain (fun x y => x + 1 = y)) (hb : (L.filter p).head? = some b) :
    a < b ∧ p b = true ∧ ∀ j, a < j → j < b → p j = false := by
  induction L generalizing a with
  | nil => simp at hb
  | cons c L ih =>
    have hc_head : a + 1 = c := (List.isChain_cons.mp hc).1 c (by simp)
    by_cases hpc : p c = true
    · simp only [List.filter_cons, hpc, ↓reduceIte, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact ⟨by omega, hpc, fun j h1 h2 => by omega⟩
    · have hpcf : p c = false := Bool.eq_false_iff.mpr hpc
      simp only [List.filter_cons, hpcf, Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨hlt, hpb, hfor⟩ := ih (List.isChain_cons.mp hc).2 hb
      refine ⟨by omega, hpb, fun j h1 h2 => ?_⟩
      by_cases hjc : j = c
      · rw [hjc]; exact hpcf
      · exact hfor j (by omega) h2

lemma isChain_filter_succ {p : ℕ → Bool} {L : List ℕ}
    (hc : L.IsChain (fun x y => x + 1 = y)) :
    (L.filter p).IsChain (fun a b => a < b ∧ p a = true ∧ p b = true ∧ ∀ j, a < j → j < b → p j = false) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa, List.isChain_cons]
      refine ⟨?_, ih (List.isChain_cons.mp hc).2⟩
      intro b hb
      obtain ⟨hlt, hpb, hfor⟩ := isChain_filter_succ_head hc hb
      exact ⟨hlt, hpa, hpb, hfor⟩
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      rw [List.filter_cons_of_neg (by simp [hpaf])]
      exact ih (List.isChain_cons.mp hc).2

lemma isChain_filter_pred_head {a b : ℕ} {p : ℕ → Bool} {L : List ℕ}
    (hc : (a :: L).IsChain (fun x y => y + 1 = x)) (hb : (L.filter p).head? = some b) :
    b < a ∧ p b = true ∧ ∀ j, b < j → j < a → p j = false := by
  induction L generalizing a with
  | nil => simp at hb
  | cons c L ih =>
    have hc_head : c + 1 = a := (List.isChain_cons.mp hc).1 c (by simp)
    by_cases hpc : p c = true
    · simp only [List.filter_cons, hpc, ↓reduceIte, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact ⟨by omega, hpc, fun j h1 h2 => by omega⟩
    · have hpcf : p c = false := Bool.eq_false_iff.mpr hpc
      simp only [List.filter_cons, hpcf, Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨hlt, hpb, hfor⟩ := ih (List.isChain_cons.mp hc).2 hb
      refine ⟨by omega, hpb, fun j h1 h2 => ?_⟩
      by_cases hjc : j = c
      · rw [hjc]; exact hpcf
      · exact hfor j h1 (by omega)

lemma isChain_filter_pred {p : ℕ → Bool} {L : List ℕ}
    (hc : L.IsChain (fun x y => y + 1 = x)) :
    (L.filter p).IsChain (fun a b => b < a ∧ p a = true ∧ p b = true ∧ ∀ j, b < j → j < a → p j = false) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa, List.isChain_cons]
      refine ⟨?_, ih (List.isChain_cons.mp hc).2⟩
      intro b hb
      obtain ⟨hlt, hpb, hfor⟩ := isChain_filter_pred_head hc hb
      exact ⟨hlt, hpa, hpb, hfor⟩
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      rw [List.filter_cons_of_neg (by simp [hpaf])]
      exact ih (List.isChain_cons.mp hc).2

lemma isChain_range_succ (K : ℕ) :
    ((List.range K).map (· + 1)).IsChain (fun x y => x + 1 = y) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]

lemma isChain_range_pred (K : ℕ) :
    (((List.range K).map (· + 1)).reverse).IsChain (fun x y => y + 1 = x) := by
  rw [List.isChain_reverse]
  exact (isChain_range_succ K).imp (fun _ _ h => h)

lemma aUnit_ne_nil_lb {N k : ℕ} (hk : 1 ≤ k) (h19 : k % 35 ≠ 19) (hne : aUnit N k ≠ []) :
    6 * k - 4 ≤ N := by
  dsimp [aUnit] at hne
  by_cases h17 : k % 35 = 17
  · simp only [h17, beq_self_eq_true, ↓reduceIte] at hne
    by_cases hlt : 6 * k - 3 < N
    · omega
    · rw [if_neg hlt] at hne; exact absurd rfl hne
  · have h17' : (k % 35 == 17) = false := beq_false_of_ne h17
    simp only [h17', Bool.false_eq_true, ↓reduceIte] at hne
    by_cases h18 : k % 35 = 18
    · simp only [h18, beq_self_eq_true, ↓reduceIte, aSpecial] at hne
      have hq : 210 * ((k + 17) / 35) - 105 = 6 * k - 3 := by omega
      rw [hq] at hne
      by_cases hlt : N < 6 * k - 3 - 1
      · rw [if_pos hlt] at hne; exact absurd rfl hne
      · omega
    · have h18' : (k % 35 == 18) = false := beq_false_of_ne h18
      have h19' : (k % 35 == 19) = false := beq_false_of_ne h19
      simp only [h18', h19', Bool.false_eq_true, ↓reduceIte, aUnitInit] at hne
      cases hr : rightOfA N k with
      | none =>
        rw [hr] at hne
        by_cases hlt : 6 * k - 3 < N
        · omega
        · rw [if_neg hlt] at hne; simp at hne
      | some x =>
        have := rightOfA_prop hk hr
        rcases this.2.2.2 with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> omega

lemma aUnit_ne_nil_of_lt {N k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hlt : k₁ < k₂)
    (hk1_19 : k₁ % 35 ≠ 19) (hk2_19 : k₂ % 35 ≠ 19) (hne2 : aUnit N k₂ ≠ []) :
    aUnit N k₁ ≠ [] := by
  have hlb := aUnit_ne_nil_lb (by omega) hk2_19 hne2
  dsimp [aUnit]
  by_cases h17 : k₁ % 35 = 17
  · simp only [h17, beq_self_eq_true, ↓reduceIte, if_pos (by omega : 6 * k₁ - 3 < N)]
    simp
  · have h17' : (k₁ % 35 == 17) = false := beq_false_of_ne h17
    simp only [h17', Bool.false_eq_true, ↓reduceIte]
    by_cases h18 : k₁ % 35 = 18
    · simp only [h18, beq_self_eq_true, ↓reduceIte, aSpecial]
      have hq : 210 * ((k₁ + 17) / 35) - 105 = 6 * k₁ - 3 := by omega
      rw [hq]
      have hge : ¬ (N < 6 * k₁ - 3 - 1) := by omega
      rw [if_neg hge]
      split_ifs <;> simp
    · have h18' : (k₁ % 35 == 18) = false := beq_false_of_ne h18
      have h19' : (k₁ % 35 == 19) = false := beq_false_of_ne hk1_19
      simp only [h18', h19', Bool.false_eq_true, ↓reduceIte, aUnitInit]
      have hlt1 : 6 * k₁ - 3 < N := by omega
      rw [if_pos hlt1]
      simp

lemma bUnit_ne_nil_lb {N k : ℕ} (hk : 1 ≤ k) (h34 : k % 35 ≠ 34) (hne : bUnit N k ≠ []) :
    6 * k - 10 ≤ N := by
  dsimp [bUnit] at hne
  by_cases h0 : k % 35 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, bSpecial] at hne
    have hq : 210 * (k / 35) = 6 * k := by omega
    rw [hq] at hne
    by_cases hlt : N < 6 * k - 10
    · rw [if_pos hlt] at hne; exact absurd rfl hne
    · omega
  · have h0' : (k % 35 == 0) = false := beq_false_of_ne h0
    have h34' : (k % 35 == 34) = false := beq_false_of_ne h34
    simp only [h0', h34', Bool.false_eq_true, ↓reduceIte] at hne
    by_cases h33 : k % 35 = 33
    · simp only [h33, beq_self_eq_true, ↓reduceIte] at hne
      by_cases hlt : 6 * k - 1 < N
      · omega
      · rw [if_neg hlt] at hne; exact absurd rfl hne
    · have h33' : (k % 35 == 33) = false := beq_false_of_ne h33
      simp only [h33', Bool.false_eq_true, ↓reduceIte, bUnitInit] at hne
      cases hl : leftOfB N k with
      | none =>
        rw [hl] at hne
        by_cases hlt : 6 * k - 1 < N
        · omega
        · rw [if_neg hlt] at hne; simp at hne
      | some x =>
        have := leftOfB_prop hl
        omega

lemma bUnit_ne_nil_of_lt {N k₁ k₂ : ℕ} (hk2 : 1 ≤ k₂) (hlt : k₂ < k₁)
    (hk1_34 : k₁ % 35 ≠ 34) (hk2_34 : k₂ % 35 ≠ 34) (hne1 : bUnit N k₁ ≠ []) :
    bUnit N k₂ ≠ [] := by
  have hlb := bUnit_ne_nil_lb (by omega) hk1_34 hne1
  have hlt2 : 6 * k₂ - 1 < N := by
    by_cases h0 : k₁ % 35 = 0
    · have hk2_le : k₂ ≤ k₁ - 2 := by omega
      omega
    · have h0' : (k₁ % 35 == 0) = false := beq_false_of_ne h0
      have h34' : (k₁ % 35 == 34) = false := beq_false_of_ne hk1_34
      dsimp [bUnit] at hne1
      simp only [h0', h34', Bool.false_eq_true, ↓reduceIte] at hne1
      by_cases h33 : k₁ % 35 = 33
      · simp only [h33, beq_self_eq_true, ↓reduceIte] at hne1
        by_cases hlt1 : 6 * k₁ - 1 < N
        · omega
        · rw [if_neg hlt1] at hne1; exact absurd rfl hne1
      · have h33' : (k₁ % 35 == 33) = false := beq_false_of_ne h33
        simp only [h33', Bool.false_eq_true, ↓reduceIte, bUnitInit] at hne1
        cases hl : leftOfB N k₁ with
        | none =>
          rw [hl] at hne1
          by_cases hlt1 : 6 * k₁ - 1 < N
          · omega
          · rw [if_neg hlt1] at hne1; simp at hne1
        | some x =>
          have := leftOfB_prop hl
          omega
  dsimp [bUnit]
  by_cases h0 : k₂ % 35 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, bSpecial]
    have hq : 210 * (k₂ / 35) = 6 * k₂ := by omega
    rw [hq]
    have hge : ¬ (N < 6 * k₂ - 10) := by omega
    rw [if_neg hge]
    split_ifs <;> simp
  · have h0' : (k₂ % 35 == 0) = false := beq_false_of_ne h0
    have h34' : (k₂ % 35 == 34) = false := beq_false_of_ne hk2_34
    simp only [h0', h34', Bool.false_eq_true, ↓reduceIte]
    by_cases h33 : k₂ % 35 = 33
    · simp only [h33, beq_self_eq_true, ↓reduceIte, if_pos hlt2]
      simp
    · have h33' : (k₂ % 35 == 33) = false := beq_false_of_ne h33
      simp only [h33', Bool.false_eq_true, ↓reduceIte, bUnitInit, if_pos hlt2]
      cases leftOfB N k₂ <;> simp

lemma aSpecial_chain {N q : ℕ} (hq : 1 ≤ q) (hN : Even N) :
    (aSpecial N q).IsChain CrossPair := by
  dsimp [aSpecial]
  set m := 210 * q - 105
  have hm_ge : 105 ≤ m := by dsimp [m]; omega
  have hm_mod : m % 210 = 105 := by dsimp [m]; omega
  have hm_21 : m % 21 = 0 := by omega
  have hm_odd : Odd m := ⟨105 * q - 53, by dsimp [m]; omega⟩
  split_ifs with h1 h2 h3 h11 h4 h11b h11c h11m hm1
  · simp
  · simp
  · simp
  · rw [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · rw [show m + 1 = (m - 2) + 3 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 2) % 3 = 1 by omega]; decide)
    · rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_right (m - 1)
  · rw [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · rw [show m + 7 = (m - 2) + 9 by omega]
      have hcop3 : Nat.Coprime (m - 2) 3 := coprime_of_mod_coprime (by rw [show (m - 2) % 3 = 1 by omega]; decide)
      exact Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)
    · rw [show m + 6 = (m + 1) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m + 1) % 5 = 1 by omega]; decide)
  · simp only [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
    · rw [show m + 1 = (m - 2) + 3 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 2) % 3 = 1 by omega]; decide)
    · rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_right (m - 1)
    · exact (coprime_two_of_odd hm_odd).symm
    · exact Nat.coprime_one_right _
    · exact Nat.coprime_one_left _
    · exact coprime_two_of_odd ⟨105 * q - 50, by omega⟩
  · simp only [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
    · rw [show m + 7 = (m - 2) + 9 by omega]
      have hcop3 : Nat.Coprime (m - 2) 3 := coprime_of_mod_coprime (by rw [show (m - 2) % 3 = 1 by omega]; decide)
      exact Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)
    · rw [show m + 6 = (m + 1) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m + 1) % 5 = 1 by omega]; decide)
    · rw [show m + 11 = (m + 6) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m + 6) % 5 = 1 by omega]; decide)
    · rw [show m + 10 = (m + 7) + 3 by omega]
      exact coprime_add_right_of_mod (by rw [show (m + 7) % 3 = 1 by omega]; decide)
  · simp only [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
    · rw [show m + 1 = (m - 2) + 3 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 2) % 3 = 1 by omega]; decide)
    · rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_right (m - 1)
    · rw [show m + 11 = m + 11 by rfl]
      exact Nat.coprime_self_add_right.mpr ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h11c).symm
    · rw [show m + 6 = (m + 1) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m + 1) % 5 = 1 by omega]; decide)
    · rw [show m + 7 = (m + 6) + 1 by omega]; exact coprime_succ_right (m + 6)
    · rw [show m + 11 = (m + 10) + 1 by omega]; exact coprime_succ_left (m + 10)
  · -- Branch: 11 ∣ m - 1, 11 * m ≤ N
    have hlt_11m : 11 * m < N := by
      obtain ⟨kN, hkN⟩ := hN
      obtain ⟨km, hkm⟩ := hm_odd
      clear hm_ge hm_mod hm_21 hm1 h11c
      by_contra hle
      have heq : 11 * m = N := by omega
      omega
    obtain ⟨cur', t, hhead, hlast, hm_cur', h11_cur', hle', hlt', htop', hcop'⟩ :=
      aChainAux_head_last (by omega : 1 ≤ 11 * m) hlt_11m (Nat.le_add_left N (11 * m))
        (dvd_mul_left m 11) (dvd_mul_right 11 m)
    have hcur'_pos : 1 ≤ cur' :=
      Nat.le_trans (by omega : 1 ≤ 11 * m) hle'
    have hch : ((aChain N m).reverse).IsChain CrossPair :=
      isChain_reverse_of_symm (fun _ _ => crossPair_symm)
        (aChainAux_chain (by omega) (dvd_mul_right 11 m))
    have hrev_head : (aChain N m).reverse.head? = some (cur', cur' - 1) := by
      rw [List.head?_reverse]; exact hlast
    have hrev_last : (aChain N m).reverse.getLast? = some (11 * m, 11 * m - 1) := by
      rw [List.getLast?_reverse]
      change (aChainAux N (11 * m) N).head? = some (11 * m, 11 * m - 1)
      rw [hhead]; rfl
    change ([(m + 6, m - 1), (m, m + 11)] ++ (aChain N m).reverse ++
      [(m - 2, m + 1), (m + 10, m + 7)]).IsChain CrossPair
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨?_, hch, ?_⟩, ?_, ?_⟩
    · rw [List.isChain_cons_cons]
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · rw [show m + 11 = (m + 6) + 5 by omega]
        exact coprime_add_right_of_mod (by rw [show (m + 6) % 5 = 1 by omega]; decide)
      · rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_right (m - 1)
    · intro x hx y hy
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hx
      rw [hrev_head, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      refine ⟨(coprime_of_dvd_pred hcur'_pos hm_cur').symm, ?_⟩
      have h11_d : Nat.Coprime 11 (m + 11) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd =>
          h11c ((Nat.dvd_add_left dvd_rfl).mp hd))
      have hm_d : Nat.Coprime m (m + 11) :=
        Nat.coprime_self_add_right.mpr
          ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h11c).symm
      exact (hcop' (m + 11) (Nat.Coprime.mul_left h11_d hm_d) h11_d).symm
    · rw [List.isChain_cons_cons]
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · rw [show m + 7 = (m - 2) + 9 by omega]
        have hcop3 : Nat.Coprime (m - 2) 3 := coprime_of_mod_coprime (by rw [show (m - 2) % 3 = 1 by omega]; decide)
        exact Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)
      · rw [show m + 10 = (m + 1) + 9 by omega]
        have hcop3 : Nat.Coprime (m + 1) 3 := coprime_of_mod_coprime (by rw [show (m + 1) % 3 = 1 by omega]; decide)
        exact Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)
    · intro x hx y hy
      have hx' : x ∈ (aChain N m).reverse.getLast? := by
        cases hrev : (aChain N m).reverse with
        | nil =>
          have : (aChain N m).reverse.head? = none := by rw [hrev]; rfl
          rw [hrev_head] at this; simp at this
        | cons r rs =>
          rw [List.getLast?_append_of_ne_nil _ (by simp [hrev])] at hx
          simpa [hrev] using hx
      rw [hrev_last, Option.mem_def, Option.some.injEq] at hx'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx' hy
      refine ⟨?_, coprime_11_mul_sub1_of_mod21 (by omega) hm_21⟩
      have hcop11 : Nat.Coprime 11 (m + 1) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => by
          obtain ⟨t1, ht1⟩ := hm1; obtain ⟨t2, ht2⟩ := hd; omega)
      exact Nat.Coprime.mul_left hcop11 (coprime_succ_right m)
  · -- Branch: ¬ 11 ∣ m - 1, 11 * m ≤ N
    have hlt_11m : 11 * m < N := by
      obtain ⟨kN, hkN⟩ := hN
      obtain ⟨km, hkm⟩ := hm_odd
      clear hm_ge hm_mod hm_21 hm1 h11c
      by_contra hle
      have heq : 11 * m = N := by omega
      omega
    obtain ⟨cur', t, hhead, hlast, hm_cur', h11_cur', hle', hlt', htop', hcop'⟩ :=
      aChainAux_head_last (by omega : 1 ≤ 11 * m) hlt_11m (Nat.le_add_left N (11 * m))
        (dvd_mul_left m 11) (dvd_mul_right 11 m)
    have hch : (aChain N m).IsChain CrossPair :=
      aChainAux_chain (by omega) (dvd_mul_right 11 m)
    change ([(m - 2, m - 1)] ++ aChain N m ++
      [(m, m + 11), (m + 6, m + 1), (m + 10, m + 7)]).IsChain CrossPair
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨by simp, hch, ?_⟩, ?_, ?_⟩
    · intro x hx y hy
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      change y ∈ (aChainAux N (11 * m) N).head? at hy
      rw [hhead, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      refine ⟨coprime_11_mul_sub1_of_mod21 (by omega) hm_21 |>.symm, ?_⟩
      have hcop11 : Nat.Coprime (m - 1) 11 :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm1).symm
      have hcopm : Nat.Coprime (m - 1) m := by
        rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_right (m - 1)
      exact Nat.Coprime.mul_right hcop11 hcopm
    · simp only [List.isChain_cons_cons]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
      · rw [show m + 1 = m + 1 by rfl]; exact coprime_succ_right m
      · rw [show m + 11 = (m + 6) + 5 by omega]
        exact (coprime_add_right_of_mod (by rw [show (m + 6) % 5 = 1 by omega]; decide)).symm
      · rw [show m + 7 = (m + 6) + 1 by omega]; exact coprime_succ_right (m + 6)
      · rw [show m + 10 = (m + 1) + 9 by omega]
        have hcop3 : Nat.Coprime (m + 1) 3 := coprime_of_mod_coprime (by rw [show (m + 1) % 3 = 1 by omega]; decide)
        exact Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)
    · intro x hx y hy
      have hx' : x ∈ (aChain N m).getLast? := by
        cases hc : aChain N m with
        | nil =>
          change aChainAux N (11 * m) N = [] at hc
          rw [hhead] at hc; simp at hc
        | cons r rs =>
          rw [List.getLast?_append_of_ne_nil _ (by simp [hc])] at hx
          simpa [hc] using hx
      change x ∈ (aChainAux N (11 * m) N).getLast? at hx'
      rw [hlast, Option.mem_def, Option.some.injEq] at hx'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx' hy
      refine ⟨?_, coprime_of_dvd_pred (by omega) hm_cur'⟩
      have h11_d : Nat.Coprime 11 (m + 11) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd =>
          h11c ((Nat.dvd_add_left dvd_rfl).mp hd))
      have hm_d : Nat.Coprime m (m + 11) :=
        Nat.coprime_self_add_right.mpr
          ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h11c).symm
      exact hcop' (m + 11) (Nat.Coprime.mul_left h11_d hm_d) h11_d

lemma bSpecial_chain {N q : ℕ} (hq : 1 ≤ q) :
    (bSpecial N q).IsChain CrossPair := by
  dsimp [bSpecial]
  set m := 210 * q
  have hm_ge : 210 ≤ m := by dsimp [m]; omega
  have hm_mod : m % 210 = 0 := by dsimp [m]; omega
  have hm_21 : m % 21 = 0 := by omega
  have hm_even : Even m := ⟨105 * q, by dsimp [m]; omega⟩
  split_ifs with h1 h2 h3 h4 h11 h11b h11m hp1
  · simp
  · simp
  · rw [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · rw [show m - 7 = (m - 10) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 10) % 3 = 2 by omega]; decide)
    · rw [show m - 6 = (m - 11) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 11) % 5 = 4 by omega]; decide) |>.symm
  · simp only [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
    · exact (coprime_two_of_odd ⟨105 * q - 1, by omega⟩).symm
    · exact Nat.coprime_one_right _
    · exact Nat.coprime_one_left _
    · exact coprime_two_of_odd ⟨105 * q - 4, by omega⟩
    · rw [show m - 7 = (m - 10) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 10) % 3 = 2 by omega]; decide)
    · rw [show m - 6 = (m - 11) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 11) % 5 = 4 by omega]; decide) |>.symm
  · simp only [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
    · rw [show m - 1 = (m - 6) + 5 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 6) % 5 = 4 by omega]; decide)
    · rw [show m = (m - 11) + 11 by omega]
      exact Nat.coprime_self_add_left.mpr ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd =>
        h11 (by rw [show m = (m - 11) + 11 by omega]; exact dvd_add hd dvd_rfl)))
    · rw [show m - 10 = (m - 11) + 1 by omega]; exact coprime_succ_right (m - 11)
    · rw [show m - 6 = (m - 7) + 1 by omega]; exact coprime_succ_left (m - 7)
  · simp only [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
    · rw [show m - 1 = (m - 6) + 5 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 6) % 5 = 4 by omega]; decide)
    · rw [show m + 2 = (m - 7) + 9 by omega]
      have hcop3 : Nat.Coprime (m - 7) 3 := coprime_of_mod_coprime (by rw [show (m - 7) % 3 = 2 by omega]; decide)
      exact (Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)).symm
    · rw [show m - 7 = (m - 10) + 3 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 10) % 3 = 2 by omega]; decide)
    · rw [show m - 6 = (m - 11) + 5 by omega]
      exact coprime_add_right_of_mod (by rw [show (m - 11) % 5 = 4 by omega]; decide) |>.symm
  · simp only [List.isChain_cons_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
    · rw [show m + 1 = m + 1 by rfl]; exact coprime_succ_left m
    · rw [show m + 2 = (m - 1) + 3 by omega]
      exact (coprime_add_right_of_mod (by rw [show (m - 1) % 3 = 2 by omega]; decide)).symm
    · rw [show m - 1 = (m - 6) + 5 by omega]
      exact coprime_add_left_of_mod (by rw [show (m - 6) % 5 = 4 by omega]; decide)
    · rw [show m = (m - 11) + 11 by omega]
      exact Nat.coprime_self_add_left.mpr ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd =>
        h11b (by rw [show m = (m - 11) + 11 by omega]; exact dvd_add hd dvd_rfl)))
    · rw [show m - 10 = (m - 11) + 1 by omega]; exact coprime_succ_right (m - 11)
    · rw [show m - 6 = (m - 7) + 1 by omega]; exact coprime_succ_left (m - 7)
  · -- Branch: 11 ∣ m + 1, 11 * m < N
    have hlt_11m : 11 * m < N := by omega
    obtain ⟨cur', t, hhead, hlast, hm_cur', h11_cur', hle', hlt', htop', hcop'⟩ :=
      bChainAux_head_last (by omega : 1 ≤ 11 * m) hlt_11m (Nat.le_add_left N (11 * m))
        (dvd_mul_left m 11) (dvd_mul_right 11 m)
    have hch : ((bChain N m).reverse).IsChain CrossPair :=
      isChain_reverse_of_symm (fun _ _ => crossPair_symm)
        (bChainAux_chain (by omega) (dvd_mul_right 11 m))
    have hrev_head : (bChain N m).reverse.head? = some (cur' + 1, cur') := by
      rw [List.head?_reverse]; exact hlast
    have hrev_last : (bChain N m).reverse.getLast? = some (11 * m + 1, 11 * m) := by
      rw [List.getLast?_reverse]
      change (bChainAux N (11 * m) N).head? = some (11 * m + 1, 11 * m)
      rw [hhead]; rfl
    change ([(m + 1, m - 6), (m - 11, m)] ++ (bChain N m).reverse ++
      [(m - 1, m + 2), (m - 7, m - 10)]).IsChain CrossPair
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨?_, hch, ?_⟩, ?_, ?_⟩
    · rw [List.isChain_cons_cons]
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · rw [show m + 1 = m + 1 by rfl]; exact coprime_succ_left m
      · rw [show m - 6 = (m - 11) + 5 by omega]
        exact (coprime_add_right_of_mod (by rw [show (m - 11) % 5 = 4 by omega]; decide)).symm
    · intro x hx y hy
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hx
      rw [hrev_head, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      refine ⟨?_, coprime_of_dvd_succ hm_cur' |>.symm⟩
      have hnd : ¬ (11 ∣ m - 11) := fun hd =>
        h11b (by rw [show m = (m - 11) + 11 by omega]; exact dvd_add hd dvd_rfl)
      have hcopm : Nat.Coprime (m - 11) m := by
        rw [show m = (m - 11) + 11 by omega]
        exact Nat.coprime_self_add_right.mpr
          ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd).symm
      have h11_d : Nat.Coprime 11 (m - 11) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd
      exact (hcop' (m - 11) (Nat.Coprime.mul_left h11_d hcopm.symm) h11_d).symm
    · rw [List.isChain_cons_cons]
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · rw [show m - 1 = (m - 10) + 9 by omega]
        have hcop3 : Nat.Coprime (m - 10) 3 := coprime_of_mod_coprime (by rw [show (m - 10) % 3 = 2 by omega]; decide)
        exact (Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)).symm
      · rw [show m + 2 = (m - 7) + 9 by omega]
        have hcop3 : Nat.Coprime (m - 7) 3 := coprime_of_mod_coprime (by rw [show (m - 7) % 3 = 2 by omega]; decide)
        exact (Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)).symm
    · intro x hx y hy
      have hx' : x ∈ (bChain N m).reverse.getLast? := by
        cases hrev : (bChain N m).reverse with
        | nil =>
          have : (bChain N m).reverse.head? = none := by rw [hrev]; rfl
          rw [hrev_head] at this; simp at this
        | cons r rs =>
          rw [List.getLast?_append_of_ne_nil _ (by simp [hrev])] at hx
          simpa [hrev] using hx
      rw [hrev_last, Option.mem_def, Option.some.injEq] at hx'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx' hy
      refine ⟨coprime_11_mul_add1_of_mod21 hm_21, ?_⟩
      have hcop11 : Nat.Coprime 11 (m - 1) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => by
          obtain ⟨t1, ht1⟩ := hp1; obtain ⟨t2, ht2⟩ := hd; omega)
      have hcopm : Nat.Coprime m (m - 1) := by
        rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_left (m - 1)
      exact Nat.Coprime.mul_left hcop11 hcopm
  · -- Branch: ¬ 11 ∣ m + 1, 11 * m < N
    have hlt_11m : 11 * m < N := by omega
    obtain ⟨cur', t, hhead, hlast, hm_cur', h11_cur', hle', hlt', htop', hcop'⟩ :=
      bChainAux_head_last (by omega : 1 ≤ 11 * m) hlt_11m (Nat.le_add_left N (11 * m))
        (dvd_mul_left m 11) (dvd_mul_right 11 m)
    have hch : (bChain N m).IsChain CrossPair :=
      bChainAux_chain (by omega) (dvd_mul_right 11 m)
    change ([(m + 1, m + 2)] ++ bChain N m ++
      [(m - 11, m), (m - 1, m - 6), (m - 7, m - 10)]).IsChain CrossPair
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨by simp, hch, ?_⟩, ?_, ?_⟩
    · intro x hx y hy
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      change y ∈ (bChainAux N (11 * m) N).head? at hy
      rw [hhead, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      refine ⟨?_, coprime_11_mul_add1_of_mod21 hm_21 |>.symm⟩
      have hcop11 : Nat.Coprime (m + 1) 11 :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hp1).symm
      exact Nat.Coprime.mul_right hcop11 (coprime_succ_left m)
    · simp only [List.isChain_cons_cons]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
      · rw [show m - 6 = (m - 11) + 5 by omega]
        exact coprime_add_right_of_mod (by rw [show (m - 11) % 5 = 4 by omega]; decide)
      · rw [show m = (m - 1) + 1 by omega]; exact coprime_succ_left (m - 1)
      · rw [show m - 1 = (m - 10) + 9 by omega]
        have hcop3 : Nat.Coprime (m - 10) 3 := coprime_of_mod_coprime (by rw [show (m - 10) % 3 = 2 by omega]; decide)
        exact (Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)).symm
      · rw [show m - 6 = (m - 7) + 1 by omega]; exact coprime_succ_left (m - 7)
    · intro x hx y hy
      have hx' : x ∈ (bChain N m).getLast? := by
        cases hc : bChain N m with
        | nil =>
          change bChainAux N (11 * m) N = [] at hc
          rw [hhead] at hc; simp at hc
        | cons r rs =>
          rw [List.getLast?_append_of_ne_nil _ (by simp [hc])] at hx
          simpa [hc] using hx
      change x ∈ (bChainAux N (11 * m) N).getLast? at hx'
      rw [hlast, Option.mem_def, Option.some.injEq] at hx'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx' hy
      refine ⟨coprime_of_dvd_succ hm_cur', ?_⟩
      have hnd : ¬ (11 ∣ m - 11) := fun hd =>
        h11b (by rw [show m = (m - 11) + 11 by omega]; exact dvd_add hd dvd_rfl)
      have hcopm : Nat.Coprime (m - 11) m := by
        rw [show m = (m - 11) + 11 by omega]
        exact Nat.coprime_self_add_right.mpr
          ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd).symm
      have h11_d : Nat.Coprime 11 (m - 11) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd
      exact hcop' (m - 11) (Nat.Coprime.mul_left h11_d hcopm.symm) h11_d

lemma aSpecial_head_mem {N q : ℕ} (hq : 1 ≤ q) (_hN : Even N)
    (hge : 210 * q - 105 - 1 ≤ N) {x : ℕ × ℕ} (hx : x ∈ (aSpecial N q).head?) :
    let m := 210 * q - 105
    x = (m - 2, m - 1) ∨ (x = (m - 2, m + 1) ∧ 11 ∣ m) ∨ (x = (m + 6, m - 1) ∧ 11 ∣ m - 1) := by
  dsimp [aSpecial] at hx
  set m := 210 * q - 105
  have hm_ge : 105 ≤ m := by dsimp [m]; omega
  have hm_odd : Odd m := ⟨105 * q - 53, by dsimp [m]; omega⟩
  have h1 : ¬ (N < m - 1) := by omega
  rw [if_neg h1] at hx
  split_ifs at hx with h2 h3 h11 h4 h11b h11c h11m hm1
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inr (Or.inl ⟨hx.symm, h11⟩)
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inr (Or.inl ⟨hx.symm, h11b⟩)
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inr (Or.inl ⟨hx.symm, h11c⟩)
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inr (Or.inr ⟨hx.symm, hm1⟩)
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inl hx.symm

lemma aSpecial_last_mem {N q : ℕ} (hq : 1 ≤ q) (hge : 210 * q - 105 + 11 ≤ N)
    {x : ℕ × ℕ} (hx : x ∈ (aSpecial N q).getLast?) :
    let m := 210 * q - 105
    x = (m + 10, m + 11) ∨ x = (m + 10, m + 7) := by
  dsimp [aSpecial] at hx
  set m := 210 * q - 105
  have hm_ge : 105 ≤ m := by dsimp [m]; omega
  have h1 : ¬ (N < m - 1) := by omega
  have h2 : ¬ (N < m + 1) := by omega
  have h3 : ¬ (N < m + 7) := by omega
  have h4 : ¬ (N < m + 11) := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hx
  split_ifs at hx with h11 h11m hm1
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx; exact Or.inr hx.symm
  · rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_append_of_ne_nil _ (by simp)] at hx
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx
    exact Or.inr hx.symm
  · rw [List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_append_of_ne_nil _ (by simp)] at hx
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx
    exact Or.inr hx.symm

lemma bSpecial_head_mem {N q : ℕ} (hq : 1 ≤ q) (hlt : 210 * q < N)
    {x : ℕ × ℕ} (hx : x ∈ (bSpecial N q).head?) :
    let m := 210 * q
    x = (m + 1, m + 2) ∨ x = (m - 1, m + 2) ∨ (x = (m + 1, m - 6) ∧ 11 ∣ m + 1) := by
  dsimp [bSpecial] at hx
  set m := 210 * q
  have hm_ge : 210 ≤ m := by dsimp [m]; omega
  have h1 : ¬ (N < m - 10) := by omega
  have h2 : ¬ (N < m - 6) := by omega
  have h3 : ¬ (N < m) := by omega
  have h4 : N ≠ m := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hx
  split_ifs at hx with h11 h11m hp1
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inr (Or.inl hx.symm)
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inr (Or.inr ⟨hx.symm, hp1⟩)
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact Or.inl hx.symm

lemma bSpecial_last_mem {N q : ℕ} (hq : 1 ≤ q) {x : ℕ × ℕ} (hx : x ∈ (bSpecial N q).getLast?) :
    let m := 210 * q
    x = (m - 11, m - 10) ∨ x = (m - 7, m - 10) := by
  dsimp [bSpecial] at hx
  set m := 210 * q
  have hm_ge : 210 ≤ m := by dsimp [m]; omega
  split_ifs at hx with h1 h2 h3 h4 h11 h11b h11m hp1
  · simp at hx
  · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx; exact Or.inr hx.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx; exact Or.inl hx.symm
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx; exact Or.inr hx.symm
  · rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_append_of_ne_nil _ (by simp)] at hx
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx
    exact Or.inr hx.symm
  · rw [List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_append_of_ne_nil _ (by simp)] at hx
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx
    exact Or.inr hx.symm

lemma aUnit_chain (N k : ℕ) (hk : 1 ≤ k) (hN : Even N) :
    (aUnit N k).IsChain CrossPair := by
  dsimp [aUnit]
  by_cases h17 : k % 35 = 17
  · simp only [h17, beq_self_eq_true, ↓reduceIte]; split_ifs <;> simp
  · have h17' : (k % 35 == 17) = false := beq_false_of_ne h17
    simp only [h17', Bool.false_eq_true, ↓reduceIte]
    by_cases h18 : k % 35 = 18
    · simp only [h18, beq_self_eq_true, ↓reduceIte]
      have hq : 1 ≤ (k + 17) / 35 := by omega
      exact aSpecial_chain hq hN
    · have h18' : (k % 35 == 18) = false := beq_false_of_ne h18
      simp only [h18', Bool.false_eq_true, ↓reduceIte]
      by_cases h19 : k % 35 = 19
      · simp [h19]
      · have h19' : (k % 35 == 19) = false := beq_false_of_ne h19
        simp only [h19', Bool.false_eq_true, ↓reduceIte, aUnitInit]
        cases hr : rightOfA N k with
        | none => split_ifs <;> simp
        | some x =>
          have hxp := rightOfA_prop hk hr
          split_ifs with hlt
          · rw [List.singleton_append, List.isChain_cons_cons]
            refine ⟨⟨?_, ?_⟩, by simp⟩
            · rcases hxp.2.2.2 with ⟨hc1, rfl⟩ | ⟨hk2, hc1n, hc2, rfl⟩
              · rw [show 6 * k - 5 + 1 = (6 * k - 4) by omega,
                  show 6 * k - 4 = (6 * k - 3) - 1 by omega,
                  show 6 * k - 3 = (6 * k - 4) + 1 by omega]
                exact coprime_succ_left (6 * k - 4)
              · rw [show 6 * k + 1 + 1 = (6 * k - 3) + 5 by omega]
                apply coprime_add_right_of_mod
                have hmod : (6 * k - 3) % 5 = (k + 2) % 5 := by omega
                rw [hmod]
                have hne5 : (k + 2) % 5 ≠ 0 := by
                  dsimp [cond2] at hc2
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc2
                  omega
                have hlt5 : (k + 2) % 5 < 5 := Nat.mod_lt _ (by decide)
                have h5 : ∀ r < 5, r ≠ 0 → Nat.Coprime r 5 := by decide
                exact h5 _ hlt5 hne5
            · rcases hxp.2.2.2 with ⟨hc1, rfl⟩ | ⟨hk2, hc1n, hc2, rfl⟩
              · rw [show 6 * k - 2 = (6 * k - 5) + 3 by omega]
                exact coprime_add_left_of_mod (by rw [show (6 * k - 5) % 3 = 1 by omega]; decide)
              · rw [show 6 * k + 1 = (6 * k - 2) + 3 by omega]
                exact coprime_add_right_of_mod (by rw [show (6 * k - 2) % 3 = 1 by omega]; decide)
          · simp

lemma bUnit_chain (N k : ℕ) (hk : 1 ≤ k) :
    (bUnit N k).IsChain CrossPair := by
  dsimp [bUnit]
  by_cases h0 : k % 35 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    have hq : 1 ≤ k / 35 := by omega
    exact bSpecial_chain hq
  · have h0' : (k % 35 == 0) = false := beq_false_of_ne h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    by_cases h34 : k % 35 = 34
    · simp [h34]
    · have h34' : (k % 35 == 34) = false := beq_false_of_ne h34
      simp only [h34', Bool.false_eq_true, ↓reduceIte]
      by_cases h33 : k % 35 = 33
      · simp only [h33, beq_self_eq_true, ↓reduceIte]; split_ifs <;> simp
      · have h33' : (k % 35 == 33) = false := beq_false_of_ne h33
        simp only [h33', Bool.false_eq_true, ↓reduceIte, bUnitInit]
        cases hl : leftOfB N k with
        | none => split_ifs <;> simp
        | some x =>
          have hxp := leftOfB_prop hl
          rw [hxp.2.2.2.2.2.2]
          split_ifs with hlt
          · rw [List.singleton_append, List.isChain_cons_cons]
            refine ⟨⟨?_, ?_⟩, by simp⟩
            · rw [show 6 * k + 1 = 6 * k + 1 by rfl]
              exact coprime_succ_left (6 * k)
            · rw [show 6 * k + 1 + 1 = (6 * k - 1) + 3 by omega]
              exact coprime_add_left_of_mod (by rw [show (6 * k - 1) % 3 = 2 by omega]; decide)
          · simp

lemma mod35_a_cond1_step :
    (List.range 35).all (fun r => !cond1 r || (!cond1 ((r + 1) % 35) && ((6 * r + 31) % 7 != 0))) = true := by
  decide

lemma mod35_a_gap_normal :
    (List.range 35).all (fun r =>
      (r == 18) || (cond1 r) || !(cond1 ((r + 1) % 35) || !cond2 r) ||
      (((6 * r + 32) % 7 != 0) && ((6 * r + 33) % 5 != 0))) = true := by
  decide

lemma mod35_a_gap_trunc :
    (List.range 35).all (fun r =>
      !(cond1 ((r + 1) % 35)) || ((6 * r + 32) % 5 != 0)) = true := by
  decide

lemma mod35_b_gap_normal :
    (List.range 35).all (fun r =>
      (r == 0) || (r == 34) || !((r == 33) || cond1 ((r + 1) % 35) || cond2 r) ||
      (((6 * r) % 5 != 0) && ((6 * r + 34) % 7 != 0))) = true := by
  decide

lemma aUnit_adj_cross {N k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hlt : k₁ < k₂) (hN : Even N)
    (hne1 : aUnit N k₁ ≠ []) (hne2 : aUnit N k₂ ≠ [])
    (hfor : ∀ j, k₁ < j → j < k₂ → aUnit N j = []) :
    ∀ x ∈ (aUnit N k₁).getLast?, ∀ y ∈ (aUnit N k₂).head?, CrossPair x y := by
  have h19_1 : k₁ % 35 ≠ 19 := by intro h; dsimp [aUnit] at hne1; simp [h] at hne1
  have h19_2 : k₂ % 35 ≠ 19 := by intro h; dsimp [aUnit] at hne2; simp [h] at hne2
  have hk_step : k₂ = k₁ + 1 ∨ (k₁ % 35 = 18 ∧ k₂ = k₁ + 2) := by
    by_cases hlt1 : k₁ + 1 < k₂
    · have hj1 := hfor (k₁ + 1) (by omega) hlt1
      have h19_mid : (k₁ + 1) % 35 = 19 := by
        by_contra hc
        exact aUnit_ne_nil_of_lt (by omega) hlt1 hc h19_2 hne2 hj1
      have h18_1 : k₁ % 35 = 18 := by omega
      by_cases hlt2 : k₁ + 2 < k₂
      · have hj2 := hfor (k₁ + 2) (by omega) hlt2
        have h19_mid2 : (k₁ + 2) % 35 = 19 := by
          by_contra hc
          exact aUnit_ne_nil_of_lt (by omega) hlt2 hc h19_2 hne2 hj2
        omega
      · exact Or.inr ⟨h18_1, by omega⟩
    · exact Or.inl (by omega)
  rcases hk_step with rfl | ⟨h18_1, rfl⟩
  · -- k₂ = k₁ + 1
    have h18_1 : k₁ % 35 ≠ 18 := by
      intro h; apply h19_2; omega
    by_cases h17_1 : k₁ % 35 = 17
    · -- k₁ % 35 = 17, k₁ + 1 % 35 = 18
      have h18_2 : (k₁ + 1) % 35 = 18 := by omega
      have hlb2 := aUnit_ne_nil_lb (by omega) h19_2 hne2
      have hu1 : aUnit N k₁ = [(6 * k₁ - 3, 6 * k₁ - 2)] := by
        dsimp [aUnit]; simp [h17_1, show 6 * k₁ - 3 < N by omega]
      have hu2 : aUnit N (k₁ + 1) = aSpecial N ((k₁ + 1 + 17) / 35) := by
        dsimp [aUnit]; simp [h18_2]
      set q := (k₁ + 1 + 17) / 35
      have hq : 1 ≤ q := by dsimp [q]; omega
      set m := 210 * q - 105
      have hm_eq : m = 6 * (k₁ + 1) - 3 := by dsimp [m, q]; omega
      have hm_ge : 105 ≤ m := by dsimp [m]; omega
      have hm_mod : m % 210 = 105 := by dsimp [m]; omega
      have hm1 : 210 * q - 105 - 1 ≤ N := by omega
      intro x hx y hy
      rw [hu1, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      rw [hu2] at hy
      have hy' := aSpecial_head_mem hq hN hm1 hy
      have hx' : x = (m - 6, m - 5) := by rw [← hx]; exact Prod.ext (by omega) (by omega)
      rw [hx']
      rcases hy' with rfl | ⟨rfl, h11⟩ | ⟨rfl, h11m1⟩
      · refine ⟨?_, ?_⟩
        · rw [show m - 1 = (m - 6) + 5 by omega]
          exact coprime_add_right_of_mod (by rw [show (m - 6) % 5 = 4 by omega]; decide)
        · rw [show m - 2 = (m - 5) + 3 by omega]
          exact coprime_add_right_of_mod (by rw [show (m - 5) % 3 = 1 by omega]; decide)
      · refine ⟨?_, ?_⟩
        · rw [show m + 1 = (m - 6) + 7 by omega]
          exact coprime_add_right_of_mod (by rw [show (m - 6) % 7 = 1 by omega]; decide)
        · rw [show m - 2 = (m - 5) + 3 by omega]
          exact coprime_add_right_of_mod (by rw [show (m - 5) % 3 = 1 by omega]; decide)
      · refine ⟨?_, ?_⟩
        · rw [show m - 1 = (m - 6) + 5 by omega]
          exact coprime_add_right_of_mod (by rw [show (m - 6) % 5 = 4 by omega]; decide)
        · rw [show m + 6 = (m - 5) + 11 by omega]
          apply coprime_add_right_of_mod
          obtain ⟨t, ht⟩ := h11m1
          rw [show (m - 5) % 11 = 7 by omega]
          decide
    · -- k₁ % 35 ∉ {17, 18, 19}, so (k₁ + 1) % 35 ∉ {18, 19}
      have h18_2 : (k₁ + 1) % 35 ≠ 18 := by omega
      have hu1 : aUnit N k₁ = aUnitInit N k₁ := aUnit_eq_aUnitInit_of_mod h17_1 h18_1 h19_1
      have hlb2 := aUnit_ne_nil_lb (by omega) h19_2 hne2
      have hlt_k1 : 6 * k₁ - 3 < N := by omega
      have hhead2 : ∀ y ∈ (aUnit N (k₁ + 1)).head?,
          (y = (6 * k₁ + 3, 6 * k₁ + 4) ∧ 6 * k₁ + 3 < N) ∨
          (y = (6 * k₁ + 1, 6 * k₁ + 2) ∧ ¬ (6 * k₁ + 3 < N) ∧ cond1 (k₁ + 1) = true) := by
        intro y hy
        dsimp [aUnit] at hy
        by_cases h17_2 : (k₁ + 1) % 35 = 17
        · simp only [h17_2, beq_self_eq_true, ↓reduceIte] at hy
          split_ifs at hy with hlt2
          · simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
            exact Or.inl ⟨by rw [← hy]; exact Prod.ext (by omega) (by omega), by omega⟩
          · simp at hy
        · have h17_2' : ((k₁ + 1) % 35 == 17) = false := beq_false_of_ne h17_2
          have h18_2' : ((k₁ + 1) % 35 == 18) = false := beq_false_of_ne h18_2
          have h19_2' : ((k₁ + 1) % 35 == 19) = false := beq_false_of_ne h19_2
          simp only [h17_2', h18_2', h19_2', Bool.false_eq_true, ↓reduceIte, aUnitInit] at hy
          by_cases hlt2 : 6 * (k₁ + 1) - 3 < N
          · simp only [hlt2, ↓reduceIte, List.singleton_append, List.head?_cons, Option.mem_def,
              Option.some.injEq] at hy
            exact Or.inl ⟨by rw [← hy]; exact Prod.ext (by omega) (by omega), by omega⟩
          · simp only [hlt2, ↓reduceIte, List.nil_append] at hy
            cases hr2 : rightOfA N (k₁ + 1) with
            | none => rw [hr2] at hy; simp at hy
            | some x2 =>
              rw [hr2] at hy
              simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
              have hxp2 := rightOfA_prop (by omega) hr2
              rcases hxp2.2.2.2 with ⟨hc1, rfl⟩ | ⟨_, _, _, rfl⟩
              · exact Or.inr ⟨by rw [← hy]; exact Prod.ext (by omega) (by omega), by omega, hc1⟩
              · exfalso; omega
      intro x hx y hy
      rw [hu1] at hx
      rcases hhead2 y hy with ⟨rfl, hlt2⟩ | ⟨rfl, hnlt2, hc1_2⟩
      · -- y = (6 * k₁ + 3, 6 * k₁ + 4)
        dsimp [aUnitInit] at hx
        cases hr1 : rightOfA N k₁ with
        | some x1 =>
          rw [hr1, if_pos hlt_k1] at hx
          simp only [List.singleton_append, List.getLast?_cons_cons, List.getLast?_singleton,
            Option.mem_def, Option.some.injEq] at hx
          subst hx
          have hxp1 := rightOfA_prop hk1 hr1
          rcases hxp1.2.2.2 with ⟨hc1_1, rfl⟩ | ⟨_, _, _, rfl⟩
          · refine ⟨?_, ?_⟩
            · rw [show 6 * k₁ + 4 = (6 * k₁ - 5) + 9 by omega]
              have hcop3 : Nat.Coprime (6 * k₁ - 5) 3 :=
                coprime_of_mod_coprime (by rw [show (6 * k₁ - 5) % 3 = 1 by omega]; decide)
              exact Nat.coprime_self_add_right.mpr (by simpa using hcop3.pow_right 2)
            · rw [show 6 * k₁ - 5 + 1 = 6 * k₁ - 4 by omega,
                show 6 * k₁ + 3 = (6 * k₁ - 4) + 7 by omega]
              apply coprime_add_right_of_mod
              have hall := List.all_eq_true.mp mod35_a_cond1_step (k₁ % 35) (by
                rw [List.mem_range]; exact Nat.mod_lt _ (by decide))
              have hc1r : cond1 (k₁ % 35) = true := by rw [← cond1_mod_35]; exact hc1_1
              simp only [hc1r, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hall
              have hmod7 : (6 * k₁ - 4) % 7 = (6 * (k₁ % 35) + 31) % 7 := by omega
              rw [hmod7]
              have hlt7 : (6 * (k₁ % 35) + 31) % 7 < 7 := Nat.mod_lt _ (by decide)
              exact (by decide : ∀ r < 7, r ≠ 0 → Nat.Coprime r 7) _ hlt7 hall.2
          · refine ⟨?_, ?_⟩
            · rw [show 6 * k₁ + 4 = (6 * k₁ + 1) + 3 by omega]
              exact coprime_add_right_of_mod (by rw [show (6 * k₁ + 1) % 3 = 1 by omega]; decide)
            · rw [show 6 * k₁ + 1 + 1 = 6 * k₁ + 2 by omega,
                show 6 * k₁ + 3 = (6 * k₁ + 2) + 1 by omega]
              exact coprime_succ_right (6 * k₁ + 2)
        | none =>
          rw [hr1, if_pos hlt_k1, List.append_nil, List.getLast?_singleton,
            Option.mem_def, Option.some.injEq] at hx
          subst hx
          have hlt_6k1 : 6 * k₁ + 1 < N := by omega
          have hc1_f : cond1 k₁ = false := by
            by_contra hc1_t
            have hct : cond1 k₁ = true := Bool.eq_true_of_not_eq_false hc1_t
            have h6 : 6 * k₁ - 5 < N := by omega
            dsimp [rightOfA] at hr1
            simp [hct, h6] at hr1
          have hcond : cond1 ((k₁ % 35 + 1) % 35) = true ∨ cond2 (k₁ % 35) = false := by
            rw [show (k₁ % 35 + 1) % 35 = (k₁ + 1) % 35 by omega,
              ← cond1_mod_35, ← cond2_mod_35]
            by_cases h1 : cond1 (k₁ + 1) = true
            · exact Or.inl h1
            · right
              by_contra h2
              have h2t : cond2 k₁ = true := Bool.eq_true_of_not_eq_false h2
              have hk2 : 2 ≤ k₁ := by
                by_contra hlt2'
                have hk1_1 : k₁ = 1 := by omega
                subst hk1_1
                simp [cond2] at h2t
              dsimp [rightOfA] at hr1
              have h1f : cond1 (k₁ + 1) = false := Bool.eq_false_iff.mpr h1
              simp [hc1_f, hk2, h1f, h2t, hlt_6k1] at hr1
          have hall := List.all_eq_true.mp mod35_a_gap_normal (k₁ % 35) (by
            rw [List.mem_range]; exact Nat.mod_lt _ (by decide))
          have hr18 : (k₁ % 35 == 18) = false := beq_false_of_ne h18_1
          have hcr : cond1 (k₁ % 35) = false := by rw [← cond1_mod_35]; exact hc1_f
          have hcond' : (!(cond1 ((k₁ % 35 + 1) % 35) || !cond2 (k₁ % 35))) = false := by
            rcases hcond with h | h <;>
              simp only [h, Bool.true_or, Bool.or_true, Bool.not_true, Bool.not_false]
          simp only [hr18, hcr, hcond', Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hall
          refine ⟨?_, ?_⟩
          · rw [show 6 * k₁ + 4 = (6 * k₁ - 3) + 7 by omega]
            apply coprime_add_right_of_mod
            have hmod7 : (6 * k₁ - 3) % 7 = (6 * (k₁ % 35) + 32) % 7 := by omega
            rw [hmod7]
            exact (by decide : ∀ r < 7, r ≠ 0 → Nat.Coprime r 7) _ (Nat.mod_lt _ (by decide)) hall.1
          · rw [show 6 * k₁ + 3 = (6 * k₁ - 2) + 5 by omega]
            apply coprime_add_right_of_mod
            have hmod5 : (6 * k₁ - 2) % 5 = (6 * (k₁ % 35) + 33) % 5 := by omega
            rw [hmod5]
            exact (by decide : ∀ r < 5, r ≠ 0 → Nat.Coprime r 5) _ (Nat.mod_lt _ (by decide)) hall.2
      · -- Truncation case: y = (6 * k₁ + 1, 6 * k₁ + 2), ¬(6 * k₁ + 3 < N), cond1 (k₁ + 1) = true
        dsimp [aUnitInit] at hx
        have hr1 : rightOfA N k₁ = none := by
          dsimp [rightOfA]
          have hc1_1 : cond1 k₁ = false := by
            have hall := List.all_eq_true.mp mod35_a_cond1_step ((k₁ % 35)) (by
              rw [List.mem_range]; exact Nat.mod_lt _ (by decide))
            by_contra hc1t
            have hc1t' : cond1 (k₁ % 35) = true := by
              rw [← cond1_mod_35]; exact Bool.eq_true_of_not_eq_false hc1t
            simp only [hc1t', Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hall
            have hc1_2' : cond1 ((k₁ % 35 + 1) % 35) = false := hall.1
            have heq : (k₁ % 35 + 1) % 35 = (k₁ + 1) % 35 := by omega
            rw [heq, ← cond1_mod_35] at hc1_2'
            simp [hc1_2'] at hc1_2
          simp [hc1_1, hc1_2]
        rw [hr1, if_pos hlt_k1, List.append_nil, List.getLast?_singleton,
          Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hall := List.all_eq_true.mp mod35_a_gap_trunc (k₁ % 35) (by
          rw [List.mem_range]; exact Nat.mod_lt _ (by decide))
        have hc1_2' : cond1 ((k₁ % 35 + 1) % 35) = true := by
          have heq : (k₁ % 35 + 1) % 35 = (k₁ + 1) % 35 := by omega
          rw [heq, ← cond1_mod_35]; exact hc1_2
        simp only [hc1_2', Bool.not_true, Bool.false_or, bne_iff_ne] at hall
        refine ⟨?_, ?_⟩
        · rw [show 6 * k₁ + 2 = (6 * k₁ - 3) + 5 by omega]
          apply coprime_add_right_of_mod
          have hmod5 : (6 * k₁ - 3) % 5 = (6 * (k₁ % 35) + 32) % 5 := by omega
          rw [hmod5]
          exact (by decide : ∀ r < 5, r ≠ 0 → Nat.Coprime r 5) _ (Nat.mod_lt _ (by decide)) hall
        · rw [show 6 * k₁ + 1 = (6 * k₁ - 2) + 3 by omega]
          exact coprime_add_right_of_mod (by rw [show (6 * k₁ - 2) % 3 = 1 by omega]; decide)
  · -- k₁ % 35 = 18, k₂ = k₁ + 2 (so (k₁ + 2) % 35 = 20)
    have h20 : (k₁ + 2) % 35 = 20 := by omega
    have hlb2 := aUnit_ne_nil_lb (by omega) h19_2 hne2
    have hc1_20 : cond1 (k₁ + 2) = false := by rw [cond1_mod_35, h20]; decide
    have hlt2 : 6 * (k₁ + 2) - 3 < N := by
      dsimp [aUnit] at hne2
      simp only [beq_iff_eq, h20, show 20 ≠ 17 by decide, show 20 ≠ 18 by decide,
        show 20 ≠ 19 by decide, ↓reduceIte] at hne2
      dsimp [aUnitInit] at hne2
      cases hr2 : rightOfA N (k₁ + 2) with
      | none =>
        rw [hr2] at hne2
        split_ifs at hne2 with hlt'
        · exact hlt'
        · simp at hne2
      | some x2 =>
        have hxp2 := rightOfA_prop (by omega) hr2
        rcases hxp2.2.2.2 with ⟨hc1', _⟩ | ⟨_, _, _, rfl⟩
        · simp [hc1_20] at hc1'
        · omega
    have hu1 : aUnit N k₁ = aSpecial N ((k₁ + 17) / 35) := by
      dsimp [aUnit]; simp [h18_1]
    have hu2 : aUnit N (k₁ + 2) = aUnitInit N (k₁ + 2) :=
      aUnit_eq_aUnitInit_of_mod (by omega) (by omega) (by omega)
    set q := (k₁ + 17) / 35
    have hq : 1 ≤ q := by dsimp [q]; omega
    set m := 210 * q - 105
    have hm_eq : m = 6 * k₁ - 3 := by dsimp [m, q]; omega
    have hm_ge : 105 ≤ m := by dsimp [m]; omega
    have hm_mod : m % 210 = 105 := by dsimp [m]; omega
    have hm11 : m + 11 ≤ N := by omega
    intro x hx y hy
    rw [hu1] at hx
    have hx' := aSpecial_last_mem hq hm11 hx
    rw [hu2] at hy
    dsimp [aUnitInit] at hy
    simp only [hlt2, ↓reduceIte, List.singleton_append, List.head?_cons,
      Option.mem_def, Option.some.injEq] at hy
    have hy' : y = (m + 12, m + 13) := by rw [← hy]; exact Prod.ext (by omega) (by omega)
    rw [hy']
    rcases hx' with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [show m + 13 = (m + 10) + 3 by omega]
        exact coprime_add_right_of_mod (by rw [show (m + 10) % 3 = 1 by omega]; decide)
      · rw [show m + 12 = (m + 11) + 1 by omega]
        exact coprime_succ_right (m + 11)
    · refine ⟨?_, ?_⟩
      · rw [show m + 13 = (m + 10) + 3 by omega]
        exact coprime_add_right_of_mod (by rw [show (m + 10) % 3 = 1 by omega]; decide)
      · rw [show m + 12 = (m + 7) + 5 by omega]
        exact coprime_add_right_of_mod (by rw [show (m + 7) % 5 = 2 by omega]; decide)

lemma bUnit_adj_cross {N k₁ k₂ : ℕ} (hk2 : 1 ≤ k₂) (hlt : k₂ < k₁) (_hN : Even N)
    (hne1 : bUnit N k₁ ≠ []) (hne2 : bUnit N k₂ ≠ [])
    (hfor : ∀ j, k₂ < j → j < k₁ → bUnit N j = []) :
    ∀ x ∈ (bUnit N k₁).getLast?, ∀ y ∈ (bUnit N k₂).head?, CrossPair x y := by
  have h34_1 : k₁ % 35 ≠ 34 := by intro h; dsimp [bUnit] at hne1; simp [h] at hne1
  have h34_2 : k₂ % 35 ≠ 34 := by intro h; dsimp [bUnit] at hne2; simp [h] at hne2
  have hk_step : k₁ = k₂ + 1 ∨ (k₁ % 35 = 0 ∧ k₂ = k₁ - 2) := by
    by_cases hlt1 : k₂ + 1 < k₁
    · have hj1 := hfor (k₁ - 1) (by omega) (by omega)
      have h34_mid : (k₁ - 1) % 35 = 34 := by
        by_contra hc
        exact bUnit_ne_nil_of_lt (by omega) (by omega) h34_1 hc hne1 hj1
      have h0_1 : k₁ % 35 = 0 := by omega
      by_cases hlt2 : k₂ + 2 < k₁
      · have hj2 := hfor (k₁ - 2) (by omega) (by omega)
        have h34_mid2 : (k₁ - 2) % 35 = 34 := by
          by_contra hc
          exact bUnit_ne_nil_of_lt (by omega) (by omega) h34_1 hc hne1 hj2
        omega
      · exact Or.inr ⟨h0_1, by omega⟩
    · exact Or.inl (by omega)
  rcases hk_step with rfl | ⟨h0_1, hk2_eq⟩
  · -- k₁ = k₂ + 1
    have h0_1 : (k₂ + 1) % 35 ≠ 0 := by
      intro h; apply h34_2; omega
    by_cases h0_2 : k₂ % 35 = 0
    · -- k₂ % 35 = 0, (k₂ + 1) % 35 = 1
      have h1_1 : (k₂ + 1) % 35 = 1 := by omega
      have hlb1 := bUnit_ne_nil_lb (by omega) h34_1 hne1
      have hlt_k1 : 6 * (k₂ + 1) - 1 < N := by
        dsimp [bUnit] at hne1
        simp only [beq_iff_eq, h1_1, show 1 ≠ 0 by decide, show 1 ≠ 34 by decide,
          show 1 ≠ 33 by decide, ↓reduceIte] at hne1
        dsimp [bUnitInit] at hne1
        cases hl1 : leftOfB N (k₂ + 1) with
        | none =>
          rw [hl1] at hne1
          split_ifs at hne1 with hlt'
          · exact hlt'
          · simp at hne1
        | some x1 =>
          have hxp1 := leftOfB_prop hl1
          omega
      have hu1 : bUnit N (k₂ + 1) = bUnitInit N (k₂ + 1) :=
        bUnit_eq_bUnitInit_of_mod h0_1 h34_1 (by omega)
      have hu2 : bUnit N k₂ = bSpecial N (k₂ / 35) := by
        dsimp [bUnit]; simp [h0_2]
      set q := k₂ / 35
      have hq : 1 ≤ q := by omega
      set m := 210 * q
      have hm_eq : m = 6 * k₂ := by dsimp [m, q]; omega
      have hm_ge : 210 ≤ m := by dsimp [m]; omega
      have hm_mod : m % 210 = 0 := by dsimp [m]; omega
      have hm_lt : m < N := by omega
      intro x hx y hy
      rw [hu1] at hx
      dsimp [bUnitInit] at hx
      rw [if_pos hlt_k1] at hx
      have hx' : x = (m + 5, m + 6) := by
        have hlast : x = (6 * (k₂ + 1) - 1, 6 * (k₂ + 1)) := by
          cases leftOfB N (k₂ + 1) <;> simpa using hx.symm
        rw [hlast]; exact Prod.ext (by omega) (by omega)
      rw [hu2] at hy
      have hy' := bSpecial_head_mem hq hm_lt hy
      rw [hx']
      rcases hy' with rfl | rfl | ⟨rfl, h11⟩
      · refine ⟨?_, ?_⟩
        · rw [show m + 5 = (m + 2) + 3 by omega]
          exact coprime_add_left_of_mod (by rw [show (m + 2) % 3 = 2 by omega]; decide)
        · rw [show m + 6 = (m + 1) + 5 by omega]
          exact coprime_add_left_of_mod (by rw [show (m + 1) % 5 = 1 by omega]; decide)
      · refine ⟨?_, ?_⟩
        · rw [show m + 5 = (m + 2) + 3 by omega]
          exact coprime_add_left_of_mod (by rw [show (m + 2) % 3 = 2 by omega]; decide)
        · rw [show m + 6 = (m - 1) + 7 by omega]
          exact coprime_add_left_of_mod (by rw [show (m - 1) % 7 = 6 by omega]; decide)
      · refine ⟨?_, ?_⟩
        · rw [show m + 5 = (m - 6) + 11 by omega]
          apply coprime_add_left_of_mod
          obtain ⟨t, ht⟩ := h11
          rw [show (m - 6) % 11 = 4 by omega]
          decide
        · rw [show m + 6 = (m + 1) + 5 by omega]
          exact coprime_add_left_of_mod (by rw [show (m + 1) % 5 = 1 by omega]; decide)
    · -- k₂ % 35 ∉ {0, 34} and (k₂ + 1) % 35 ∉ {0, 34}
      have hlt_k1 : 6 * (k₂ + 1) - 1 < N := by
        dsimp [bUnit] at hne1
        have h0_1' : ((k₂ + 1) % 35 == 0) = false := beq_false_of_ne h0_1
        have h34_1' : ((k₂ + 1) % 35 == 34) = false := beq_false_of_ne h34_1
        simp only [h0_1', h34_1', Bool.false_eq_true, ↓reduceIte] at hne1
        by_cases h33 : (k₂ + 1) % 35 = 33
        · simp only [h33, beq_self_eq_true, ↓reduceIte] at hne1
          by_cases hlt' : 6 * (k₂ + 1) - 1 < N
          · exact hlt'
          · rw [if_neg hlt'] at hne1; exact absurd rfl hne1
        · have h33' : ((k₂ + 1) % 35 == 33) = false := beq_false_of_ne h33
          simp only [h33', Bool.false_eq_true, ↓reduceIte, bUnitInit] at hne1
          cases hl1 : leftOfB N (k₂ + 1) with
          | none =>
            rw [hl1] at hne1
            by_cases hlt' : 6 * (k₂ + 1) - 1 < N
            · exact hlt'
            · rw [if_neg hlt'] at hne1; simp at hne1
          | some x1 =>
            have hxp1 := leftOfB_prop hl1
            omega
      have hx_last : ∀ x ∈ (bUnit N (k₂ + 1)).getLast?, x = (6 * k₂ + 5, 6 * k₂ + 6) := by
        intro x hx
        dsimp [bUnit] at hx
        have h0_1' : ((k₂ + 1) % 35 == 0) = false := beq_false_of_ne h0_1
        have h34_1' : ((k₂ + 1) % 35 == 34) = false := beq_false_of_ne h34_1
        simp only [h0_1', h34_1', Bool.false_eq_true, ↓reduceIte] at hx
        by_cases h33 : (k₂ + 1) % 35 = 33
        · simp only [h33, beq_self_eq_true, ↓reduceIte, if_pos hlt_k1, List.getLast?_singleton,
            Option.mem_def, Option.some.injEq] at hx
          rw [← hx]; exact Prod.ext (by omega) (by omega)
        · have h33' : ((k₂ + 1) % 35 == 33) = false := beq_false_of_ne h33
          simp only [h33', Bool.false_eq_true, ↓reduceIte, bUnitInit, if_pos hlt_k1] at hx
          have hlast : x = (6 * (k₂ + 1) - 1, 6 * (k₂ + 1)) := by
            cases leftOfB N (k₂ + 1) <;> simpa using hx.symm
          rw [hlast]; exact Prod.ext (by omega) (by omega)
      have hlt_k2 : 6 * k₂ - 1 < N := by omega
      have hlt_k2_6 : 6 * k₂ + 1 < N := by omega
      have hy_head : ∀ y ∈ (bUnit N k₂).head?,
          (y = (6 * k₂ + 1, 6 * k₂ + 2) ∧ 2 ≤ k₂ ∧ cond1 (k₂ + 1) = false ∧ cond2 k₂ = false) ∨
          (y = (6 * k₂ - 1, 6 * k₂) ∧
            (k₂ = 1 ∨ k₂ % 35 = 33 ∨ cond1 (k₂ + 1) = true ∨ cond2 k₂ = true)) := by
        intro y hy
        dsimp [bUnit] at hy
        have h0_2' : (k₂ % 35 == 0) = false := beq_false_of_ne h0_2
        have h34_2' : (k₂ % 35 == 34) = false := beq_false_of_ne h34_2
        simp only [h0_2', h34_2', Bool.false_eq_true, ↓reduceIte] at hy
        by_cases hk33 : k₂ % 35 = 33
        · simp only [hk33, beq_self_eq_true, ↓reduceIte, if_pos hlt_k2, List.head?_singleton,
            Option.mem_def, Option.some.injEq] at hy
          exact Or.inr ⟨hy.symm, Or.inr (Or.inl hk33)⟩
        · have h33' : (k₂ % 35 == 33) = false := beq_false_of_ne hk33
          simp only [h33', Bool.false_eq_true, ↓reduceIte, bUnitInit] at hy
          cases hl2 : leftOfB N k₂ with
          | some x2 =>
            rw [hl2] at hy
            simp only [List.singleton_append, List.head?_cons, Option.mem_def,
              Option.some.injEq] at hy
            have hxp2 := leftOfB_prop hl2
            exact Or.inl ⟨by rw [← hy, hxp2.2.2.2.2.2.2], hxp2.2.2.2.1, hxp2.2.2.2.2.1,
              hxp2.2.2.2.2.2.1⟩
          | none =>
            rw [hl2, List.nil_append, if_pos hlt_k2, List.head?_singleton, Option.mem_def,
              Option.some.injEq] at hy
            refine Or.inr ⟨hy.symm, ?_⟩
            by_cases hk1 : k₂ = 1
            · exact Or.inl hk1
            · right; right
              by_contra hneither
              have h1f : cond1 (k₂ + 1) = false := by
                cases h : cond1 (k₂ + 1) with
                | false => rfl
                | true => exact False.elim (hneither (Or.inl h))
              have h2f : cond2 k₂ = false := by
                cases h : cond2 k₂ with
                | false => rfl
                | true => exact False.elim (hneither (Or.inr h))
              dsimp [leftOfB] at hl2
              have hkge2 : 2 ≤ k₂ := by omega
              simp [hkge2, h1f, h2f, hlt_k2_6] at hl2
      intro x hx y hy
      rw [hx_last x hx]
      rcases hy_head y hy with ⟨rfl, hk2_ge, hc1, hc2⟩ | ⟨rfl, hdisj⟩
      · refine ⟨?_, ?_⟩
        · rw [show 6 * k₂ + 5 = (6 * k₂ + 2) + 3 by omega]
          exact coprime_add_left_of_mod (by rw [show (6 * k₂ + 2) % 3 = 2 by omega]; decide)
        · rw [show 6 * k₂ + 6 = (6 * k₂ + 1) + 5 by omega]
          apply coprime_add_left_of_mod
          have hne5 : (6 * k₂ + 1) % 5 ≠ 0 := by
            have hmod : (6 * k₂ + 1) % 5 = (k₂ + 1) % 5 := by omega
            dsimp [cond2] at hc2
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc2
            omega
          exact (by decide : ∀ r < 5, r ≠ 0 → Nat.Coprime r 5) _ (Nat.mod_lt _ (by decide)) hne5
      · rcases hdisj with rfl | hdisj
        · exact ⟨by decide, by decide⟩
        · have hall := List.all_eq_true.mp mod35_b_gap_normal (k₂ % 35) (by
            rw [List.mem_range]; exact Nat.mod_lt _ (by decide))
          have hr0 : (k₂ % 35 == 0) = false := beq_false_of_ne h0_2
          have hr34 : (k₂ % 35 == 34) = false := beq_false_of_ne h34_2
          have hcond' : ((k₂ % 35 == 33) || cond1 ((k₂ % 35 + 1) % 35) || cond2 (k₂ % 35)) = true := by
            rcases hdisj with h | h | h
            · simp [h]
            · have heq : (k₂ % 35 + 1) % 35 = (k₂ + 1) % 35 := by omega
              rw [heq, ← cond1_mod_35]; simp [h]
            · rw [← cond2_mod_35]; simp [h]
          simp only [hr0, hr34, hcond', Bool.false_or, Bool.not_true, Bool.and_eq_true,
            bne_iff_ne] at hall
          refine ⟨?_, ?_⟩
          · rw [show 6 * k₂ + 5 = (6 * k₂) + 5 by omega]
            apply coprime_add_left_of_mod
            have hmod5 : (6 * k₂) % 5 = (6 * (k₂ % 35)) % 5 := by omega
            rw [hmod5]
            exact (by decide : ∀ r < 5, r ≠ 0 → Nat.Coprime r 5) _ (Nat.mod_lt _ (by decide)) hall.1
          · rw [show 6 * k₂ + 6 = (6 * k₂ - 1) + 7 by omega]
            apply coprime_add_left_of_mod
            have hmod7 : (6 * k₂ - 1) % 7 = (6 * (k₂ % 35) + 34) % 7 := by omega
            rw [hmod7]
            exact (by decide : ∀ r < 7, r ≠ 0 → Nat.Coprime r 7) _ (Nat.mod_lt _ (by decide)) hall.2
  · -- k₁ % 35 = 0, k₂ = k₁ - 2 (so k₂ % 35 = 33)
    subst hk2_eq
    have h33 : (k₁ - 2) % 35 = 33 := by omega
    have hlb1 := bUnit_ne_nil_lb (by omega) h34_1 hne1
    have hu1 : bUnit N k₁ = bSpecial N (k₁ / 35) := by
      dsimp [bUnit]; simp [h0_1]
    have hu2 : bUnit N (k₁ - 2) = [(6 * (k₁ - 2) - 1, 6 * (k₁ - 2))] := by
      dsimp [bUnit]; simp [h33, show 6 * (k₁ - 2) - 1 < N by omega]
    set q := k₁ / 35
    have hq : 1 ≤ q := by dsimp [q]; omega
    set m := 210 * q
    have hm_eq : m = 6 * k₁ := by dsimp [m, q]; omega
    have hm_ge : 210 ≤ m := by dsimp [m]; omega
    have hm_mod : m % 210 = 0 := by dsimp [m]; omega
    intro x hx y hy
    rw [hu1] at hx
    have hx' := bSpecial_last_mem hq hx
    rw [hu2, List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
    have hy' : y = (m - 13, m - 12) := by rw [← hy]; exact Prod.ext (by omega) (by omega)
    rw [hy']
    rcases hx' with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [show m - 11 = (m - 12) + 1 by omega]; exact coprime_succ_left (m - 12)
      · rw [show m - 10 = (m - 13) + 3 by omega]
        exact coprime_add_left_of_mod (by rw [show (m - 13) % 3 = 2 by omega]; decide)
    · refine ⟨?_, ?_⟩
      · rw [show m - 7 = (m - 12) + 5 by omega]
        exact coprime_add_left_of_mod (by rw [show (m - 12) % 5 = 3 by omega]; decide)
      · rw [show m - 10 = (m - 13) + 3 by omega]
        exact coprime_add_left_of_mod (by rw [show (m - 13) % 3 = 2 by omega]; decide)

lemma aList_chain (N : ℕ) (hN : Even N) (h8 : 8 ≤ N) :
    (aList N).IsChain CrossPair ∧ (aList N).head? = some (3, 4) := by
  have hhead : (aList N).head? = some (3, 4) := by
    dsimp [aList]
    have hK : 1 ≤ 35 * blockCount N := by dsimp [blockCount]; omega
    have hr : (List.range (35 * blockCount N)).map (· + 1) =
        1 :: ((List.range (35 * blockCount N - 1)).map (· + 2)) := by
      have h1 : 35 * blockCount N = 1 + (35 * blockCount N - 1) := by omega
      conv_lhs => rw [h1, List.range_add]
      simp [List.range_one]
      intro a _; omega
    have ha1 : aUnit N 1 = [(3, 4)] := by
      dsimp [aUnit, aUnitInit, rightOfA]
      simp [cond1_one, show 3 < N by omega]
    rw [hr, List.flatMap_cons, ha1]
    simp
  refine ⟨?_, hhead⟩
  dsimp [aList]
  rw [flatMap_filter_nonempty]
  apply isChain_flatMap_of_ne_nil
  · intro k hk
    rw [List.mem_filter] at hk
    simpa [List.isEmpty_iff] using hk.2
  · intro k hk
    rw [List.mem_filter, List.mem_map] at hk
    rcases hk.1 with ⟨k0, _, rfl⟩
    exact aUnit_chain N (k0 + 1) (by omega) hN
  · have hcf := isChain_filter_succ (p := fun k => !(aUnit N k).isEmpty)
      (isChain_range_succ (35 * blockCount N))
    have hmem : ∀ k ∈ ((List.range (35 * blockCount N)).map (· + 1)).filter
        (fun k => !(aUnit N k).isEmpty), 1 ≤ k := by
      intro k hk
      rw [List.mem_filter, List.mem_map] at hk
      rcases hk.1 with ⟨k0, _, rfl⟩; omega
    rw [List.isChain_iff_getElem] at hcf ⊢
    intro i hi
    have hc := hcf i hi
    have hk1 : 1 ≤ _ := hmem _ (List.getElem_mem (n := i) (Nat.lt_of_succ_lt hi))
    exact aUnit_adj_cross hk1 hc.1 hN
      (by simpa [List.isEmpty_iff] using hc.2.1)
      (by simpa [List.isEmpty_iff] using hc.2.2.1)
      (fun j h1 h2 => by simpa [List.isEmpty_iff] using hc.2.2.2 j h1 h2)

lemma bList_chain (N : ℕ) (hN : Even N) (h8 : 8 ≤ N) :
    (bList N).IsChain CrossPair ∧ (bList N).getLast? = some (5, 6) := by
  have hlast : (bList N).getLast? = some (5, 6) := by
    dsimp [bList]
    have hK : 1 ≤ 35 * blockCount N := by dsimp [blockCount]; omega
    have hr : ((List.range (35 * blockCount N)).map (· + 1)).reverse =
        ((List.range (35 * blockCount N - 1)).map (· + 2)).reverse ++ [1] := by
      have h1 : 35 * blockCount N = 1 + (35 * blockCount N - 1) := by omega
      conv_lhs => rw [h1, List.range_add]
      simp [List.range_one]
      intro a _; omega
    have hb1 : bUnit N 1 = [(5, 6)] := by
      dsimp [bUnit, bUnitInit, leftOfB]
      simp [show 5 < N by omega]
    rw [hr, List.flatMap_append, List.flatMap_singleton, hb1, List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  refine ⟨?_, hlast⟩
  dsimp [bList]
  rw [flatMap_filter_nonempty]
  apply isChain_flatMap_of_ne_nil
  · intro k hk
    rw [List.mem_filter] at hk
    simpa [List.isEmpty_iff] using hk.2
  · intro k hk
    rw [List.mem_filter, List.mem_reverse, List.mem_map] at hk
    rcases hk.1 with ⟨k0, _, rfl⟩
    exact bUnit_chain N (k0 + 1) (by omega)
  · have hcf := isChain_filter_pred (p := fun k => !(bUnit N k).isEmpty)
      (isChain_range_pred (35 * blockCount N))
    have hmem : ∀ k ∈ (((List.range (35 * blockCount N)).map (· + 1)).reverse).filter
        (fun k => !(bUnit N k).isEmpty), 1 ≤ k := by
      intro k hk
      rw [List.mem_filter, List.mem_reverse, List.mem_map] at hk
      rcases hk.1 with ⟨k0, _, rfl⟩; omega
    rw [List.isChain_iff_getElem] at hcf ⊢
    intro i hi
    have hc := hcf i hi
    have hk2 : 1 ≤ _ := hmem _ (List.getElem_mem hi)
    exact bUnit_adj_cross hk2 hc.1 hN
      (by simpa [List.isEmpty_iff] using hc.2.1)
      (by simpa [List.isEmpty_iff] using hc.2.2.1)
      (fun j h1 h2 => by simpa [List.isEmpty_iff] using hc.2.2.2 j h1 h2)

lemma fullList_cross (n : ℕ) (hn : 4 ≤ n) :
    (fullList n).IsChain CrossPair := by
  let N := 2 * n
  have hN : Even N := ⟨n, by omega⟩
  have h8 : 8 ≤ N := by omega
  obtain ⟨ha_ch, ha_hd⟩ := aList_chain N hN h8
  obtain ⟨hb_ch, hb_lt⟩ := bList_chain N hN h8
  dsimp [fullList]
  change ((if used12 N then [] else [(1, 2)]) ++ bList N ++ [(7, 8)] ++ aList N).IsChain CrossPair
  rw [List.isChain_append, List.isChain_append, List.isChain_append]
  refine ⟨⟨⟨?_, hb_ch, ?_⟩, by simp, ?_⟩, ha_ch, ?_⟩
  · split_ifs <;> simp
  · intro x hx y hy
    split_ifs at hx
    · simp at hx
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      subst hx
      have hy_mem : y ∈ bList N := List.mem_of_mem_head? hy
      have hy_full : y ∈ fullList n := by
        change y ∈ (if used12 N then [] else [(1, 2)]) ++ bList N ++ [(7, 8)] ++ aList N
        simp [hy_mem]
      have hodd := (fullList_vert n hn y hy_full).2
      exact ⟨Nat.coprime_one_left _, coprime_two_of_odd hodd⟩
  · intro x hx y hy
    have hx' : x ∈ (bList N).getLast? := by
      cases hb : bList N with
      | nil => rw [hb] at hb_lt; simp at hb_lt
      | cons _ _ =>
        rw [List.getLast?_append_of_ne_nil _ (by simp [hb])] at hx
        simpa [hb] using hx
    rw [hb_lt, Option.mem_def, Option.some.injEq] at hx'
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
    subst hx' hy
    exact ⟨by decide, by decide⟩
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    rw [ha_hd, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    exact ⟨by decide, by decide⟩

lemma ladderList_valid (n : ℕ) : ValidCrossList n (ladderList n) := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | rfl | rfl | hn
  · exact ⟨by decide, by decide, by simp [ladderList]⟩
  · exact ⟨by decide, by decide, by simp only [ladderList, List.isChain_singleton]⟩
  · exact ⟨by decide, by decide, by
      simp only [ladderList, List.isChain_cons_cons, List.isChain_singleton, CrossPair]; decide⟩
  · exact ⟨by decide, by decide, by
      simp only [ladderList, List.isChain_cons_cons, List.isChain_singleton, CrossPair]; decide⟩
  · cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            change ValidCrossList (m + 4) (fullList (m + 4))
            exact ⟨fullList_perm (m + 4) hn,
              fun p hp => (fullList_vert (m + 4) hn p hp).1,
              fullList_cross (m + 4) hn⟩

end GridPrimeLadder

theorem oma_step_grid_prime_labeling_R1_H1 : OMA.R_grid_prime_labeling_R1.H1 := fun n =>
  GridPrimeLadder.validCrossList_imp_H1 n (GridPrimeLadder.ladderList n)
    (GridPrimeLadder.ladderList_valid n)

/-- `H2` (large ladder widths with no good cut) is the accepted `R1.H1` (every ladder `2 × n` has a prime labeling)
restricted to `4096 < n`; the no-good-cut hypothesis is unused. -/
theorem OMA.solution : OMA.R_grid_prime_labeling_R1_H1_R1.H2 := by
  intro n _ _
  exact oma_step_grid_prime_labeling_R1_H1 n
