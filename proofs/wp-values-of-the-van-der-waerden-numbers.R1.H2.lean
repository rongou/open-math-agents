import OMAReductions.R_wp_values_of_the_van_der_waerden_numbers_R1

-- Step wp-values-of-the-van-der-waerden-numbers.R1.H2: hypothesis H2 of reduction wp-values-of-the-van-der-waerden-numbers.R1 = conjunct 2 of the root statement OMA.S_wp_values_of_the_van_der_waerden_numbers.main.
-- The body below is the ACCEPTED root proof proofs/wp-values-of-the-van-der-waerden-numbers.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_wp_values_of_the_van_der_waerden_numbers); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
Proof of `wp-values-of-the-van-der-waerden-numbers`:
`W 2 3 = 9 ∧ W 2 4 = 35 ∧ W 3 3 = 27`.

- Lower bounds: explicit AP-free colorings of `Fin 8`, `Fin 34`, and `Fin 26`, verified by `decide`.
- Upper bounds: shallow DPLL refutation trees (`depth ≤ 27`) checked by a depth-6 binary-tree
  state verifier `checkCert`, with color-permutation and reflection symmetry breaking.
-/

namespace WpVdW

open OMA.S_wp_values_of_the_van_der_waerden_numbers

/-! ### Section 1: Depth-6 binary tree map for fast kernel lookup/update -/

private inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

private def mkEmpty : ℕ → BTree (Option ℕ)
  | 0 => .leaf none
  | d + 1 => .node (mkEmpty d) (mkEmpty d)

private def getD : ℕ → BTree (Option ℕ) → ℕ → Option ℕ
  | 0, .leaf v, _ => v
  | 0, .node _ _, _ => none
  | _ + 1, .leaf v, _ => v
  | d + 1, .node l r, p =>
    if p % 2 == 0 then getD d l (p / 2) else getD d r (p / 2)

private def setD : ℕ → BTree (Option ℕ) → ℕ → Option ℕ → BTree (Option ℕ)
  | 0, _, _, v => .leaf v
  | d + 1, .node l r, p, v =>
    if p % 2 == 0 then .node (setD d l (p / 2) v) r else .node l (setD d r (p / 2) v)
  | _ + 1, .leaf w, _, _ => .leaf w

private def IsFull : ℕ → BTree (Option ℕ) → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => IsFull d l ∧ IsFull d r

private lemma isFull_mkEmpty : ∀ d : ℕ, IsFull d (mkEmpty d)
  | 0 => trivial
  | d + 1 => ⟨isFull_mkEmpty d, isFull_mkEmpty d⟩

private lemma isFull_setD : ∀ (d : ℕ) (t : BTree (Option ℕ)) (p : ℕ) (v : Option ℕ),
    IsFull d t → IsFull d (setD d t p v)
  | 0, _, _, _, _ => trivial
  | _ + 1, .leaf _, _, _, h => False.elim h
  | d + 1, .node l r, p, v, ⟨hl, hr⟩ => by
    simp only [setD]
    split_ifs
    · exact ⟨isFull_setD d l (p / 2) v hl, hr⟩
    · exact ⟨hl, isFull_setD d r (p / 2) v hr⟩

private lemma getD_mkEmpty : ∀ (d p : ℕ), getD d (mkEmpty d) p = none
  | 0, _ => rfl
  | d + 1, p => by
    simp only [mkEmpty, getD]
    split_ifs <;> exact getD_mkEmpty d (p / 2)

private lemma getD_setD : ∀ (d : ℕ) (t : BTree (Option ℕ)) (p q : ℕ) (v : Option ℕ),
    IsFull d t → p < 2 ^ d → q < 2 ^ d →
    getD d (setD d t p v) q = if p = q then v else getD d t q
  | 0, .leaf _, p, q, _, _, hp, hq => by
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0; rfl
  | 0, .node _ _, _, _, _, h, _, _ => False.elim h
  | _ + 1, .leaf _, _, _, _, h, _, _ => False.elim h
  | d + 1, .node l r, p, q, v, ⟨hl, hr⟩, hp, hq => by
    have hp2 : p / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hq2 : q / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    simp only [setD]
    by_cases hpm : p % 2 = 0 <;> by_cases hqm : q % 2 = 0
    · simp only [beq_iff_eq, hpm, hqm, ↓reduceIte, getD]
      rw [getD_setD d l (p / 2) (q / 2) v hl hp2 hq2]
      have hiff : p / 2 = q / 2 ↔ p = q := by omega
      simp [hiff]
    · simp only [beq_iff_eq, hpm, hqm, ↓reduceIte, getD]
      have hne : p ≠ q := by omega
      simp [hne]
    · simp only [beq_iff_eq, hpm, hqm, ↓reduceIte, getD]
      have hne : p ≠ q := by omega
      simp [hne]
    · simp only [beq_iff_eq, hpm, hqm, ↓reduceIte, getD]
      rw [getD_setD d r (p / 2) (q / 2) v hr hp2 hq2]
      have hiff : p / 2 = q / 2 ↔ p = q := by omega
      simp [hiff]

/-! ### Section 2: Shallow DPLL decision tree certificate and soundness -/

private inductive K where
  | a : ℕ → ℕ → K
  | b : ℕ → K → K → K
  | c : ℕ → K → K → K → K

private def checkAP (k N a d c : ℕ) (t : BTree (Option ℕ)) : Bool :=
  decide ((a + 1) + (k - 1) * (d + 1) ≤ N) &&
  (List.range k).all fun i => getD 6 t (a + i * (d + 1)) == some c

private def checkCert (r k N : ℕ) (t : BTree (Option ℕ)) : K → Bool
  | .a a d => (List.range r).any (fun c => checkAP k N a d c t)
  | .b p c0 c1 =>
    decide (r = 2 ∧ p < N) &&
    checkCert r k N (setD 6 t p (some 0)) c0 &&
    checkCert r k N (setD 6 t p (some 1)) c1
  | .c p c0 c1 c2 =>
    decide (r = 3 ∧ p < N) &&
    checkCert r k N (setD 6 t p (some 0)) c0 &&
    checkCert r k N (setD 6 t p (some 1)) c1 &&
    checkCert r k N (setD 6 t p (some 2)) c2

private def HasAP (r k N : ℕ) (color : Fin N → Fin r) : Prop :=
  ∃ c : Fin r, ∃ a : Fin N, ∃ d : Fin N,
    ∃ h : ((a : ℕ) + 1) + (k - 1) * ((d : ℕ) + 1) ≤ N,
      ∀ i : Fin k, color ⟨(a : ℕ) + (i : ℕ) * ((d : ℕ) + 1), by
        have h2 : (i : ℕ) * ((d : ℕ) + 1) ≤ (k - 1) * ((d : ℕ) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega⟩ = c

private def Matches (r N : ℕ) (color : Fin N → Fin r) (t : BTree (Option ℕ)) : Prop :=
  IsFull 6 t ∧ ∀ (p : Fin N) (c : ℕ), getD 6 t p.val = some c → (color p).val = c

private lemma checkAP_sound {r k N a d c : ℕ} {color : Fin N → Fin r} {t : BTree (Option ℕ)}
    (hk : 2 ≤ k) (hc : c < r) (hmat : Matches r N color t)
    (hchk : checkAP k N a d c t = true) : HasAP r k N color := by
  simp only [checkAP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hchk
  rcases hchk with ⟨hle, hall⟩
  have ha_lt : a < N := by omega
  have hd_lt : d < N := by
    have : 1 * (d + 1) ≤ (k - 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨⟨c, hc⟩, ⟨a, ha_lt⟩, ⟨d, hd_lt⟩, hle, ?_⟩
  intro i
  have hi := hall i.val i.isLt
  have hbound : a + i.val * (d + 1) < N := by
    have h2 : i.val * (d + 1) ≤ (k - 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have heq := hmat.2 ⟨a + i.val * (d + 1), hbound⟩ c hi
  exact Fin.ext heq

private lemma matches_mkEmpty {r N : ℕ} (color : Fin N → Fin r) :
    Matches r N color (mkEmpty 6) := by
  refine ⟨isFull_mkEmpty 6, ?_⟩
  intro p c hget
  rw [getD_mkEmpty] at hget
  cases hget

private lemma matches_setD {r N : ℕ} {color : Fin N → Fin r} {t : BTree (Option ℕ)}
    {p c : ℕ} (hN : N ≤ 64) (hp : p < N) (hmat : Matches r N color t)
    (hcol : (color ⟨p, hp⟩).val = c) :
    Matches r N color (setD 6 t p (some c)) := by
  refine ⟨isFull_setD 6 t p (some c) hmat.1, ?_⟩
  intro q c' hget
  rw [getD_setD 6 t p q.val (some c) hmat.1 (by omega) (by omega)] at hget
  split_ifs at hget with heq
  · injection hget with hcc
    subst hcc
    have hq : q = ⟨p, hp⟩ := Fin.ext heq.symm
    rw [hq, hcol]
  · exact hmat.2 q c' hget

private lemma checkCert_sound {r k N : ℕ} {color : Fin N → Fin r}
    (hk : 2 ≤ k) (hN : N ≤ 64) :
    ∀ (cert : K) (t : BTree (Option ℕ)),
      Matches r N color t → checkCert r k N t cert = true → HasAP r k N color
  | .a a d, t, hmat, hchk => by
    simp only [checkCert, List.any_eq_true, List.mem_range] at hchk
    rcases hchk with ⟨c, hcr, hcap⟩
    exact checkAP_sound hk hcr hmat hcap
  | .b p c0 c1, t, hmat, hchk => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hr2, hpN⟩, h0⟩, h1⟩
    have hlt : (color ⟨p, hpN⟩).val < 2 := hr2 ▸ (color ⟨p, hpN⟩).isLt
    by_cases hv : (color ⟨p, hpN⟩).val = 0
    · exact checkCert_sound hk hN c0 _ (matches_setD hN hpN hmat hv) h0
    · exact checkCert_sound hk hN c1 _ (matches_setD hN hpN hmat (by omega)) h1
  | .c p c0 c1 c2, t, hmat, hchk => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hr3, hpN⟩, h0⟩, h1⟩, h2⟩
    have hlt : (color ⟨p, hpN⟩).val < 3 := hr3 ▸ (color ⟨p, hpN⟩).isLt
    by_cases hv0 : (color ⟨p, hpN⟩).val = 0
    · exact checkCert_sound hk hN c0 _ (matches_setD hN hpN hmat hv0) h0
    · by_cases hv1 : (color ⟨p, hpN⟩).val = 1
      · exact checkCert_sound hk hN c1 _ (matches_setD hN hpN hmat hv1) h1
      · exact checkCert_sound hk hN c2 _ (matches_setD hN hpN hmat (by omega)) h2

private def initTree (pairs : List (ℕ × ℕ)) : BTree (Option ℕ) :=
  pairs.foldl (fun t p => setD 6 t p.1 (some p.2)) (mkEmpty 6)

/-! ### Section 3: General helpers for `W` and symmetry breaking -/

private lemma vdWForall_mono {r k M N : ℕ} (hMN : M ≤ N) (hM : vdWForall r k M) :
    vdWForall r k N := by
  intro color
  let color' : Fin M → Fin r := fun i => color ⟨i.val, lt_of_lt_of_le i.isLt hMN⟩
  rcases hM color' with ⟨c, a, d, hle, hall⟩
  refine ⟨c, ⟨a.val, lt_of_lt_of_le a.isLt hMN⟩, ⟨d.val, lt_of_lt_of_le d.isLt hMN⟩,
    le_trans hle hMN, ?_⟩
  intro i
  exact hall i

private lemma W_eq_of_bounds {r k N : ℕ} (hN : vdWForall r k N)
    (hpred : ¬ vdWForall r k (N - 1)) (hNpos : 1 ≤ N) : W r k = N := by
  unfold W
  have hmem : N ∈ {M : ℕ | vdWForall r k M} := hN
  have hle : sInf {M : ℕ | vdWForall r k M} ≤ N := Nat.sInf_le hmem
  have hge : N ≤ sInf {M : ℕ | vdWForall r k M} := by
    by_contra hlt
    have hlt' : sInf {M : ℕ | vdWForall r k M} ≤ N - 1 := by omega
    have hinf_mem : sInf {M : ℕ | vdWForall r k M} ∈ {M : ℕ | vdWForall r k M} :=
      Nat.sInf_mem ⟨N, hN⟩
    exact hpred (vdWForall_mono hlt' hinf_mem)
  omega

private lemma hasAP_of_perm {r k N : ℕ} {color : Fin N → Fin r} (σ : Equiv.Perm (Fin r))
    (h : HasAP r k N (fun i => σ (color i))) : HasAP r k N color := by
  rcases h with ⟨c, a, d, hle, hall⟩
  refine ⟨σ.symm c, a, d, hle, ?_⟩
  intro i
  have hi := hall i
  exact σ.injective (by simpa using hi)

private lemma hasAP_of_rev {r k N : ℕ} {color : Fin N → Fin r} (hk : 1 ≤ k)
    (h : HasAP r k N (fun i => color ⟨N - 1 - i.val, by omega⟩)) : HasAP r k N color := by
  rcases h with ⟨c, a, d, hle, hall⟩
  set a' : ℕ := N - 1 - (a.val + (k - 1) * (d.val + 1))
  have ha'_lt : a' < N := by omega
  have hle' : (a' + 1) + (k - 1) * (d.val + 1) ≤ N := by omega
  refine ⟨c, ⟨a', ha'_lt⟩, d, hle', ?_⟩
  intro i
  let j : Fin k := ⟨k - 1 - i.val, by omega⟩
  have hj := hall j
  have hidx : N - 1 - (a.val + (k - 1 - i.val) * (d.val + 1)) = a' + i.val * (d.val + 1) := by
    have hmul : (k - 1 - i.val) * (d.val + 1) + i.val * (d.val + 1) = (k - 1) * (d.val + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  convert hj using 2
  exact Fin.ext hidx.symm

/-! ### Section 4: Lower-bound witnesses -/

private def checkAPFree (r k N : ℕ) (col : List ℕ) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if (a + 1) + (k - 1) * (d + 1) ≤ N then
        (List.range r).all fun c =>
          (List.range k).any fun i => (col.getD (a + i * (d + 1)) 0 % r) != c
      else true

private lemma not_vdWForall_of_checkAPFree {r k N : ℕ} (hr : 0 < r) (col : List ℕ)
    (hchk : checkAPFree r k N col = true) : ¬ vdWForall r k N := by
  intro hvdw
  let color : Fin N → Fin r := fun i => ⟨col.getD i.val 0 % r, Nat.mod_lt _ hr⟩
  rcases hvdw color with ⟨c, a, d, hle, hall⟩
  simp only [checkAPFree, List.all_eq_true, List.mem_range] at hchk
  have h1 := hchk a.val a.isLt d.val d.isLt
  simp only [hle, ↓reduceIte, List.all_eq_true, List.mem_range, List.any_eq_true, bne_iff_ne] at h1
  rcases h1 c.val c.isLt with ⟨i, hi, hne⟩
  have hcol := congrArg Fin.val (hall ⟨i, hi⟩)
  exact hne hcol

private lemma not_vdW_2_3_8 : ¬ vdWForall 2 3 8 :=
  not_vdWForall_of_checkAPFree (by omega) [0, 0, 1, 1, 0, 0, 1, 1] (by decide)

private lemma not_vdW_2_4_34 : ¬ vdWForall 2 4 34 :=
  not_vdWForall_of_checkAPFree (by omega)
    [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1]
    (by decide)

private lemma not_vdW_3_3_26 : ¬ vdWForall 3 3 26 :=
  not_vdWForall_of_checkAPFree (by omega)
    [0, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 0, 2, 0, 0, 1, 0, 1, 1, 2, 0, 2, 2, 1, 2, 1]
    (by decide)

/-! ### Section 5: Shallow refutation certificates -/

private def c1 : K := (.b 22 (.b 4 (.a 4 5) (.b 28 (.a 10 5) (.b 25 (.b 19 (.a 16 2) (.b 9 (.b 1 (.a 1 7) (.b 20 (.a 10 4) (.b 12 (.b 6 (.a 6 2) (.b 7 (.a 7 4) (.b 5 (.b 0 (.a 0 4) (.b 2 (.b 11 (.a 9 0) (.b 13 (.a 5 3) (.a 1 5))) (.a 0 1))) (.a 4 0)))) (.a 4 7)))) (.a 4 4))) (.b 11 (.b 13 (.a 11 1) (.b 23 (.b 5 (.a 5 5) (.b 19 (.a 11 3) (.b 7 (.b 3 (.a 3 3) (.b 2 (.b 6 (.b 1 (.a 1 4) (.b 8 (.b 9 (.a 2 6) (.a 4 4)) (.a 3 4))) (.a 3 0)) (.a 2 0))) (.a 7 5)))) (.a 13 4))) (.a 4 6))))) (.b 26 (.b 20 (.b 5 (.a 5 4) (.b 23 (.a 17 2) (.b 25 (.a 10 4) (.b 24 (.b 3 (.a 3 6) (.b 12 (.a 12 3) (.b 28 (.a 16 3) (.b 13 (.b 7 (.a 7 2) (.b 1 (.b 9 (.b 11 (.a 11 1) (.b 4 (.b 8 (.b 0 (.a 0 7) (.b 6 (.a 4 1) (.a 0 5))) (.a 5 2)) (.a 4 6))) (.a 3 1)) (.a 1 1))) (.a 13 4))))) (.a 22 0))))) (.b 24 (.b 3 (.a 3 6) (.b 31 (.a 10 6) (.b 19 (.b 13 (.a 10 2) (.b 4 (.b 8 (.b 0 (.a 0 7) (.b 6 (.a 4 1) (.b 9 (.b 7 (.a 7 0) (.b 11 (.a 8 0) (.b 12 (.a 4 3) (.a 0 5)))) (.a 0 2)))) (.a 3 4)) (.a 4 8))) (.b 21 (.b 11 (.a 11 4) (.b 27 (.b 9 (.a 9 5) (.b 4 (.b 25 (.a 24 0) (.b 13 (.b 7 (.a 7 2) (.b 5 (.b 0 (.a 0 4) (.b 6 (.b 8 (.a 4 1) (.b 2 (.b 28 (.b 29 (.a 5 7) (.b 30 (.a 21 2) (.b 32 (.b 33 (.a 6 8) (.a 0 10)) (.a 11 6)))) (.a 22 2)) (.a 2 5))) (.a 0 2))) (.a 5 1))) (.a 13 5))) (.a 4 4))) (.a 3 7))) (.a 19 0))))) (.a 18 1))) (.a 14 3)))
private def c2 : K := (.b 6 (.b 22 (.b 12 (.b 7 (.a 7 4) (.b 9 (.a 6 2) (.b 8 (.b 1 (.a 1 6) (.b 4 (.a 4 3) (.a 1 2))) (.a 7 0)))) (.b 8 (.b 1 (.a 1 6) (.b 29 (.a 8 6) (.b 28 (.b 34 (.a 16 5) (.b 23 (.b 26 (.b 20 (.a 17 2) (.b 24 (.a 22 1) (.b 4 (.b 2 (.a 2 1) (.b 11 (.b 5 (.a 5 5) (.b 13 (.a 11 1) (.b 9 (.b 7 (.a 6 0) (.b 3 (.b 0 (.a 0 2) (.b 19 (.a 11 3) (.a 1 5))) (.a 1 1))) (.a 1 3)))) (.a 2 8))) (.a 4 9)))) (.a 10 7)) (.a 1 10))) (.b 19 (.b 13 (.a 13 2) (.b 11 (.b 7 (.a 7 3) (.b 4 (.b 2 (.a 2 1) (.b 21 (.a 6 4) (.a 7 6))) (.a 4 2))) (.a 11 0))) (.a 1 8))))) (.a 8 1))) (.a 10 3)) (.a 6 3))
private def c3 : K := (.b 10 c1 c2)
private def c4 : K := (.b 18 (.a 15 0) c3)
private def c5 : K := (.b 14 (.a 14 0) c4)
private def c6 : K := (.b 23 (.b 5 (.a 5 5) (.b 29 (.a 11 5) (.b 26 (.b 20 (.a 17 2) (.b 10 (.b 2 (.a 2 7) (.b 21 (.a 11 4) (.b 13 (.b 7 (.a 7 2) (.b 8 (.a 8 4) (.b 6 (.b 1 (.a 1 4) (.b 3 (.b 12 (.a 10 0) (.b 14 (.a 6 3) (.a 2 5))) (.a 1 1))) (.a 5 0)))) (.a 5 7)))) (.a 5 4))) (.b 12 (.b 14 (.a 12 1) (.b 24 (.b 6 (.a 6 5) (.b 20 (.a 12 3) (.b 8 (.b 0 (.a 0 7) (.b 4 (.a 4 3) (.b 2 (.b 3 (.b 7 (.a 2 4) (.a 4 0)) (.a 3 0)) (.a 0 1)))) (.a 8 5)))) (.a 14 4))) (.a 5 6))))) (.b 27 (.b 21 (.b 6 (.a 6 4) (.b 24 (.a 18 2) (.b 26 (.a 11 4) (.b 25 (.b 4 (.a 4 6) (.b 13 (.a 13 3) (.b 29 (.a 17 3) (.b 14 (.b 8 (.a 8 2) (.b 2 (.b 10 (.b 12 (.a 12 1) (.b 0 (.b 5 (.b 7 (.a 0 6) (.b 1 (.b 3 (.a 0 0) (.b 9 (.a 0 8) (.a 6 2))) (.a 1 5))) (.a 5 6)) (.a 0 3))) (.a 4 1)) (.a 2 1))) (.a 14 4))))) (.a 23 0))))) (.b 25 (.b 4 (.a 4 6) (.b 32 (.a 11 6) (.b 22 (.b 12 (.a 12 4) (.b 20 (.a 16 1) (.b 28 (.b 10 (.a 10 5) (.b 5 (.b 26 (.a 25 0) (.b 14 (.b 8 (.a 8 2) (.b 0 (.b 6 (.b 1 (.a 1 4) (.b 7 (.b 9 (.a 0 8) (.b 3 (.b 29 (.b 30 (.a 6 7) (.b 31 (.a 22 2) (.b 33 (.a 0 10) (.a 12 6)))) (.a 23 2)) (.a 3 5))) (.a 1 2))) (.a 6 1)) (.a 0 3))) (.a 14 5))) (.a 5 4))) (.a 4 7)))) (.b 20 (.b 14 (.a 11 2) (.b 5 (.b 9 (.b 0 (.a 0 8) (.b 1 (.a 1 7) (.b 7 (.a 5 1) (.a 0 6)))) (.a 4 4)) (.a 5 8))) (.a 20 0))))) (.a 19 1))) (.a 15 3)))
private def c7 : K := (.b 7 (.b 23 (.b 13 (.b 8 (.a 8 4) (.b 10 (.a 7 2) (.b 9 (.b 2 (.a 2 6) (.b 5 (.a 5 3) (.a 2 2))) (.a 8 0)))) (.b 9 (.b 2 (.a 2 6) (.b 30 (.a 9 6) (.b 3 (.b 5 (.a 3 1) (.b 8 (.b 6 (.a 6 0) (.b 10 (.a 7 0) (.b 0 (.b 12 (.b 4 (.a 4 3) (.b 14 (.a 12 1) (.a 2 3))) (.a 10 0)) (.a 0 4)))) (.a 2 2))) (.b 27 (.b 0 (.a 0 8) (.b 1 (.b 25 (.a 1 7) (.b 20 (.b 14 (.a 14 2) (.b 12 (.b 8 (.a 8 3) (.b 5 (.b 22 (.a 12 4) (.b 6 (.b 4 (.a 4 0) (.b 24 (.a 6 5) (.b 26 (.a 17 2) (.b 28 (.b 29 (.b 31 (.b 33 (.a 18 4) (.a 0 10)) (.a 4 8)) (.a 8 6)) (.a 19 2))))) (.a 6 7))) (.a 5 2))) (.a 12 0))) (.a 15 4))) (.a 0 0))) (.a 3 7))))) (.a 9 1))) (.a 11 3)) (.a 7 3))
private def c8 : K := (.b 11 c6 c7)
private def c9 : K := (.b 19 (.a 16 0) c8)
private def c10 : K := (.b 20 (.a 12 3) (.b 10 (.b 3 (.a 3 6) (.b 14 (.a 10 1) (.b 31 (.a 10 6) (.b 11 (.b 9 (.a 9 0) (.b 13 (.a 10 0) (.b 8 (.b 0 (.a 0 7) (.b 4 (.a 4 3) (.b 6 (.a 6 1) (.a 0 2)))) (.a 3 4)))) (.b 7 (.b 2 (.a 2 4) (.b 8 (.b 0 (.a 0 7) (.b 1 (.b 4 (.a 4 3) (.b 5 (.b 6 (.a 6 1) (.a 0 1)) (.a 2 0))) (.a 0 0))) (.a 2 5))) (.a 3 3)))))) (.b 5 (.b 25 (.b 26 (.b 19 (.a 5 6) (.b 21 (.b 11 (.a 11 4) (.b 7 (.b 2 (.a 2 4) (.b 13 (.a 13 3) (.b 9 (.b 1 (.a 1 7) (.b 3 (.a 3 1) (.b 0 (.b 4 (.b 6 (.a 4 0) (.b 8 (.a 0 7) (.a 3 4))) (.a 1 0)) (.a 0 0)))) (.a 9 1)))) (.a 7 3))) (.a 18 0))) (.b 2 (.b 7 (.a 2 4) (.b 34 (.b 23 (.b 1 (.a 1 10) (.b 4 (.b 3 (.a 2 0) (.b 8 (.a 4 3) (.b 9 (.a 2 6) (.a 7 0)))) (.a 1 2))) (.b 29 (.b 19 (.a 19 4) (.b 11 (.b 8 (.a 2 2) (.b 9 (.b 1 (.a 1 7) (.b 4 (.b 3 (.a 2 0) (.b 13 (.a 5 3) (.a 1 5))) (.a 1 2))) (.a 7 0))) (.a 11 3))) (.a 20 2))) (.a 10 7))) (.a 2 7))) (.a 10 4)) (.a 5 4))))
private def c11 : K := (.b 21 (.b 22 (.b 7 (.a 7 4) (.b 27 (.a 12 4) (.b 25 (.b 13 (.a 13 3) (.b 19 (.a 16 2) (.b 1 (.b 9 (.a 1 7) (.b 0 (.b 11 (.b 6 (.a 6 4) (.b 8 (.b 4 (.a 4 3) (.b 5 (.b 2 (.a 2 2) (.b 10 (.b 14 (.a 8 2) (.a 9 4)) (.a 4 2))) (.a 4 0))) (.a 6 0))) (.a 7 3)) (.a 0 8))) (.a 1 5)))) (.b 26 (.b 11 (.a 11 4) (.b 3 (.b 4 (.b 8 (.a 4 3) (.b 10 (.a 4 5) (.b 9 (.b 6 (.a 3 2) (.b 5 (.b 2 (.a 2 0) (.b 13 (.a 9 3) (.b 14 (.b 19 (.a 5 6) (.a 7 5)) (.a 6 3)))) (.a 5 0))) (.a 8 0)))) (.a 4 6)) (.a 3 3))) (.a 24 0))))) (.b 20 (.b 8 (.a 8 3) (.b 1 (.b 29 (.b 25 (.a 17 3) (.b 23 (.b 11 (.a 11 5) (.b 4 (.b 14 (.a 14 2) (.b 5 (.b 10 (.b 7 (.a 1 2) (.b 3 (.b 2 (.a 2 0) (.b 6 (.a 3 0) (.b 9 (.b 13 (.a 5 7) (.b 19 (.a 17 1) (.a 7 5))) (.a 6 0)))) (.a 3 3))) (.a 10 3)) (.a 5 2))) (.a 4 6))) (.a 22 0))) (.a 8 6)) (.a 1 6))) (.a 18 1))) (.a 15 2))
private def c12 : K := (.b 24 c10 c11)
private def c13 : K := (.b 9 (.b 21 (.b 13 (.a 9 3) (.b 14 (.b 23 (.b 2 (.a 2 6) (.b 19 (.a 17 1) (.b 20 (.a 14 2) (.b 30 (.a 9 6) (.b 24 (.b 22 (.a 21 0) (.b 25 (.b 1 (.a 1 7) (.b 7 (.b 0 (.a 0 6) (.b 3 (.b 5 (.a 3 1) (.b 6 (.b 8 (.a 6 0) (.a 1 6)) (.a 0 5))) (.a 0 0))) (.a 1 5))) (.a 15 4))) (.a 12 5)))))) (.b 8 (.b 11 (.a 8 2) (.b 10 (.b 7 (.a 7 0) (.b 3 (.b 19 (.b 4 (.a 4 4) (.b 24 (.a 3 6) (.b 6 (.b 0 (.a 0 2) (.b 2 (.a 2 3) (.b 25 (.b 1 (.a 1 7) (.b 22 (.a 16 2) (.b 20 (.b 26 (.a 8 5) (.b 28 (.b 29 (.a 17 3) (.b 30 (.b 31 (.b 32 (.b 33 (.a 9 7) (.a 0 10)) (.a 2 9)) (.a 4 8)) (.a 12 5))) (.a 13 4))) (.a 18 1)))) (.a 4 6)))) (.a 6 5)))) (.a 11 3)) (.a 3 3))) (.a 10 0))) (.a 8 4))) (.a 12 0))) (.a 12 2)) (.a 9 2))
private def c14 : K := (.b 12 c12 c13)
private def c15 : K := (.b 18 c9 c14)
private def c16 : K := (.b 11 (.a 11 2) (.b 23 (.a 14 2) (.b 8 (.b 2 (.a 2 5) (.b 9 (.b 26 (.a 8 5) (.b 10 (.b 7 (.a 7 0) (.b 12 (.a 8 1) (.b 21 (.b 13 (.a 9 3) (.b 28 (.b 32 (.b 24 (.a 20 3) (.b 6 (.b 4 (.a 4 1) (.b 25 (.b 1 (.a 1 7) (.b 3 (.b 0 (.a 0 2) (.b 15 (.a 3 5) (.b 19 (.b 22 (.a 19 2) (.b 29 (.a 17 3) (.b 30 (.b 31 (.b 33 (.a 9 7) (.a 0 10)) (.a 4 8)) (.a 12 5)))) (.a 1 5)))) (.a 1 0))) (.a 4 6))) (.a 6 5))) (.b 22 (.b 19 (.a 19 0) (.b 1 (.b 5 (.b 15 (.a 1 6) (.a 11 3)) (.a 5 6)) (.a 1 5))) (.a 2 9))) (.a 13 4))) (.a 11 4)))) (.a 2 7))) (.a 2 6))) (.b 13 (.b 9 (.b 5 (.a 5 3) (.b 2 (.b 21 (.a 9 3) (.b 6 (.b 10 (.a 2 3) (.b 26 (.b 27 (.a 6 6) (.b 24 (.b 19 (.a 9 4) (.b 3 (.b 0 (.a 0 2) (.b 12 (.a 3 2) (.b 4 (.b 1 (.a 1 0) (.b 15 (.b 22 (.a 20 1) (.b 25 (.b 28 (.b 30 (.a 15 4) (.b 31 (.b 32 (.a 14 5) (.b 33 (.a 6 8) (.a 0 10))) (.a 1 9))) (.a 1 8)) (.a 16 2))) (.a 0 4))) (.a 4 3)))) (.a 3 7))) (.a 18 2))) (.a 11 4))) (.a 6 4))) (.a 2 2))) (.b 2 (.b 10 (.b 6 (.a 2 3) (.b 1 (.b 7 (.b 4 (.a 4 2) (.b 12 (.a 2 4) (.a 4 3))) (.a 6 0)) (.a 1 4))) (.a 8 0)) (.a 2 6))) (.a 8 4)))))
private def c17 : K := (.b 22 (.b 12 (.b 7 (.a 7 4) (.b 27 (.a 12 4) (.b 13 (.b 11 (.a 11 0) (.b 15 (.a 12 0) (.b 3 (.b 19 (.b 31 (.b 4 (.a 4 8) (.b 25 (.a 13 5) (.a 4 6))) (.b 23 (.b 21 (.a 17 1) (.b 1 (.b 6 (.b 9 (.a 3 2) (.a 9 5)) (.a 6 4)) (.a 1 9))) (.a 7 7))) (.a 7 3)) (.a 3 3)))) (.b 6 (.b 10 (.b 2 (.a 2 3) (.b 8 (.a 8 1) (.b 3 (.b 9 (.a 3 2) (.b 0 (.b 11 (.b 23 (.b 5 (.a 5 5) (.b 1 (.b 24 (.a 3 6) (.b 21 (.b 19 (.a 17 1) (.b 25 (.b 28 (.b 29 (.a 11 5) (.b 30 (.a 3 8) (.b 31 (.a 1 9) (.b 32 (.b 33 (.a 0 10) (.a 24 2)) (.a 8 7))))) (.a 16 3)) (.a 7 5))) (.a 18 2))) (.a 1 3))) (.a 2 6)) (.a 7 1)) (.a 0 8))) (.a 3 4)))) (.a 7 2)) (.a 6 6))))) (.b 8 (.b 11 (.a 8 2) (.b 24 (.b 15 (.b 1 (.a 1 6) (.b 6 (.b 29 (.a 8 6) (.b 2 (.b 4 (.a 2 1) (.b 10 (.a 2 3) (.b 7 (.b 5 (.a 5 0) (.b 9 (.a 6 0) (.a 9 0))) (.a 1 2)))) (.a 2 8))) (.a 1 4))) (.b 9 (.b 19 (.a 9 4) (.b 7 (.b 6 (.a 6 0) (.b 0 (.b 1 (.b 10 (.a 7 0) (.b 5 (.b 3 (.a 3 1) (.b 13 (.a 5 3) (.a 10 2))) (.a 5 4))) (.a 1 4)) (.a 0 5))) (.a 7 3))) (.a 9 2))) (.a 12 3))) (.a 8 3))) (.a 16 1))
private def c18 : K := (.b 20 c16 c17)
private def c19 : K := (.b 12 (.b 20 (.b 22 (.b 7 (.a 7 4) (.b 27 (.a 12 4) (.b 21 (.b 19 (.a 19 0) (.b 23 (.a 20 0) (.b 15 (.b 31 (.b 13 (.b 4 (.a 4 8) (.b 9 (.a 9 3) (.a 4 4))) (.b 1 (.b 8 (.a 1 6) (.a 8 4)) (.a 1 5))) (.a 19 3)) (.a 15 3)))) (.b 0 (.b 24 (.b 26 (.a 20 1) (.b 11 (.b 28 (.b 4 (.a 4 7) (.b 31 (.b 10 (.a 10 6) (.b 1 (.b 2 (.b 3 (.a 0 0) (.b 6 (.b 13 (.b 15 (.a 11 1) (.b 9 (.b 5 (.a 5 3) (.b 25 (.a 1 7) (.b 23 (.b 29 (.a 2 8) (.b 32 (.a 2 9) (.b 33 (.a 0 10) (.a 15 5)))) (.a 21 1)))) (.a 9 5))) (.a 7 2)) (.a 6 3))) (.a 2 7)) (.a 1 2))) (.a 16 4))) (.a 7 6)) (.a 11 4))) (.a 18 2)) (.a 0 6))))) (.b 10 (.b 26 (.b 23 (.a 17 2) (.b 19 (.b 5 (.a 5 6) (.b 32 (.b 33 (.a 12 6) (.b 28 (.b 1 (.a 1 8) (.b 4 (.a 4 7) (.b 24 (.a 20 3) (.b 21 (.b 15 (.a 15 1) (.b 6 (.b 8 (.a 6 1) (.a 1 6)) (.a 6 8))) (.a 21 0))))) (.a 18 4))) (.a 5 8))) (.b 13 (.b 11 (.a 10 0) (.b 15 (.b 5 (.a 5 4) (.b 8 (.b 6 (.a 6 1) (.b 1 (.b 21 (.b 9 (.a 9 3) (.b 2 (.b 4 (.b 0 (.a 0 3) (.b 3 (.a 1 0) (.a 0 2))) (.a 4 4)) (.a 2 6))) (.a 6 4)) (.a 1 4))) (.a 5 2))) (.a 11 3))) (.a 13 2)))) (.a 14 3)) (.a 10 3))) (.a 14 1)) (.a 12 1))
private def c20 : K := (.c 21 (.a 13 3) (.c 7 (.a 7 4) (.a 7 6) (.c 16 (.a 8 3) (.a 11 4) (.c 22 (.a 12 4) (.c 20 (.c 6 (.a 6 6) (.a 6 7) (.c 23 (.a 17 2) (.a 21 0) (.c 9 (.a 9 3) (.c 4 (.a 4 7) (.a 4 4) (.c 1 (.c 10 (.a 8 1) (.a 9 0) (.a 4 5)) (.a 1 9) (.a 1 2))) (.a 9 6)))) (.a 20 0) (.a 16 1)) (.c 10 (.a 8 1) (.c 9 (.a 9 3) (.a 9 0) (.c 26 (.a 8 8) (.c 2 (.c 5 (.a 2 2) (.c 0 (.c 1 (.a 0 0) (.a 1 9) (.c 4 (.a 4 3) (.c 3 (.a 3 4) (.a 3 0) (.c 6 (.a 0 5) (.a 6 3) (.a 3 2))) (.a 1 2))) (.a 0 4) (.a 0 8)) (.a 5 1)) (.a 2 11) (.a 2 6)) (.a 18 3))) (.a 10 5))))) (.c 15 (.a 13 1) (.c 7 (.a 7 4) (.a 7 3) (.c 16 (.a 8 3) (.a 14 0) (.c 26 (.a 8 8) (.c 4 (.a 4 3) (.a 4 10) (.c 10 (.a 8 1) (.c 9 (.a 9 3) (.a 9 0) (.c 2 (.c 5 (.a 2 2) (.a 5 4) (.a 5 1)) (.a 2 11) (.a 2 6))) (.a 4 5))) (.a 16 4)))) (.a 15 2)))
private def c21 : K := (.c 16 (.a 8 3) (.c 3 (.a 3 4) (.c 19 (.c 7 (.a 7 5) (.a 3 3) (.c 25 (.a 13 5) (.a 3 10) (.c 21 (.c 26 (.a 12 6) (.c 20 (.a 19 0) (.a 14 5) (.c 15 (.c 9 (.a 9 5) (.c 4 (.a 4 3) (.a 4 4) (.c 1 (.a 1 6) (.c 5 (.a 5 7) (.a 1 3) (.c 6 (.c 10 (.a 8 1) (.a 9 0) (.a 4 2)) (.a 6 9) (.a 5 0))) (.a 1 2))) (.a 9 7)) (.a 14 0) (.a 15 4))) (.c 10 (.a 8 1) (.c 4 (.a 4 3) (.a 4 5) (.c 9 (.c 6 (.a 6 2) (.a 6 4) (.c 5 (.a 5 7) (.c 1 (.c 15 (.a 1 6) (.a 5 4) (.a 4 10)) (.a 1 1) (.a 1 2)) (.a 5 0))) (.a 9 0) (.a 9 7))) (.a 10 7))) (.a 11 4) (.a 17 3)))) (.a 3 7) (.a 17 0)) (.c 10 (.a 8 1) (.c 4 (.a 4 3) (.a 4 5) (.c 6 (.c 9 (.a 6 2) (.a 9 0) (.c 0 (.a 0 5) (.c 5 (.c 2 (.a 2 2) (.c 1 (.c 7 (.a 1 5) (.a 0 6) (.c 15 (.a 1 6) (.a 14 0) (.a 3 5))) (.a 0 0) (.a 1 7)) (.a 2 0)) (.a 0 4) (.a 3 0)) (.a 0 8))) (.a 6 4) (.c 9 (.c 5 (.a 5 3) (.c 0 (.c 15 (.a 9 2) (.a 5 4) (.c 21 (.c 24 (.a 0 11) (.c 19 (.c 20 (.a 19 0) (.a 16 3) (.c 22 (.c 2 (.a 2 9) (.c 23 (.a 19 1) (.a 5 8) (.a 17 2)) (.a 2 1)) (.a 10 5) (.a 18 1))) (.a 14 4) (.a 15 1)) (.a 6 8)) (.a 11 4) (.a 15 2))) (.a 0 4) (.a 0 2)) (.a 4 0)) (.a 9 0) (.a 3 2)))) (.a 3 6))) (.a 16 0))
private def c22 : K := (.c 17 c20 (.a 11 2) c21)
private def c23 : K := (.c 18 (.a 8 4) (.c 4 (.a 4 3) (.a 4 6) (.c 10 (.a 8 1) (.a 10 3) (.c 16 (.a 8 3) (.a 14 1) (.a 4 5)))) c22)
private def c24 : K := (.c 7 (.a 7 4) (.c 9 (.a 9 3) (.a 7 1) (.c 15 (.a 13 1) (.a 7 3) (.c 3 (.c 10 (.a 3 6) (.c 21 (.a 3 8) (.a 7 6) (.a 9 5)) (.a 8 0)) (.a 3 3) (.a 3 5)))) (.c 9 (.a 9 3) (.c 22 (.a 12 4) (.c 6 (.c 0 (.a 0 5) (.a 0 10) (.c 4 (.c 18 (.a 6 5) (.a 14 3) (.c 10 (.c 16 (.a 4 5) (.c 2 (.a 2 3) (.a 2 6) (.c 5 (.a 4 0) (.c 1 (.c 15 (.a 13 1) (.a 14 0) (.c 19 (.a 1 8) (.a 9 4) (.c 20 (.a 4 7) (.c 21 (.a 13 3) (.a 11 4) (.a 15 2)) (.a 18 0)))) (.a 1 3) (.a 0 0)) (.a 2 2))) (.a 0 7)) (.a 9 0) (.c 2 (.a 2 1) (.c 5 (.a 4 0) (.c 16 (.c 19 (.a 13 2) (.a 9 4) (.c 1 (.c 20 (.a 4 7) (.a 2 8) (.a 0 9)) (.a 1 3) (.a 1 8))) (.a 2 6) (.a 0 7)) (.a 0 4)) (.a 2 7)))) (.a 4 4) (.a 0 3))) (.a 6 7) (.a 6 0)) (.c 15 (.a 13 1) (.c 21 (.a 13 3) (.a 9 5) (.c 16 (.c 10 (.a 10 2) (.a 9 0) (.c 4 (.c 19 (.a 13 2) (.a 9 4) (.c 20 (.a 4 7) (.c 25 (.c 1 (.a 1 11) (.c 6 (.c 2 (.a 2 1) (.a 2 8) (.c 5 (.a 4 0) (.a 1 3) (.a 2 2))) (.a 1 4) (.a 6 1)) (.a 1 8)) (.a 15 4) (.a 19 2)) (.a 20 0))) (.a 4 4) (.a 4 2))) (.a 14 0) (.c 10 (.c 3 (.a 3 6) (.a 3 5) (.c 19 (.c 5 (.a 5 6) (.c 1 (.a 1 8) (.a 1 3) (.c 4 (.c 20 (.a 4 7) (.c 2 (.c 0 (.a 0 1) (.c 6 (.a 2 3) (.c 18 (.a 2 7) (.a 0 8) (.c 23 (.c 24 (.a 2 10) (.a 6 8) (.a 8 7)) (.a 5 8) (.a 21 0))) (.a 6 0)) (.a 0 7)) (.a 2 8) (.a 1 0)) (.a 20 0)) (.a 4 4) (.a 1 2))) (.a 3 1)) (.a 9 4) (.a 16 2))) (.a 9 0) (.a 10 5)))) (.a 8 6))) (.a 7 0)))
private def c25 : K := (.c 9 (.c 15 (.a 9 2) (.a 11 3) (.c 24 (.c 22 (.a 22 1) (.c 0 (.a 0 12) (.a 0 10) (.c 6 (.a 6 2) (.a 6 7) (.c 3 (.c 16 (.c 10 (.a 10 2) (.c 1 (.c 7 (.a 1 5) (.c 4 (.c 18 (.a 12 5) (.a 14 3) (.c 21 (.a 3 8) (.a 7 6) (.a 15 2))) (.a 4 2) (.a 0 3)) (.a 6 0)) (.a 1 8) (.a 1 6)) (.a 6 1)) (.a 16 2) (.a 0 7)) (.a 3 7) (.a 0 2)))) (.a 8 6)) (.a 14 4) (.c 6 (.a 6 2) (.c 1 (.c 10 (.c 16 (.a 10 2) (.a 6 4) (.a 8 7)) (.a 6 3) (.a 10 6)) (.a 1 4) (.a 1 6)) (.a 6 8)))) (.a 9 4) (.c 10 (.c 7 (.a 7 2) (.c 0 (.a 0 12) (.a 0 6) (.c 16 (.a 10 2) (.c 18 (.a 10 7) (.a 14 1) (.a 0 8)) (.a 0 7))) (.a 7 0)) (.c 1 (.c 7 (.a 1 5) (.c 0 (.a 0 12) (.a 0 6) (.c 4 (.c 15 (.a 4 10) (.a 11 3) (.c 3 (.c 18 (.c 6 (.a 6 5) (.a 6 3) (.c 21 (.a 3 8) (.a 7 6) (.a 9 5))) (.a 10 3) (.a 0 8)) (.a 3 7) (.a 3 5))) (.a 4 2) (.a 0 3))) (.a 7 0)) (.a 1 8) (.a 1 7)) (.a 8 0)))
private def c26 : K := (.c 18 (.c 15 (.a 12 2) (.c 24 (.a 12 5) (.c 6 (.a 6 5) (.a 6 8) (.c 4 (.c 7 (.c 10 (.a 10 7) (.c 20 (.a 4 7) (.a 10 4) (.c 23 (.a 13 4) (.c 22 (.a 4 8) (.a 22 0) (.c 16 (.c 21 (.a 16 4) (.c 1 (.a 1 5) (.a 1 9) (.c 9 (.c 5 (.a 5 3) (.a 5 8) (.c 2 (.a 2 6) (.c 25 (.a 7 8) (.a 21 1) (.a 19 2)) (.a 2 2))) (.a 9 5) (.a 1 7))) (.a 17 1)) (.a 14 0) (.a 16 2))) (.a 17 2))) (.a 6 1)) (.a 7 3) (.a 6 0)) (.a 4 9) (.a 4 1))) (.c 10 (.a 10 7) (.c 6 (.a 6 5) (.a 6 3) (.c 7 (.c 16 (.c 20 (.a 12 3) (.a 10 4) (.c 21 (.a 16 4) (.c 1 (.a 1 5) (.a 1 9) (.c 9 (.c 5 (.a 5 3) (.a 5 4) (.c 2 (.a 2 6) (.c 22 (.a 18 3) (.c 0 (.a 0 12) (.a 0 10) (.c 23 (.a 9 6) (.a 21 0) (.a 17 2))) (.a 20 1)) (.a 2 2))) (.a 9 5) (.a 1 7))) (.a 17 1))) (.a 14 0) (.a 8 7)) (.a 7 3) (.a 6 0))) (.a 10 6))) (.a 15 1)) (.c 15 (.c 4 (.a 4 10) (.a 4 6) (.c 0 (.a 0 12) (.c 9 (.a 9 2) (.a 0 8) (.c 7 (.c 1 (.a 1 5) (.c 2 (.a 2 4) (.a 0 0) (.c 6 (.c 5 (.a 5 0) (.c 3 (.c 10 (.a 7 2) (.a 0 4) (.a 8 0)) (.a 1 1) (.a 2 0)) (.a 2 2)) (.a 1 4) (.a 4 1))) (.a 1 7)) (.a 0 6) (.a 7 0))) (.a 0 3))) (.c 21 (.c 16 (.a 16 4) (.a 14 1) (.c 0 (.a 0 12) (.c 22 (.c 4 (.a 4 8) (.a 4 6) (.c 10 (.c 7 (.a 7 2) (.a 0 6) (.c 9 (.c 6 (.a 6 2) (.c 1 (.c 3 (.a 3 8) (.a 0 2) (.c 2 (.a 2 9) (.c 5 (.a 5 7) (.c 20 (.a 20 0) (.a 2 8) (.c 23 (.a 1 10) (.a 5 8) (.a 17 2))) (.a 3 1)) (.a 2 0))) (.a 1 4) (.a 1 2)) (.a 4 1)) (.a 0 8) (.a 7 0))) (.a 10 3) (.a 4 5))) (.a 0 10) (.a 16 2)) (.a 0 7))) (.a 15 2) (.a 17 1)) (.a 15 1)) (.a 17 0))
private def c27 : K := (.c 19 (.a 12 6) c25 c26)
private def c28 : K := (.c 24 (.a 2 10) (.c 22 (.a 2 9) (.a 22 1) (.c 19 (.c 25 (.a 13 5) (.a 24 0) (.c 16 (.a 13 2) (.c 15 (.c 9 (.a 9 2) (.c 7 (.a 7 5) (.a 7 1) (.c 6 (.c 4 (.a 2 1) (.a 4 9) (.c 0 (.a 0 5) (.c 10 (.a 2 3) (.a 9 0) (.a 4 2)) (.a 0 3))) (.a 6 9) (.a 6 0))) (.a 9 7)) (.a 14 0) (.a 8 6)) (.c 7 (.a 7 5) (.c 0 (.c 4 (.a 0 1) (.a 4 9) (.c 6 (.a 0 5) (.c 1 (.a 0 0) (.a 1 4) (.c 5 (.a 5 6) (.a 5 0) (.c 3 (.c 9 (.c 10 (.c 15 (.a 3 5) (.a 6 8) (.a 5 9)) (.a 6 3) (.a 10 5)) (.a 7 1) (.a 9 7)) (.a 3 3) (.a 1 1)))) (.a 4 1))) (.a 0 6) (.a 0 7)) (.a 7 8)))) (.a 14 4) (.c 25 (.c 18 (.c 15 (.a 12 2) (.c 6 (.a 6 5) (.a 6 8) (.c 4 (.c 7 (.a 2 4) (.a 7 3) (.a 6 0)) (.a 4 10) (.a 4 1))) (.a 8 6)) (.c 16 (.c 10 (.a 10 2) (.a 10 7) (.c 1 (.a 1 11) (.c 6 (.c 4 (.a 2 1) (.a 4 9) (.c 0 (.a 0 5) (.c 7 (.a 7 8) (.a 0 6) (.a 4 2)) (.a 0 3))) (.a 1 4) (.a 6 1)) (.a 1 8))) (.a 14 1) (.a 16 2)) (.a 17 0)) (.a 24 0) (.a 19 2)))) (.c 20 (.c 16 (.a 12 3) (.c 6 (.a 6 6) (.a 6 9) (.c 4 (.a 4 7) (.c 7 (.a 2 4) (.c 10 (.c 0 (.a 0 9) (.a 0 6) (.c 3 (.c 1 (.a 1 0) (.a 1 2) (.c 9 (.c 15 (.a 3 5) (.a 4 10) (.a 6 8)) (.a 4 4) (.a 1 7))) (.a 3 3) (.a 0 2))) (.a 4 5) (.a 10 6)) (.a 6 0)) (.a 4 1))) (.a 8 7)) (.a 14 5) (.c 22 (.a 2 9) (.c 6 (.c 0 (.a 0 5) (.a 0 10) (.c 4 (.a 2 1) (.c 9 (.a 6 2) (.a 4 4) (.c 7 (.a 2 4) (.c 1 (.c 3 (.a 1 0) (.a 3 3) (.c 10 (.a 2 3) (.a 4 2) (.a 0 9))) (.a 1 2) (.a 1 7)) (.a 7 0))) (.a 0 3))) (.a 6 7) (.c 7 (.a 2 4) (.c 15 (.c 9 (.a 9 2) (.a 7 1) (.c 3 (.c 1 (.a 1 0) (.c 4 (.a 2 0) (.a 1 2) (.a 4 1)) (.a 1 7)) (.a 3 3) (.a 3 2))) (.a 7 3) (.a 6 8)) (.a 6 0))) (.a 20 1))))
private def c29 : K := (.c 19 (.a 5 6) (.c 9 (.a 5 3) (.a 9 4) (.c 21 (.a 5 7) (.c 1 (.c 3 (.a 1 1) (.a 3 7) (.c 7 (.a 1 5) (.a 7 6) (.a 7 0))) (.a 1 9) (.a 1 7)) (.c 15 (.c 10 (.a 5 4) (.c 1 (.c 3 (.a 1 1) (.a 3 7) (.c 6 (.c 4 (.a 4 0) (.c 7 (.a 1 5) (.a 4 2) (.a 7 0)) (.a 2 0)) (.a 6 3) (.a 3 2))) (.a 1 8) (.a 1 7)) (.a 8 0)) (.a 11 3) (.a 9 5)))) (.c 21 (.a 5 7) (.c 9 (.a 5 3) (.c 15 (.c 10 (.a 5 4) (.a 9 0) (.c 1 (.c 3 (.a 1 1) (.c 6 (.c 4 (.a 4 0) (.a 4 4) (.c 0 (.a 0 5) (.c 7 (.a 1 5) (.a 7 6) (.a 4 2)) (.a 0 3))) (.a 3 2) (.a 2 3)) (.a 3 6)) (.a 1 9) (.a 1 8))) (.a 9 5) (.a 15 1)) (.c 1 (.c 7 (.a 1 5) (.a 7 6) (.a 7 0)) (.a 1 9) (.a 1 7))) (.a 17 1)))
private def c30 : K := (.c 4 (.a 4 7) (.c 6 (.a 6 6) (.a 4 0) (.c 15 (.c 9 (.a 9 2) (.a 4 4) (.c 3 (.c 10 (.a 10 4) (.c 7 (.c 1 (.a 1 5) (.c 16 (.a 12 3) (.a 4 5) (.a 2 6)) (.a 1 7)) (.a 4 2) (.a 7 0)) (.a 2 3)) (.a 3 0) (.a 3 2))) (.a 4 10) (.c 16 (.a 12 3) (.c 10 (.c 7 (.a 7 2) (.c 0 (.a 0 9) (.a 0 6) (.c 1 (.c 3 (.c 19 (.a 1 8) (.c 21 (.a 3 8) (.a 7 6) (.c 9 (.c 18 (.c 22 (.a 18 1) (.a 16 2) (.a 8 6)) (.a 4 6) (.a 15 2)) (.a 9 4) (.a 9 5))) (.a 15 1)) (.a 3 3) (.a 0 2)) (.a 1 2) (.a 1 6))) (.a 6 0)) (.a 4 5) (.a 2 3)) (.a 15 0)))) (.c 6 (.a 6 6) (.c 16 (.a 12 3) (.a 6 9) (.c 10 (.c 0 (.a 0 9) (.c 3 (.c 7 (.a 7 2) (.a 0 6) (.c 1 (.c 15 (.a 10 4) (.c 19 (.a 1 8) (.a 11 3) (.c 21 (.a 3 8) (.c 9 (.c 18 (.c 22 (.a 18 1) (.a 0 10) (.a 16 2)) (.a 15 2) (.a 17 0)) (.a 9 5) (.a 2 6)) (.a 17 1))) (.a 15 0)) (.a 1 4) (.a 1 2))) (.a 0 2) (.a 2 0)) (.a 0 7)) (.a 6 3) (.a 4 5))) (.a 4 1)))
private def c31 : K := (.c 23 (.c 1 (.a 1 10) (.c 3 (.a 3 9) (.a 1 1) (.c 6 (.c 9 (.a 6 2) (.a 1 3) (.c 18 (.a 6 5) (.c 4 (.c 10 (.c 7 (.a 7 2) (.c 0 (.a 0 5) (.a 0 6) (.c 15 (.c 16 (.a 4 5) (.a 14 1) (.a 0 7)) (.a 7 3) (.a 3 5))) (.a 7 0)) (.a 10 7) (.a 3 6)) (.a 4 6) (.a 2 0)) (.c 0 (.a 0 5) (.c 7 (.c 10 (.a 7 2) (.a 0 4) (.a 2 7)) (.a 0 6) (.a 7 0)) (.a 0 8)))) (.a 1 4) (.c 9 (.c 15 (.a 9 2) (.c 4 (.c 7 (.c 10 (.a 7 2) (.a 5 4) (.a 3 6)) (.a 7 3) (.a 6 0)) (.a 4 10) (.a 4 1)) (.c 16 (.a 9 6) (.c 18 (.a 13 4) (.a 14 1) (.c 21 (.c 19 (.a 19 1) (.c 10 (.c 7 (.a 7 2) (.c 0 (.c 4 (.c 22 (.a 4 8) (.a 16 2) (.a 8 6)) (.a 1 2) (.a 4 1)) (.a 0 6) (.a 0 2)) (.a 6 0)) (.a 1 8) (.a 2 7)) (.a 15 1)) (.a 1 9) (.a 15 2))) (.a 15 0))) (.a 1 3) (.a 3 2)))) (.c 3 (.a 3 9) (.c 19 (.c 7 (.a 7 5) (.a 3 3) (.c 4 (.c 15 (.a 15 3) (.c 9 (.c 6 (.a 6 2) (.c 0 (.c 16 (.a 9 6) (.a 6 9) (.c 18 (.a 0 8) (.c 21 (.a 19 1) (.a 15 2) (.c 22 (.a 4 8) (.a 6 7) (.a 20 0))) (.a 16 1))) (.a 0 2) (.a 0 0)) (.a 6 0)) (.a 3 5) (.a 1 7)) (.a 1 6)) (.a 3 0) (.a 1 2))) (.a 3 7) (.c 18 (.a 13 4) (.c 10 (.c 7 (.a 7 2) (.a 3 3) (.c 4 (.c 16 (.a 4 5) (.a 14 1) (.c 22 (.a 4 8) (.a 18 3) (.a 16 2))) (.a 4 6) (.a 1 2))) (.a 10 7) (.a 1 8)) (.a 18 0))) (.a 1 0))) (.a 5 8) (.a 17 2))
private def c32 : K := (.c 20 c30 (.a 14 5) c31)
private def c33 : K := (.c 5 c29 c32 (.a 2 2))
private def c34 : K := (.c 2 c28 (.a 2 11) c33)
private def c35 : K := (.c 26 c27 c34 (.a 8 8))
private def c36 : K := (.c 17 c24 (.a 11 2) c35)
private def c37 : K := (.c 8 c23 (.a 8 2) c36)
private def c38 : K := (.c 10 (.a 7 2) (.c 1 (.a 1 5) (.a 1 8) (.c 6 (.c 9 (.a 6 2) (.a 9 4) (.c 5 (.a 5 0) (.c 0 (.a 0 5) (.a 0 4) (.c 2 (.a 2 4) (.c 8 (.a 6 0) (.a 2 5) (.c 15 (.c 17 (.a 7 4) (.c 18 (.a 6 5) (.a 2 7) (.a 0 8)) (.a 1 7)) (.a 5 4) (.a 1 6))) (.a 0 0))) (.a 1 3))) (.a 6 3) (.a 1 4))) (.c 9 (.c 17 (.a 7 4) (.c 15 (.a 9 2) (.a 15 1) (.c 5 (.a 5 3) (.c 20 (.c 18 (.c 23 (.a 13 4) (.a 5 8) (.c 24 (.a 12 5) (.a 14 4) (.c 6 (.a 6 6) (.c 4 (.a 4 7) (.a 4 0) (.c 16 (.a 12 3) (.c 22 (.a 18 1) (.a 6 7) (.a 22 0)) (.a 4 5))) (.a 6 8)))) (.a 17 0) (.c 2 (.a 2 4) (.c 4 (.a 4 7) (.c 6 (.a 6 6) (.a 2 1) (.c 1 (.a 1 5) (.c 8 (.a 7 0) (.a 2 5) (.a 6 1)) (.a 1 4))) (.a 4 6)) (.a 2 7))) (.a 14 2) (.a 10 4)) (.a 5 4))) (.c 5 (.a 5 3) (.c 23 (.c 3 (.a 3 9) (.c 1 (.a 1 10) (.a 1 1) (.c 6 (.a 6 2) (.c 24 (.c 0 (.a 0 11) (.a 0 2) (.c 2 (.a 2 10) (.c 8 (.a 7 0) (.a 2 5) (.c 4 (.c 15 (.a 7 7) (.c 16 (.a 9 6) (.a 14 0) (.a 0 7)) (.a 1 6)) (.a 2 1) (.a 0 3))) (.a 0 0))) (.a 14 4) (.a 10 6)) (.a 1 4))) (.a 3 6)) (.a 5 8) (.a 11 5)) (.a 5 5))) (.a 9 4) (.a 9 0)))
private def c39 : K := (.c 10 (.a 7 2) (.c 18 (.c 6 (.a 6 5) (.a 6 3) (.c 1 (.a 1 5) (.c 15 (.a 12 2) (.c 8 (.a 8 4) (.a 1 6) (.c 5 (.c 3 (.a 3 1) (.c 2 (.a 2 4) (.a 1 0) (.c 9 (.a 5 3) (.a 3 5) (.c 16 (.c 17 (.a 7 4) (.a 3 6) (.c 20 (.a 12 3) (.a 10 4) (.a 2 8))) (.a 14 0) (.a 2 6)))) (.a 3 7)) (.a 5 4) (.a 5 2))) (.a 11 3)) (.a 1 4))) (.a 10 3) (.c 17 (.a 7 4) (.c 3 (.c 20 (.c 4 (.a 4 7) (.c 6 (.a 6 6) (.a 6 3) (.c 1 (.a 1 5) (.c 16 (.a 12 3) (.a 4 5) (.a 6 4)) (.a 1 4))) (.a 4 6)) (.a 14 2) (.a 18 0)) (.a 3 6) (.a 3 7)) (.a 17 0))) (.c 1 (.a 1 5) (.c 9 (.c 15 (.a 9 2) (.c 8 (.a 7 0) (.a 1 6) (.c 5 (.a 5 3) (.c 3 (.c 6 (.a 6 2) (.c 23 (.a 3 9) (.a 5 8) (.c 17 (.a 7 4) (.c 21 (.a 3 8) (.c 18 (.c 24 (.a 12 5) (.a 6 8) (.c 16 (.c 20 (.a 12 3) (.a 14 2) (.c 0 (.a 0 8) (.c 2 (.a 2 6) (.a 0 0) (.a 2 8)) (.a 0 9))) (.a 15 0) (.a 8 7))) (.a 15 2) (.c 2 (.a 2 4) (.c 4 (.c 20 (.a 4 7) (.a 14 2) (.a 18 0)) (.a 2 1) (.a 4 6)) (.a 2 7))) (.a 19 1)) (.a 11 5))) (.a 6 1)) (.a 1 1) (.a 3 7)) (.a 5 2))) (.a 11 3)) (.c 17 (.a 7 4) (.a 1 7) (.c 5 (.c 3 (.a 3 1) (.c 2 (.a 2 4) (.a 1 0) (.c 6 (.a 5 0) (.a 3 2) (.a 2 3))) (.a 3 7)) (.a 1 3) (.a 5 5))) (.a 9 0)) (.a 1 8)))
private def c40 : K := (.c 19 (.a 7 5) c38 c39)
private def c41 : K := (.c 3 (.a 3 8) (.a 3 1) (.c 0 (.c 6 (.a 0 5) (.a 5 0) (.c 9 (.c 19 (.c 16 (.a 13 2) (.c 15 (.a 9 5) (.a 14 0) (.c 18 (.a 0 8) (.a 14 1) (.c 23 (.a 19 1) (.a 5 8) (.c 17 (.a 13 3) (.c 20 (.a 19 0) (.a 14 2) (.c 24 (.a 0 11) (.c 4 (.c 2 (.a 0 1) (.c 8 (.a 4 3) (.a 8 7) (.c 10 (.c 1 (.a 1 8) (.c 22 (.a 4 8) (.c 25 (.a 13 5) (.a 7 8) (.a 11 6)) (.a 8 6)) (.a 1 6)) (.a 10 6) (.a 10 4))) (.a 2 8)) (.a 4 9) (.a 4 6)) (.a 6 8))) (.a 11 5))))) (.a 6 4)) (.c 24 (.a 0 11) (.a 14 4) (.c 15 (.a 9 5) (.c 16 (.c 10 (.a 10 2) (.a 5 4) (.c 2 (.a 2 6) (.c 8 (.a 0 7) (.a 2 5) (.a 6 1)) (.a 2 3))) (.a 14 0) (.a 6 4)) (.a 6 8))) (.a 3 7)) (.a 5 1) (.a 3 2))) (.a 0 6) (.c 6 (.c 9 (.a 6 2) (.a 5 1) (.c 18 (.a 6 5) (.c 10 (.c 16 (.a 10 2) (.a 14 1) (.c 2 (.a 2 3) (.c 8 (.a 8 1) (.a 2 5) (.a 0 7)) (.a 2 6))) (.a 10 3) (.a 9 0)) (.a 0 8))) (.a 5 0) (.a 0 2))))
private def c42 : K := (.c 17 (.a 13 3) (.c 8 (.c 4 (.a 4 3) (.c 10 (.a 8 1) (.a 4 2) (.c 0 (.c 9 (.c 15 (.a 9 5) (.c 16 (.a 0 7) (.a 15 0) (.c 6 (.a 0 5) (.c 22 (.c 2 (.a 2 9) (.a 2 1) (.c 18 (.a 0 8) (.c 20 (.a 20 0) (.a 14 2) (.a 2 8)) (.a 2 7))) (.a 6 7) (.a 10 5)) (.a 6 4))) (.a 5 4)) (.a 4 4) (.a 9 0)) (.a 0 6) (.a 0 4))) (.c 3 (.a 3 8) (.c 10 (.a 8 1) (.a 3 6) (.c 0 (.c 6 (.a 0 5) (.c 9 (.c 15 (.a 9 5) (.c 16 (.a 0 7) (.a 15 0) (.a 4 5)) (.a 5 4)) (.a 3 2) (.a 9 0)) (.a 4 0)) (.a 0 6) (.a 0 4))) (.a 3 0))) (.c 20 (.c 6 (.a 6 6) (.a 6 0) (.c 4 (.a 4 7) (.c 1 (.c 16 (.a 12 3) (.c 25 (.a 1 11) (.a 7 8) (.c 15 (.c 9 (.a 9 5) (.a 4 4) (.c 3 (.a 3 8) (.c 10 (.a 10 4) (.a 3 6) (.a 9 0)) (.a 3 2))) (.a 15 0) (.a 5 9))) (.a 6 4)) (.a 1 2) (.a 1 4)) (.a 4 0))) (.a 8 5) (.c 2 (.c 0 (.c 6 (.a 0 5) (.a 6 0) (.c 1 (.a 0 0) (.c 4 (.a 0 1) (.a 1 2) (.a 4 0)) (.a 1 4))) (.a 0 6) (.c 22 (.a 2 9) (.c 10 (.c 6 (.a 2 3) (.a 6 7) (.c 3 (.a 3 8) (.c 16 (.a 10 2) (.c 18 (.a 2 7) (.a 14 3) (.c 9 (.c 15 (.a 9 5) (.a 8 6) (.c 19 (.c 1 (.a 1 8) (.c 4 (.c 24 (.a 2 10) (.a 8 7) (.a 6 8)) (.a 1 2) (.a 4 6)) (.a 1 4)) (.a 16 2) (.a 11 3))) (.a 7 0) (.a 0 8))) (.a 6 4)) (.a 0 2))) (.c 3 (.a 3 8) (.a 3 6) (.c 4 (.c 6 (.a 2 1) (.a 6 7) (.a 0 2)) (.a 4 2) (.a 3 0))) (.a 0 9)) (.a 0 10))) (.a 2 5) (.a 2 8))) (.a 5 2)) (.a 5 5))
private def c43 : K := (.c 5 (.a 5 7) c41 c42)
private def c44 : K := (.c 8 (.a 8 3) (.a 8 5) (.c 26 (.c 0 (.a 0 12) (.a 0 6) (.c 6 (.a 6 9) (.c 5 (.c 10 (.a 10 2) (.a 6 3) (.c 9 (.a 5 3) (.c 4 (.c 3 (.a 3 0) (.a 3 2) (.c 17 (.c 19 (.a 12 6) (.a 9 4) (.a 3 7)) (.a 14 2) (.a 3 6))) (.a 4 4) (.a 0 3)) (.a 9 0))) (.a 5 0) (.a 5 2)) (.c 10 (.a 10 2) (.c 4 (.c 15 (.a 4 10) (.a 10 4) (.c 18 (.c 17 (.a 16 0) (.a 14 2) (.c 19 (.a 12 6) (.c 1 (.c 9 (.c 5 (.a 5 3) (.c 3 (.c 22 (.a 4 8) (.c 23 (.a 1 10) (.a 5 8) (.a 11 5)) (.a 0 10)) (.a 3 1) (.a 0 2)) (.a 5 5)) (.a 9 4) (.a 9 5)) (.a 1 8) (.a 1 9)) (.a 11 3))) (.a 10 3) (.a 15 2))) (.a 4 2) (.a 0 3)) (.a 6 1)))) (.a 14 5) (.c 17 (.c 9 (.a 9 3) (.c 5 (.c 19 (.a 5 6) (.a 9 4) (.c 15 (.a 13 1) (.c 3 (.c 1 (.a 1 1) (.c 4 (.a 3 0) (.a 4 4) (.c 0 (.c 6 (.a 0 5) (.c 10 (.a 3 6) (.a 10 4) (.c 18 (.a 16 0) (.c 22 (.a 12 4) (.a 6 7) (.c 23 (.a 3 9) (.a 7 7) (.a 19 1))) (.a 10 7))) (.a 4 1)) (.a 0 6) (.a 0 3))) (.a 1 9)) (.a 3 5) (.a 3 7)) (.a 11 3))) (.a 5 1) (.a 5 2)) (.c 10 (.a 10 2) (.c 15 (.a 13 1) (.a 10 4) (.a 9 5)) (.a 9 0))) (.a 14 2) (.a 8 8))))
private def c45 : K := (.c 19 (.a 13 2) (.c 9 (.c 2 (.a 2 6) (.c 8 (.a 8 3) (.a 2 5) (.c 5 (.a 5 3) (.c 6 (.a 6 2) (.a 5 0) (.c 10 (.a 10 2) (.c 1 (.c 4 (.c 15 (.a 9 2) (.a 5 4) (.c 18 (.c 0 (.a 0 8) (.a 0 6) (.c 3 (.c 22 (.a 4 8) (.c 23 (.a 1 10) (.a 5 8) (.c 17 (.a 1 7) (.c 24 (.a 12 5) (.a 10 6) (.a 6 8)) (.a 11 5))) (.a 0 10)) (.a 3 1) (.a 0 2))) (.a 2 7) (.a 15 2))) (.a 4 2) (.a 4 1)) (.a 1 8) (.a 1 9)) (.a 6 1))) (.a 5 2))) (.a 2 8)) (.a 9 4) (.c 10 (.a 10 2) (.c 1 (.c 15 (.c 18 (.a 12 2) (.a 10 3) (.c 0 (.c 2 (.a 0 0) (.c 4 (.c 6 (.a 0 5) (.a 6 3) (.c 8 (.a 0 7) (.a 2 5) (.c 22 (.a 4 8) (.c 24 (.a 0 11) (.a 14 4) (.a 18 2)) (.a 18 1)))) (.a 4 2) (.a 4 6)) (.a 2 8)) (.a 0 6) (.a 0 8))) (.c 23 (.a 1 10) (.a 7 7) (.c 17 (.c 18 (.a 16 0) (.a 10 3) (.c 0 (.c 2 (.a 0 0) (.c 4 (.c 6 (.a 0 5) (.a 6 3) (.c 8 (.a 0 7) (.a 2 5) (.c 5 (.c 3 (.a 1 1) (.c 22 (.a 4 8) (.c 24 (.a 0 11) (.a 14 4) (.a 18 2)) (.a 18 1)) (.a 3 2)) (.a 5 4) (.a 5 2)))) (.a 4 2) (.a 4 6)) (.a 2 8)) (.a 0 6) (.a 0 8))) (.a 15 1) (.a 11 5))) (.a 9 5)) (.a 1 8) (.a 1 9)) (.a 9 0))) (.a 19 0))
private def c46 : K := (.c 20 (.a 12 3) c44 c45)
private def c47 : K := (.c 15 (.c 18 (.a 12 2) (.a 14 1) (.c 25 (.c 1 (.a 1 11) (.c 4 (.c 0 (.c 24 (.a 0 11) (.c 8 (.a 4 3) (.a 8 7) (.c 5 (.a 5 9) (.c 6 (.a 0 5) (.a 5 0) (.c 9 (.a 9 2) (.a 1 3) (.c 3 (.c 19 (.a 13 5) (.a 14 4) (.c 17 (.a 13 1) (.c 10 (.c 20 (.a 0 9) (.a 16 3) (.a 19 0)) (.a 10 6) (.a 6 1)) (.a 17 1))) (.a 3 1) (.a 3 2)))) (.a 5 2))) (.a 18 2)) (.a 0 6) (.c 9 (.a 9 2) (.c 5 (.a 5 9) (.a 1 3) (.c 8 (.a 4 3) (.a 7 0) (.a 5 2))) (.a 0 8))) (.a 1 2) (.a 4 6)) (.a 1 9)) (.a 7 8) (.a 11 6))) (.a 14 0) (.c 18 (.c 6 (.a 6 5) (.c 8 (.a 8 4) (.a 6 0) (.c 5 (.c 9 (.a 5 3) (.c 19 (.a 5 6) (.a 9 4) (.a 11 3)) (.a 9 5)) (.a 5 0) (.a 5 2))) (.c 24 (.a 12 5) (.c 8 (.a 8 4) (.a 8 7) (.c 4 (.c 19 (.c 5 (.a 5 6) (.c 9 (.c 0 (.a 0 8) (.a 0 6) (.c 3 (.c 20 (.a 4 7) (.a 16 3) (.c 2 (.a 2 0) (.c 22 (.a 4 8) (.c 10 (.c 1 (.a 1 8) (.c 23 (.a 3 9) (.a 5 8) (.c 17 (.a 3 6) (.c 25 (.a 13 5) (.a 7 8) (.a 15 4)) (.a 11 5))) (.a 1 9)) (.a 10 5) (.a 0 9)) (.a 0 10)) (.a 2 8))) (.a 3 1) (.a 0 2))) (.a 5 1) (.a 9 5)) (.a 5 2)) (.a 14 4) (.a 11 3)) (.a 4 9) (.a 4 1))) (.a 6 8))) (.a 14 1) (.a 15 2)))
private def c48 : K := (.c 16 c46 c47 (.a 11 4))
private def c49 : K := (.c 21 c43 (.a 7 6) c48)
private def c50 : K := (.c 2 (.a 2 6) (.c 8 (.a 8 3) (.a 2 5) (.c 5 (.a 5 3) (.c 6 (.a 6 2) (.c 10 (.a 10 2) (.a 5 4) (.c 4 (.c 22 (.a 4 8) (.a 6 7) (.c 23 (.a 9 6) (.a 5 8) (.c 17 (.a 9 3) (.c 19 (.a 13 2) (.a 15 1) (.c 20 (.a 4 7) (.a 14 2) (.c 24 (.c 0 (.a 0 11) (.c 1 (.c 3 (.c 18 (.a 12 5) (.c 21 (.a 3 8) (.a 15 2) (.a 19 1)) (.a 18 1)) (.a 0 2) (.a 3 7)) (.a 0 0) (.a 1 8)) (.a 0 10)) (.a 6 8) (.a 20 1)))) (.a 11 5)))) (.a 2 1) (.a 4 2))) (.a 6 0)) (.a 5 2))) (.c 20 (.a 12 3) (.c 8 (.a 8 3) (.a 8 5) (.c 5 (.a 5 3) (.c 6 (.a 6 2) (.c 10 (.a 10 2) (.a 10 4) (.c 4 (.c 17 (.a 9 3) (.a 14 2) (.c 22 (.a 4 8) (.a 6 7) (.c 23 (.a 9 6) (.a 5 8) (.a 11 5)))) (.a 4 0) (.a 4 2))) (.a 6 0)) (.a 5 2))) (.a 2 8)))
private def c51 : K := (.c 6 (.a 6 2) (.c 5 (.a 5 3) (.c 25 (.c 4 (.c 22 (.a 4 8) (.a 6 7) (.c 10 (.c 19 (.a 13 5) (.c 17 (.a 9 7) (.a 15 1) (.c 23 (.c 3 (.a 3 9) (.c 0 (.c 1 (.a 1 11) (.a 1 1) (.c 18 (.a 0 8) (.c 20 (.a 0 9) (.a 18 0) (.c 2 (.a 0 1) (.c 8 (.a 4 3) (.a 2 5) (.c 21 (.a 21 1) (.a 15 2) (.a 1 9))) (.a 2 8))) (.a 16 0))) (.a 0 2) (.a 0 10)) (.a 3 3)) (.a 5 8) (.a 11 5))) (.a 16 2)) (.a 5 4) (.a 10 5))) (.a 4 0) (.c 1 (.a 1 11) (.c 3 (.c 8 (.a 3 4) (.a 1 6) (.c 10 (.c 21 (.a 3 8) (.c 18 (.c 0 (.a 0 8) (.c 2 (.a 2 7) (.a 0 0) (.c 23 (.a 3 9) (.a 5 8) (.c 17 (.a 9 7) (.c 19 (.a 13 5) (.a 17 1) (.c 20 (.c 22 (.a 18 1) (.a 6 7) (.a 16 2)) (.a 14 2) (.a 2 8))) (.a 11 5)))) (.a 0 7)) (.a 15 2) (.a 4 6)) (.a 11 4)) (.a 5 4) (.a 4 5))) (.a 1 1) (.a 3 3)) (.a 1 2))) (.a 5 9) (.a 7 8)) (.c 17 (.a 9 3) (.c 3 (.c 8 (.a 3 4) (.c 21 (.a 3 8) (.c 25 (.c 1 (.a 1 11) (.a 1 6) (.c 4 (.c 2 (.a 2 0) (.a 2 5) (.c 19 (.a 13 5) (.a 17 1) (.c 10 (.c 20 (.a 4 7) (.a 8 5) (.a 2 8)) (.a 6 3) (.a 1 8)))) (.a 4 1) (.a 1 2))) (.a 17 3) (.a 7 8)) (.a 11 4)) (.a 5 2)) (.c 25 (.c 19 (.a 13 5) (.a 15 1) (.c 22 (.c 1 (.a 1 11) (.c 2 (.a 2 9) (.a 1 0) (.c 8 (.c 10 (.a 8 1) (.a 3 6) (.c 0 (.c 4 (.a 4 8) (.c 18 (.a 0 8) (.c 20 (.c 21 (.a 20 0) (.a 15 2) (.a 11 4)) (.a 14 2) (.a 2 8)) (.a 2 7)) (.a 4 5)) (.a 0 2) (.a 0 4))) (.a 1 6) (.a 5 2))) (.c 4 (.a 4 8) (.c 2 (.a 2 9) (.a 2 1) (.c 0 (.c 8 (.c 10 (.a 8 1) (.a 3 6) (.a 1 8)) (.a 4 1) (.a 5 2)) (.a 0 2) (.a 0 0))) (.a 1 2))) (.a 6 7) (.a 16 2))) (.a 3 10) (.a 7 8)) (.a 3 3)) (.a 5 5))) (.a 6 4))
private def c52 : K := (.c 16 c50 (.a 14 0) c51)
private def c53 : K := (.c 15 (.a 9 2) c52 (.a 7 3))
private def c54 : K := (.c 4 (.c 20 (.a 4 7) (.c 8 (.a 3 4) (.a 8 5) (.c 5 (.a 3 0) (.c 23 (.a 3 9) (.a 5 8) (.c 17 (.c 15 (.a 13 1) (.c 10 (.a 3 6) (.a 10 4) (.c 21 (.a 3 8) (.a 9 5) (.c 1 (.c 16 (.c 19 (.a 13 2) (.a 9 4) (.a 19 1)) (.a 14 0) (.a 11 4)) (.a 1 3) (.a 1 9)))) (.a 7 7)) (.a 14 2) (.a 11 5))) (.a 5 2))) (.c 2 (.a 2 0) (.c 8 (.a 3 4) (.a 2 5) (.c 5 (.a 3 0) (.c 23 (.a 3 9) (.a 5 8) (.c 26 (.c 15 (.a 4 10) (.c 19 (.a 12 6) (.a 9 4) (.c 21 (.a 3 8) (.a 9 5) (.a 19 1))) (.a 7 7)) (.a 2 11) (.a 20 2))) (.a 5 2))) (.a 2 8))) (.a 4 4) (.c 15 (.c 18 (.a 12 2) (.c 10 (.c 16 (.a 10 2) (.a 14 1) (.c 21 (.a 3 8) (.c 24 (.c 0 (.a 0 11) (.a 0 8) (.c 2 (.a 2 10) (.c 6 (.a 6 8) (.c 8 (.a 3 4) (.a 2 5) (.a 0 7)) (.a 6 4)) (.a 0 1))) (.a 18 2) (.c 8 (.a 3 4) (.c 20 (.a 10 4) (.a 8 5) (.a 16 3)) (.a 8 7))) (.a 11 4))) (.a 10 3) (.a 4 2)) (.a 4 6)) (.c 21 (.a 3 8) (.a 9 5) (.c 16 (.c 10 (.a 10 2) (.c 8 (.a 3 4) (.a 8 0) (.c 5 (.c 1 (.a 1 1) (.c 6 (.c 0 (.a 0 5) (.c 18 (.a 6 5) (.a 0 8) (.a 4 6)) (.a 0 3)) (.a 6 3) (.a 4 1)) (.a 1 9)) (.a 5 4) (.a 5 2))) (.a 4 2)) (.a 14 0) (.a 11 4))) (.a 7 3)))
private def c55 : K := (.c 15 (.c 25 (.c 19 (.a 13 5) (.a 9 4) (.c 17 (.a 13 1) (.c 1 (.a 1 11) (.a 1 7) (.c 4 (.c 6 (.c 10 (.c 20 (.a 4 7) (.a 14 2) (.c 2 (.a 2 3) (.c 8 (.a 4 3) (.a 2 5) (.c 5 (.a 5 9) (.c 16 (.a 4 5) (.a 2 6) (.c 0 (.a 0 5) (.c 18 (.a 6 5) (.a 0 8) (.a 16 1)) (.a 0 7))) (.a 5 2))) (.a 2 8))) (.a 3 6) (.a 1 8)) (.a 3 2) (.a 1 4)) (.a 4 4) (.a 1 2))) (.c 5 (.a 5 9) (.c 1 (.a 1 11) (.a 1 3) (.c 4 (.c 6 (.c 18 (.a 6 5) (.c 0 (.a 0 5) (.a 0 8) (.c 2 (.a 2 1) (.c 8 (.a 4 3) (.a 2 5) (.c 10 (.c 16 (.a 4 5) (.a 2 6) (.a 0 7)) (.a 2 7) (.a 1 8))) (.a 0 0))) (.a 17 0)) (.a 3 2) (.a 1 4)) (.a 4 4) (.a 1 2))) (.a 5 5)))) (.a 3 10) (.c 18 (.a 12 2) (.c 16 (.c 10 (.a 10 2) (.a 10 3) (.c 4 (.c 19 (.a 13 2) (.a 9 4) (.c 22 (.a 4 8) (.a 14 3) (.a 19 2))) (.a 4 4) (.a 4 2))) (.a 14 1) (.a 7 8)) (.a 11 6))) (.a 3 5) (.a 7 3))
private def c56 : K := (.c 3 c54 c55 (.a 3 3))
private def c57 : K := (.c 9 c53 c56 (.a 7 1))
private def c58 : K := (.c 7 c40 c49 c57)
private def c59 : K := (.c 21 (.a 13 3) (.a 7 6) (.c 15 (.a 13 1) (.c 9 (.a 9 3) (.a 9 2) (.c 2 (.c 11 (.c 18 (.a 2 7) (.a 12 2) (.c 0 (.c 20 (.a 0 9) (.c 4 (.a 0 1) (.a 4 7) (.c 23 (.a 11 5) (.a 7 7) (.a 9 6))) (.a 16 1)) (.a 0 6) (.a 0 8))) (.a 7 3) (.a 11 4)) (.a 2 4) (.a 2 6))) (.c 9 (.a 9 3) (.c 11 (.c 5 (.a 5 5) (.a 5 1) (.c 24 (.a 10 6) (.c 18 (.c 2 (.a 2 7) (.a 2 4) (.c 4 (.a 4 6) (.a 4 9) (.c 0 (.c 3 (.a 3 6) (.c 6 (.c 8 (.a 8 4) (.a 7 0) (.a 2 2)) (.a 6 2) (.a 2 1)) (.a 3 0)) (.a 0 11) (.a 0 1)))) (.a 12 5) (.a 15 2)) (.c 6 (.c 2 (.a 2 3) (.a 2 4) (.c 8 (.a 6 1) (.a 7 0) (.a 8 7))) (.a 6 2) (.a 6 8)))) (.a 7 1) (.a 11 4)) (.a 9 5))))
private def c60 : K := (.c 18 (.c 2 (.a 2 7) (.a 2 4) (.c 8 (.a 8 4) (.c 9 (.c 0 (.a 0 8) (.a 0 6) (.c 4 (.c 11 (.a 4 6) (.a 8 2) (.c 5 (.a 5 3) (.c 6 (.c 3 (.a 3 2) (.a 3 1) (.c 19 (.c 1 (.a 1 8) (.c 15 (.c 20 (.a 6 6) (.a 8 5) (.a 2 8)) (.a 1 6) (.a 15 0)) (.a 1 0)) (.a 5 6) (.a 3 7))) (.a 6 0) (.a 6 4)) (.a 5 5))) (.a 4 3) (.a 0 1))) (.a 7 0) (.a 2 6)) (.c 0 (.c 5 (.a 0 4) (.c 9 (.a 0 8) (.a 5 1) (.a 2 6)) (.a 2 2)) (.a 0 6) (.a 0 7)))) (.c 15 (.c 24 (.c 2 (.a 2 10) (.a 2 4) (.c 6 (.a 6 8) (.a 6 5) (.c 11 (.a 11 1) (.c 4 (.c 9 (.c 3 (.a 3 5) (.a 3 3) (.c 0 (.c 8 (.a 0 3) (.a 8 2) (.c 5 (.a 5 4) (.c 21 (.a 9 5) (.a 7 6) (.c 19 (.c 1 (.a 1 8) (.c 22 (.a 4 8) (.a 14 3) (.c 20 (.a 0 9) (.c 23 (.a 15 3) (.a 1 10) (.a 21 0)) (.a 20 0))) (.a 1 0)) (.a 5 6) (.a 17 1))) (.a 2 2))) (.a 0 6) (.a 0 2))) (.a 7 1) (.a 2 6)) (.a 4 6) (.a 2 1)) (.a 6 4)))) (.a 12 5) (.c 20 (.a 10 4) (.c 8 (.c 6 (.a 6 1) (.a 6 5) (.c 11 (.a 11 1) (.c 3 (.a 3 4) (.a 3 3) (.c 0 (.c 4 (.a 0 3) (.a 4 7) (.c 2 (.c 5 (.a 5 4) (.c 9 (.a 8 0) (.a 7 1) (.a 3 2)) (.a 4 0)) (.a 2 8) (.a 2 1))) (.a 0 6) (.a 0 2))) (.a 6 4))) (.a 8 5) (.a 8 7)) (.a 16 3))) (.a 12 2) (.a 15 0)) (.a 16 0))
private def c61 : K := (.c 17 c59 (.a 7 4) c60)
private def c62 : K := (.c 5 (.c 9 (.a 5 3) (.a 9 4) (.c 15 (.a 5 9) (.c 11 (.c 8 (.a 5 2) (.c 1 (.a 1 11) (.a 1 6) (.c 2 (.c 4 (.c 17 (.a 5 5) (.a 15 1) (.a 1 7)) (.a 4 3) (.a 1 2)) (.a 2 5) (.a 2 6))) (.a 7 0)) (.a 11 3) (.a 7 1)) (.c 21 (.a 5 7) (.c 3 (.c 8 (.a 3 4) (.c 2 (.c 4 (.a 3 0) (.a 4 3) (.c 1 (.a 1 11) (.c 11 (.c 17 (.a 3 6) (.a 17 1) (.a 15 0)) (.a 1 9) (.a 7 3)) (.a 1 2))) (.a 2 5) (.a 2 6)) (.a 7 0)) (.a 3 8) (.a 3 5)) (.a 9 5)))) (.a 5 6) (.c 9 (.c 17 (.a 9 7) (.c 11 (.a 9 1) (.a 11 2) (.c 8 (.a 8 0) (.c 15 (.c 3 (.a 3 5) (.c 20 (.a 15 4) (.a 8 5) (.c 2 (.c 6 (.a 2 3) (.c 18 (.a 2 7) (.a 6 5) (.a 16 1)) (.a 6 4)) (.a 2 5) (.a 2 8))) (.a 3 3)) (.a 15 1) (.a 7 3)) (.a 5 2))) (.c 11 (.a 9 1) (.c 3 (.c 6 (.a 3 2) (.c 1 (.a 1 11) (.a 1 4) (.c 8 (.a 3 4) (.a 8 2) (.c 0 (.c 15 (.a 3 5) (.a 11 3) (.a 1 6)) (.a 0 5) (.a 0 7)))) (.a 5 0)) (.a 3 7) (.a 3 1)) (.a 5 5))) (.a 9 4) (.a 5 1)))
private def c63 : K := (.c 8 (.c 9 (.a 8 0) (.a 4 4) (.c 5 (.c 2 (.a 2 2) (.c 0 (.a 0 4) (.a 0 1) (.c 3 (.a 3 4) (.a 2 0) (.c 6 (.a 6 1) (.a 2 1) (.a 3 2)))) (.a 2 6)) (.c 3 (.a 3 4) (.a 3 0) (.c 6 (.a 6 1) (.a 4 0) (.a 3 2))) (.a 5 1))) (.a 4 3) (.c 9 (.c 24 (.c 20 (.a 20 1) (.a 4 7) (.c 17 (.a 9 7) (.c 11 (.a 9 1) (.a 11 2) (.c 2 (.a 2 10) (.c 0 (.c 3 (.c 5 (.a 0 4) (.c 6 (.a 3 2) (.a 2 1) (.a 6 4)) (.a 5 2)) (.a 2 0) (.a 3 7)) (.a 0 1) (.a 0 7)) (.a 2 8))) (.c 23 (.a 23 0) (.c 1 (.a 1 11) (.a 1 10) (.c 5 (.a 5 3) (.a 5 8) (.c 2 (.a 2 10) (.c 0 (.c 3 (.c 6 (.a 3 2) (.a 2 1) (.a 6 0)) (.a 2 0) (.a 3 1)) (.a 0 1) (.a 0 7)) (.a 2 2)))) (.a 17 2)))) (.a 4 9) (.a 8 7)) (.a 4 4) (.a 7 0)))
private def c64 : K := (.c 21 (.a 21 1) (.c 3 (.a 3 9) (.a 3 8) (.c 11 (.c 15 (.a 11 1) (.c 9 (.a 9 1) (.a 9 5) (.c 8 (.c 5 (.a 5 2) (.c 6 (.a 6 1) (.c 0 (.a 0 10) (.a 0 5) (.c 18 (.a 11 6) (.a 6 5) (.a 0 8))) (.a 3 2)) (.a 5 1)) (.a 1 6) (.a 7 0))) (.c 9 (.a 9 1) (.c 5 (.c 17 (.a 11 5) (.a 1 7) (.a 15 1)) (.a 1 3) (.a 3 1)) (.a 3 5))) (.a 1 9) (.a 3 7))) (.c 11 (.c 17 (.a 11 5) (.c 9 (.a 9 1) (.a 1 7) (.c 15 (.a 11 1) (.c 8 (.c 5 (.a 5 2) (.c 3 (.a 3 9) (.a 1 1) (.c 6 (.a 6 1) (.c 0 (.a 0 10) (.a 0 5) (.c 18 (.a 11 6) (.a 6 5) (.a 0 8))) (.a 3 2))) (.a 5 1)) (.a 1 6) (.a 7 0)) (.a 9 5))) (.a 17 1)) (.c 17 (.c 20 (.a 17 2) (.c 26 (.c 8 (.a 8 8) (.a 8 5) (.c 0 (.a 0 12) (.c 6 (.c 2 (.a 2 3) (.a 2 8) (.c 3 (.a 3 9) (.c 5 (.c 9 (.a 9 7) (.c 15 (.a 5 9) (.a 3 5) (.c 18 (.a 10 7) (.a 0 8) (.a 15 2))) (.a 2 6)) (.a 1 1) (.a 2 2)) (.a 2 0))) (.a 0 5) (.a 4 1)) (.a 0 7))) (.a 14 5) (.a 16 4)) (.a 19 0)) (.a 11 2) (.a 17 1)) (.a 11 4)))
private def c65 : K := (.c 15 (.c 17 (.a 13 1) (.c 9 (.c 11 (.a 11 1) (.a 11 2) (.c 3 (.a 3 5) (.c 5 (.a 5 9) (.a 1 1) (.c 8 (.a 8 6) (.c 20 (.a 15 4) (.a 8 5) (.c 2 (.c 6 (.a 2 3) (.c 18 (.a 2 7) (.a 6 5) (.a 4 6)) (.a 6 4)) (.a 2 5) (.a 2 8))) (.a 5 2))) (.a 3 7))) (.a 1 7) (.a 9 6)) (.c 11 (.a 11 1) (.c 8 (.a 8 6) (.a 8 2) (.c 6 (.c 20 (.a 6 6) (.c 2 (.a 2 3) (.a 2 8) (.c 5 (.a 5 9) (.c 3 (.c 0 (.a 0 2) (.c 9 (.a 3 5) (.a 1 3) (.a 9 6)) (.a 0 7)) (.a 1 1) (.a 2 0)) (.a 2 2))) (.a 17 2)) (.a 1 4) (.a 4 1))) (.a 11 5))) (.c 9 (.c 8 (.a 8 0) (.a 1 6) (.c 0 (.c 18 (.a 0 8) (.a 12 2) (.c 11 (.a 0 10) (.c 6 (.c 17 (.a 9 7) (.a 11 2) (.a 17 0)) (.a 1 4) (.a 4 1)) (.a 4 6))) (.c 6 (.c 2 (.a 2 3) (.a 0 0) (.c 3 (.a 3 2) (.c 5 (.a 5 3) (.a 1 1) (.a 2 2)) (.a 2 0))) (.a 0 5) (.a 4 1)) (.a 0 7))) (.a 9 2) (.a 9 6)) (.a 7 7))
private def c66 : K := (.c 23 c64 (.a 1 10) c65)
private def c67 : K := (.c 1 (.a 1 11) c66 (.a 1 2))
private def c68 : K := (.c 4 (.a 4 8) c63 c67)
private def c69 : K := (.c 18 (.c 2 (.a 2 7) (.a 2 9) (.c 11 (.a 11 6) (.c 8 (.a 8 4) (.a 8 2) (.c 0 (.c 5 (.a 0 4) (.c 6 (.c 9 (.a 0 8) (.c 1 (.a 1 11) (.a 1 3) (.c 3 (.a 0 2) (.c 4 (.c 15 (.c 17 (.a 13 1) (.a 5 5) (.c 21 (.a 15 2) (.a 3 8) (.a 17 1))) (.a 3 5) (.a 1 6)) (.a 4 4) (.a 1 2)) (.a 1 0))) (.a 2 6)) (.a 6 7) (.a 6 0)) (.a 2 2)) (.a 0 10) (.a 0 7))) (.c 6 (.c 20 (.a 6 6) (.c 8 (.a 8 4) (.a 8 5) (.c 21 (.c 5 (.a 5 7) (.c 15 (.a 15 2) (.c 9 (.c 0 (.a 0 8) (.c 3 (.a 3 2) (.c 1 (.a 1 11) (.a 1 1) (.c 4 (.c 17 (.a 9 7) (.a 12 4) (.c 23 (.a 13 4) (.a 5 8) (.a 11 5))) (.a 4 7) (.a 1 2))) (.a 3 7)) (.a 0 7)) (.a 9 2) (.a 2 6)) (.a 11 3)) (.a 5 2)) (.a 20 0) (.a 11 4))) (.a 2 8)) (.a 6 7) (.a 6 4)))) (.a 14 3) (.c 17 (.c 21 (.a 17 3) (.c 3 (.a 3 6) (.a 3 8) (.c 20 (.c 6 (.a 6 6) (.a 6 7) (.c 0 (.a 0 9) (.c 9 (.a 9 7) (.c 11 (.c 2 (.a 2 8) (.a 2 9) (.c 1 (.a 1 11) (.c 4 (.c 5 (.a 5 5) (.a 1 3) (.a 3 1)) (.a 4 4) (.a 2 1)) (.a 1 0))) (.a 0 10) (.a 3 7)) (.a 3 2)) (.a 0 2))) (.a 20 0) (.a 16 1))) (.c 15 (.a 13 1) (.c 9 (.a 9 7) (.a 9 2) (.c 2 (.c 6 (.a 2 3) (.a 6 7) (.c 3 (.a 3 6) (.c 8 (.c 5 (.a 2 2) (.c 1 (.a 1 11) (.a 1 1) (.c 4 (.c 0 (.a 0 3) (.c 11 (.c 20 (.a 2 8) (.c 23 (.a 11 5) (.a 5 8) (.a 9 6)) (.a 16 1)) (.a 0 10) (.a 1 9)) (.a 0 8)) (.a 3 0) (.a 1 2))) (.a 5 1)) (.a 8 6) (.a 7 0)) (.a 3 2))) (.a 2 9) (.a 2 6))) (.a 15 2))) (.a 12 4) (.a 17 0)))
private def c70 : K := (.c 22 c68 c69 (.a 16 2))
private def c71 : K := (.c 19 (.a 13 5) c62 c70)
private def c72 : K := (.c 8 (.a 3 4) (.c 11 (.c 9 (.a 9 1) (.c 15 (.a 11 1) (.a 9 2) (.c 17 (.a 3 6) (.a 9 7) (.a 15 0))) (.c 2 (.c 4 (.a 2 0) (.a 4 3) (.c 1 (.a 1 0) (.c 15 (.a 11 1) (.a 1 6) (.c 17 (.a 3 6) (.c 20 (.a 2 8) (.a 8 5) (.c 18 (.a 2 7) (.c 6 (.a 2 3) (.a 6 5) (.c 19 (.a 3 7) (.a 17 0) (.c 21 (.c 5 (.a 5 7) (.c 22 (.c 23 (.a 3 9) (.a 1 10) (.a 7 7)) (.a 12 4) (.a 16 2)) (.a 5 1)) (.a 17 3) (.a 9 5)))) (.a 16 1))) (.a 15 0))) (.a 1 2))) (.a 2 5) (.a 2 6))) (.a 8 2) (.c 20 (.c 6 (.a 6 6) (.c 0 (.a 0 9) (.a 0 5) (.c 9 (.c 15 (.a 3 5) (.c 5 (.a 5 3) (.a 5 9) (.c 17 (.a 3 6) (.c 21 (.c 19 (.a 19 0) (.a 15 1) (.c 22 (.a 20 0) (.a 6 7) (.a 0 10))) (.a 17 3) (.a 11 4)) (.a 5 5))) (.a 7 3)) (.a 6 2) (.a 7 1))) (.a 6 4)) (.a 8 5) (.c 2 (.c 4 (.a 2 0) (.a 4 3) (.c 1 (.a 1 0) (.c 6 (.a 2 3) (.c 9 (.c 15 (.a 3 5) (.a 1 6) (.a 7 3)) (.a 6 2) (.a 7 1)) (.a 6 4)) (.a 1 2))) (.a 2 5) (.a 2 8)))) (.c 9 (.c 6 (.a 3 2) (.c 0 (.c 18 (.a 0 8) (.a 6 5) (.c 17 (.a 3 6) (.c 11 (.a 9 1) (.a 11 2) (.c 5 (.a 0 4) (.c 4 (.c 15 (.a 3 5) (.a 5 9) (.a 7 3)) (.a 4 0) (.a 4 6)) (.a 5 2))) (.a 16 0))) (.a 0 5) (.a 0 7)) (.a 6 0)) (.c 6 (.c 0 (.a 0 2) (.c 17 (.a 3 6) (.a 9 7) (.c 15 (.c 18 (.c 24 (.a 6 8) (.a 0 11) (.a 8 7)) (.a 0 8) (.a 16 0)) (.a 9 2) (.a 15 0))) (.a 0 7)) (.a 6 2) (.a 6 0)) (.a 7 0)))
private def c73 : K := (.c 5 (.c 9 (.a 5 3) (.c 15 (.a 5 4) (.a 9 2) (.c 17 (.c 11 (.a 5 5) (.c 0 (.a 0 4) (.c 24 (.a 10 6) (.a 0 11) (.c 6 (.c 4 (.a 4 0) (.a 4 4) (.c 2 (.a 2 3) (.c 1 (.c 8 (.a 6 1) (.a 2 5) (.a 8 7)) (.a 0 0) (.a 1 2)) (.a 2 0))) (.a 0 5) (.a 6 8))) (.c 6 (.c 4 (.a 4 0) (.a 4 4) (.c 2 (.a 2 3) (.c 8 (.a 6 1) (.a 2 5) (.a 0 7)) (.a 0 1))) (.a 6 2) (.a 0 2))) (.a 7 3)) (.a 9 7) (.a 15 0))) (.c 15 (.a 5 4) (.c 6 (.c 2 (.a 2 3) (.c 8 (.a 6 1) (.a 2 5) (.a 7 0)) (.a 2 6)) (.c 0 (.a 0 4) (.a 0 5) (.c 18 (.c 2 (.a 2 7) (.c 8 (.a 8 4) (.a 2 5) (.a 0 7)) (.a 2 6)) (.a 6 5) (.a 0 8))) (.a 3 2)) (.a 3 5))) (.c 15 (.c 11 (.a 11 1) (.c 17 (.a 13 1) (.a 5 5) (.c 18 (.c 8 (.a 8 4) (.a 8 2) (.c 23 (.a 13 4) (.a 5 8) (.c 20 (.a 10 4) (.c 2 (.a 2 7) (.a 2 8) (.c 4 (.c 26 (.a 4 10) (.a 14 5) (.a 8 8)) (.a 4 7) (.a 2 0))) (.a 17 2)))) (.a 11 6) (.a 16 0))) (.a 3 3)) (.a 5 9) (.c 23 (.c 9 (.c 11 (.a 9 1) (.c 8 (.a 8 0) (.a 8 2) (.c 17 (.a 9 3) (.a 5 5) (.a 15 0))) (.a 7 3)) (.c 17 (.c 11 (.a 11 5) (.c 18 (.a 13 4) (.a 11 6) (.c 20 (.a 17 2) (.c 21 (.a 13 3) (.c 6 (.c 2 (.a 2 3) (.a 2 8) (.c 1 (.c 4 (.c 8 (.a 6 1) (.a 8 5) (.c 19 (.a 1 8) (.a 5 6) (.c 22 (.a 4 8) (.a 20 0) (.a 8 6)))) (.a 4 7) (.a 2 0)) (.a 1 9) (.a 1 0))) (.a 6 2) (.c 8 (.c 24 (.a 10 6) (.c 0 (.c 4 (.a 0 3) (.a 4 9) (.c 1 (.c 2 (.a 0 0) (.a 2 8) (.a 2 1)) (.a 1 9) (.a 1 2))) (.a 0 11) (.a 0 2)) (.a 6 8)) (.a 8 5) (.a 6 0))) (.a 15 2)) (.a 16 1))) (.a 7 3)) (.a 9 7) (.a 15 0)) (.a 3 5)) (.a 5 8) (.a 7 7))) (.a 3 1))
private def c74 : K := (.c 3 c72 (.a 3 10) c73)
private def c75 : K := (.c 25 c71 c74 (.a 7 8))
private def c76 : K := (.c 7 (.a 7 2) c61 c75)
private def c77 : K := (.c 16 (.a 10 2) (.a 12 1) c76)
private def c78 : K := (.c 9 (.c 5 (.a 5 3) (.a 5 6) (.c 11 (.a 9 1) (.c 15 (.c 3 (.a 3 5) (.a 3 7) (.c 17 (.a 9 3) (.a 11 2) (.a 3 6))) (.a 11 3) (.a 5 4)) (.c 17 (.a 9 3) (.c 15 (.c 21 (.a 9 5) (.a 17 1) (.c 20 (.c 18 (.a 16 1) (.a 17 0) (.c 2 (.a 2 6) (.c 8 (.c 0 (.a 0 7) (.c 1 (.a 1 6) (.a 0 0) (.a 1 9)) (.a 0 4)) (.a 2 5) (.a 5 2)) (.a 2 7))) (.a 14 2) (.c 2 (.a 2 6) (.c 8 (.c 0 (.a 0 7) (.c 1 (.a 1 6) (.a 0 0) (.a 1 9)) (.a 0 9)) (.a 2 5) (.a 5 2)) (.a 2 8)))) (.a 15 1) (.a 5 4)) (.a 5 5)))) (.a 9 4) (.c 8 (.c 24 (.a 8 7) (.a 14 4) (.c 11 (.c 5 (.a 5 2) (.a 5 6) (.c 0 (.a 0 7) (.c 6 (.a 6 4) (.a 0 5) (.c 3 (.a 3 4) (.c 7 (.c 1 (.a 1 5) (.c 2 (.c 15 (.a 7 3) (.c 17 (.c 18 (.a 8 4) (.a 12 2) (.c 21 (.a 11 4) (.a 3 8) (.a 18 2))) (.a 15 1) (.a 10 6)) (.a 6 8)) (.a 1 0) (.a 2 3)) (.a 1 3)) (.a 0 6) (.a 5 1)) (.a 3 2))) (.a 0 4))) (.c 3 (.a 3 4) (.a 3 7) (.c 15 (.c 17 (.a 13 1) (.a 11 2) (.a 10 6)) (.a 11 3) (.a 3 5))) (.a 9 0))) (.c 11 (.c 2 (.c 20 (.a 2 8) (.a 8 5) (.c 15 (.a 11 1) (.c 24 (.a 2 10) (.a 14 4) (.c 17 (.c 5 (.a 5 5) (.a 5 6) (.c 1 (.c 0 (.a 0 0) (.c 6 (.a 6 4) (.a 0 5) (.c 3 (.a 1 0) (.c 4 (.c 7 (.a 1 5) (.a 0 6) (.a 5 1)) (.a 4 3) (.a 4 0)) (.a 3 2))) (.a 0 9)) (.a 1 6) (.a 1 3))) (.a 15 1) (.a 10 6))) (.a 10 4))) (.a 2 5) (.c 6 (.a 6 4) (.c 18 (.c 4 (.a 4 6) (.a 4 3) (.c 0 (.c 7 (.c 3 (.a 3 3) (.c 20 (.a 16 1) (.a 8 5) (.c 15 (.a 7 3) (.c 1 (.a 1 5) (.a 1 6) (.c 5 (.c 17 (.a 5 5) (.a 15 1) (.a 1 7)) (.a 5 6) (.a 1 3))) (.a 10 4))) (.a 2 0)) (.a 6 0) (.a 4 2)) (.a 0 5) (.a 0 1))) (.a 6 5) (.a 2 7)) (.a 2 3))) (.a 8 2) (.a 9 0)) (.a 8 0)))
private def c79 : K := (.c 17 (.c 21 (.a 13 3) (.a 7 6) (.c 9 (.a 1 7) (.c 15 (.a 13 1) (.a 9 2) (.c 5 (.c 11 (.a 5 5) (.a 7 1) (.a 11 3)) (.a 5 1) (.a 5 4))) (.c 15 (.a 13 1) (.c 11 (.c 18 (.a 16 0) (.a 12 2) (.c 0 (.c 2 (.a 0 0) (.a 2 4) (.a 2 7)) (.a 0 6) (.a 0 8))) (.a 7 3) (.a 9 0)) (.a 9 5)))) (.a 7 4) (.c 21 (.c 15 (.c 18 (.a 15 2) (.c 24 (.c 2 (.a 2 10) (.a 2 4) (.c 6 (.a 6 8) (.a 6 5) (.a 2 3))) (.a 12 5) (.a 10 6)) (.a 17 0)) (.c 11 (.a 1 9) (.a 7 3) (.c 5 (.a 5 7) (.c 3 (.c 2 (.a 1 0) (.a 2 4) (.c 6 (.c 0 (.a 0 2) (.a 0 6) (.c 9 (.a 3 2) (.a 9 2) (.a 9 0))) (.a 5 0) (.a 2 3))) (.a 3 1) (.a 3 7)) (.a 5 5))) (.a 15 1)) (.a 7 6) (.a 17 1)))
private def c80 : K := (.c 17 (.c 18 (.a 16 0) (.a 14 3) (.c 2 (.c 6 (.a 2 1) (.a 6 7) (.c 0 (.a 0 1) (.c 24 (.a 2 10) (.a 0 11) (.c 15 (.a 13 1) (.c 8 (.c 5 (.a 2 2) (.c 9 (.a 1 7) (.a 9 2) (.c 3 (.a 3 4) (.c 11 (.c 20 (.a 2 8) (.c 21 (.a 1 9) (.a 3 8) (.a 18 2)) (.a 18 0)) (.a 0 10) (.a 7 1)) (.a 3 2))) (.a 5 0)) (.a 8 6) (.a 6 1)) (.a 6 8))) (.c 3 (.a 2 0) (.c 9 (.a 1 7) (.c 15 (.a 13 1) (.a 3 5) (.c 21 (.a 13 3) (.a 3 8) (.a 15 2))) (.a 0 8)) (.a 0 2)))) (.a 2 9) (.a 2 7))) (.a 12 4) (.c 18 (.c 23 (.a 13 4) (.c 21 (.c 5 (.a 5 7) (.a 5 8) (.c 6 (.c 2 (.a 2 1) (.a 2 9) (.c 8 (.a 8 4) (.c 11 (.a 1 9) (.a 8 2) (.a 5 5)) (.a 2 2))) (.a 6 7) (.a 5 0))) (.a 21 0) (.a 17 1)) (.c 11 (.a 4 6) (.c 8 (.a 8 4) (.a 8 2) (.c 6 (.c 2 (.a 2 1) (.a 2 9) (.c 5 (.a 4 0) (.c 20 (.a 6 6) (.c 21 (.c 15 (.a 15 2) (.c 9 (.c 0 (.a 0 8) (.a 0 10) (.c 3 (.a 3 2) (.c 24 (.a 18 2) (.a 20 1) (.a 10 6)) (.a 3 6))) (.a 9 2) (.a 8 0)) (.a 7 7)) (.a 20 0) (.a 19 1)) (.a 17 2)) (.a 2 2))) (.a 6 7) (.a 6 1))) (.a 11 5))) (.a 14 3) (.a 17 0)))
private def c81 : K := (.c 25 (.a 1 11) (.c 3 (.c 5 (.a 1 1) (.c 23 (.a 3 9) (.a 5 8) (.c 15 (.c 11 (.a 11 1) (.c 8 (.a 1 6) (.a 8 2) (.c 9 (.a 3 5) (.c 6 (.c 17 (.a 13 1) (.a 9 7) (.c 18 (.c 20 (.a 6 6) (.c 2 (.a 2 1) (.a 2 8) (.c 21 (.a 15 2) (.c 24 (.a 6 8) (.c 0 (.a 0 2) (.a 0 11) (.c 26 (.a 4 10) (.a 14 5) (.a 8 8))) (.a 10 6)) (.a 19 1))) (.a 17 2)) (.a 11 6) (.a 17 0))) (.a 6 2) (.a 6 1)) (.a 8 0))) (.c 9 (.a 3 5) (.c 17 (.a 13 1) (.a 9 7) (.a 11 5)) (.a 7 1))) (.a 5 9) (.a 7 7))) (.c 9 (.c 6 (.a 3 2) (.c 0 (.c 15 (.a 3 5) (.c 18 (.a 0 8) (.a 6 5) (.c 2 (.a 2 6) (.c 8 (.a 0 7) (.a 2 5) (.c 11 (.a 9 1) (.c 17 (.a 1 7) (.a 11 2) (.a 17 0)) (.a 5 2))) (.a 2 7))) (.a 5 4)) (.a 0 5) (.a 0 4)) (.a 5 0)) (.c 6 (.c 0 (.a 0 2) (.c 15 (.c 17 (.a 13 1) (.a 9 7) (.c 11 (.a 6 4) (.c 8 (.a 1 6) (.a 8 2) (.c 2 (.a 2 1) (.c 18 (.c 20 (.a 6 6) (.a 2 8) (.c 21 (.a 15 2) (.c 23 (.a 3 9) (.a 21 1) (.a 17 2)) (.a 17 1))) (.a 0 8) (.a 17 0)) (.a 2 2))) (.a 5 5))) (.a 9 2) (.a 5 4)) (.a 0 4)) (.a 6 2) (.a 5 0)) (.a 5 1))) (.a 3 10) (.c 11 (.c 17 (.c 5 (.a 5 5) (.c 15 (.a 13 1) (.a 5 9) (.c 9 (.a 1 7) (.c 6 (.a 6 4) (.a 6 2) (.c 23 (.a 11 5) (.a 5 8) (.a 7 7))) (.a 3 5))) (.a 3 1)) (.c 9 (.a 9 1) (.a 9 7) (.c 6 (.a 6 4) (.c 15 (.a 11 1) (.c 5 (.c 8 (.a 5 2) (.c 18 (.a 4 6) (.a 6 5) (.c 0 (.c 2 (.a 0 1) (.a 2 5) (.a 2 7)) (.a 0 5) (.a 0 8))) (.a 8 0)) (.a 5 9) (.a 5 1)) (.a 3 5)) (.a 3 2))) (.a 3 6)) (.c 17 (.c 18 (.a 16 0) (.a 11 6) (.c 26 (.c 8 (.a 8 8) (.a 8 2) (.c 6 (.a 6 9) (.c 0 (.a 0 12) (.a 0 5) (.c 9 (.a 1 7) (.a 6 2) (.a 0 8))) (.a 6 1))) (.c 2 (.c 20 (.c 24 (.a 2 10) (.a 24 0) (.c 21 (.a 13 3) (.c 23 (.a 17 2) (.a 21 1) (.a 22 0)) (.a 18 2))) (.a 14 5) (.a 18 1)) (.a 2 11) (.a 2 7)) (.a 10 7))) (.a 11 2) (.a 3 6)) (.a 3 7))) (.a 19 2))
private def c82 : K := (.c 22 (.a 4 8) c80 c81)
private def c83 : K := (.c 8 (.c 24 (.a 8 7) (.a 4 9) (.c 15 (.a 1 6) (.c 18 (.a 8 4) (.a 12 2) (.c 20 (.c 26 (.c 17 (.a 8 8) (.c 21 (.a 16 4) (.c 3 (.a 3 4) (.a 3 8) (.c 11 (.c 2 (.a 2 8) (.c 0 (.a 0 12) (.a 0 1) (.c 5 (.a 5 2) (.c 6 (.a 6 9) (.a 2 1) (.a 0 2)) (.a 0 4))) (.a 2 7)) (.a 11 2) (.a 3 7))) (.a 18 2)) (.a 10 6)) (.a 4 10) (.a 10 7)) (.a 4 7) (.a 18 0))) (.c 20 (.c 6 (.a 6 6) (.c 0 (.a 0 7) (.a 0 5) (.c 5 (.c 2 (.a 2 2) (.a 2 1) (.c 9 (.a 5 3) (.a 4 4) (.c 3 (.a 3 4) (.c 11 (.a 5 2) (.c 17 (.c 18 (.a 8 4) (.a 4 6) (.a 0 8)) (.a 11 2) (.a 10 6)) (.a 11 3)) (.a 3 5)))) (.a 4 0) (.a 5 4))) (.a 6 8)) (.a 4 7) (.a 10 4)))) (.a 4 3) (.c 9 (.c 11 (.a 9 1) (.c 17 (.a 1 7) (.a 11 2) (.c 18 (.c 20 (.a 16 1) (.a 4 7) (.c 0 (.a 0 8) (.c 2 (.a 2 6) (.a 0 1) (.c 5 (.a 5 3) (.c 3 (.c 6 (.a 3 2) (.a 0 5) (.a 2 3)) (.a 3 0) (.a 3 6)) (.a 2 2))) (.a 0 9))) (.a 4 6) (.a 17 0))) (.c 5 (.a 5 3) (.c 3 (.c 6 (.a 3 2) (.a 4 0) (.a 6 1)) (.a 3 0) (.a 3 7)) (.a 5 2))) (.a 4 4) (.a 8 0)))
private def c84 : K := (.c 4 c82 c83 (.a 4 2))
private def c85 : K := (.c 7 (.a 1 5) c79 c84)
private def c86 : K := (.c 18 (.a 13 4) (.c 15 (.c 17 (.a 13 1) (.c 7 (.a 7 7) (.a 7 4) (.c 9 (.a 9 6) (.a 1 7) (.c 11 (.a 11 1) (.a 11 2) (.a 7 1)))) (.c 3 (.a 3 9) (.c 21 (.c 5 (.a 5 7) (.a 1 1) (.c 11 (.a 11 4) (.c 7 (.a 7 7) (.a 3 3) (.c 4 (.c 6 (.c 2 (.a 2 1) (.a 1 0) (.c 8 (.a 4 1) (.a 8 2) (.a 2 2))) (.a 6 5) (.a 5 0)) (.a 4 6) (.a 4 2))) (.a 5 5))) (.a 3 8) (.a 17 1)) (.a 3 6))) (.a 12 2) (.c 6 (.c 11 (.a 6 4) (.c 17 (.c 20 (.a 6 6) (.c 21 (.a 13 3) (.a 1 9) (.c 9 (.a 9 6) (.c 5 (.c 4 (.a 4 0) (.a 4 7) (.c 7 (.a 5 0) (.a 7 1) (.a 4 2))) (.a 1 3) (.a 5 4)) (.a 9 5))) (.a 10 4)) (.a 11 2) (.a 15 1)) (.a 11 3)) (.a 6 5) (.c 24 (.c 2 (.a 2 10) (.c 3 (.a 3 9) (.a 1 0) (.c 0 (.c 8 (.a 8 7) (.a 2 5) (.a 6 1)) (.a 0 0) (.a 0 2))) (.a 2 3)) (.a 12 5) (.a 6 8)))) (.c 17 (.c 20 (.a 17 2) (.c 26 (.c 8 (.a 8 8) (.a 8 5) (.c 6 (.a 6 9) (.c 0 (.a 0 12) (.a 0 5) (.c 4 (.c 9 (.a 9 6) (.a 6 2) (.a 0 8)) (.a 4 7) (.a 0 3))) (.a 6 1))) (.a 14 5) (.a 10 7)) (.a 18 0)) (.c 9 (.a 9 6) (.a 1 7) (.c 11 (.c 20 (.c 2 (.a 2 8) (.c 0 (.c 3 (.a 3 9) (.a 1 0) (.c 6 (.a 6 6) (.c 8 (.a 0 7) (.a 2 5) (.a 8 0)) (.a 3 2))) (.a 0 0) (.a 0 8)) (.a 2 7)) (.a 14 2) (.a 18 0)) (.a 11 2) (.a 9 0))) (.a 17 0)))
private def c87 : K := (.c 11 (.a 11 4) (.c 17 (.a 13 3) (.a 11 2) (.c 8 (.c 3 (.a 3 4) (.c 5 (.a 5 7) (.a 1 1) (.c 0 (.a 0 7) (.c 18 (.a 8 4) (.c 15 (.c 9 (.a 9 5) (.a 0 8) (.c 7 (.c 6 (.a 6 0) (.a 6 5) (.c 2 (.c 4 (.c 22 (.a 4 8) (.a 0 10) (.c 24 (.a 2 10) (.a 0 11) (.a 10 6))) (.a 4 6) (.a 4 0)) (.a 1 0) (.a 2 3))) (.a 0 6) (.a 5 1))) (.a 12 2) (.a 5 4)) (.a 17 0)) (.a 0 4))) (.a 3 6)) (.a 8 2) (.c 6 (.c 20 (.a 6 6) (.c 26 (.a 6 9) (.a 14 5) (.a 8 8)) (.a 17 2)) (.a 1 4) (.a 6 1)))) (.c 17 (.a 13 3) (.c 9 (.c 15 (.a 9 5) (.c 26 (.a 16 4) (.c 2 (.a 2 6) (.a 2 11) (.c 18 (.c 8 (.a 8 4) (.a 8 8) (.c 5 (.a 5 7) (.c 3 (.c 6 (.a 3 2) (.c 0 (.a 0 8) (.a 0 5) (.c 4 (.c 20 (.a 16 1) (.a 14 5) (.a 0 9)) (.a 4 10) (.a 0 3))) (.a 2 3)) (.a 1 1) (.a 3 7)) (.a 5 2))) (.a 12 2) (.a 2 7))) (.c 18 (.c 8 (.a 8 4) (.a 1 6) (.c 5 (.a 5 7) (.c 3 (.c 6 (.a 3 2) (.c 0 (.a 0 8) (.a 0 5) (.c 4 (.c 20 (.a 16 1) (.a 14 2) (.a 0 9)) (.a 4 0) (.a 0 3))) (.a 6 1)) (.a 1 1) (.a 3 7)) (.a 5 2))) (.a 12 2) (.a 10 7))) (.a 15 3)) (.a 1 7) (.a 9 0)) (.a 11 5)))
private def c88 : K := (.c 11 (.c 15 (.a 11 1) (.c 9 (.a 9 1) (.a 9 5) (.c 8 (.c 3 (.a 3 4) (.a 3 8) (.c 6 (.a 6 4) (.c 0 (.a 0 7) (.a 0 5) (.c 5 (.a 5 2) (.c 18 (.a 8 4) (.a 6 5) (.a 0 8)) (.a 0 4))) (.a 3 2))) (.a 1 6) (.a 8 0))) (.a 15 3)) (.a 1 9) (.c 3 (.c 9 (.c 15 (.a 3 5) (.c 8 (.a 3 4) (.a 1 6) (.c 5 (.a 5 3) (.c 6 (.a 3 2) (.c 17 (.a 9 3) (.c 24 (.c 20 (.a 16 3) (.a 14 2) (.c 0 (.c 2 (.a 2 10) (.c 18 (.a 0 8) (.a 6 5) (.a 18 0)) (.a 2 8)) (.a 0 5) (.a 0 9))) (.a 6 8) (.c 22 (.c 4 (.a 4 8) (.a 4 0) (.c 0 (.c 7 (.c 18 (.a 0 8) (.a 6 5) (.a 4 6)) (.a 7 6) (.a 4 2)) (.a 0 5) (.a 0 3))) (.a 6 7) (.a 22 0))) (.a 11 5)) (.a 6 1)) (.a 5 2))) (.a 15 3)) (.c 15 (.c 17 (.a 13 1) (.a 1 7) (.a 11 5)) (.a 9 5) (.a 15 3)) (.a 9 0)) (.a 3 8) (.a 3 7)))
private def c89 : K := (.c 21 c87 c88 (.a 19 1))
private def c90 : K := (.c 23 c86 (.a 1 10) c89)
private def c91 : K := (.c 1 c85 c90 (.a 1 8))
private def c92 : K := (.c 19 (.a 13 2) c78 c91)
private def c93 : K := (.c 22 (.a 4 8) (.c 2 (.c 6 (.a 2 1) (.a 6 7) (.c 11 (.c 18 (.a 4 6) (.a 14 3) (.c 17 (.c 20 (.a 2 8) (.c 8 (.c 21 (.a 13 3) (.a 20 0) (.c 15 (.a 13 1) (.c 9 (.a 9 3) (.a 9 2) (.c 0 (.a 0 3) (.c 3 (.a 3 4) (.c 23 (.a 11 5) (.c 5 (.a 5 5) (.a 5 8) (.c 1 (.c 7 (.a 1 5) (.a 7 7) (.a 5 1)) (.a 1 10) (.a 1 3))) (.a 9 6)) (.a 3 2)) (.a 0 8))) (.a 15 2))) (.a 8 5) (.a 6 1)) (.a 16 1)) (.a 12 4) (.a 16 0))) (.c 0 (.a 0 1) (.a 0 10) (.c 3 (.a 2 0) (.c 8 (.c 5 (.a 2 2) (.c 18 (.a 8 4) (.a 14 3) (.c 17 (.c 9 (.a 9 3) (.c 15 (.a 13 1) (.a 3 5) (.c 21 (.a 13 3) (.a 3 8) (.a 15 2))) (.a 0 8)) (.a 5 5) (.a 16 0))) (.a 0 4)) (.a 8 2) (.a 0 7)) (.a 0 2))) (.a 6 4))) (.a 2 9) (.c 6 (.c 18 (.c 20 (.a 6 6) (.c 8 (.a 8 4) (.a 8 5) (.c 5 (.a 4 0) (.c 23 (.a 13 4) (.a 5 8) (.c 24 (.c 21 (.a 18 2) (.a 20 0) (.c 11 (.a 4 6) (.c 0 (.c 9 (.a 0 8) (.c 15 (.a 6 8) (.a 9 2) (.c 1 (.c 7 (.a 1 5) (.a 7 1) (.a 7 7)) (.a 1 3) (.a 1 6))) (.a 9 6)) (.a 0 10) (.a 0 7)) (.a 11 4))) (.a 20 1) (.a 8 7))) (.a 2 2))) (.c 11 (.a 4 6) (.c 0 (.c 8 (.a 8 4) (.a 8 2) (.c 5 (.a 4 0) (.c 9 (.a 0 8) (.c 15 (.c 17 (.a 13 1) (.a 5 5) (.c 3 (.a 0 2) (.c 21 (.a 15 2) (.a 3 8) (.c 19 (.c 7 (.a 7 5) (.a 3 3) (.c 23 (.a 13 4) (.a 5 8) (.a 17 2))) (.a 3 7) (.a 17 1))) (.a 3 6))) (.a 9 2) (.a 10 4)) (.a 2 6)) (.a 2 2))) (.a 0 10) (.a 0 9)) (.a 2 8))) (.a 14 3) (.a 2 7)) (.a 6 7) (.a 2 3))) (.a 10 5))
private def c94 : K := (.c 9 (.c 17 (.a 9 3) (.c 11 (.a 9 1) (.a 11 2) (.c 22 (.c 24 (.c 20 (.a 20 1) (.a 4 7) (.c 2 (.a 2 10) (.c 0 (.c 6 (.c 3 (.a 3 2) (.a 2 0) (.c 7 (.c 8 (.a 7 0) (.a 2 5) (.c 5 (.a 5 3) (.c 15 (.a 6 8) (.c 18 (.a 0 8) (.a 12 2) (.a 16 1)) (.a 10 4)) (.a 5 2))) (.a 7 4) (.a 3 3))) (.a 2 1) (.a 6 4)) (.a 0 1) (.a 0 9)) (.a 2 8))) (.a 4 9) (.c 8 (.c 7 (.a 7 0) (.a 7 4) (.c 3 (.a 3 4) (.c 5 (.a 5 3) (.a 3 0) (.c 15 (.a 8 6) (.c 18 (.a 8 4) (.a 12 2) (.c 2 (.c 20 (.c 6 (.a 6 6) (.c 0 (.c 21 (.a 20 0) (.a 3 8) (.a 11 4)) (.a 0 5) (.a 0 4)) (.a 6 4)) (.a 4 7) (.a 16 3)) (.a 2 0) (.a 2 7))) (.a 5 4))) (.a 3 3))) (.a 4 3) (.a 8 7))) (.a 12 4) (.a 10 5))) (.c 24 (.c 5 (.a 5 3) (.c 3 (.c 6 (.a 3 2) (.a 4 0) (.c 2 (.a 2 10) (.c 8 (.a 3 4) (.a 2 5) (.a 6 1)) (.a 2 3))) (.a 3 0) (.a 3 6)) (.c 11 (.a 9 1) (.c 18 (.c 0 (.a 0 8) (.c 2 (.a 2 10) (.a 0 1) (.c 6 (.c 3 (.a 3 2) (.c 8 (.a 8 4) (.a 4 3) (.a 2 2)) (.a 3 6)) (.a 0 5) (.a 2 3))) (.a 0 4)) (.a 4 6) (.a 16 0)) (.a 5 5))) (.a 4 9) (.a 10 6))) (.a 4 4) (.c 8 (.c 2 (.c 24 (.a 2 10) (.a 4 9) (.c 20 (.c 11 (.a 2 8) (.c 17 (.c 18 (.a 8 4) (.a 4 6) (.c 21 (.a 13 3) (.c 3 (.a 3 4) (.a 3 8) (.c 6 (.a 6 6) (.c 0 (.c 1 (.a 0 0) (.a 1 9) (.c 5 (.a 2 2) (.a 4 0) (.a 1 3))) (.a 0 5) (.a 0 8)) (.a 3 2))) (.a 18 2))) (.a 11 2) (.a 10 6)) (.a 9 0)) (.a 4 7) (.a 16 3))) (.c 3 (.a 3 4) (.a 2 0) (.c 6 (.c 7 (.a 6 0) (.a 2 4) (.c 20 (.a 6 6) (.a 4 7) (.c 0 (.c 18 (.a 8 4) (.c 11 (.c 5 (.a 5 2) (.c 15 (.a 11 1) (.a 12 2) (.a 3 5)) (.a 5 1)) (.a 4 6) (.a 3 3)) (.a 16 1)) (.a 0 1) (.a 0 9)))) (.a 2 1) (.a 3 2))) (.a 2 6)) (.a 4 3) (.a 8 0)))
private def c95 : K := (.c 4 c93 c94 (.a 4 5))
private def c96 : K := (.c 16 c92 (.a 12 1) c95)
private def c97 : K := (.c 6 (.c 24 (.c 15 (.a 6 8) (.a 12 2) (.c 16 (.a 8 7) (.c 20 (.a 6 6) (.a 12 3) (.c 10 (.a 6 1) (.c 2 (.a 2 10) (.a 2 7) (.c 4 (.a 4 1) (.a 4 5) (.c 3 (.a 3 4) (.c 11 (.c 9 (.a 9 1) (.c 0 (.c 17 (.c 21 (.a 13 3) (.a 3 8) (.c 7 (.a 6 0) (.c 5 (.a 5 5) (.a 5 1) (.c 22 (.a 0 10) (.a 10 5) (.a 20 0))) (.a 7 6))) (.a 3 6) (.a 14 2)) (.a 0 8) (.a 0 1)) (.a 4 4)) (.a 10 0) (.a 2 8)) (.a 2 0)))) (.a 10 4))) (.a 14 0))) (.a 12 5) (.c 4 (.a 4 1) (.c 20 (.a 6 6) (.a 4 7) (.c 16 (.c 11 (.a 6 4) (.a 4 6) (.c 19 (.a 13 2) (.c 17 (.c 15 (.a 13 1) (.a 12 2) (.c 7 (.a 6 0) (.c 2 (.c 5 (.a 2 2) (.a 5 6) (.c 10 (.a 2 3) (.a 4 2) (.a 10 4))) (.a 2 4) (.a 2 8)) (.a 7 3))) (.a 17 0) (.a 14 2)) (.a 14 4))) (.c 10 (.a 6 1) (.a 4 5) (.c 15 (.c 11 (.a 11 1) (.a 4 6) (.c 17 (.a 13 1) (.a 16 0) (.a 10 6))) (.a 12 2) (.a 10 4))) (.a 16 3))) (.a 4 9))) (.a 6 5) (.c 15 (.c 22 (.a 8 6) (.c 17 (.a 13 1) (.a 12 4) (.c 11 (.a 11 1) (.c 10 (.c 20 (.a 10 4) (.a 18 1) (.a 14 2)) (.a 10 0) (.a 6 3)) (.a 11 2))) (.a 6 7)) (.a 12 2) (.c 24 (.c 16 (.a 8 7) (.c 10 (.c 17 (.a 10 6) (.a 16 0) (.c 20 (.c 22 (.a 20 1) (.c 2 (.a 2 10) (.a 2 9) (.c 19 (.c 26 (.c 3 (.a 3 4) (.c 21 (.a 19 0) (.a 3 8) (.c 7 (.a 7 5) (.c 9 (.a 8 0) (.c 0 (.a 0 12) (.a 0 8) (.c 1 (.a 1 8) (.c 4 (.c 11 (.c 5 (.a 5 2) (.a 1 3) (.c 23 (.a 20 2) (.a 1 10) (.a 5 8))) (.a 3 3) (.a 11 2)) (.a 1 2) (.a 2 1)) (.a 0 0))) (.a 9 5)) (.a 7 6))) (.c 0 (.a 0 12) (.c 1 (.a 1 8) (.c 9 (.a 8 0) (.a 0 8) (.a 3 5)) (.a 1 0)) (.a 0 2))) (.a 18 3) (.a 2 11)) (.a 16 2) (.a 15 1))) (.a 6 7)) (.a 12 3) (.a 14 2))) (.c 2 (.a 2 10) (.a 2 7) (.c 4 (.c 22 (.a 4 8) (.a 10 5) (.a 6 7)) (.a 4 5) (.a 2 1))) (.a 6 3)) (.a 14 0)) (.a 12 5) (.a 6 8))))
private def c98 : K := (.c 16 (.a 10 5) (.c 9 (.a 8 0) (.c 6 (.a 6 1) (.a 6 2) (.c 15 (.a 8 6) (.a 9 2) (.c 23 (.c 21 (.a 21 0) (.c 3 (.a 3 9) (.a 3 8) (.c 24 (.a 22 0) (.c 0 (.c 11 (.a 0 10) (.a 11 4) (.c 4 (.a 4 8) (.c 7 (.a 7 2) (.c 1 (.c 2 (.a 0 0) (.a 2 6) (.c 5 (.a 0 4) (.a 5 1) (.c 17 (.c 19 (.a 1 8) (.c 20 (.a 0 9) (.a 4 7) (.a 2 8)) (.a 3 7)) (.a 7 4) (.a 5 5)))) (.a 1 2) (.a 1 4)) (.a 7 3)) (.a 4 6))) (.a 0 11) (.a 0 2)) (.a 6 8))) (.a 15 2)) (.a 9 6) (.c 7 (.a 7 2) (.c 5 (.c 2 (.a 2 2) (.a 2 6) (.c 4 (.a 4 8) (.c 11 (.a 5 2) (.a 7 1) (.c 1 (.c 17 (.c 19 (.a 1 8) (.c 20 (.c 21 (.a 5 7) (.c 3 (.a 3 6) (.a 3 8) (.c 0 (.a 0 9) (.c 24 (.a 10 6) (.a 0 11) (.a 6 8)) (.a 0 2))) (.a 15 2)) (.a 4 7) (.a 2 8)) (.a 15 3)) (.a 7 4) (.a 11 5)) (.a 1 2) (.a 1 4))) (.a 2 1))) (.a 5 1) (.a 5 8)) (.a 7 7))))) (.c 4 (.a 4 8) (.c 0 (.c 20 (.a 0 9) (.a 4 7) (.c 26 (.a 0 12) (.c 6 (.a 6 1) (.a 6 9) (.c 3 (.a 3 4) (.c 5 (.a 0 4) (.a 3 0) (.c 7 (.a 7 2) (.c 1 (.c 2 (.a 0 0) (.a 2 4) (.c 11 (.a 0 10) (.a 3 3) (.a 2 8))) (.a 1 2) (.a 1 3)) (.a 5 1))) (.a 3 2))) (.a 14 5))) (.c 6 (.a 6 1) (.a 0 5) (.c 3 (.a 3 4) (.c 21 (.c 5 (.a 5 7) (.a 3 0) (.c 7 (.a 7 2) (.c 1 (.c 11 (.a 1 9) (.a 3 3) (.c 17 (.a 13 3) (.a 7 4) (.a 5 5))) (.a 1 2) (.a 1 3)) (.a 5 1))) (.a 3 8) (.c 7 (.a 7 2) (.c 15 (.a 8 6) (.c 24 (.c 2 (.a 2 10) (.a 2 4) (.c 17 (.a 10 6) (.a 7 4) (.c 1 (.c 11 (.c 5 (.a 5 2) (.a 3 1) (.c 19 (.a 1 8) (.c 20 (.a 20 1) (.a 4 7) (.a 14 2)) (.a 9 4))) (.a 7 3) (.a 11 2)) (.a 1 2) (.a 1 7)))) (.a 0 11) (.a 18 2)) (.a 9 5)) (.a 7 6))) (.a 3 2))) (.a 0 8)) (.a 4 4))) (.a 14 1))
private def c99 : K := (.c 4 (.a 4 8) (.c 16 (.c 0 (.a 0 7) (.c 24 (.a 8 7) (.a 0 11) (.c 19 (.a 16 2) (.c 20 (.c 6 (.a 6 6) (.a 0 5) (.c 15 (.a 8 6) (.c 21 (.a 20 0) (.c 3 (.a 3 4) (.a 3 8) (.c 9 (.c 2 (.a 2 6) (.a 0 1) (.c 1 (.c 5 (.a 5 3) (.a 5 6) (.c 7 (.a 1 5) (.a 4 2) (.a 3 1))) (.a 1 8) (.a 1 0))) (.a 9 5) (.a 3 2))) (.a 18 2)) (.a 6 8))) (.a 0 9) (.c 26 (.c 6 (.a 6 9) (.a 0 5) (.c 15 (.a 8 6) (.c 17 (.a 8 8) (.a 15 1) (.a 14 2)) (.a 6 8))) (.a 12 6) (.a 14 5))) (.a 14 4))) (.c 7 (.c 9 (.a 7 0) (.c 6 (.a 6 0) (.a 6 2) (.c 3 (.a 3 4) (.c 15 (.a 8 6) (.a 3 5) (.c 21 (.c 5 (.a 5 7) (.a 3 0) (.c 11 (.a 11 4) (.a 10 0) (.c 1 (.a 1 5) (.c 17 (.a 13 3) (.a 1 7) (.a 5 5)) (.a 1 4)))) (.a 3 8) (.a 15 2))) (.a 0 2))) (.a 0 8)) (.a 4 2) (.a 0 6))) (.a 4 5) (.a 14 1)) (.c 11 (.c 9 (.a 9 1) (.c 15 (.a 8 6) (.a 9 2) (.c 3 (.a 3 4) (.c 21 (.c 16 (.a 11 4) (.c 17 (.a 13 3) (.a 3 6) (.c 20 (.a 20 0) (.a 12 3) (.a 14 2))) (.a 14 1)) (.a 3 8) (.a 15 2)) (.c 5 (.a 5 2) (.c 0 (.a 0 10) (.a 0 4) (.c 6 (.c 1 (.a 1 4) (.a 1 3) (.c 7 (.a 6 0) (.a 5 1) (.a 0 6))) (.a 6 2) (.a 0 2))) (.a 3 0)))) (.a 4 4)) (.a 10 0) (.a 4 6)))
private def c100 : K := (.c 10 c98 c99 (.a 10 3))
private def c101 : K := (.c 16 (.a 10 2) (.c 9 (.a 8 0) (.c 6 (.a 6 1) (.a 6 2) (.c 17 (.c 15 (.a 13 1) (.a 9 2) (.c 21 (.a 13 3) (.c 3 (.a 3 6) (.a 3 8) (.c 24 (.a 10 6) (.c 0 (.c 20 (.a 0 9) (.a 16 3) (.c 19 (.c 25 (.a 13 5) (.c 7 (.a 7 5) (.a 7 8) (.c 5 (.a 0 4) (.c 1 (.a 1 8) (.a 1 3) (.c 2 (.c 4 (.a 0 3) (.c 11 (.c 23 (.a 11 5) (.a 9 6) (.a 7 7)) (.a 11 4) (.a 1 4)) (.a 1 2)) (.a 2 9) (.a 1 0))) (.a 3 1))) (.a 3 10)) (.a 16 2) (.a 18 0))) (.a 0 11) (.a 0 2)) (.a 6 8))) (.a 15 2))) (.a 12 4) (.c 19 (.c 20 (.c 15 (.a 10 4) (.a 9 2) (.c 21 (.a 19 0) (.c 3 (.a 3 4) (.a 3 8) (.c 0 (.a 0 9) (.c 11 (.c 2 (.a 2 8) (.a 2 9) (.c 1 (.a 1 8) (.c 5 (.a 5 2) (.a 1 3) (.c 7 (.a 7 5) (.c 4 (.c 23 (.c 24 (.c 25 (.a 13 5) (.a 7 8) (.a 3 10)) (.a 0 11) (.a 6 8)) (.a 1 10) (.a 5 8)) (.a 1 2) (.a 2 1)) (.a 3 1))) (.a 1 0))) (.a 0 10) (.a 11 2)) (.a 0 2))) (.a 15 2))) (.a 12 3) (.a 14 2)) (.a 16 2) (.a 17 0)))) (.c 19 (.c 20 (.c 0 (.a 0 9) (.c 6 (.a 6 6) (.a 0 5) (.c 3 (.a 3 4) (.c 21 (.a 19 0) (.a 3 8) (.c 7 (.a 7 5) (.c 15 (.a 10 4) (.c 24 (.c 2 (.a 2 10) (.a 2 9) (.c 17 (.a 10 6) (.a 12 4) (.c 1 (.a 1 8) (.c 4 (.c 11 (.c 5 (.a 5 2) (.a 3 1) (.c 23 (.c 25 (.a 13 5) (.a 7 8) (.a 9 7)) (.a 1 10) (.a 5 8))) (.a 0 10) (.a 11 2)) (.a 1 2) (.a 4 4)) (.a 1 7)))) (.a 0 11) (.a 18 2)) (.a 9 5)) (.a 7 6))) (.a 3 2))) (.a 0 8)) (.a 12 3) (.c 17 (.c 26 (.a 8 8) (.c 6 (.a 6 1) (.a 6 9) (.c 3 (.a 3 6) (.c 21 (.a 13 3) (.a 3 8) (.c 7 (.a 7 5) (.c 15 (.a 15 1) (.c 4 (.c 0 (.a 0 3) (.c 24 (.a 10 6) (.a 0 11) (.a 18 2)) (.a 0 8)) (.a 4 10) (.a 4 4)) (.a 9 5)) (.a 7 6))) (.a 3 2))) (.a 14 5)) (.a 12 4) (.a 14 2))) (.a 16 2) (.a 9 4))) (.a 14 1))
private def c102 : K := (.c 16 (.c 24 (.a 8 7) (.c 0 (.a 0 7) (.a 0 11) (.c 17 (.c 9 (.a 9 3) (.c 15 (.a 13 1) (.a 9 2) (.c 21 (.a 13 3) (.c 3 (.a 3 4) (.a 3 8) (.c 6 (.c 7 (.a 6 0) (.c 4 (.a 4 1) (.a 4 2) (.c 2 (.c 5 (.a 2 2) (.a 5 1) (.a 3 0)) (.a 2 9) (.a 0 1))) (.a 0 6)) (.a 6 2) (.a 0 2))) (.a 15 2))) (.a 0 8)) (.a 10 6) (.c 11 (.c 9 (.a 9 1) (.c 6 (.a 6 4) (.a 6 2) (.c 3 (.a 3 4) (.c 15 (.a 11 1) (.a 3 5) (.c 19 (.a 13 2) (.c 5 (.a 5 2) (.a 5 6) (.c 20 (.c 2 (.a 2 8) (.a 2 9) (.c 1 (.c 7 (.a 1 5) (.c 4 (.c 21 (.a 1 9) (.a 3 8) (.a 15 2)) (.a 4 2) (.a 2 1)) (.a 0 6)) (.a 1 8) (.a 0 0))) (.a 20 1) (.a 14 2))) (.a 15 1))) (.a 0 2))) (.a 0 8)) (.a 10 0) (.a 11 2)))) (.c 19 (.a 13 2) (.c 21 (.c 5 (.a 5 7) (.a 5 6) (.c 11 (.a 11 4) (.a 10 0) (.c 17 (.a 13 3) (.a 12 4) (.a 5 5)))) (.c 3 (.a 3 4) (.a 3 8) (.c 25 (.c 1 (.a 1 11) (.a 1 8) (.c 2 (.c 5 (.a 2 2) (.a 5 6) (.a 1 1)) (.a 2 9) (.a 1 0))) (.a 19 2) (.a 3 10))) (.a 18 2)) (.a 14 4))) (.a 10 5) (.a 14 1))
private def c103 : K := (.c 10 c101 c102 (.a 10 3))
private def c104 : K := (.c 22 c100 c103 (.a 14 3))
private def c105 : K := (.c 18 (.a 8 4) c97 c104)
private def c106 : K := (.c 17 (.a 13 1) (.c 7 (.a 7 2) (.a 7 4) (.c 21 (.c 18 (.a 15 2) (.c 6 (.c 24 (.a 6 8) (.a 12 5) (.c 4 (.c 19 (.c 20 (.a 6 6) (.c 22 (.a 4 8) (.a 12 4) (.c 23 (.a 15 3) (.a 17 2) (.a 22 0))) (.a 16 3)) (.a 17 0) (.a 14 4)) (.a 4 3) (.a 4 9))) (.a 6 5) (.c 5 (.a 5 7) (.c 11 (.a 11 1) (.a 5 5) (.a 6 4)) (.a 5 0))) (.a 14 1)) (.c 25 (.c 19 (.a 13 5) (.a 17 1) (.c 22 (.c 4 (.a 4 8) (.a 4 3) (.c 1 (.a 1 11) (.c 9 (.c 3 (.a 3 5) (.a 3 8) (.c 5 (.a 5 9) (.c 2 (.c 11 (.a 11 1) (.a 1 9) (.a 3 7)) (.a 2 2) (.a 2 0)) (.a 3 1))) (.a 1 7) (.a 9 4)) (.a 1 2))) (.a 12 4) (.a 16 2))) (.a 17 3) (.a 7 8)) (.a 7 6))) (.c 11 (.a 11 1) (.c 5 (.a 5 4) (.a 5 2) (.c 20 (.a 10 4) (.c 18 (.c 2 (.a 2 7) (.a 2 8) (.c 23 (.a 13 4) (.c 26 (.a 10 7) (.a 20 2) (.a 2 11)) (.a 5 8))) (.c 25 (.c 19 (.a 13 5) (.a 18 0) (.c 22 (.c 4 (.a 4 8) (.a 4 7) (.c 6 (.c 2 (.a 2 3) (.a 2 8) (.c 24 (.a 6 8) (.a 12 5) (.a 4 9))) (.a 6 5) (.a 4 0))) (.a 18 1) (.a 16 2))) (.a 11 6) (.c 7 (.a 7 2) (.c 3 (.c 9 (.a 3 5) (.a 7 1) (.a 9 7)) (.a 3 3) (.a 3 10)) (.a 7 8))) (.a 14 1)) (.a 14 2))) (.a 11 2)))
private def c107 : K := (.c 18 (.c 23 (.a 13 4) (.c 7 (.a 7 2) (.a 7 7) (.c 25 (.c 1 (.a 1 11) (.a 1 10) (.c 4 (.c 19 (.a 13 5) (.a 15 3) (.c 9 (.c 0 (.a 0 8) (.c 22 (.a 4 8) (.a 8 6) (.a 16 2)) (.a 0 6)) (.a 9 2) (.a 9 4))) (.a 4 3) (.a 1 2))) (.c 21 (.c 5 (.a 5 7) (.a 5 9) (.c 9 (.c 0 (.a 0 8) (.c 6 (.c 3 (.a 3 2) (.c 20 (.a 6 6) (.a 15 4) (.c 17 (.a 13 3) (.c 11 (.a 9 1) (.a 11 5) (.c 2 (.a 2 7) (.c 24 (.a 18 2) (.a 0 11) (.a 16 3)) (.a 2 8))) (.a 14 2))) (.a 3 1)) (.a 0 5) (.a 5 0)) (.a 0 6)) (.a 9 2) (.a 5 1))) (.a 21 1) (.a 7 6)) (.a 7 8))) (.c 9 (.c 5 (.a 5 3) (.c 2 (.a 2 7) (.a 2 2) (.c 11 (.a 9 1) (.a 5 2) (.c 17 (.a 9 3) (.c 7 (.a 7 2) (.a 7 4) (.c 0 (.a 0 8) (.c 6 (.c 3 (.a 3 2) (.c 20 (.a 6 6) (.c 21 (.c 24 (.a 18 2) (.a 0 11) (.c 4 (.c 19 (.c 1 (.a 1 8) (.a 1 6) (.c 22 (.a 4 8) (.a 8 6) (.a 22 0))) (.a 5 6) (.a 14 4)) (.a 4 7) (.a 4 9))) (.a 3 8) (.a 7 6)) (.a 2 8)) (.a 3 3)) (.a 0 5) (.a 6 4)) (.a 0 6))) (.a 11 5)))) (.a 5 8)) (.a 9 2) (.a 9 6))) (.a 12 2) (.a 14 1))
private def c108 : K := (.c 15 c106 c107 (.a 14 0))
private def c109 : K := (.c 16 (.a 10 2) (.a 8 3) c108)
private def c110 : K := (.c 26 (.a 6 9) (.c 19 (.a 13 2) (.a 12 6) (.c 18 (.c 17 (.a 16 0) (.a 8 8) (.c 11 (.a 6 4) (.c 20 (.a 6 6) (.c 23 (.a 13 4) (.a 20 2) (.c 5 (.c 4 (.a 4 0) (.a 4 7) (.c 7 (.a 5 0) (.c 3 (.c 1 (.a 1 1) (.c 9 (.a 5 3) (.a 7 1) (.a 9 4)) (.a 1 8)) (.a 3 3) (.a 3 6)) (.a 4 2))) (.a 5 2) (.a 5 8))) (.a 14 2)) (.a 11 2))) (.c 24 (.c 15 (.a 6 8) (.a 12 2) (.c 11 (.a 6 4) (.c 5 (.c 4 (.a 4 0) (.a 4 6) (.c 7 (.a 5 0) (.c 2 (.a 2 10) (.a 2 4) (.c 3 (.c 0 (.a 0 2) (.c 1 (.a 1 1) (.c 9 (.a 5 3) (.a 0 8) (.a 9 4)) (.a 1 8)) (.a 0 1)) (.a 3 3) (.a 2 0))) (.a 4 2))) (.a 5 2) (.a 5 4)) (.a 11 3))) (.a 12 5) (.a 14 4)) (.a 10 3))) (.c 20 (.a 6 6) (.c 2 (.c 4 (.a 2 1) (.a 4 7) (.c 9 (.a 2 6) (.c 7 (.c 15 (.c 24 (.a 2 10) (.c 18 (.c 23 (.a 7 7) (.c 1 (.a 1 5) (.a 1 10) (.c 17 (.a 13 1) (.a 17 2) (.c 11 (.a 6 4) (.c 5 (.a 5 0) (.a 5 2) (.c 0 (.c 3 (.a 0 2) (.c 19 (.a 7 5) (.a 3 7) (.a 1 8)) (.a 3 6)) (.a 0 11) (.a 0 4))) (.a 11 2)))) (.c 5 (.a 5 0) (.c 1 (.a 1 5) (.a 1 3) (.c 11 (.a 6 4) (.a 5 2) (.c 17 (.a 13 1) (.c 19 (.a 7 5) (.a 5 6) (.a 1 8)) (.a 11 5)))) (.a 5 8))) (.a 12 5) (.a 10 7)) (.a 4 9)) (.a 9 2) (.a 4 10)) (.a 7 0) (.a 4 2)) (.a 4 4))) (.c 11 (.a 6 4) (.a 2 8) (.c 18 (.c 17 (.a 16 0) (.c 23 (.a 13 4) (.a 17 2) (.c 5 (.c 4 (.a 4 0) (.a 4 7) (.c 7 (.a 5 0) (.a 7 4) (.a 4 2))) (.a 2 2) (.a 5 8))) (.a 11 2)) (.c 19 (.a 13 2) (.a 18 0) (.c 15 (.c 17 (.a 13 1) (.c 24 (.a 6 8) (.a 12 5) (.a 14 4)) (.a 11 2)) (.a 12 2) (.a 11 3))) (.a 10 7))) (.a 2 11)) (.a 14 5)))
private def c111 : K := (.c 18 (.c 9 (.c 0 (.a 0 8) (.a 0 5) (.c 5 (.a 5 3) (.c 2 (.a 2 6) (.a 2 2) (.c 4 (.c 7 (.c 1 (.a 1 5) (.c 11 (.a 4 6) (.a 1 4) (.c 17 (.a 9 3) (.c 19 (.a 7 5) (.a 5 6) (.c 3 (.c 15 (.a 3 5) (.a 1 6) (.a 11 3)) (.a 1 1) (.a 3 7))) (.a 11 2))) (.a 0 0)) (.a 6 0) (.a 0 6)) (.a 4 3) (.a 0 1))) (.a 0 4))) (.a 6 2) (.c 4 (.c 11 (.a 4 6) (.c 19 (.a 13 2) (.c 17 (.a 16 0) (.c 22 (.a 4 8) (.a 12 4) (.c 23 (.a 13 4) (.a 11 5) (.c 5 (.c 3 (.a 3 0) (.a 3 7) (.c 15 (.c 21 (.a 5 7) (.a 17 1) (.a 21 0)) (.a 11 3) (.a 3 5))) (.a 5 6) (.a 5 8)))) (.c 1 (.c 3 (.c 5 (.a 1 1) (.a 5 6) (.c 0 (.c 7 (.a 1 5) (.a 6 0) (.a 5 1)) (.a 0 5) (.a 0 4))) (.a 3 7) (.a 3 6)) (.a 1 4) (.a 1 7))) (.a 9 4)) (.a 9 0)) (.a 4 3) (.a 4 4))) (.a 6 5) (.a 10 3))
private def c112 : K := (.c 6 c110 c111 (.a 6 3))
private def c113 : K := (.c 4 (.c 22 (.a 4 8) (.c 15 (.c 17 (.a 13 1) (.a 12 4) (.c 11 (.a 11 1) (.c 26 (.a 4 10) (.c 18 (.c 24 (.c 2 (.a 2 10) (.a 2 9) (.c 6 (.a 6 8) (.c 9 (.c 0 (.a 0 8) (.a 0 10) (.c 1 (.c 3 (.a 3 5) (.c 5 (.a 5 3) (.a 5 2) (.a 0 4)) (.a 3 6)) (.a 1 4) (.a 0 0))) (.a 6 2) (.a 2 6)) (.a 6 3))) (.a 22 1) (.a 10 6)) (.a 18 3) (.a 10 3)) (.c 2 (.c 0 (.a 0 1) (.a 0 10) (.c 3 (.a 2 0) (.c 5 (.c 6 (.a 2 1) (.c 7 (.c 1 (.a 1 5) (.a 1 4) (.c 9 (.a 5 3) (.a 6 2) (.a 1 7))) (.a 3 3) (.a 0 6)) (.a 6 9)) (.a 5 2) (.a 0 4)) (.a 3 6))) (.a 2 9) (.a 2 11))) (.a 11 2))) (.a 8 6) (.a 14 0)) (.a 10 5)) (.a 4 3) (.a 4 5))
private def c114 : K := (.c 16 c112 (.a 8 3) c113)
private def c115 : K := (.c 10 c109 (.a 8 1) c114)
private def c116 : K := (.c 20 (.c 11 (.a 2 8) (.c 10 (.c 24 (.a 2 10) (.c 0 (.a 0 9) (.a 0 11) (.c 7 (.a 7 2) (.c 15 (.a 10 4) (.a 7 3) (.c 16 (.a 10 2) (.c 6 (.a 6 6) (.a 6 4) (.c 3 (.c 1 (.a 1 0) (.c 4 (.a 2 0) (.a 1 2) (.a 0 3)) (.a 1 6)) (.a 3 3) (.a 0 2))) (.a 0 7))) (.a 0 6))) (.c 16 (.a 10 2) (.c 6 (.a 6 6) (.a 6 4) (.c 7 (.a 7 2) (.c 15 (.a 10 4) (.a 7 3) (.a 6 8)) (.a 6 0))) (.a 8 7))) (.a 10 0) (.c 6 (.a 6 6) (.c 9 (.c 16 (.a 2 6) (.a 6 4) (.c 0 (.c 1 (.a 0 0) (.a 1 4) (.c 4 (.a 0 1) (.c 5 (.a 5 3) (.a 4 0) (.c 18 (.a 0 8) (.a 4 6) (.a 10 3))) (.a 4 5))) (.a 0 5) (.a 0 7))) (.a 6 2) (.a 8 0)) (.a 6 3))) (.a 8 2)) (.c 4 (.c 6 (.a 2 1) (.c 0 (.a 0 1) (.a 0 5) (.c 16 (.c 9 (.a 2 6) (.a 6 2) (.c 10 (.a 4 5) (.c 11 (.c 15 (.a 11 1) (.a 10 4) (.c 3 (.a 2 0) (.c 18 (.a 4 6) (.a 6 5) (.a 0 8)) (.a 3 5))) (.a 10 0) (.a 8 2)) (.a 8 0))) (.a 12 3) (.a 0 7))) (.c 22 (.a 4 8) (.c 24 (.a 2 10) (.a 20 1) (.c 16 (.c 10 (.a 4 5) (.c 0 (.a 0 1) (.a 0 9) (.c 3 (.a 2 0) (.c 11 (.c 15 (.a 11 1) (.a 10 4) (.a 6 8)) (.a 10 0) (.a 8 2)) (.a 0 2))) (.a 6 3)) (.a 12 3) (.a 8 7))) (.a 6 7))) (.a 4 7) (.c 24 (.a 2 10) (.c 0 (.c 16 (.c 9 (.a 2 6) (.c 6 (.c 11 (.a 6 4) (.c 10 (.a 2 3) (.a 10 0) (.c 7 (.c 18 (.c 19 (.a 7 5) (.c 3 (.a 0 2) (.a 3 7) (.c 5 (.a 5 0) (.a 5 6) (.a 3 0))) (.c 1 (.a 1 5) (.c 5 (.a 5 0) (.a 1 3) (.c 3 (.a 0 2) (.c 15 (.c 17 (.a 13 1) (.a 1 7) (.c 21 (.a 15 2) (.a 1 9) (.a 17 1))) (.a 3 5) (.a 5 4)) (.a 3 0))) (.a 1 8))) (.a 12 5) (.a 10 3)) (.a 7 1) (.a 4 2))) (.a 8 2)) (.a 6 2) (.a 4 1)) (.a 4 4)) (.a 16 3) (.c 18 (.c 9 (.a 0 8) (.c 6 (.c 10 (.a 2 7) (.c 11 (.c 15 (.a 11 1) (.a 10 4) (.a 14 0)) (.a 10 0) (.a 8 2)) (.a 4 5)) (.a 6 2) (.a 4 1)) (.a 4 4)) (.a 12 5) (.a 14 1))) (.a 0 11) (.a 0 3)) (.a 4 9))) (.a 8 5))
private def c117 : K := (.c 7 (.c 11 (.c 15 (.a 7 3) (.c 9 (.a 9 1) (.a 9 2) (.c 10 (.a 7 2) (.c 19 (.a 7 5) (.c 1 (.a 1 5) (.a 1 8) (.c 5 (.c 6 (.a 5 0) (.a 2 3) (.c 3 (.a 3 3) (.c 4 (.c 17 (.a 5 5) (.a 3 6) (.a 1 7)) (.a 2 0) (.a 4 4)) (.a 3 2))) (.a 5 6) (.a 1 3))) (.a 9 4)) (.a 8 0))) (.c 1 (.a 1 5) (.c 3 (.a 3 3) (.a 1 0) (.c 9 (.a 9 1) (.c 16 (.c 6 (.a 6 4) (.a 6 2) (.c 0 (.c 10 (.a 10 2) (.c 19 (.a 7 5) (.a 1 8) (.c 17 (.c 5 (.a 5 5) (.a 1 3) (.c 18 (.a 16 0) (.a 2 7) (.c 21 (.a 11 4) (.c 22 (.a 0 10) (.a 2 9) (.a 6 7)) (.a 15 2)))) (.a 1 7) (.a 15 1))) (.a 6 3)) (.a 0 0) (.a 0 2))) (.a 2 6) (.a 14 0)) (.a 3 5))) (.a 1 6))) (.c 10 (.a 7 2) (.a 10 0) (.c 20 (.c 6 (.a 6 6) (.c 1 (.a 1 5) (.a 1 4) (.c 9 (.c 18 (.c 0 (.a 0 8) (.a 0 5) (.c 4 (.c 5 (.a 5 3) (.c 16 (.a 16 1) (.a 6 4) (.a 0 7)) (.a 0 4)) (.a 2 1) (.a 0 3))) (.a 6 5) (.a 10 3)) (.a 6 2) (.a 8 0))) (.a 6 3)) (.a 2 8) (.a 8 5))) (.a 8 2)) (.a 2 4) (.c 9 (.c 11 (.a 9 1) (.c 20 (.c 6 (.a 6 6) (.c 0 (.c 10 (.a 0 9) (.a 2 3) (.c 4 (.c 18 (.a 0 8) (.a 6 5) (.a 10 3)) (.a 2 1) (.a 4 2))) (.a 0 5) (.a 0 6)) (.a 6 0)) (.a 2 8) (.a 8 5)) (.a 8 2)) (.c 6 (.c 20 (.a 6 6) (.c 11 (.c 15 (.a 11 1) (.a 9 2) (.c 1 (.a 1 4) (.c 0 (.c 3 (.a 0 2) (.a 1 0) (.c 5 (.c 4 (.a 4 0) (.a 4 7) (.c 10 (.a 0 4) (.c 16 (.a 6 4) (.a 2 6) (.a 14 0)) (.a 4 2))) (.a 1 3) (.a 3 1))) (.a 0 0) (.a 0 6)) (.a 1 6))) (.a 2 8) (.a 8 2)) (.a 8 5)) (.a 6 2) (.a 6 0)) (.a 7 0)))
private def c118 : K := (.c 2 c116 c117 (.a 2 5))

private def cert23 : K := (.b 2 (.b 0 (.a 0 1) (.b 3 (.a 2 0) (.b 6 (.a 2 1) (.a 0 2)))) (.b 5 (.b 3 (.a 3 0) (.b 1 (.b 6 (.a 4 0) (.b 0 (.b 7 (.a 1 2) (.b 8 (.a 0 3) (.a 6 0))) (.a 0 2))) (.a 1 0))) (.b 8 (.b 0 (.a 0 3) (.b 1 (.b 6 (.a 4 1) (.b 3 (.b 7 (.a 1 2) (.a 5 0)) (.a 0 2))) (.a 0 0))) (.a 2 2))))
private def cert24a : K := (.b 15 c5 c15)
private def cert24b : K := (.b 14 c18 c19)
private def cert33a : K := (.c 11 (.a 11 0) c37 c58)
private def cert33b : K := (.c 10 c77 (.a 10 1) c96)
private def cert33c : K := (.c 8 c105 c115 c118)

private lemma ok_23 : checkCert 2 3 9 (initTree [(4, 0)]) cert23 = true := by decide

private lemma ok_24a : checkCert 2 4 35 (initTree [(17, 0), (16, 0)]) cert24a = true := by decide

private lemma ok_24b : checkCert 2 4 35 (initTree [(17, 0), (16, 1), (18, 1)]) cert24b = true := by decide

private lemma ok_33a : checkCert 3 3 27 (initTree [(13, 0), (12, 0), (14, 1)]) cert33a = true := by decide

private lemma ok_33b : checkCert 3 3 27 (initTree [(13, 0), (12, 1), (14, 1)]) cert33b = true := by decide

private lemma ok_33c : checkCert 3 3 27 (initTree [(13, 0), (12, 1), (14, 2)]) cert33c = true := by decide

/-! ### Section 6: Upper bounds via symmetry breaking + certificate soundness -/

private lemma vdW_2_3_9 : vdWForall 2 3 9 := by
  intro color
  have hmain : ∀ col : Fin 9 → Fin 2, (col ⟨4, by omega⟩).val = 0 → HasAP 2 3 9 col := by
    intro col h4
    have hmat : Matches 2 9 col (initTree [(4, 0)]) :=
      matches_setD (by omega) (by omega) (matches_mkEmpty col) h4
    exact checkCert_sound (by omega) (by omega) cert23 _ hmat ok_23
  by_cases h4 : (color ⟨4, by omega⟩).val = 0
  · exact hmain color h4
  · refine hasAP_of_perm (Equiv.swap (0 : Fin 2) 1) (hmain _ ?_)
    have hlt := (color ⟨4, by omega⟩).isLt
    have h1 : color ⟨4, by omega⟩ = 1 := Fin.ext (by omega)
    rw [h1]; decide

private lemma vdW_2_4_35 : vdWForall 2 4 35 := by
  intro color
  have hnorm : ∀ col : Fin 35 → Fin 2, (col ⟨17, by omega⟩).val = 0 → HasAP 2 4 35 col := by
    intro col h17
    have hcaseA : ∀ c : Fin 35 → Fin 2,
        (c ⟨17, by omega⟩).val = 0 → (c ⟨16, by omega⟩).val = 0 → HasAP 2 4 35 c := by
      intro c hc17 hc16
      have hmat : Matches 2 35 c (initTree [(17, 0), (16, 0)]) :=
        matches_setD (by omega) (by omega)
          (matches_setD (by omega) (by omega) (matches_mkEmpty c) hc17) hc16
      exact checkCert_sound (by omega) (by omega) cert24a _ hmat ok_24a
    by_cases h16 : (col ⟨16, by omega⟩).val = 0
    · exact hcaseA col h17 h16
    · have h16_1 : (col ⟨16, by omega⟩).val = 1 := by
        have := (col ⟨16, by omega⟩).isLt; omega
      by_cases h18 : (col ⟨18, by omega⟩).val = 0
      · exact hasAP_of_rev (by omega) (hcaseA (fun i => col ⟨34 - i.val, by omega⟩) h17 h18)
      · have h18_1 : (col ⟨18, by omega⟩).val = 1 := by
          have := (col ⟨18, by omega⟩).isLt; omega
        have hmat : Matches 2 35 col (initTree [(17, 0), (16, 1), (18, 1)]) :=
          matches_setD (by omega) (by omega)
            (matches_setD (by omega) (by omega)
              (matches_setD (by omega) (by omega) (matches_mkEmpty col) h17) h16_1) h18_1
        exact checkCert_sound (by omega) (by omega) cert24b _ hmat ok_24b
  by_cases h17 : (color ⟨17, by omega⟩).val = 0
  · exact hnorm color h17
  · refine hasAP_of_perm (Equiv.swap (0 : Fin 2) 1) (hnorm _ ?_)
    have hlt := (color ⟨17, by omega⟩).isLt
    have h1 : color ⟨17, by omega⟩ = 1 := Fin.ext (by omega)
    rw [h1]; decide

private lemma vdW_3_3_27 : vdWForall 3 3 27 := by
  intro color
  have hcaseA : ∀ c : Fin 27 → Fin 3,
      (c ⟨13, by omega⟩).val = 0 → (c ⟨12, by omega⟩).val = 0 → (c ⟨14, by omega⟩).val = 1 →
      HasAP 3 3 27 c := by
    intro c h13 h12 h14
    have hmat : Matches 3 27 c (initTree [(13, 0), (12, 0), (14, 1)]) :=
      matches_setD (by omega) (by omega)
        (matches_setD (by omega) (by omega)
          (matches_setD (by omega) (by omega) (matches_mkEmpty c) h13) h12) h14
    exact checkCert_sound (by omega) (by omega) cert33a _ hmat ok_33a
  have hcaseB : ∀ c : Fin 27 → Fin 3,
      (c ⟨13, by omega⟩).val = 0 → (c ⟨12, by omega⟩).val = 1 → (c ⟨14, by omega⟩).val = 1 →
      HasAP 3 3 27 c := by
    intro c h13 h12 h14
    have hmat : Matches 3 27 c (initTree [(13, 0), (12, 1), (14, 1)]) :=
      matches_setD (by omega) (by omega)
        (matches_setD (by omega) (by omega)
          (matches_setD (by omega) (by omega) (matches_mkEmpty c) h13) h12) h14
    exact checkCert_sound (by omega) (by omega) cert33b _ hmat ok_33b
  have hcaseC : ∀ c : Fin 27 → Fin 3,
      (c ⟨13, by omega⟩).val = 0 → (c ⟨12, by omega⟩).val = 1 → (c ⟨14, by omega⟩).val = 2 →
      HasAP 3 3 27 c := by
    intro c h13 h12 h14
    have hmat : Matches 3 27 c (initTree [(13, 0), (12, 1), (14, 2)]) :=
      matches_setD (by omega) (by omega)
        (matches_setD (by omega) (by omega)
          (matches_setD (by omega) (by omega) (matches_mkEmpty c) h13) h12) h14
    exact checkCert_sound (by omega) (by omega) cert33c _ hmat ok_33c
  have h00 : ∀ c : Fin 27 → Fin 3,
      (c ⟨13, by omega⟩).val = 0 → (c ⟨12, by omega⟩).val = 0 → HasAP 3 3 27 c := by
    intro c h13 h12
    have h14lt := (c ⟨14, by omega⟩).isLt
    by_cases h14_0 : (c ⟨14, by omega⟩).val = 0
    · refine ⟨0, ⟨12, by omega⟩, ⟨0, by omega⟩, by norm_num, ?_⟩
      intro i
      fin_cases i
      · exact Fin.ext h12
      · exact Fin.ext h13
      · exact Fin.ext h14_0
    · by_cases h14_1 : (c ⟨14, by omega⟩).val = 1
      · exact hcaseA c h13 h12 h14_1
      · have h14_2 : c ⟨14, by omega⟩ = 2 := Fin.ext (by omega)
        have h13_0 : c ⟨13, by omega⟩ = 0 := Fin.ext h13
        have h12_0 : c ⟨12, by omega⟩ = 0 := Fin.ext h12
        refine hasAP_of_perm (Equiv.swap (1 : Fin 3) 2) (hcaseA _ ?_ ?_ ?_)
        · rw [h13_0]; decide
        · rw [h12_0]; decide
        · rw [h14_2]; decide
  have hnorm : ∀ c : Fin 27 → Fin 3, (c ⟨13, by omega⟩).val = 0 → HasAP 3 3 27 c := by
    intro c h13
    have h12lt := (c ⟨12, by omega⟩).isLt
    by_cases h12_0 : (c ⟨12, by omega⟩).val = 0
    · exact h00 c h13 h12_0
    · have h01 : ∀ d : Fin 27 → Fin 3,
          (d ⟨13, by omega⟩).val = 0 → (d ⟨12, by omega⟩).val = 1 → HasAP 3 3 27 d := by
        intro d hd13 hd12
        have h14lt := (d ⟨14, by omega⟩).isLt
        by_cases h14_0 : (d ⟨14, by omega⟩).val = 0
        · exact hasAP_of_rev (by omega) (h00 (fun i => d ⟨26 - i.val, by omega⟩) hd13 h14_0)
        · by_cases h14_1 : (d ⟨14, by omega⟩).val = 1
          · exact hcaseB d hd13 hd12 h14_1
          · exact hcaseC d hd13 hd12 (by omega)
      by_cases h12_1 : (c ⟨12, by omega⟩).val = 1
      · exact h01 c h13 h12_1
      · have h12_2 : c ⟨12, by omega⟩ = 2 := Fin.ext (by omega)
        have h13_0 : c ⟨13, by omega⟩ = 0 := Fin.ext h13
        refine hasAP_of_perm (Equiv.swap (1 : Fin 3) 2) (h01 _ ?_ ?_)
        · rw [h13_0]; decide
        · rw [h12_2]; decide
  have h13lt := (color ⟨13, by omega⟩).isLt
  by_cases h13_0 : (color ⟨13, by omega⟩).val = 0
  · exact hnorm color h13_0
  · by_cases h13_1 : (color ⟨13, by omega⟩).val = 1
    · refine hasAP_of_perm (Equiv.swap (0 : Fin 3) 1) (hnorm _ ?_)
      have h1 : color ⟨13, by omega⟩ = 1 := Fin.ext h13_1
      rw [h1]; decide
    · refine hasAP_of_perm (Equiv.swap (0 : Fin 3) 2) (hnorm _ ?_)
      have h2 : color ⟨13, by omega⟩ = 2 := Fin.ext (by omega)
      rw [h2]; decide

end WpVdW

theorem oma_root_main_wp_values_of_the_van_der_waerden_numbers : type_of% @OMA.S_wp_values_of_the_van_der_waerden_numbers.main :=
  ⟨WpVdW.W_eq_of_bounds WpVdW.vdW_2_3_9 WpVdW.not_vdW_2_3_8 (by omega),
   WpVdW.W_eq_of_bounds WpVdW.vdW_2_4_35 WpVdW.not_vdW_2_4_34 (by omega),
   WpVdW.W_eq_of_bounds WpVdW.vdW_3_3_27 WpVdW.not_vdW_3_3_26 (by omega)⟩

theorem OMA.solution : OMA.R_wp_values_of_the_van_der_waerden_numbers_R1.H2 :=
  oma_root_main_wp_values_of_the_van_der_waerden_numbers.2.1
