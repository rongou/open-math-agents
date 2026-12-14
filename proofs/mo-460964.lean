import OMAStatements.S_mo_460964
import Mathlib

/-!
The first child of the root is the subtree of even labels. Its opening and
closing events occupy twice as many places as there are even labels. Thus
the first half of the word contains the root opening and every even opening.
An arbitrary swap can correct at most one opening in the wrong half.
-/

namespace OMA.Tree460964

open OMA.S_mo_460964 Finset

def InMiddle {n : ℕ} (e : Event n) : Prop :=
  (e.1.val = 0 ∧ e.2 = false) ∨
    (e.1.val % 2 = 1 ∧ ¬ (n % 2 = 0 ∧ e.1.val = 1 ∧ e.2 = true))

-- For labels at least 3, a leading 2 is followed by another prime, at most n.
private lemma key_lt_cutoff_of_label_ge_three (i n s : ℕ) (hi : i + 3 ≤ n) :
    (i + 3).primeFactorsList ++ [s] < [2, n + 2 + n % 2] ↔ 2 ∣ i + 3 := by
  rw [Nat.primeFactorsList_add_two (i + 1), List.cons_append]
  by_cases hd : 2 ∣ i + 3
  · rw [(Nat.minFac_eq_two_iff _).2 hd]
    have hq : 1 < (i + 3) / 2 := by omega
    cases hs : ((i + 3) / 2).primeFactorsList with
    | nil => exact False.elim (((Nat.primeFactorsList_ne_nil _).mpr hq) hs)
    | cons p ps =>
      have hp : p ≤ (i + 3) / 2 := Nat.le_of_mem_primeFactorsList (by rw [hs]; simp)
      exact iff_of_true (List.Lex.cons (List.Lex.rel (by omega))) hd
  · have hle := (Nat.minFac_prime (show i + 3 ≠ 1 by omega)).two_le
    have hne := mt (Nat.minFac_eq_two_iff _).mp hd
    simp [List.cons_lt_cons_iff, show ¬ (i + 3).minFac < 2 by omega, hne, hd]

-- The cutoff equals the closing key of label 2 for even n. For odd n its
-- second entry increases by one, so that closing event lies below it too.
private lemma inMiddle_iff_key_lt_cutoff {n : ℕ} (e : Event n) :
    InMiddle e ↔ key e < [2, n + 2 + n % 2] := by
  rcases e with ⟨⟨i, hi⟩, b⟩
  change ((i = 0 ∧ b = false) ∨ (i % 2 = 1 ∧ ¬ (n % 2 = 0 ∧ i = 1 ∧ b = true))) ↔
    (i + 1).primeFactorsList ++ [if b then n + 2 else 0] < [2, n + 2 + n % 2]
  rcases i with _ | _ | i
  · cases b <;> simp [List.cons_lt_cons_iff]
    omega
  · cases b <;> simp [List.cons_lt_cons_iff]
    omega
  · rw [key_lt_cutoff_of_label_ge_three i n _ (by omega)]
    omega

lemma middle_lt {n : ℕ} {e f : Event n} (he : InMiddle e) (hf : ¬ InMiddle f) :
    key e < key f :=
  lt_of_lt_of_le ((inMiddle_iff_key_lt_cutoff e).mp he)
    (le_of_not_gt (fun h => hf ((inMiddle_iff_key_lt_cutoff f).mpr h)))

private theorem swaps_lower_bound {α : Type*} [DecidableEq α] {s t : Finset α} {k : ℕ}
    (h : Swaps t k s) : (s \ t).card ≤ k := by
  induction h with
  | done => simp
  | @move k s x y hx hy rest ih =>
    -- Every old mismatch except possibly x survives the move.
    have hsub : s \ t ⊆ insert x (insert y (s.erase x) \ t) := by
      intro z hz
      obtain ⟨hzs, hzt⟩ := Finset.mem_sdiff.mp hz
      by_cases hzx : z = x
      · exact Finset.mem_insert.mpr (Or.inl hzx)
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzs⟩), hzt⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih))

private theorem swaps_attained {α : Type*} [DecidableEq α] (s t : Finset α)
    (hcard : s.card = t.card) : Swaps t (s \ t).card s := by
  generalize hd : (s \ t).card = d
  induction d generalizing s with
  | zero =>
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
    obtain rfl := Finset.eq_of_subset_of_card_le hsub hcard.ge
    exact Swaps.done
  | succ d ih =>
    have hpos : 0 < (s \ t).card := hd ▸ Nat.succ_pos d
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (hpos.trans_eq (Finset.card_sdiff_comm hcard))
    obtain ⟨hxs, _⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyt, hys⟩ := Finset.mem_sdiff.mp hy
    apply Swaps.move x y hxs hys
    apply ih
    · have hye : y ∉ s.erase x := fun h => hys (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hye, Finset.card_erase_add_one hxs, hcard]
    · rw [Finset.insert_sdiff_of_mem _ hyt, Finset.erase_sdiff_comm]
      exact Nat.succ.inj ((Finset.card_erase_add_one hx).trans hd)

/-- The minimum number of swaps is the number of occupied positions outside the target. -/
theorem swap_distance {α : Type*} [DecidableEq α] (s t : Finset α)
    (hcard : s.card = t.card) :
    sInf {k : ℕ | Swaps t k s} = (s \ t).card := by
  exact IsLeast.csInf_eq ⟨swaps_attained s t hcard, fun _ hk => swaps_lower_bound hk⟩

def evenLabels (n : ℕ) : Finset (Fin n) := univ.filter fun v => v.val % 2 = 1

theorem card_evenLabels (n : ℕ) : (evenLabels n).card = n / 2 := by
  rw [← Finset.card_range (n / 2)]
  apply Finset.card_bij (fun (v : Fin n) _ => v.val / 2)
  · intro v hv
    have := (Finset.mem_filter.mp hv).2
    exact Finset.mem_range.mpr (by omega)
  · intro v hv w hw h
    have := (Finset.mem_filter.mp hv).2
    have := (Finset.mem_filter.mp hw).2
    apply Fin.ext
    change v.val / 2 = w.val / 2 at h
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    let v : Fin n := ⟨2 * j + 1, by omega⟩
    refine ⟨v, ?_, ?_⟩
    · simp [evenLabels, v]
    · dsimp [v]
      omega

def closedEven (n : ℕ) : Finset (Fin n) :=
  (evenLabels n).filter fun v => ¬ (n % 2 = 0 ∧ v.val = 1)

theorem card_closedEven {n : ℕ} (hn : 0 < n) :
    (closedEven n).card = if n % 2 = 0 then n / 2 - 1 else n / 2 := by
  split_ifs with h
  · let v : Fin n := ⟨1, by omega⟩
    have eqv : closedEven n = (evenLabels n).erase v := by
      ext x
      simp only [closedEven, Finset.mem_filter, Finset.mem_erase, h, true_and]
      have : x = v ↔ x.val = 1 := Fin.ext_iff
      tauto
    have mem : v ∈ evenLabels n := by simp [evenLabels, v]
    rw [eqv, Finset.card_erase_of_mem mem, card_evenLabels]
  · simpa [closedEven, h] using card_evenLabels n

def opens {n : ℕ} (hn : 0 < n) : Finset (Event n) :=
  (insert (⟨0, hn⟩ : Fin n) (evenLabels n)) ×ˢ {false}

def midpoint {n : ℕ} (hn : 0 < n) : Finset (Event n) :=
  opens hn ∪ (closedEven n ×ˢ {true})

theorem mem_midpoint {n : ℕ} (hn : 0 < n) (e : Event n) :
    e ∈ midpoint hn ↔ InMiddle e := by
  obtain ⟨v, b⟩ := e
  cases b <;> simp [midpoint, opens, closedEven, evenLabels, InMiddle, Fin.ext_iff]

theorem card_opens {n : ℕ} (hn : 0 < n) : (opens hn).card = n / 2 + 1 := by
  have hr : (⟨0, hn⟩ : Fin n) ∉ evenLabels n := by simp [evenLabels]
  rw [opens, Finset.card_product, Finset.card_insert_of_notMem hr, Finset.card_singleton,
    Nat.mul_one, card_evenLabels]

theorem card_midpoint {n : ℕ} (hn : 0 < n) : (midpoint hn).card = n := by
  have disj : Disjoint (opens hn) (closedEven n ×ˢ {true}) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,b⟩ h₁ h₂
    have hb := (Finset.mem_product.mp h₁).2
    have hb' := (Finset.mem_product.mp h₂).2
    simp only [Finset.mem_singleton] at hb hb'
    simp_all
  rw [midpoint, Finset.card_union_of_disjoint disj, card_opens, Finset.card_product,
    Finset.card_singleton, Nat.mul_one, card_closedEven hn]
  split_ifs <;> omega

theorem early_eq_midpoint {n : ℕ} (hn : 0 < n) : early n = midpoint hn := by
  classical
  ext e
  unfold early
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, rank]
  let s := univ.filter (fun f : Event n => key f < key e)
  change s.card < n ↔ e ∈ midpoint hn
  by_cases he : e ∈ midpoint hn
  · have sub : s ⊆ midpoint hn := by
      intro f hf
      by_contra h
      exact (not_lt_of_gt (middle_lt ((mem_midpoint hn e).mp he)
        (fun hm => h ((mem_midpoint hn f).mpr hm)))) ((Finset.mem_filter.mp hf).2)
    have strict := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
      ⟨e, he, fun h => (lt_irrefl (key e)) ((Finset.mem_filter.mp h).2)⟩)
    simp_all [card_midpoint]
  · have sub : midpoint hn ⊆ s := by
      intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, middle_lt ((mem_midpoint hn f).mp hf)
        (fun hm => he ((mem_midpoint hn e).mpr hm))⟩
    have := Finset.card_le_card sub
    simp_all [card_midpoint]

theorem separation_exact {n : ℕ} (hn : 0 < n) : separation n = n / 2 + 1 := by
  classical
  have hones : ones n = (univ : Finset (Fin n)) ×ˢ {false} := by
    ext ⟨v,b⟩
    cases b <;> simp [ones]
  have same : (ones n).card = ((early n)ᶜ).card := by
    rw [hones, early_eq_midpoint hn, Finset.card_compl, card_midpoint, Finset.card_product]
    simp [Event]
    omega
  have diff : ones n \ (early n)ᶜ = opens hn := by
    rw [early_eq_midpoint hn]
    ext e
    obtain ⟨v,b⟩ := e
    cases b <;> simp [ones, midpoint, opens, closedEven] <;> tauto
  rw [separation, swap_distance (ones n) (early n)ᶜ same, diff, card_opens]

end OMA.Tree460964

open OMA.S_mo_460964

theorem OMA.solution : type_of% @OMA.S_mo_460964.main := by
  have hexact (n : ℕ) (hn : 0 < n) : separation n = n / 2 + 1 :=
    OMA.Tree460964.separation_exact hn
  have bounds (n : ℕ) (hn : 0 < n) :
      3 * n ≤ scaledError n + 2 ∧ scaledError n ≤ 3 * n := by
    rw [scaledError, hexact n hn]
    omega
  have count_eq (N k : ℕ) (hk : k ≤ N) : countBelow N k = k := by
    have hfilter : (Finset.range N).filter (fun j => scaledError (j + 1) ≤ 3 * k) =
        Finset.range k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      obtain ⟨hl, hu⟩ := bounds (j + 1) (by omega)
      omega
    simp only [countBelow, hfilter, Finset.card_range]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rcases n with _ | n
    · simp [scaledError]
    cases n with
    | zero => norm_num [scaledError, hexact 1 (by decide), Nat.log_one_right]
    | succ m =>
      obtain ⟨hl, hu⟩ := bounds (m + 2) (by omega)
      have hlog : 0 < Nat.log 2 (m + 2) := Nat.log_pos (by decide) (by omega)
      have hslack : 2 ≤ 1 + Nat.log 2 (m + 2) := by omega
      exact ⟨hl.trans (Nat.add_le_add_left hslack _), hu⟩
  · intro N k hk
    rw [count_eq N k hk]
    omega
  · intro ε hε
    apply Filter.Eventually.of_forall
    intro N k hk
    simpa only [count_eq N k hk, sub_self, abs_zero] using hε
