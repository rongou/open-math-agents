-- Credit: @MBimrose
import OMAReductions.R_arxiv_1809_04421_R1

-- H1: the fueled split recurrence characterizes fertility.
-- Stack-sort maximum decomposition and permutation invariance are proved
-- directly for the `popUntil` machine of the target; the remaining
-- development identifies the recurrence with the list preimage count and
-- transports it to permutations of `Fin n`.

open OMA.S_arxiv_1809_04421

namespace OMA.S_arxiv_1809_04421

/-- Every entry left on the stack by `popUntil x` was already on the stack. -/
lemma popUntil_mem_snd {x t : ℕ} {st : List ℕ} (ht : t ∈ (popUntil x st).2) : t ∈ st := by
  induction st with
  | nil => simp [popUntil] at ht
  | cons u us ih =>
    rw [popUntil] at ht
    split_ifs at ht with h
    · exact ht
    · exact List.mem_cons_of_mem _ (ih ht)

/-- If every stack entry is smaller than `x`, pushing `x` pops the whole stack,
in stack order, and leaves the stack empty. -/
lemma popUntil_all_lt {x : ℕ} {st : List ℕ} (h : ∀ t ∈ st, t < x) :
    popUntil x st = (st, []) := by
  induction st with
  | nil => simp [popUntil]
  | cons t ts ih =>
    have ht : ¬ (x < t) := Nat.not_lt.mpr (h t (List.mem_cons_self ..)).le
    have hts : ∀ y ∈ ts, y < x := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [popUntil, ht, ih hts]

/-- An element `m` sitting at the bottom of the stack is never touched by
popping entries below `m`. -/
lemma popUntil_append_gt {x m : ℕ} {st : List ℕ} (hxm : x < m) :
    popUntil x (st ++ [m]) = ((popUntil x st).1, (popUntil x st).2 ++ [m]) := by
  induction st with
  | nil => simp [popUntil, hxm]
  | cons t ts ih =>
    simp only [List.cons_append, popUntil]
    split_ifs with ht
    · simp
    · simp [ih]

/-- A maximum sitting at the bottom of the stack nothing changes: sorting `R`
with `m` at the bottom of the stack is sorting `R` with the original stack,
followed by `m`. -/
lemma stackSort_append_gt {R st : List ℕ} {m : ℕ} (hR : ∀ x ∈ R, x < m) :
    stackSort R (st ++ [m]) = stackSort R st ++ [m] := by
  induction R generalizing st with
  | nil => simp [stackSort]
  | cons x xs ih =>
    have hxm : x < m := hR x (by simp)
    have hxs : ∀ y ∈ xs, y < m := fun y hy => hR y (by simp [hy])
    simp only [stackSort, popUntil_append_gt hxm]
    rw [← List.cons_append, ih hxs, List.append_assoc]

/-- `popUntil` only moves entries around: the popped prefix followed by the
remaining stack is a permutation of the original stack. -/
lemma popUntil_perm (x : ℕ) (st : List ℕ) :
    ((popUntil x st).1 ++ (popUntil x st).2).Perm st := by
  induction st with
  | nil => simp [popUntil]
  | cons t ts ih =>
    rw [popUntil]
    split_ifs with h
    · exact List.Perm.refl _
    · simpa using ih.cons t

/-- Stack-sorting only permutes the data: sorting `w` from the stack `st`
returns a permutation of `w ++ st`.  In particular `stackSort w []` is a
permutation of `w` (see `stackSort_perm_of_nodup`). -/
lemma stackSort_perm (w st : List ℕ) : (stackSort w st).Perm (w ++ st) := by
  induction w generalizing st with
  | nil => simp [stackSort]
  | cons x xs ih =>
    simp only [stackSort]
    have h1 := ih (x :: (popUntil x st).2)
    have h2 : ((popUntil x st).1 ++ stackSort xs (x :: (popUntil x st).2)).Perm
        ((popUntil x st).1 ++ (xs ++ x :: (popUntil x st).2)) :=
      List.Perm.append_left _ h1
    refine h2.trans ?_
    have h3 : ((popUntil x st).1 ++ (xs ++ x :: (popUntil x st).2)).Perm
        (x :: xs ++ ((popUntil x st).1 ++ (popUntil x st).2)) := by
      have ha : ((popUntil x st).1 ++ (xs ++ x :: (popUntil x st).2)).Perm
          (xs ++ ((popUntil x st).1 ++ x :: (popUntil x st).2)) :=
        List.perm_append_comm_assoc _ _ _
      have hb : ((popUntil x st).1 ++ x :: (popUntil x st).2).Perm
          (x :: ((popUntil x st).1 ++ (popUntil x st).2)) := List.perm_middle
      exact (ha.trans (List.Perm.append_left xs hb)).trans List.perm_middle
    exact h3.trans (List.Perm.append_left (x :: xs) (popUntil_perm x st))

/-- `stackSort xs []` is a permutation of `xs`. -/
theorem stackSort_perm_of_nodup (xs : List ℕ) (_h : xs.Nodup) :
    (stackSort xs []).Perm xs := by
  simpa using stackSort_perm xs []

/-- Splitting the stack-sorting map at a maximum, with an arbitrary initial
stack: if `m` is larger than every entry of `L`, of `R` and of `st`, then
sorting `L ++ [m] ++ R` from `st` first flushes `st` and `L`, then sorts `R`
from scratch, and finally outputs `m`. -/
lemma stackSort_split {L R st : List ℕ} {m : ℕ}
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) (hst : ∀ t ∈ st, t < m) :
    stackSort (L ++ m :: R) st = stackSort L st ++ stackSort R [] ++ [m] := by
  induction L generalizing st with
  | nil =>
    simp only [List.nil_append, stackSort, popUntil_all_lt hst]
    have h1 := stackSort_append_gt (st := []) hR
    simpa using h1
  | cons x xs ih =>
    have hxm : x < m := hL x (by simp)
    have hxs : ∀ y ∈ xs, y < m := fun y hy => hL y (by simp [hy])
    have hst' : ∀ t ∈ x :: (popUntil x st).2, t < m := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hxm
      · exact hst t (popUntil_mem_snd ht')
    simp only [List.cons_append, stackSort]
    rw [ih hxs hst']
    simp only [List.append_assoc]

/-- **H1 maximum decomposition.**  If `x` exceeds every entry of `α` and of
`β`, then stack-sorting `α ++ [x] ++ β` gives the stack-sorting of `α`, then
that of `β`, and then `x`. -/
theorem stackSort_append_max (α β : List ℕ) (x : ℕ)
    (hα : ∀ y ∈ α, y < x) (hβ : ∀ y ∈ β, y < x) :
    stackSort (α ++ x :: β) [] = stackSort α [] ++ stackSort β [] ++ [x] :=
  stackSort_split hα hβ (fun _ h => absurd h (List.not_mem_nil))

/-- Alias matching the H1 assembly's working statement: splitting at a strict
maximum, from the empty stack. -/
theorem stackSort_split_max {m : ℕ} (L R : List ℕ)
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    stackSort (L ++ m :: R) [] = stackSort L [] ++ stackSort R [] ++ [m] :=
  stackSort_append_max L R m hL hR

end OMA.S_arxiv_1809_04421

namespace H1Work

def westFertility (xs : List ℕ) : ℕ :=
  if h : xs = [] then 1
  else
    let body := xs.dropLast
    let m := xs.getLast h
    if body.all (fun z => decide (z < m)) then
      ((List.range (body.length + 1)).attach.map fun ⟨i, _⟩ =>
        have _ : (body.take i).length < xs.length := by
          rw [List.length_take]
          simp only [body, List.length_dropLast]
          have := List.length_pos_of_ne_nil h
          omega
        have _ : (body.drop i).length < xs.length := by
          rw [List.length_drop]
          simp only [body, List.length_dropLast]
          have := List.length_pos_of_ne_nil h
          omega
        westFertility (body.take i) * westFertility (body.drop i)).sum
    else 0
termination_by xs.length

theorem westFertility_nil : westFertility [] = 1 := by
  rw [westFertility, dif_pos rfl]

private theorem list_range_map_sum_nat (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

theorem westFertility_snoc_of_lt (body : List ℕ) (m : ℕ) (hlt : ∀ z ∈ body, z < m) :
    westFertility (body ++ [m]) =
      ∑ i ∈ Finset.range (body.length + 1), westFertility (body.take i) * westFertility (body.drop i) := by
  have hne : body ++ [m] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  rw [westFertility, dif_neg hne]
  dsimp only
  have hall : ((body ++ [m]).dropLast.all fun z => decide (z < (body ++ [m]).getLast hne)) = true := by
    simp only [List.dropLast_concat, List.getLast_concat]
    exact List.all_eq_true.mpr fun z hz => decide_eq_true (hlt z hz)
  rw [if_pos hall]
  have hmap : ∀ (l : List ℕ) (f : ℕ → ℕ), (l.attach.map fun x => f x.val) = l.map f := by
    intro l f; simp
  rw [hmap _ (fun i => westFertility ((body ++ [m]).dropLast.take i) * westFertility ((body ++ [m]).dropLast.drop i))]
  simp only [List.dropLast_concat]
  exact list_range_map_sum_nat (fun i => westFertility (body.take i) * westFertility (body.drop i))
    (body.length + 1)

theorem westFertility_snoc_of_not_lt (body : List ℕ) (m : ℕ) (hnlt : ¬ ∀ z ∈ body, z < m) :
    westFertility (body ++ [m]) = 0 := by
  have hne : body ++ [m] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  rw [westFertility, dif_neg hne]
  dsimp only
  simp only [List.dropLast_concat, List.getLast_concat]
  have hall : ¬ (body.all fun z => decide (z < m)) = true := by
    intro h
    apply hnlt
    intro z hz
    exact of_decide_eq_true (List.all_eq_true.mp h z hz)
  rw [if_neg hall]

theorem westFertility_single (x : ℕ) : westFertility [x] = 1 := by
  have h := westFertility_snoc_of_lt [] x (by intro _ hz; nomatch hz)
  simpa [westFertility_nil] using h

namespace LassalleCombBridge

private lemma append_cons_inj_of_not_mem {m : ℕ} :
    ∀ {L₁ R₁ L₂ R₂ : List ℕ}, m ∉ L₁ → m ∉ L₂ →
      L₁ ++ m :: R₁ = L₂ ++ m :: R₂ → L₁ = L₂ ∧ R₁ = R₂
  | [], R₁, [], R₂, _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.2⟩
  | [], _, y :: ys, _, _, hm₂, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hm₂
  | x :: xs, _, [], _, hm₁, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd (h.1.symm ▸ List.mem_cons_self) hm₁
  | x :: xs, R₁, y :: ys, R₂, hm₁, hm₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨rfl, rfl⟩ := append_cons_inj_of_not_mem
      (fun hm => hm₁ (List.mem_cons_of_mem _ hm))
      (fun hm => hm₂ (List.mem_cons_of_mem _ hm)) hrest
    exact ⟨rfl, rfl⟩

private lemma exists_max_of_ne_nil :
    ∀ (xs : List ℕ), xs ≠ [] → ∃ M ∈ xs, ∀ z ∈ xs, z ≤ M
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun z hz => by simp at hz; omega⟩
  | x :: y :: ys, _ => by
    obtain ⟨M, hM_mem, hM_ge⟩ := exists_max_of_ne_nil (y :: ys) (List.cons_ne_nil _ _)
    by_cases hx : M ≤ x
    · exact ⟨x, List.mem_cons_self, fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_rfl
        · exact le_trans (hM_ge z hz') hx⟩
    · exact ⟨M, List.mem_cons_of_mem _ hM_mem, fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact hM_ge z hz'⟩

private lemma stackSort_eq_snoc_imp_lt {σ body : List ℕ} {m : ℕ}
    (hnd : (body ++ [m]).Nodup) (hperm : σ.Perm (body ++ [m]))
    (hsort : stackSort σ [] = body ++ [m]) : ∀ z ∈ body, z < m := by
  have hne_bm : body ++ [m] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hσ_ne : σ ≠ [] := by
    intro h0; subst h0; exact hne_bm hperm.symm.eq_nil
  have hσ_nd : σ.Nodup := hperm.nodup_iff.mpr hnd
  obtain ⟨M, hM_mem, hM_ge⟩ := exists_max_of_ne_nil σ hσ_ne
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hM_mem
  have hnd_L_MR := List.nodup_append.mp hσ_nd
  have hnd_MR := List.nodup_cons.mp hnd_L_MR.2.1
  have hL_lt : ∀ x ∈ L, x < M := by
    intro x hx
    have hle := hM_ge x (List.mem_append_left _ hx)
    have hne : x ≠ M := hnd_L_MR.2.2 x hx M List.mem_cons_self
    omega
  have hR_lt : ∀ x ∈ R, x < M := by
    intro x hx
    have hle := hM_ge x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hne : x ≠ M := fun heq => hnd_MR.1 (heq ▸ hx)
    omega
  have hsp := stackSort_split_max L R hL_lt hR_lt
  rw [hsort] at hsp
  have hlast_eq : (body ++ [m]).getLast hne_bm =
      (stackSort L [] ++ stackSort R [] ++ [M]).getLast
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
    simp only [hsp]
  rw [List.getLast_concat, List.getLast_concat] at hlast_eq
  subst hlast_eq
  have hbm_nd := List.nodup_append.mp hnd
  intro z hz
  have hz_σ : z ∈ L ++ m :: R := hperm.symm.subset (List.mem_append_left _ hz)
  have hle := hM_ge z hz_σ
  have hne : z ≠ m := hbm_nd.2.2 z hz m List.mem_cons_self
  omega

/-- Finset of permutations of `π` whose stack-sort image is `π`. -/
def preimageSet (π : List ℕ) : Finset (List ℕ) :=
  π.permutations.toFinset.filter (fun σ => stackSort σ [] = π)

private lemma filter_permutations_length_eq_card (π : List ℕ) (hnd : π.Nodup) :
    (π.permutations.filter (fun σ => stackSort σ [] = π)).length = (preimageSet π).card := by
  have hnd_f : (π.permutations.filter (fun σ => stackSort σ [] = π)).Nodup :=
    (List.nodup_permutations π hnd).filter _
  rw [← List.toFinset_card_of_nodup hnd_f]
  congr 1
  ext σ
  simp [preimageSet]

private theorem preimageSet_card_eq_westFertility_aux :
    ∀ (n : ℕ) (π : List ℕ), π.length = n → π.Nodup → (preimageSet π).card = westFertility π := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro π hlen hnd
    by_cases hne : π = []
    · subst hne
      rw [westFertility_nil]
      have heq : preimageSet [] = {[]} := by
        ext σ
        simp only [preimageSet, List.permutations_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_filter, Finset.mem_singleton, insert_empty_eq]
        exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
      rw [heq, Finset.card_singleton]
    · have hsnoc : π.dropLast ++ [π.getLast hne] = π := List.dropLast_append_getLast hne
      set body := π.dropLast
      set m := π.getLast hne
      rw [← hsnoc] at hnd hlen ⊢
      by_cases hlt : ∀ z ∈ body, z < m
      · rw [westFertility_snoc_of_lt body m hlt]
        have hbody_nd : body.Nodup := (List.nodup_append.mp hnd).1
        let S := (Finset.range (body.length + 1)).sigma fun i =>
          preimageSet (body.take i) ×ˢ preimageSet (body.drop i)
        have hcard_bij : S.card = (preimageSet (body ++ [m])).card := by
          refine Finset.card_bij (fun x _ => x.2.1 ++ m :: x.2.2) ?_ ?_ ?_
          · rintro ⟨i, L, R⟩ hx
            simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
              preimageSet, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hx ⊢
            obtain ⟨hi, ⟨hL_perm, hL_sort⟩, ⟨hR_perm, hR_sort⟩⟩ := hx
            have hL_lt : ∀ z ∈ L, z < m := fun z hz =>
              hlt z (List.take_sublist i body |>.subset (hL_perm.subset hz))
            have hR_lt : ∀ z ∈ R, z < m := fun z hz =>
              hlt z (List.drop_sublist i body |>.subset (hR_perm.subset hz))
            refine ⟨?_, ?_⟩
            · have hp1 : (L ++ m :: R).Perm (body.take i ++ m :: body.drop i) :=
                hL_perm.append (List.Perm.cons m hR_perm)
              have hp2 : (body.take i ++ m :: body.drop i).Perm
                  (body.take i ++ (body.drop i ++ [m])) :=
                List.Perm.append_left (body.take i)
                  (List.perm_append_singleton m (body.drop i)).symm
              refine hp1.trans ?_
              simpa [← List.append_assoc, List.take_append_drop] using hp2
            · rw [stackSort_split_max L R hL_lt hR_lt, hL_sort, hR_sort, List.take_append_drop]
          · rintro ⟨i₁, L₁, R₁⟩ hx₁ ⟨i₂, L₂, R₂⟩ hx₂ heq
            dsimp only at heq
            simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
              preimageSet, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hx₁ hx₂
            have hm₁ : m ∉ L₁ := fun hm =>
              Nat.lt_irrefl m (hlt m (List.take_sublist i₁ body |>.subset (hx₁.2.1.1.subset hm)))
            have hm₂ : m ∉ L₂ := fun hm =>
              Nat.lt_irrefl m (hlt m (List.take_sublist i₂ body |>.subset (hx₂.2.1.1.subset hm)))
            obtain ⟨rfl, rfl⟩ := append_cons_inj_of_not_mem hm₁ hm₂ heq
            have hlen₁ : L₁.length = i₁ := by
              rw [hx₁.2.1.1.length_eq, List.length_take_of_le (by omega)]
            have hlen₂ : L₁.length = i₂ := by
              rw [hx₂.2.1.1.length_eq, List.length_take_of_le (by omega)]
            have hi_eq : i₁ = i₂ := hlen₁.symm.trans hlen₂
            subst hi_eq
            rfl
          · intro σ hσ
            simp only [preimageSet, Finset.mem_filter, List.mem_toFinset,
              List.mem_permutations] at hσ
            obtain ⟨hσ_perm, hσ_sort⟩ := hσ
            have hm_mem : m ∈ σ := hσ_perm.symm.subset (List.mem_append_right _ List.mem_cons_self)
            obtain ⟨L, R, rfl⟩ := List.append_of_mem hm_mem
            have hσ_nd : (L ++ m :: R).Nodup := hσ_perm.nodup_iff.mpr hnd
            have hnd_L_MR := List.nodup_append.mp hσ_nd
            have hnd_MR := List.nodup_cons.mp hnd_L_MR.2.1
            have hL_lt : ∀ x ∈ L, x < m := by
              intro x hx
              have hx_bm : x ∈ body ++ [m] := hσ_perm.subset (List.mem_append_left _ hx)
              rcases List.mem_append.mp hx_bm with hxb | hxm
              · exact hlt x hxb
              · simp only [List.mem_singleton] at hxm
                exact absurd hxm (hnd_L_MR.2.2 x hx m List.mem_cons_self)
            have hR_lt : ∀ x ∈ R, x < m := by
              intro x hx
              have hx_bm : x ∈ body ++ [m] :=
                hσ_perm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
              rcases List.mem_append.mp hx_bm with hxb | hxm
              · exact hlt x hxb
              · simp only [List.mem_singleton] at hxm
                exact absurd (hxm ▸ hx) hnd_MR.1
            rw [stackSort_split_max L R hL_lt hR_lt] at hσ_sort
            have hbody_eq : stackSort L [] ++ stackSort R [] = body :=
              (List.append_inj_left' hσ_sort rfl)
            have hL_sperm : (stackSort L []).Perm L := by
              simpa using stackSort_perm L []
            have hR_sperm : (stackSort R []).Perm R := by
              simpa using stackSort_perm R []
            let i := L.length
            have hsL_len : (stackSort L []).length = i := hL_sperm.length_eq
            have hi_le : i ≤ body.length := by
              rw [← hbody_eq, List.length_append, hsL_len]; omega
            have hL_eq : stackSort L [] = body.take i := by
              rw [← hbody_eq, List.take_append_of_le_length (by omega),
                  ← hsL_len, List.take_length]
            have hR_eq : stackSort R [] = body.drop i := by
              rw [← hbody_eq, List.drop_append_of_le_length (by omega),
                  ← hsL_len, List.drop_length, List.nil_append]
            refine ⟨⟨i, L, R⟩, ?_, rfl⟩
            simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
              preimageSet, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
            refine ⟨by omega, ⟨?_, hL_eq⟩, ⟨?_, hR_eq⟩⟩
            · exact hL_sperm.symm.trans (hL_eq ▸ List.Perm.refl _)
            · exact hR_sperm.symm.trans (hR_eq ▸ List.Perm.refl _)
        rw [← hcard_bij]
        simp only [S, Finset.card_sigma, Finset.card_product]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hc1 := ih (body.take i).length (by simp at hlen ⊢; omega) (body.take i) rfl
          (hbody_nd.sublist (List.take_sublist _ _))
        have hc2 := ih (body.drop i).length (by simp at hlen ⊢; omega) (body.drop i) rfl
          (hbody_nd.sublist (List.drop_sublist _ _))
        rw [hc1, hc2]
      · rw [westFertility_snoc_of_not_lt body m hlt]
        suffices h_emp : preimageSet (body ++ [m]) = ∅ by rw [h_emp, Finset.card_empty]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        simp only [preimageSet, Finset.mem_filter, List.mem_toFinset,
          List.mem_permutations] at hσ
        exact hlt (stackSort_eq_snoc_imp_lt hnd hσ.1 hσ.2)

/-- For any distinct-label word `π`, the number of permutations of `π` sorting to `π` is `westFertility π`. -/
theorem permutations_preimage_count_eq_westFertility {π : List ℕ} (hnd : π.Nodup) :
    (π.permutations.filter (fun σ => stackSort σ [] = π)).length = westFertility π := by
  rw [filter_permutations_length_eq_card π hnd]
  exact preimageSet_card_eq_westFertility_aux π.length π rfl hnd

/-- Exact upstream `perms` definition. -/
def perms (n : ℕ) : List (List ℕ) := (List.range' 1 n).permutations

/-- Bridge #1: For every `π ∈ perms n`, the upstream filter count equals `westFertility π`. -/
theorem perms_preimage_count_eq_westFertility {n : ℕ} {π : List ℕ} (hπ : π ∈ perms n) :
    ((perms n).filter (fun σ => stackSort σ [] = π)).length = westFertility π := by
  have hperm : π.Perm (List.range' 1 n) := List.mem_permutations.mp hπ
  have hnd_r : (List.range' 1 n).Nodup := List.nodup_range'
  have hnd_π : π.Nodup := hperm.nodup_iff.mpr hnd_r
  have hp_list : (perms n).Perm π.permutations := hperm.symm.permutations
  rw [(hp_list.filter (fun σ => stackSort σ [] = π)).length_eq]
  exact permutations_preimage_count_eq_westFertility hnd_π

end LassalleCombBridge

end H1Work

namespace H1Work

open OMA.S_arxiv_1809_04421

lemma word_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) : (word π).Nodup := by
  rw [word, List.nodup_ofFn]
  exact Fin.val_injective.comp π.injective

lemma word_mem_permutations {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    word σ ∈ (word π).permutations := by
  rw [List.mem_permutations, word]
  let τ : Equiv.Perm (Fin n) := σ.trans π.symm
  have heq : (fun i => (σ i).val) = (fun i => (π i).val) ∘ τ := by
    funext i
    simp [τ, Equiv.trans_apply]
  rw [heq]
  exact Equiv.Perm.ofFn_comp_perm τ (fun i => (π i).val)

theorem fertility_eq_westFertility {n : ℕ} (π : Equiv.Perm (Fin n)) :
    OMA.S_arxiv_1809_04421.fertility π = westFertility (word π) := by
  rw [← LassalleCombBridge.permutations_preimage_count_eq_westFertility (word_nodup π)]
  unfold OMA.S_arxiv_1809_04421.fertility
  have hnd_filter : ((word π).permutations.filter
      (fun σ => decide (stackSort σ [] = word π))).Nodup :=
    (List.nodup_permutations _ (word_nodup π)).filter _
  rw [← List.toFinset_card_of_nodup hnd_filter]
  refine Finset.card_bij (fun σ _ => word σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [List.mem_toFinset, List.mem_filter, List.mem_permutations]
    exact ⟨List.mem_permutations.mp (word_mem_permutations π σ), decide_eq_true hσ⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hfun : (fun i => (σ₁ i).val) = (fun i => (σ₂ i).val) := by
      apply List.ofFn_injective
      exact heq
    apply Equiv.ext
    intro i
    apply Fin.ext
    exact congrFun hfun i
  · intro b hb
    simp only [List.mem_toFinset, List.mem_filter, List.mem_permutations] at hb
    obtain ⟨hbperm, hbsort⟩ := hb
    have hlen : b.length = n := by
      rw [hbperm.length_eq]
      simp [word]
    have hbnd : b.Nodup := hbperm.nodup_iff.mpr (word_nodup π)
    have hbounds : ∀ x ∈ b, x < n := by
      intro x hx
      have hxw : x ∈ word π := hbperm.subset hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxw
      exact (π i).isLt
    let f : Fin n → Fin n := fun i =>
      ⟨b.get (Fin.cast hlen.symm i), hbounds _ (List.get_mem b _)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hget : b.get (Fin.cast hlen.symm i) = b.get (Fin.cast hlen.symm j) :=
        congrArg Fin.val hij
      have hcast : Fin.cast hlen.symm i = Fin.cast hlen.symm j := hbnd.get_inj_iff.mp hget
      exact Fin.cast_injective hlen.symm hcast
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hword : word σ = b := by
      change List.ofFn (fun i => b.get (Fin.cast hlen.symm i)) = b
      exact (List.ofFn_congr hlen b.get).symm.trans (List.ofFn_get b)
    refine ⟨σ, ?_, hword⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hword]
    exact of_decide_eq_true hbsort

end H1Work

namespace H1Work

open OMA.S_arxiv_1809_04421

theorem c_eq_westFertility (c : ℕ → List ℕ → ℕ)
    (hc0 : ∀ fuel, c fuel [] = 1)
    (hcrec : ∀ fuel v m, c (fuel + 1) (v ++ [m]) =
      if v.all (fun x => decide (x < m)) then
        ∑ i ∈ Finset.range (v.length + 1), c fuel (v.take i) * c fuel (v.drop i)
      else 0) :
    ∀ fuel w, w.length ≤ fuel → c fuel w = westFertility w := by
  intro fuel
  induction fuel with
  | zero =>
      intro w hw
      have hw0 : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst hw0
      rw [hc0, westFertility_nil]
  | succ fuel ih =>
      intro w hw
      by_cases hne : w = []
      · subst hne
        rw [hc0, westFertility_nil]
      · have hsnoc : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
        set body := w.dropLast
        set m := w.getLast hne
        have hbody : body.length ≤ fuel := by
          simp only [body, List.length_dropLast]
          have := List.length_pos_of_ne_nil hne
          omega
        have htake : ∀ i, (body.take i).length ≤ fuel := by
          intro i
          exact (List.take_sublist i body).length_le.trans hbody
        have hdrop : ∀ i, (body.drop i).length ≤ fuel := by
          intro i
          exact (List.drop_sublist i body).length_le.trans hbody
        conv_lhs => rw [← hsnoc]
        conv_rhs => rw [← hsnoc]
        by_cases hlt : ∀ x ∈ body, x < m
        · rw [hcrec, if_pos (List.all_eq_true.mpr fun x hx => decide_eq_true (hlt x hx)),
            westFertility_snoc_of_lt body m hlt]
          apply Finset.sum_congr rfl
          intro i hi
          rw [ih _ (htake i), ih _ (hdrop i)]
        · rw [hcrec, if_neg (by
            intro h
            apply hlt
            intro x hx
            exact of_decide_eq_true (List.all_eq_true.mp h x hx)),
            westFertility_snoc_of_not_lt body m hlt]

end H1Work

theorem OMA.solution : OMA.R_arxiv_1809_04421_R1.H1 := by
  intro c hc0 hcrec n π
  rw [H1Work.fertility_eq_westFertility]
  exact (H1Work.c_eq_westFertility c hc0 hcrec n (OMA.S_arxiv_1809_04421.word π)
    (by simp [OMA.S_arxiv_1809_04421.word])).symm
