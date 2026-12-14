import OMAReductions.R_oeis_a088618_R1

/-! Odd multiples of five are permanent candidates until chosen. The two
bounds follow by counting candidates and counting the odd numbers below an
omitted multiple.

The same counting idea appears in @joaonevess's proof at
https://github.com/lefttosolve2/open-math-agents/pull/136314. -/

namespace OMA.GreedyOddFive

open OMA.S_oeis_a088618 OMA.R_oeis_a088618_R1

private theorem cat_pos {x : ℕ} (hx : 0 < x) (y : ℕ) : 0 < cat x y := by
  unfold cat
  have hp : 0 < x * 10 ^ (Nat.digits 10 y).length := Nat.mul_pos hx (by positivity)
  omega

private theorem fold_pos (l : List ℕ) {x : ℕ} (hx : 0 < x) : 0 < l.foldl cat x := by
  induction l generalizing x with
  | nil => exact hx
  | cons y rest ih => exact ih (cat_pos hx y)

private theorem prefix_properties (k : ℕ) :
    (∀ m ∈ terms k, Odd m) ∧ (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [terms, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact ih.1 _ h
      · exact (chosen k).1
    · rw [terms, ← List.concat_eq_append]
      exact List.Nodup.concat (chosen k).2.1 ih.2

private theorem positive_suffix {k j : ℕ} (hj : j < (terms k).length) :
    0 < catList ((terms k).drop j) := by
  have hn : (terms k).drop j ≠ [] := fun he => (Nat.not_le_of_lt hj) (List.drop_eq_nil_iff.mp he)
  obtain ⟨v, rest, he⟩ := List.exists_cons_of_ne_nil hn
  have hvDrop : v ∈ (terms k).drop j := by rw [he]; simp
  have hv : v ∈ terms k := List.mem_of_mem_drop hvDrop
  have hp := ((prefix_properties k).1 v hv).pos
  rw [he]
  change 0 < rest.foldl cat (cat 0 v)
  exact fold_pos rest (by simpa [cat] using hp)

private theorem multiple_candidate {k m : ℕ} (ho : Odd m) (hm : 5 ∣ m)
    (hnew : m ∉ terms k) : m ∈ cands (terms k) := by
  refine ⟨ho, hnew, ?_⟩
  intro j hj hp
  rw [suffix_eq] at hp
  have hd := five_divides ho.pos hm (catList ((terms k).drop j))
  have he := hp.eq_one_or_self_of_dvd 5 hd
  have hpos := positive_suffix hj
  have hp' : 0 < catList ((terms k).drop j) * 10 ^ (Nat.digits 10 m).length :=
    Nat.mul_pos hpos (by positivity)
  have hm' := Nat.le_of_dvd ho.pos hm
  unfold cat at he
  omega

private theorem choice_bound (k : ℕ) : a (k+1) ≤ 10*k+5 := by
  let available := (Finset.range (k+1)).image (fun i => 10*i+5)
  have hcard : available.card = k+1 := by
    rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
  have hshort := List.toFinset_card_le (terms k)
  rw [size] at hshort
  obtain ⟨m, hm, hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (terms k).toFinset.card < available.card by omega)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
  have hi' := Finset.mem_range.mp hi
  have hc := multiple_candidate (k := k) (m := 10*i+5) ⟨5*i+2, by omega⟩ ⟨2*i+1, by omega⟩
    (fun h => hnew (List.mem_toFinset.mpr h))
  have hle := Nat.sInf_le hc
  rw [last_choice]
  omega

private theorem occurs_by_bound {m : ℕ} (ho : Odd m) (hm : 5 ∣ m) :
    m ∈ terms (m / 2 + 1) := by
  let k := m / 2 + 1
  change m ∈ terms k
  by_contra hmiss
  have hlt (v : ℕ) (hv : v ∈ terms k) : v < m := by
    obtain ⟨j, hj, hjk, hvj⟩ := appeared hv
    have hnew : m ∉ terms (j - 1) := fun h => hmiss (persists (by omega) h)
    have ha : a j = sInf (cands (terms (j-1))) := by
      simpa only [show j - 1 + 1 = j by omega] using last_choice (j-1)
    have hle := Nat.sInf_le (multiple_candidate ho hm hnew)
    rw [← ha, hvj] at hle
    exact lt_of_le_of_ne hle (fun e => hmiss (e ▸ hv))
  have hcard : (terms k).toFinset.card ≤ (Finset.range (m/2)).card := by
    apply Finset.card_le_card_of_injOn (fun v => v / 2)
    · intro v hv
      have hm' : v ∈ terms k := List.mem_toFinset.mp hv
      have hvo := Nat.odd_iff.mp ((prefix_properties k).1 v hm')
      have hmo := Nat.odd_iff.mp ho
      have hvlt := hlt v hm'
      apply Finset.mem_range.mpr
      change v / 2 < m / 2
      omega
    · intro u hu v hv he
      have huo := Nat.odd_iff.mp ((prefix_properties k).1 u (List.mem_toFinset.mp hu))
      have hvo := Nat.odd_iff.mp ((prefix_properties k).1 v (List.mem_toFinset.mp hv))
      change u / 2 = v / 2 at he
      omega
  rw [List.toFinset_card_of_nodup (prefix_properties k).2, size, Finset.card_range] at hcard
  exact (Nat.not_succ_le_self _) hcard

end OMA.GreedyOddFive

open OMA.S_oeis_a088618 OMA.R_oeis_a088618_R1 OMA.GreedyOddFive in
theorem OMA.solution : OMA.R_oeis_a088618_R1.H1 := by
  refine ⟨fun _ => always_next _, choice_bound, ?_⟩
  intro m ho hm
  exact appeared (occurs_by_bound ho hm)
