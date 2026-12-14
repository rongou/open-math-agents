import OMAStatements.S_oeis_a382871
/- Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
Adapted from the earlier proof by @my-other-github-account (Hermes).
A balanced partition with a linear lower bound on both sums lets us
start the induction at 89 instead of 1600. It uses six seed extensions
and no precomputed colouring.
Conjecture: Seiichi Manyama, OEIS A382871 (CC BY-SA 4.0). Formal statement: @JeremyDevs. Proof: Hermes for @my-other-github-account. Uses Mathlib Chebyshev.pi_ge. -/

namespace A382871
private def Covers (s : Finset ℕ) (l u : ℕ) := ∀ n, l ≤ n → n ≤ u → ∃ t ⊆ s, ∑ i ∈ t, i = n
private theorem extend {s : Finset ℕ} {l u p : ℕ} (h : Covers s l u) (hp : p ∉ s) (hw : p+l ≤ u+1) : Covers (insert p s) l (u+p) := by
  intro n hn hu
  by_cases hnu : n ≤ u
  · obtain ⟨t, ht, e⟩ := h n hn hnu
    exact ⟨t, ht.trans (Finset.subset_insert _ _), e⟩
  · obtain ⟨t, ht, e⟩ := h (n-p) (by omega) (by omega)
    refine ⟨insert p t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun hh => hp (ht hh)), e]; omega
private theorem cov {s : Finset ℕ} {l u : ℕ} (h : ∀ n < u+1, l ≤ n → ∃ t ∈ s.powerset, ∑ i ∈ t, i = n) : Covers s l u :=
  fun n hn hu => let ⟨t, ht, e⟩ := h n (by omega) hn; ⟨t, Finset.mem_powerset.1 ht, e⟩
private def seed0 : Finset ℕ := {2,5,11,17,23,31,41,47,59}
private theorem seed0OK : Covers seed0 69 167 := cov (by decide +kernel)
private def seed1 : Finset ℕ := {3,7,13,19,29,37,43,53,61}
private theorem seed1OK : Covers seed1 71 194 := cov (by decide +kernel)
private theorem small (n : ℕ) (hl : 28 ≤ n) (hu : n ≤ 70) : ∃ S T : Finset ℕ, Disjoint S T ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧ ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  have h : ∀ n < 71, 28 ≤ n → ∃ x ∈ [([({3,5,7,13},{11,17}),({2,3,7,17},{5,11,13}),({2,3,5,7,13},{11,19}),({3,11,17},{5,7,19}),({2,11,19},{3,5,7,17}),({2,5,7,19},{3,13,17}),({2,3,5,7,17},{11,23}),({2,3,11,19},{5,13,17}),({2,3,7,11,13},{17,19}),({2,5,11,19},{7,13,17}),({2,13,23},{3,7,11,17}),({2,7,13,17},{5,11,23}),({2,3,5,11,19},{17,23}),({2,3,17,19},{7,11,23}),({2,5,7,11,17},{19,23}),({2,5,13,23},{7,17,19}),({2,19,23},{3,11,13,17}),({2,11,13,19},{5,17,23}),({2,5,7,13,19},{17,29}),({2,3,13,29},{11,17,19}),({2,5,11,13,17},{19,29}),({3,5,7,11,23},{13,17,19}),({2,3,5,17,23},{7,11,13,19}),({2,7,13,29},{11,17,23}),({3,7,13,29},{5,11,17,19}),({2,3,5,7,17,19},{11,13,29}),({3,5,17,29},{7,11,13,23}),({2,5,7,11,13,17},{3,23,29}),({2,5,7,13,29},{3,11,19,23}),({3,5,7,19,23},{11,17,29}),({2,3,5,19,29},{7,11,17,23}),({2,3,5,7,13,29},{17,19,23}),({3,5,23,29},{11,13,17,19}),({2,3,5,11,17,23},{13,19,29}),({2,3,11,17,29},{7,13,19,23}),({2,5,7,13,17,19},{11,23,29}),({2,5,7,19,31},{11,13,17,23}),({2,3,5,11,13,31},{17,19,29}),({2,3,11,19,31},{7,13,17,29}),({2,5,7,11,13,29},{17,19,31}),({2,3,11,23,29},{7,13,17,31}),({2,5,7,11,13,31},{17,23,29}),({2,5,11,23,29},{7,13,19,31})] : List (Finset ℕ × Finset ℕ))[n-28]!], Disjoint x.1 x.2 ∧ (∀ p ∈ x.1, p.Prime) ∧ (∀ p ∈ x.2, p.Prime) ∧ ∑ p ∈ x.1, p = n ∧ ∑ p ∈ x.2, p = n := by decide +kernel
  obtain ⟨x, -, h⟩ := h n (by omega) hl; exact ⟨_, _, h⟩

private theorem countEst (x : ℕ) (hx : 89 ≤ x) : x ≤ (x.log2+1)*(x.primeCounting+1) := by
  have hp := Chebyshev.pi_ge x
  have xpos : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have h := (div_le_iff₀ (Real.log_pos xpos)).mp hp
  have hr : (x:ℝ)+1 ≤ 2^(x.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=x))
  have hL := Real.log_le_log (by positivity : 0 < (x:ℝ)+1) hr
  rw [Real.log_pow] at hL
  have hM := Real.log_le_log (by linarith : 0 < (x:ℝ)) (by linarith : (x:ℝ) ≤ x+1)
  have hh := mul_le_mul_of_nonneg_left (hM.trans hL) (Nat.cast_nonneg (α:=ℝ) x.primeCounting)
  have hh' : (x:ℝ)*Real.log 2 ≤ ((x.log2+1:ℕ):ℝ)*((x.primeCounting+1:ℕ):ℝ)*Real.log 2 := by push_cast at *; nlinarith only [h, hL, hh]
  exact_mod_cast (le_of_mul_le_mul_right hh' (Real.log_pos (by norm_num)))
private theorem dyadic (t : ℕ) (ht : 12 ≤ t) : 20*(t+1)^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 2]; nlinarith [Nat.mul_self_le_mul_self ht]
private theorem sumBound (s : Finset ℕ) (k : ℕ) : k*s.card ≤ (∑ i ∈ s, i)+k*k := by
  let a := s.filter (fun i => i < k)
  let b := s.filter (fun i => ¬ i < k)
  have h1 : a ⊆ Finset.range k := by intro i h; exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have h2 := Finset.card_le_card h1
  simp only [Finset.card_range] at h2
  have h3 : k*b.card ≤ ∑ i ∈ b, i := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s:=b) (f:=fun _ => k) (g:=id) (fun i hi => Nat.le_of_not_gt (Finset.mem_filter.mp hi).2))
  have h4 : (∑ i ∈ b, i) ≤ ∑ i ∈ s, i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hh : a.card+b.card = s.card := Finset.card_filter_add_card_filter_not _
  nlinarith only [Nat.mul_le_mul_left k h2, h3, h4, congrArg (k* ·) hh]

private def Good (x : ℕ) (s : Finset ℕ) :=
  (∀ p ∈ s, p ≤ x ∧ p.Prime) ∧ x.primeCounting ≤ 2*s.card+1 ∧
  (459 ≤ ∑ i ∈ s, i ∧ 62*s.card ≤ (∑ i ∈ s, i)+285) ∧ Covers s 71 ((∑ i ∈ s, i)-71)

private theorem width {x : ℕ} (hx : 89 ≤ x) {s : Finset ℕ} (h : Good x s) :
    x+142 ≤ ∑ i ∈ s, i := by
  let d := x.log2+1
  have b : x ≤ d*(2*s.card+2) :=
    (countEst x hx).trans (Nat.mul_le_mul_left d (by have := h.2.1; omega))
  obtain ⟨hl,hw⟩ := h.2.2.1
  by_cases hd : d ≤ 12
  · have := b.trans (Nat.mul_le_mul_right _ hd)
    omega
  have ht : 12 ≤ x.log2 := by dsimp [d] at hd; omega
  have hh : 20*d^2 ≤ x := (dyadic _ ht).trans (Nat.log2_self_le (by omega))
  have ee : 13 ≤ d := by omega
  nlinarith only [b,hh,ee,Nat.mul_self_le_mul_self ee,sumBound s (4*d)]

private def Inv (x : ℕ) := ∃ s t, Good x s ∧ Good x t ∧ Disjoint s t ∧
  x.primeCounting ≤ s.card+t.card

private theorem base : Inv 89 := by
  have a := extend seed0OK (show 67 ∉ seed0 by decide) (by decide)
  have b := extend a (show 73 ∉ insert 67 seed0 by decide) (by decide)
  have c := extend b (show 83 ∉ insert 73 (insert 67 seed0) by decide) (by decide)
  have f := extend seed1OK (show 71 ∉ seed1 by decide) (by decide)
  have g := extend f (show 79 ∉ insert 71 seed1 by decide) (by decide)
  have h := extend g (show 89 ∉ insert 79 (insert 71 seed1) by decide) (by decide)
  refine ⟨insert 83 (insert 73 (insert 67 seed0)),insert 89 (insert 79 (insert 71 seed1)),
    ⟨by decide,by decide,by decide,?_⟩,⟨by decide,by decide,by decide,?_⟩,by decide,by decide⟩
  · intro n hn hu
    change n ≤ 388 at hu
    exact c n (by omega) (by omega)
  · exact h

private theorem addSide {x : ℕ} {s t : Finset ℕ} (hx : 89 ≤ x) (hs : Good x s) (ht : Good x t) (hd : Disjoint s t) (hb : x.primeCounting ≤ s.card+t.card) (hle : s.card ≤ t.card) (hp : (x+1).Prime) (he : (x+1).primeCounting = x.primeCounting+1) : Inv (x+1) := by
  have hw := width hx hs
  obtain ⟨hs1,hs2,hs3,hs4⟩ := hs
  obtain ⟨ht1,ht2,ht3,ht4⟩ := ht
  have hn : x+1 ∉ s := fun h => by have := (hs1 _ h).1; omega
  have hm : x+1 ∉ t := fun h => by have := (ht1 _ h).1; omega
  have hcov := extend hs4 hn (show x+1+71 ≤ ((∑ i ∈ s, i)-71)+1 by omega)
  refine ⟨insert (x+1) s,t,⟨?_,?_,?_,?_⟩,⟨?_,?_,ht3,ht4⟩,?_,?_⟩
  · intro p h; rcases Finset.mem_insert.mp h with rfl|hh
    · exact ⟨le_rfl,hp⟩
    · exact ⟨(hs1 _ hh).1.trans (by omega),(hs1 _ hh).2⟩
  · rw [Finset.card_insert_of_notMem hn,he]; omega
  · rw [Finset.sum_insert hn,Finset.card_insert_of_notMem hn]; constructor <;> omega
  · rw [Finset.sum_insert hn]; convert hcov using 1; omega
  · intro p h; exact ⟨(ht1 _ h).1.trans (by omega),(ht1 _ h).2⟩
  · omega
  · exact Finset.disjoint_insert_left.mpr ⟨hm,hd⟩
  · rw [Finset.card_insert_of_notMem hn,he]; omega
private theorem succInv {x : ℕ} (hx : 89 ≤ x) (h : Inv x) : Inv (x+1) := by
  obtain ⟨s,t,hs,ht,hd,hb⟩ := h
  have eqn := Nat.primesLE_succ x
  by_cases hp : (x+1).Prime
  · simp only [if_pos hp] at eqn
    have he := congrArg Finset.card eqn
    rw [Nat.primesLE_card_eq_primeCounting,Finset.card_insert_of_notMem (Nat.notMem_primesLE x),Nat.primesLE_card_eq_primeCounting] at he
    rcases le_total s.card t.card with h|h
    · exact addSide hx hs ht hd hb h hp he
    · exact addSide hx ht hs hd.symm (by omega) h hp he
  · simp only [if_neg hp] at eqn
    have he := congrArg Finset.card eqn
    simp only [Nat.primesLE_card_eq_primeCounting] at he
    have carry : ∀ a, Good x a → Good (x+1) a := by
      rintro a ⟨ha,hb,hc,hd⟩
      exact ⟨fun p h => ⟨(ha _ h).1.trans (by omega),(ha _ h).2⟩, by omega,hc,hd⟩
    exact ⟨s,t,carry _ hs,carry _ ht,hd,by omega⟩
private theorem solve (n : ℕ) (hn : 27 < n) : ∃ S T : Finset ℕ, Disjoint S T ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧ ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  by_cases hl : n ≤ 70
  · exact small n hn hl
  let x := n+89
  have hx : 89 ≤ x := by dsimp [x]; omega
  have hh : Inv x := Nat.le_induction base (fun _ hu ih => succInv hu ih) x hx
  obtain ⟨s,t,hs,ht,hd,_⟩ := hh
  have pick : ∀ a, Good x a → ∃ u ⊆ a, ∑ i ∈ u, i = n := by
    intro a ha
    have hw := width hx ha
    have hv := ha.2.2.2
    apply hv n (by omega); dsimp [x] at hw; omega
  obtain ⟨u,hu,eu⟩ := pick _ hs
  obtain ⟨v,hv,ev⟩ := pick _ ht
  exact ⟨u,v,hd.mono hu hv,fun _ h => (hs.1 _ (hu h)).2,fun _ h => (ht.1 _ (hv h)).2,eu,ev⟩
end A382871

theorem OMA.solution : type_of% @OMA.S_oeis_a382871.main := A382871.solve
