import OMAStatements.S_oeis_a362809
/-!
A362809 reduces to an arithmetic inequality for diagrams with a positive initial
run followed by a zero. The reduction verifies that the geometric connected
component has the required area, and handles all odd inputs directly. It also
checks that a rough solution of the divisor-sum equation would yield a
counterexample at six times that solution.

Hoft's Theorem 2 (OEIS A384149) motivates the arithmetic replacement. Here the
connection is proved directly for the actual edge-adjacency model in the merged
A362809 statement. See https://oeis.org/A384149/a384149.pdf.
-/

namespace GridStripeComponent

private abbrev Cell := ℕ × ℕ

private def grid : SimpleGraph Cell :=
  SimpleGraph.fromRel fun c d =>
    (c.1 = d.1 ∧ c.2 + 1 = d.2) ∨ (c.2 = d.2 ∧ c.1 + 1 = d.1)

private def diagonal (c : Cell) : ℤ := (c.2 : ℤ) - c.1

private def component (S : Set Cell) (origin : S) : Set Cell :=
  {c | ∃ hc : c ∈ S, (grid.induce S).Reachable origin ⟨c, hc⟩}

private theorem adj_diagonal {x y : Cell} (h : grid.Adj x y) : diagonal x ≤ diagonal y + 1 := by
  rcases x with ⟨i, j⟩
  rcases y with ⟨i', j'⟩
  unfold grid at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with hs | hs <;> rcases hs with hs | hs <;> obtain ⟨h₁, h₂⟩ := hs <;>
    simp [diagonal] at h₁ h₂ ⊢ <;> omega

private theorem adj_vertical (i t : ℕ) :
    grid.Adj (i, i + t.succ) (i, i + t) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
  intro h
  have hh := congrArg Prod.snd h
  simp only at hh
  omega

private theorem adj_horizontal (i t : ℕ) :
    grid.Adj (i, i + t.succ) (i + 1, i + 1 + t) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_, Or.inl (Or.inr ⟨by omega, rfl⟩)⟩
  intro h
  have hh := congrArg Prod.fst h
  simp only at hh
  omega

theorem upper_reachable (S : Set Cell) (top low : ℕ) (L U : ℕ → ℕ)
    (hTopL : L top = 0) (hTopU : U top = 1)
    (hStripe : ∀ t, low ≤ t → t ≤ top → ∀ i, (i, i + t) ∈ S ↔ L t < i ∧ i ≤ U t)
    (hPositive : ∀ t, low ≤ t → t ≤ top → L t < U t)
    (hStep : ∀ t, low ≤ t → t < top → L (t+1) ≤ L t ∧ U t ≤ U (t+1)+1)
    (hOrigin : (1, 1 + top) ∈ S) :
    ∀ t, low ≤ t → t ≤ top → ∀ i, L t < i → i ≤ U t →
      (i, i + t) ∈ component S ⟨(1, 1+top), hOrigin⟩ := by
  intro t htL htU i hiL hiU
  let d := top - t
  have hd : t = top - d := by dsimp [d]; omega
  have hdTop : d ≤ top := by dsimp [d]; omega
  clear_value d
  induction d generalizing t i with
  | zero =>
      have ht : t = top := by omega
      rw [ht, hTopL] at hiL
      rw [ht, hTopU] at hiU
      have hi : i = 1 := by omega
      rw [hi, ht]
      exact ⟨hOrigin, SimpleGraph.Reachable.rfl⟩
  | succ d ih =>
      have htu : t < top := by omega
      have ht' : t+1 = top-d := by omega
      have htNext : t+1 ≤ top := by omega
      have hs : (i, i+t) ∈ S := (hStripe t htL htU i).mpr ⟨hiL, hiU⟩
      obtain ⟨hL, hU⟩ := hStep t htL htu
      have hPos := hPositive (t+1) (by omega) htNext
      by_cases h : i ≤ U (t+1)
      · obtain ⟨hPrev, hReach⟩ := ih (t+1) (by omega) htNext i (hL.trans_lt hiL) h ht' (by omega)
        have ha : (grid.induce S).Adj ⟨(i,i+(t+1)), hPrev⟩ ⟨(i,i+t), hs⟩ := adj_vertical i t
        exact ⟨hs, hReach.trans (SimpleGraph.Adj.reachable ha)⟩
      · let k := U (t+1)
        have hik : i = k+1 := by dsimp [k]; omega
        obtain ⟨hPrev, hReach⟩ := ih (t+1) (by omega) htNext k hPos le_rfl ht' (by omega)
        have ha : grid.Adj (k, k+(t+1)) (i,i+t) := by rw [hik]; exact adj_horizontal k t
        have ha' : (grid.induce S).Adj ⟨(k,k+(t+1)), hPrev⟩ ⟨(i,i+t), hs⟩ := ha
        exact ⟨hs, hReach.trans (SimpleGraph.Adj.reachable ha')⟩

theorem diagonal_barrier (S : Set Cell) (threshold : ℤ) (origin : S)
    (hOrigin : threshold ≤ diagonal origin.val)
    (hEmpty : ∀ c ∈ S, diagonal c ≠ threshold - 1) :
    ∀ c ∈ component S origin, threshold ≤ diagonal c := by
  intro c hc
  obtain ⟨hS, hr⟩ := hc
  have hwalk := (SimpleGraph.reachable_iff_reflTransGen origin ⟨c, hS⟩).mp hr
  have hinv : ∀ v : S, Relation.ReflTransGen (grid.induce S).Adj origin v →
      threshold ≤ diagonal v.val := by
    intro v hw
    induction hw with
    | refl => exact hOrigin
    | @tail u v p huv ih =>
        have hz := adj_diagonal (show grid.Adj u.val v.val from huv)
        by_contra! hlt
        have hbad : diagonal v.val = threshold - 1 := by omega
        exact hEmpty v.val v.property hbad
  exact hinv ⟨c,hS⟩ hwalk

theorem first_component_from_stripes (S : Set Cell) (top low : ℕ) (L U : ℕ → ℕ)
    (hTopL : L top = 0) (hTopU : U top = 1)
    (hStripe : ∀ t, low ≤ t → t ≤ top → ∀ i, (i, i + t) ∈ S ↔ L t < i ∧ i ≤ U t)
    (hPositive : ∀ t, low ≤ t → t ≤ top → L t < U t)
    (hStep : ∀ t, low ≤ t → t < top → L (t+1) ≤ L t ∧ U t ≤ U (t+1)+1)
    (hBound : ∀ c ∈ S, diagonal c ≤ top)
    (hEmpty : ∀ c ∈ S, diagonal c ≠ (low : ℤ) - 1)
    (hLow : low ≤ top) (hOrigin : (1, 1 + top) ∈ S) :
    component S ⟨(1, 1+top), hOrigin⟩ = {c ∈ S | (low : ℤ) ≤ diagonal c} := by
  ext c
  constructor
  · intro h
    refine ⟨h.choose, diagonal_barrier S low ⟨(1, 1+top), hOrigin⟩ ?_ hEmpty c h⟩
    simp [diagonal]
    exact_mod_cast hLow
  · intro h
    change c ∈ S ∧ (low : ℤ) ≤ diagonal c at h
    let t := c.2-c.1
    have hd : (t : ℤ) = diagonal c := by
      dsimp [t,diagonal] at *
      omega
    have hL : low ≤ t := by omega
    have hU : t ≤ top := by have := hBound c h.1; omega
    have hc : (c.1, c.1+t) = c := by
      ext
      · rfl
      · dsimp [t, diagonal] at *
        omega
    have hh := (hStripe t hL hU c.1).mp (hc ▸ h.1)
    rw [← hc]
    exact upper_reachable S top low L U hTopL hTopU hStripe hPositive hStep hOrigin
      t hL hU c.1 hh.1 hh.2




open Finset

theorem first_component_card (S : Set Cell) (top low : ℕ) (L U : ℕ → ℕ)
    (hTopL : L top = 0) (hTopU : U top = 1)
    (hStripe : ∀ t, low ≤ t → t ≤ top → ∀ i, (i, i + t) ∈ S ↔ L t < i ∧ i ≤ U t)
    (hPositive : ∀ t, low ≤ t → t ≤ top → L t < U t)
    (hStep : ∀ t, low ≤ t → t < top → L (t+1) ≤ L t ∧ U t ≤ U (t+1)+1)
    (hBound : ∀ c ∈ S, diagonal c ≤ top)
    (hEmpty : ∀ c ∈ S, diagonal c ≠ (low : ℤ) - 1)
    (hLow : low ≤ top) (hOrigin : (1, 1 + top) ∈ S) :
    (component S ⟨(1, 1+top), hOrigin⟩).ncard = ∑ t ∈ Icc low top, (U t - L t) := by
  rw [first_component_from_stripes S top low L U hTopL hTopU hStripe hPositive hStep
    hBound hEmpty hLow hOrigin]
  let cells := fun t => (Ioc (L t) (U t)).image (fun i => (i, i+t))
  have heq : {c ∈ S | (low : ℤ) ≤ diagonal c} = ↑((Icc low top).biUnion cells) := by
    ext c
    constructor
    · intro h
      change c ∈ S ∧ (low : ℤ) ≤ diagonal c at h
      let t := c.2-c.1
      have hd : (t : ℤ) = diagonal c := by dsimp [t,diagonal] at *; omega
      have htL : low ≤ t := by omega
      have htU : t ≤ top := by have := hBound c h.1; omega
      have hz : (c.1, c.1 + t) = c := by
        ext
        · rfl
        · dsimp [t,diagonal] at *
          omega
      have hh := (hStripe t htL htU c.1).mp (hz ▸ h.1)
      exact mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨htL,htU⟩, mem_image.mpr ⟨_,mem_Ioc.mpr hh,hz⟩⟩
    · intro h
      obtain ⟨t, ht, hc⟩ := mem_biUnion.mp h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      obtain ⟨htL,htU⟩ := mem_Icc.mp ht
      exact ⟨(hStripe t htL htU i).mpr (mem_Ioc.mp hi), by simp [diagonal]; exact_mod_cast htL⟩
  rw [heq, Set.ncard_coe_finset, card_biUnion]
  · apply sum_congr rfl
    intro t _
    rw [show (cells t).card = (Ioc (L t) (U t)).card from
      card_image_of_injective _ (fun i j h => congrArg Prod.fst h), Nat.card_Ioc]
  · intro t ht u hu hne
    change Disjoint (cells t) (cells u)
    rw [disjoint_left]
    intro c hc hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    obtain ⟨j, hj, hei⟩ := mem_image.mp hd
    have h₁ := congrArg Prod.fst hei
    have h₂ := congrArg Prod.snd hei
    exact hne (by simp only at h₁ h₂; omega)




/-- Right endpoint of the cells on a diagonal below a monotone staircase. -/
private def profile (segments : ℕ) (x y : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((Icc 1 segments).filter (fun p => p % 2 = 1)).sup (fun p => min (x p) (y p - t))

theorem under_profile (segments : ℕ) (x y : ℕ → ℕ)
    (hx₀ : x 0 = 0) (hy : Antitone y)
    (hV : ∀ p, 1 ≤ p → p ≤ segments → p % 2 = 0 → x p = x (p-1))
    (i t : ℕ) :
    (∃ p ∈ Icc 1 segments, p % 2 = 1 ∧ x (p-1) < i ∧ i ≤ x p ∧ i+t ≤ y p) ↔
      1 ≤ i ∧ i ≤ profile segments x y t := by
  constructor
  · rintro ⟨p,hp,ho,hl,hr,ht⟩
    refine ⟨by omega, le_trans ?_ (le_sup (f := fun p => min (x p) (y p-t))
      (mem_filter.mpr ⟨hp,ho⟩))⟩
    exact le_min hr (by omega)
  · rintro ⟨hi,hprof⟩
    obtain ⟨p,hp,hip⟩ : ∃ p ∈ (Icc 1 segments).filter (fun p => p % 2 = 1),
        i ≤ min (x p) (y p-t) := by
      by_contra! h
      have hs : profile segments x y t ≤ i-1 := by
        apply Finset.sup_le
        intro p hp
        have hh := h p hp
        omega
      omega
    have hxip : i ≤ x p := (le_min_iff.mp hip).1
    have hyp : i ≤ y p-t := (le_min_iff.mp hip).2
    have hExists : ∃ q, q ≤ p ∧ i ≤ x q := ⟨p, le_rfl, hxip⟩
    let q := Nat.find hExists
    have hq := Nat.find_spec hExists
    have hq1 : 1 ≤ q := by
      by_contra! h
      have hz : q = 0 := by omega
      have ht := hq.2
      change i ≤ x q at ht
      rw [hz,hx₀] at ht
      omega
    have hqp : q ≤ p := hq.1
    have hqS : q ≤ segments := hqp.trans (mem_Icc.mp (mem_filter.mp hp).1).2
    have hxmin : x (q-1) < i := by
      by_contra! h
      exact Nat.find_min hExists (show q-1 < Nat.find hExists by omega)
        ⟨by omega, h⟩
    have hqo : q % 2 = 1 := by
      by_contra! h
      have hEven : q % 2 = 0 := by omega
      have hh := hV q hq1 hqS hEven
      have hxr : i ≤ x q := hq.2
      omega
    have hyqp := hy hqp
    exact ⟨q,mem_Icc.mpr ⟨hq1,hqS⟩,hqo,hxmin,hq.2,by omega⟩

theorem profile_step (segments : ℕ) (x y : ℕ → ℕ) (t : ℕ) :
    profile segments x y (t+1) ≤ profile segments x y t ∧
      profile segments x y t ≤ profile segments x y (t+1)+1 := by
  constructor
  · apply Finset.sup_le
    intro p hp
    have hle : min (x p) (y p-(t+1)) ≤ min (x p) (y p-t) :=
      min_le_min le_rfl (Nat.sub_le_sub_left (Nat.le_succ _) _)
    exact hle.trans (le_sup (f := fun p => min (x p) (y p-t)) hp)
  · apply Finset.sup_le
    intro p hp
    have hf : min (x p) (y p-(t+1)) ≤ profile segments x y (t+1) := by
      unfold profile
      exact le_sup (f := fun p => min (x p) (y p-(t+1))) hp
    by_cases h : x p ≤ y p-(t+1)
    · rw [min_eq_left h] at hf
      exact (min_le_left _ _).trans (hf.trans (Nat.le_succ _))
    · rw [min_eq_right (by omega)] at hf
      exact (min_le_right _ _).trans (by omega)




theorem profile_horizontal (segments : ℕ) (x y : ℕ → ℕ) (p t : ℕ)
    (hx : Monotone x) (hy : Antitone y)
    (hp : p ∈ Icc 1 segments) (ho : p % 2 = 1)
    (hL : x (p-1) ≤ y p-t) (hU : y p-t ≤ x p) :
    profile segments x y t = y p-t := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    by_cases h : i < p
    · exact (min_le_left _ _).trans ((hx (by omega)).trans hL)
    · exact (min_le_right _ _).trans (Nat.sub_le_sub_right (hy (by omega : p ≤ i)) t)
  · have hmem : p ∈ (Icc 1 segments).filter (fun p => p % 2 = 1) := mem_filter.mpr ⟨hp,ho⟩
    have h := le_sup (f := fun i => min (x i) (y i-t)) hmem
    rw [min_eq_right hU] at h
    simpa only [profile] using h

theorem profile_vertical (segments : ℕ) (x y : ℕ → ℕ) (p t : ℕ)
    (hx : Monotone x) (hy : Antitone y)
    (hp : p ∈ Icc 1 segments) (ho : p % 2 = 0)
    (heq : x p = x (p-1))
    (hL : y p-t ≤ x p) (hU : x (p-1) ≤ y (p-1)-t) :
    profile segments x y t = x p := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    by_cases h : i ≤ p
    · exact (min_le_left _ _).trans (hx h)
    · exact (min_le_right _ _).trans ((Nat.sub_le_sub_right (hy (by omega : p ≤ i)) t).trans hL)
  · have hp' : p-1 ∈ (Icc 1 segments).filter (fun p => p % 2 = 1) := by
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    have h := le_sup (f := fun i => min (x i) (y i-t)) hp'
    rw [min_eq_left hU] at h
    simpa only [heq, profile] using h




/-- Horizontal progress on the upper half of an alternating staircase. -/
theorem profile_sum (segments r : ℕ) (x y A : ℕ → ℕ)
    (hr : 0 < r) (hrS : r ≤ segments) (hx0 : x 0 = 0)
    (hx : Monotone x) (hy : Antitone y) (hA : Antitone A)
    (hLast : A (r+1) = 0)
    (hLine : ∀ p ≤ r, y p = x p + A (p+1))
    (hOddY : ∀ p, p ∈ Icc 1 r → p % 2 = 1 → y p = y (p-1))
    (hEvenX : ∀ p, p ∈ Icc 1 r → p % 2 = 0 → x p = x (p-1))
    (hPrefix : ∀ p ≤ r, x p =
      ∑ j ∈ (Icc 1 p).filter (fun j => j % 2 = 1), (A j - A (j+1)))
    (t : ℕ) :
    profile segments x y t =
      ∑ p ∈ Icc 1 r, if p % 2 = 1 then (A p-t) - (A (p+1)-t) else 0 := by
  let f := fun p => if p % 2 = 1 then (A p-t) - (A (p+1)-t) else 0
  change profile segments x y t = ∑ p ∈ Icc 1 r, f p
  by_cases ht : A 1 ≤ t
  · have htop : y 0 = A 1 := by simpa [hx0] using hLine 0 (Nat.zero_le r)
    have hp0 : profile segments x y t = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply Finset.sup_le
      intro p hp
      have hp' : y p ≤ t := (hy (Nat.zero_le p)).trans (htop ▸ ht)
      simp [Nat.sub_eq_zero_of_le hp']
    rw [hp0]
    symm
    apply sum_eq_zero
    intro p hp
    have hp1 := (mem_Icc.mp hp).1
    have hpt := (hA hp1).trans ht
    simp [f,Nat.sub_eq_zero_of_le hpt]
  · have hex : ∃ j, j ∈ Icc 1 r ∧ A (j+1) ≤ t :=
      ⟨r, mem_Icc.mpr ⟨hr,le_rfl⟩, by simp [hLast]⟩
    let j := Nat.find hex
    have hj := Nat.find_spec hex
    have hj1 : 1 ≤ j := (mem_Icc.mp hj.1).1
    have hjr : j ≤ r := (mem_Icc.mp hj.1).2
    have hjNext : A (j+1) ≤ t := hj.2
    have hjCur : t < A j := by
      by_contra! hjBad
      by_cases hjOne : j = 1
      · exact ht (hjOne ▸ hjBad)
      · apply Nat.find_min hex (show j-1 < Nat.find hex by omega)
        refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
        simpa [show j-1+1=j by omega] using hjBad
    have hdrop : (∑ p ∈ Icc 1 r, f p) = ∑ p ∈ Icc 1 j, f p := by
      symm
      apply sum_subset (Icc_subset_Icc_right hjr)
      intro p hp hpNot
      have hpj : j+1 ≤ p := by simp only [mem_Icc] at hp hpNot; omega
      have hpt := (hA hpj).trans hjNext
      simp [f,Nat.sub_eq_zero_of_le hpt]
    have hsub : (Icc 1 j : Finset ℕ) = insert j (Icc 1 (j-1)) := by
      ext p
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : j ∉ (Icc 1 (j-1) : Finset ℕ) := by simp only [mem_Icc]; omega
    have hsum : (∑ p ∈ Icc 1 (j-1), f p) = x (j-1) := by
      rw [hPrefix _ (by omega), sum_filter]
      apply sum_congr rfl
      intro p hp
      dsimp [f]
      have hpj : p+1 ≤ j := by have := (mem_Icc.mp hp).2; omega
      have hpA : t ≤ A (p+1) := ((hjCur.le).trans (hA hpj))
      split
      · omega
      · rfl
    rw [hdrop,hsub,sum_insert hnot,hsum]
    have hjS : j ∈ Icc 1 segments := mem_Icc.mpr ⟨hj1,hjr.trans hrS⟩
    have hlinej := hLine j hjr
    have hlinePrev := hLine (j-1) (by omega)
    rw [show j-1+1=j by omega] at hlinePrev
    by_cases hjOdd : j % 2 = 1
    · have hyEq := hOddY j hj.1 hjOdd
      rw [profile_horizontal segments x y j t hx hy hjS hjOdd (by omega) (by omega)]
      simp [f,hjOdd,Nat.sub_eq_zero_of_le hjNext]
      omega
    · have hEven : j % 2 = 0 := by omega
      have hxeq := hEvenX j hj.1 hEven
      rw [profile_vertical segments x y j t hx hy hjS hEven hxeq (by omega) (by omega)]
      simpa [f,hjOdd] using hxeq




private theorem parity_telescope (F : ℕ → ℤ) (r : ℕ) :
    (∑ p ∈ Icc 1 r, if p % 2 = 1 then F p - F (p+1) else 0) =
      (∑ p ∈ Icc 1 r, (if p % 2 = 1 then F p else -F p)) -
        (if r % 2 = 1 then F (r+1) else 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have heq : (Icc 1 (r+1) : Finset ℕ) = insert (r+1) (Icc 1 r) := by
        ext p; simp only [mem_Icc,mem_insert]; omega
      have hNot : r+1 ∉ (Icc 1 r : Finset ℕ) := by simp
      rw [heq,sum_insert hNot,sum_insert hNot,ih]
      by_cases h : r % 2 = 1
      · have h' : (r+1)%2 ≠ 1 := by omega
        simp [h,h']
        ring
      · have h' : (r+1)%2 = 1 := by omega
        simp [h,h']
        ring

theorem tail_height_contrast (A B : ℕ → ℕ) (r t : ℕ)
    (ha : A (r+1) = 0) (hb : B (r+1) = 0)
    (hMono : ∀ p ∈ Icc 1 r, B p ≤ A p)
    (hStep : ∀ p ∈ Icc 1 r, A p ≤ B p + 1) :
    (∑ p ∈ Icc 1 r, if p % 2 = 1 then ((A p-t : ℕ) : ℤ) - ((A (p+1)-t : ℕ) : ℤ) else 0) -
      (∑ p ∈ Icc 1 r, if p % 2 = 1 then ((B p-t : ℕ) : ℤ) - ((B (p+1)-t : ℕ) : ℤ) else 0) =
        ∑ p ∈ Icc 1 r, if t < A p then
          (if p % 2 = 1 then (A p : ℤ) - B p else (B p : ℤ) - A p) else 0 := by
  rw [parity_telescope (fun p => ((A p-t : ℕ) : ℤ)),
    parity_telescope (fun p => ((B p-t : ℕ) : ℤ))]
  simp only [ha,hb,Nat.zero_sub,Nat.cast_zero,ite_self,sub_zero,← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  have hmono := hMono p hp
  have hstep := hStep p hp
  by_cases h : t < A p <;> by_cases h' : p%2=1 <;> simp [h,h'] <;> omega


end GridStripeComponent

namespace OMA.R_oeis_a362809_R1

open OMA.S_oeis_a362809 GridStripeComponent Finset

private def boundary (n t : ℕ) : ℕ := profile (2 * rowLen n) (px n) (py n) t

private theorem px_zero (n : ℕ) : px n 0 = 0 := by simp [px]

private theorem px_mono (n : ℕ) : Monotone (px n) := by
  intro p q hpq
  unfold px
  apply sum_le_sum_of_subset
  exact filter_subset_filter _ (Icc_subset_Icc_right hpq)

private theorem py_anti (n : ℕ) : Antitone (py n) := by
  intro p q hpq
  unfold py
  apply Nat.sub_le_sub_left _ n
  apply sum_le_sum_of_subset
  exact filter_subset_filter _ (Icc_subset_Icc_right hpq)

private theorem px_even (n p : ℕ) (hp : p % 2 = 0) : px n p = px n (p-1) := by
  unfold px
  have hs : ((Icc 1 p).filter fun q => q % 2 = 1) =
      ((Icc 1 (p-1)).filter fun q => q % 2 = 1) := by
    ext q
    simp only [mem_filter,mem_Icc]
    omega
  rw [hs]

private theorem py_odd (n p : ℕ) (hp : p % 2 = 1) : py n p = py n (p-1) := by
  unfold py
  have hs : ((Icc 1 p).filter fun q => q % 2 = 0) =
      ((Icc 1 (p-1)).filter fun q => q % 2 = 0) := by
    ext q
    simp only [mem_filter,mem_Icc]
    omega
  rw [hs]

theorem under_diagonal (n i t : ℕ) :
    (i,i+t) ∈ under n ↔ 1 ≤ i ∧ i ≤ boundary n t := by
  change (1 ≤ i+t ∧ ∃ p ∈ Icc 1 (2*rowLen n),
    p % 2 = 1 ∧ px n (p-1) < i ∧ i ≤ px n p ∧ i + t ≤ py n p) ↔ _
  rw [under_profile _ _ _ (px_zero n) (py_anti n) (fun p _ _ h => px_even n p h)]
  change (1 ≤ i+t ∧ 1 ≤ i ∧ i ≤ boundary n t) ↔ _
  omega

theorem srs_diagonal (n i t : ℕ) :
    (i,i+t) ∈ srs n ↔ boundary (n-1) t < i ∧ i ≤ boundary n t := by
  simp only [srs,Set.mem_sdiff,under_diagonal]
  omega

theorem boundary_step (n t : ℕ) :
    boundary n (t+1) ≤ boundary n t ∧ boundary n t ≤ boundary n (t+1)+1 :=
  profile_step _ _ _ _

private theorem boundary_zero_of_le (n t : ℕ) (h : n ≤ t) : boundary n t = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  unfold boundary profile
  apply Finset.sup_le
  intro p hp
  have hh : py n p ≤ t := (Nat.sub_le _ _).trans h
  simp [Nat.sub_eq_zero_of_le hh]

private theorem srs_diagonal_bound {n : ℕ} {c : Cell} (hc : c ∈ srs n) :
    diagonal c ≤ ((n-1 : ℕ) : ℤ) := by
  obtain ⟨_,p,_,_,hi,_,hj⟩ := hc.1
  have ht : py n p ≤ n := Nat.sub_le _ _
  unfold diagonal
  omega

theorem exact_first_part_card (n low : ℕ)
    (hLow : 1 ≤ low) (hLe : low ≤ n-1)
    (hTop : boundary n (n-1) = 1)
    (hPositive : ∀ t, low ≤ t → t ≤ n-1 → boundary (n-1) t < boundary n t)
    (hSeparator : boundary n (low-1) = boundary (n-1) (low-1)) :
    (firstPart n).ncard = ∑ t ∈ Icc low (n-1), (boundary n t - boundary (n-1) t) := by
  have hn : 1 ≤ n := by omega
  have hL : boundary (n-1) (n-1) = 0 := boundary_zero_of_le _ _ le_rfl
  have hOrigin : (1,1+(n-1)) ∈ srs n := (srs_diagonal n 1 (n-1)).mpr (by simp [hL,hTop])
  have hEmpty : ∀ c ∈ srs n, diagonal c ≠ (low : ℤ) - 1 := by
    intro c hc hd
    have heq : (c.1,c.1+(low-1)) = c := by
      ext
      · rfl
      · unfold diagonal at hd
        omega
    rw [← heq, srs_diagonal, hSeparator] at hc
    omega
  have hcomp :
      firstPart n = component (srs n) ⟨(1,1+(n-1)), hOrigin⟩ := by
    have heq : 1+(n-1)=n := by omega
    ext c
    change (∃ (hc : c ∈ srs n) (ht : (1,n) ∈ srs n),
      (srsGraph n).Reachable ⟨(1,n),ht⟩ ⟨c,hc⟩) ↔
        ∃ hc : c ∈ srs n,
          (srsGraph n).Reachable ⟨(1,1+(n-1)),hOrigin⟩ ⟨c,hc⟩
    have hroot (ht : (1,n) ∈ srs n) :
        (⟨(1,n),ht⟩ : srs n) = ⟨(1,1+(n-1)),hOrigin⟩ :=
          Subtype.ext (congrArg (fun b : ℕ => ((1 : ℕ), b)) heq.symm)
    constructor
    · rintro ⟨hc,ht,h⟩
      exact ⟨hc,hroot ht ▸ h⟩
    · rintro ⟨hc,h⟩
      have ht : (1,n) ∈ srs n := by simpa [heq] using hOrigin
      exact ⟨hc,ht,(hroot ht).symm ▸ h⟩
  rw [hcomp]
  exact first_component_card _ _ _ _ _ hL hTop
    (fun t _ _ i => srs_diagonal n i t) hPositive
    (fun t _ _ => ⟨(boundary_step (n-1) t).1,(boundary_step n t).2⟩)
    (fun _ h => srs_diagonal_bound h) hEmpty hLe hOrigin




private theorem row_cutoff (n k : ℕ) : k ≤ rowLen n ↔ k*(k+1) ≤ 2*n := by
  unfold rowLen
  have hz : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  have haux : k ≤ (Nat.sqrt (8*n+1)-1)/2 ↔ 2*k+1 ≤ Nat.sqrt (8*n+1) := by omega
  rw [haux, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

private def triangular (k : ℕ) : ℕ := k*(k+1)/2

private theorem triangular_double (k : ℕ) : 2 * triangular k = k*(k+1) := by
  have h : 2 ∣ k*(k+1) := by
    rcases Nat.even_or_odd k with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine ⟨u*(k+1), ?_⟩
      have he : k = 2*u := by omega
      calc
        k*(k+1) = (2*u)*(k+1) := congrArg (fun x => x*(k+1)) he
        _ = _ := by ring
    · refine ⟨k*(u+1), ?_⟩
      have he : k+1 = 2*(u+1) := by omega
      calc
        k*(k+1) = k*(2*(u+1)) := congrArg (fun x => k*x) he
        _ = _ := by ring
  unfold triangular
  omega

private theorem height_one (n : ℕ) : A235791 n 1 = n := by
  unfold A235791
  norm_num

private theorem height_pos {n k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ rowLen n) :
    0 < A235791 n k := by
  have hpos : (0 : ℚ) < (k : ℚ) := by positivity
  have hc : (k : ℚ)*((k : ℚ)+1) ≤ 2*(n : ℚ) := by exact_mod_cast (row_cutoff n k).mp hkr
  unfold A235791
  apply Int.lt_ceil.mpr
  push_cast
  apply sub_pos.mpr
  apply (lt_div_iff₀ hpos).mpr
  nlinarith

private theorem height_last_zero (n : ℕ) : A235791 n (rowLen n+1) = 0 := by
  let k := rowLen n + 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hpos : (0 : ℚ) < (k : ℚ) := by positivity
  have hu : 2*n < k*(k+1) := by
    apply lt_of_not_ge
    intro h
    have hh := (row_cutoff n k).mpr h
    dsimp [k] at hh
    omega
  have hU : 2*(n+1) ≤ k*(k+1) := by have := triangular_double k; omega
  have hL : (k-1)*k ≤ 2*n := by
    have h := (row_cutoff n (rowLen n)).mp le_rfl
    simpa [k] using h
  have hU' : 2*((n:ℚ)+1) ≤ (k:ℚ)*((k:ℚ)+1) := by exact_mod_cast hU
  have hk' : ((k-1 : ℕ) : ℚ) = (k:ℚ)-1 := by exact Nat.cast_sub hk
  have hL' : ((k:ℚ)-1)*(k:ℚ) ≤ 2*(n:ℚ) := by
    rw [← hk']
    exact_mod_cast hL
  change A235791 n k = 0
  unfold A235791
  apply Int.ceil_eq_iff.mpr
  push_cast
  constructor
  · apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ hpos).mpr
    nlinarith
  · apply sub_nonpos.mpr
    apply (div_le_iff₀ hpos).mpr
    nlinarith

private theorem height_strict {n k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ rowLen n) :
    A235791 n (k+1) < A235791 n k := by
  let F := fun i : ℕ => ((n : ℚ) + 1) / i - ((i : ℚ) + 1) / 2
  have hpos : (0 : ℚ) < (k : ℚ) := by positivity
  have hprod : (0 : ℚ) < (k : ℚ)*((k : ℚ)+1) := by positivity
  have hR : (k : ℚ)*((k : ℚ)+1) ≤ 2*(n : ℚ) := by exact_mod_cast (row_cutoff n k).mp hkr
  have hfrac : (1/2 : ℚ) < ((n : ℚ)+1) / ((k : ℚ)*((k : ℚ)+1)) := by
    apply (lt_div_iff₀ hprod).mpr
    nlinarith
  have heq : F k - F (k+1) = ((n : ℚ)+1) / ((k : ℚ)*((k : ℚ)+1)) + 1/2 := by
    dsimp [F]
    push_cast
    field_simp
    ring
  have hgap : F (k+1) + 1 < F k := by linarith
  change ⌈F (k+1)⌉ < ⌈F k⌉
  have ha := Int.ceil_lt_add_one (F (k+1))
  have hb := Int.le_ceil (F k)
  exact_mod_cast (ha.trans hgap).trans_le hb

private def tailHeight (n k : ℕ) : ℕ :=
  if k = 0 then n else if k ≤ rowLen n then (A235791 n k).toNat else 0

private theorem tail_one (n : ℕ) : tailHeight n 1 = n := by
  by_cases h : 1 ≤ n
  · have hr : 1 ≤ rowLen n := (row_cutoff n 1).mpr (by omega)
    simp [tailHeight,hr,height_one]
  · have hz : n=0 := by omega
    subst n
    decide

private theorem tail_eq_height {n k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ rowLen n+1) :
    (tailHeight n k : ℤ) = A235791 n k := by
  by_cases h : k ≤ rowLen n
  · rw [tailHeight, if_neg (by omega), if_pos h, Int.toNat_of_nonneg (height_pos hk h).le]
  · have he : k = rowLen n+1 := by omega
    subst k
    simp [tailHeight,height_last_zero]

private theorem tail_anti (n : ℕ) : Antitone (tailHeight n) := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases hk : k=0
  · subst k
    rw [tail_one]
    simp [tailHeight]
  · by_cases h : k < rowLen n
    · exact_mod_cast (show (tailHeight n (k+1) : ℤ) ≤ (tailHeight n k : ℤ) by
        rw [tail_eq_height (by omega) (by omega), tail_eq_height (by omega) (by omega)]
        exact (height_strict (by omega) h.le).le)
    · have h0 : tailHeight n (k+1)=0 := by simp [tailHeight,show ¬ k+1 ≤ rowLen n by omega]
      simp [h0]

private theorem tail_leg {n k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ rowLen n) :
    seg n k = tailHeight n k - tailHeight n (k+1) := by
  rw [seg, if_pos hkr, A237591, ← tail_eq_height hk (by omega),
    ← tail_eq_height (by omega : 1 ≤ k+1) (by omega : k+1 ≤ rowLen n+1)]
  omega

private theorem tail_sum (A : ℕ → ℕ) (hA : Antitone A) (p : ℕ) :
    (∑ j ∈ Icc 1 p, (A j - A (j+1))) + A (p+1) = A 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
      have hsplit : (Icc 1 (p+1) : Finset ℕ) = insert (p+1) (Icc 1 p) := by
        ext j; simp only [mem_Icc,mem_insert]; omega
      rw [hsplit,sum_insert (by simp)]
      have h := hA (show p+1 ≤ p+1+1 by omega)
      omega

private theorem boundary_line {n p : ℕ} (hp : p ≤ rowLen n) :
    py n p = px n p + tailHeight n (p+1) := by
  let V := ∑ q ∈ (Icc 1 p).filter (fun q => q % 2 = 0), seg n q
  have hs : px n p + V = ∑ j ∈ Icc 1 p, seg n j := by
    have he : (Icc 1 p).filter (fun q => q%2=0) = (Icc 1 p).filter (fun q => ¬ q%2=1) := by
      ext q
      have hpar : (q % 2 = 0) ↔ ¬ q % 2 = 1 := by omega
      simp only [mem_filter,hpar]
    unfold px V
    rw [he,sum_filter_add_sum_filter_not]
  have ht : (∑ j ∈ Icc 1 p, seg n j) + tailHeight n (p+1) = n := by
    have hz : (∑ j ∈ Icc 1 p, seg n j) =
        ∑ j ∈ Icc 1 p, (tailHeight n j - tailHeight n (j+1)) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      exact tail_leg hl (hu.trans hp)
    rw [hz]
    exact (tail_sum _ (tail_anti n) p).trans (tail_one n)
  change n - V = px n p + tailHeight n (p+1)
  omega

theorem boundary_formula {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    boundary n t = ∑ p ∈ Icc 1 (rowLen n), if p % 2 = 1 then
      (tailHeight n p-t) - (tailHeight n (p+1)-t) else 0 := by
  have hr : 0 < rowLen n := (row_cutoff n 1).mpr (by omega)
  apply profile_sum _ _ _ _ _ hr (by omega) (px_zero n) (px_mono n) (py_anti n)
    (tail_anti n) (by simp [tailHeight]) (fun _ h => boundary_line h)
    (fun p _ h => py_odd n p h) (fun p _ h => px_even n p h)
  intro p hp
  unfold px
  apply sum_congr rfl
  intro k hk
  obtain ⟨hkl,hku⟩ := mem_Icc.mp (mem_filter.mp hk).1
  exact tail_leg hkl (hku.trans hp)




private theorem rat_ceil_div_succ (a k : ℤ) (hk : 0 < k) :
    ⌈((a : ℚ)+1)/(k : ℚ)⌉ = a / k + 1 := by
  have hK : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have h₀ := Int.emod_nonneg a (ne_of_gt hk)
  have h₁ := Int.emod_lt_of_pos a hk
  have h₂ := Int.emod_add_mul_ediv a k
  have hL : (a/k)*k < a+1 := by rw [mul_comm]; omega
  have hU : a+1 ≤ (a/k+1)*k := by rw [add_mul, mul_comm (a/k) k, one_mul]; omega
  apply Int.ceil_eq_iff.mpr
  push_cast
  rw [add_sub_cancel_right]
  exact ⟨(lt_div_iff₀ hK).mpr (by exact_mod_cast hL),
    (div_le_iff₀ hK).mpr (by exact_mod_cast hU)⟩

private theorem height_ediv {n k : ℕ} (hk : 1 ≤ k) :
    A235791 n k = ((n : ℤ) - (triangular k : ℤ)) / (k : ℤ) + 1 := by
  have hK : (0 : ℚ) < (k : ℚ) := by positivity
  have hT : 2*(triangular k : ℚ) = (k : ℚ)*((k : ℚ)+1) := by
    exact_mod_cast triangular_double k
  have hEq : ((n : ℚ)+1)/(k : ℚ)-((k : ℚ)+1)/2 =
      (((((n : ℤ)-(triangular k : ℤ)) : ℤ) : ℚ) + 1)/((k : ℤ) : ℚ) := by
    push_cast
    field_simp [hK.ne']
    nlinarith
  unfold A235791
  rw [hEq]
  simpa using rat_ceil_div_succ ((n : ℤ)-(triangular k : ℤ)) (k : ℤ) (by exact_mod_cast hk)

private theorem ediv_step (a k : ℤ) (hk : 0 < k) :
    a / k - (a-1) / k = if k ∣ a then 1 else 0 := by
  have h₀ := Int.emod_nonneg a (ne_of_gt hk)
  have h₁ := Int.emod_lt_of_pos a hk
  have h₂ := Int.emod_add_mul_ediv a k
  by_cases hD : k ∣ a
  · have hmod : a%k=0 := Int.dvd_iff_emod_eq_zero.mp hD
    have he : (k-1) + k * (a/k-1) = a-1 := by
      rw [mul_sub, mul_one]; omega
    have hq : (a-1)/k = a/k-1 :=
      ((Int.ediv_emod_unique'' (a := a-1) (b := k) (r := k-1) (q := a/k-1)
        (ne_of_gt hk)).mpr ⟨he, by omega, by rw [abs_of_pos hk]; omega⟩).1
    simp [hD,hq]
  · have hmod : a%k≠0 := fun e => hD (Int.dvd_iff_emod_eq_zero.mpr e)
    have he : (a%k-1)+k*(a/k)=a-1 := by omega
    have hq : (a-1)/k = a/k :=
      ((Int.ediv_emod_unique'' (a := a-1) (b := k) (r := a%k-1) (q := a/k)
        (ne_of_gt hk)).mpr ⟨he, by omega, by rw [abs_of_pos hk]; omega⟩).1
    simp [hD,hq]

private theorem triangular_odd (k : ℕ) (ho : k%2=1) :
    triangular k = k*((k+1)/2) := by
  have h := triangular_double k
  have he : 2*((k+1)/2)=k+1 := by omega
  have hc := congrArg (fun x : ℕ => k*x) he
  nlinarith

private theorem triangular_even (k : ℕ) (he : k%2=0) :
    triangular k = k*(k/2)+k/2 := by
  have h := triangular_double k
  have he' : 2*(k/2)=k := by omega
  have hc := congrArg (fun x : ℕ => k*x) he'
  nlinarith

private theorem dvd_sub_mul_iff (k a b : ℤ) :
    k ∣ a-k*b ↔ k ∣ a := by
  constructor
  · intro h
    simpa using dvd_add h (dvd_mul_right k b)
  · intro h
    exact dvd_sub h (dvd_mul_right k b)

theorem height_marker {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hR : k ≤ rowLen n) :
    A235791 n k - A235791 (n-1) k = A237048 n k := by
  have hn' : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := by exact Nat.cast_sub hn
  rw [height_ediv hk, height_ediv hk, hn']
  rw [show (n : ℤ)-1-(triangular k : ℤ) = (n : ℤ)-(triangular k : ℤ)-1 by ring]
  have hs := ediv_step ((n:ℤ)-(triangular k:ℤ)) (k:ℤ) (by exact_mod_cast hk)
  rw [show ((n : ℤ) - ↑(triangular k)) / ↑k + 1 - (((n : ℤ) - ↑(triangular k) - 1) / ↑k + 1) =
    ((n : ℤ) - ↑(triangular k)) / ↑k - ((n : ℤ) - ↑(triangular k) - 1) / ↑k by ring, hs]
  unfold A237048
  by_cases hO : k%2=1
  · have hDiv : ((k : ℤ) ∣ (n : ℤ)-(triangular k : ℤ)) ↔ k ∣ n := by
      rw [triangular_odd k hO, Nat.cast_mul, dvd_sub_mul_iff, Int.natCast_dvd_natCast]
    simp only [if_pos hO, hDiv]
  · have hE : k%2=0 := by omega
    have hc : k/2 ≤ n := by
      have h := (row_cutoff n k).mp hR
      exact (Nat.div_le_self k 2).trans (by nlinarith)
    have hc' : ((n-k/2 : ℕ) : ℤ) = (n : ℤ) - (k/2 : ℕ) := by exact Nat.cast_sub hc
    have hDiv : ((k : ℤ) ∣ (n : ℤ)-(triangular k : ℤ)) ↔ k ∣ n-k/2 := by
      rw [triangular_even k hE, Nat.cast_add, Nat.cast_mul,
        show (n:ℤ)-((k:ℤ)*((k/2:ℕ):ℤ)+((k/2:ℕ):ℤ)) =
          ((n:ℤ)-((k/2:ℕ):ℤ))-(k:ℤ)*((k/2:ℕ):ℤ) by ring,
        dvd_sub_mul_iff, ← hc', Int.natCast_dvd_natCast]
    simp only [if_neg hO, hDiv]




private theorem row_mono {n m : ℕ} (h : n ≤ m) : rowLen n ≤ rowLen m :=
  (row_cutoff m (rowLen n)).mpr <|
    ((row_cutoff n (rowLen n)).mp le_rfl).trans (by omega)

private theorem row_pred {n k : ℕ} (hk : 1 ≤ k) (hR : k ≤ rowLen n) :
    k ≤ rowLen (n-1)+1 := by
  have hh := (row_cutoff n k).mp hR
  have hn : 1 ≤ n := by nlinarith
  have hprev : (k-1)*((k-1)+1) ≤ 2*(n-1) := by
    rw [show k-1+1=k by omega]
    have hk' : k-1+1=k := by omega
    have hn' : n-1+1=n := by omega
    nlinarith
  have hh' := (row_cutoff (n-1) (k-1)).mpr hprev
  omega

private theorem tail_after {n p : ℕ} (hp : rowLen n < p) : tailHeight n p = 0 := by
  simp [tailHeight, show p ≠ 0 by omega, not_le_of_gt hp]

private theorem tail_height_strict {n p : ℕ} (hp : 1 ≤ p) (hR : p ≤ rowLen n) :
    tailHeight n (p+1) < tailHeight n p := by
  have hL := tail_eq_height (n := n) (k := p+1) (by omega) (by omega)
  have hU := tail_eq_height (n := n) (k := p) hp (by omega)
  have h := height_strict hp hR
  omega

private theorem boundary_cast_sum (n r t : ℕ) (hR : rowLen n ≤ r) :
    (boundary n t : ℤ) = ∑ p ∈ Icc 1 r, if p % 2 = 1 then
      ((tailHeight n p-t : ℕ) : ℤ) - ((tailHeight n (p+1)-t : ℕ) : ℤ) else 0 := by
  have hsum : (boundary n t : ℤ) =
      ∑ p ∈ Icc 1 (rowLen n), if p % 2 = 1 then
        ((tailHeight n p-t : ℕ) : ℤ) - ((tailHeight n (p+1)-t : ℕ) : ℤ) else 0 := by
    by_cases hn : 1 ≤ n
    · rw [boundary_formula hn t, Nat.cast_sum]
      apply sum_congr rfl
      intro p _
      by_cases hp : p % 2 = 1
      · simp only [if_pos hp]
        rw [Nat.cast_sub (Nat.sub_le_sub_right ((tail_anti n) (by omega : p ≤ p+1)) t)]
      · simp [hp]
    · have hz : n=0 := by omega
      subst n
      have h0 : rowLen 0 = 0 := by decide
      rw [boundary_zero_of_le 0 t (Nat.zero_le t),h0]
      simp
  rw [hsum]
  apply sum_subset (Icc_subset_Icc_right hR)
  intro p hp hnot
  have hL : rowLen n < p := by simp only [mem_Icc] at hp hnot; omega
  rw [tail_after hL,tail_after (show rowLen n < p+1 by omega)]
  simp

private theorem marker_range (n p : ℕ) : 0 ≤ A237048 n p ∧ A237048 n p ≤ 1 := by
  unfold A237048
  split_ifs <;> decide

private theorem leg_sign (p : ℕ) :
    (-1 : ℤ)^(p+1) = if p%2=1 then 1 else -1 := by
  by_cases h : p%2=1
  · have hE : Even (p+1) := ⟨(p+1)/2, by omega⟩
    rw [if_pos h,hE.neg_one_pow]
  · have hO : Odd (p+1) := ⟨p/2, by omega⟩
    rw [if_neg h,hO.neg_one_pow]

theorem boundary_width_sum {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (boundary n t : ℤ) - (boundary (n-1) t : ℤ) =
      ∑ p ∈ Icc 1 (rowLen n), if t < tailHeight n p then
        (-1 : ℤ) ^ (p+1) * A237048 n p else 0 := by
  let r := rowLen n
  have hr : rowLen (n-1) ≤ r := row_mono (Nat.sub_le _ _)
  have ha : tailHeight n (r+1) = 0 := tail_after (by dsimp [r]; omega)
  have hb : tailHeight (n-1) (r+1) = 0 := tail_after (by omega)
  have hd : ∀ p ∈ Icc 1 r,
      (tailHeight n p : ℤ) - tailHeight (n-1) p = A237048 n p := by
    intro p hp
    obtain ⟨hL,hU⟩ := mem_Icc.mp hp
    rw [tail_eq_height hL (by omega),tail_eq_height hL (row_pred hL hU)]
    exact height_marker hn hL hU
  have h1 : ∀ p ∈ Icc 1 r, tailHeight (n-1) p ≤ tailHeight n p := by
    intro p hp
    have h := hd p hp
    have h' := (marker_range n p).1
    omega
  have h2 : ∀ p ∈ Icc 1 r, tailHeight n p ≤ tailHeight (n-1) p+1 := by
    intro p hp
    have h := hd p hp
    have h' := (marker_range n p).2
    omega
  rw [boundary_cast_sum n r t (le_refl _), boundary_cast_sum (n-1) r t hr,
    tail_height_contrast _ _ _ _ ha hb h1 h2]
  apply sum_congr rfl
  intro p hp
  by_cases ht : t < tailHeight n p
  · rw [if_pos ht,if_pos ht,leg_sign]
    by_cases h : p%2=1
    · rw [if_pos h,if_pos h,one_mul,hd p hp]
    · rw [if_neg h,if_neg h,neg_one_mul,← hd p hp]
      ring
  · rw [if_neg ht,if_neg ht]

theorem boundary_width_band {n p t : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hpr : p ≤ rowLen n) (hl : tailHeight n (p+1) ≤ t) (hu : t < tailHeight n p) :
    (boundary n t : ℤ) - (boundary (n-1) t : ℤ) = A249223 n p := by
  rw [boundary_width_sum hn t,A249223]
  let f := fun q => if t < tailHeight n q then (-1 : ℤ)^(q+1)*A237048 n q else 0
  change (∑ q ∈ Icc 1 (rowLen n), f q) = ∑ q ∈ Icc 1 p, (-1 : ℤ)^(q+1)*A237048 n q
  calc
    _ = ∑ q ∈ Icc 1 p, f q := by
      symm
      apply sum_subset (Icc_subset_Icc_right hpr)
      intro q hq hnot
      have hpq : p+1 ≤ q := by simp only [mem_Icc] at hq hnot; omega
      simp [f,not_lt_of_ge (((tail_anti n) hpq).trans hl)]
    _ = _ := by
      apply sum_congr rfl
      intro q hq
      simp [f,hu.trans_le ((tail_anti n) (mem_Icc.mp hq).2)]

private theorem boundary_top (n : ℕ) (hn : 1 ≤ n) : boundary n (n-1)=1 := by
  have hr : 1 ≤ rowLen n := (row_cutoff n 1).mpr (by omega)
  have hGap : tailHeight n 2 < n := by
    simpa only [tail_one] using tail_height_strict (n := n) (by decide : 1 ≤ 1) hr
  have h := boundary_width_band (n := n) (p := 1) (t := n-1) hn (by decide) hr
    (by change tailHeight n 2 ≤ n-1; omega) (by rw [tail_one]; omega)
  rw [boundary_zero_of_le _ _ le_rfl] at h
  have hW : A249223 n 1 = 1 := by simp [A249223,A237048]
  omega



private theorem before_first_zero_band {n j t : ℕ} (hj : 2 ≤ j)
    (hLow : tailHeight n j ≤ t) (hTop : t < n) :
    ∃ p ∈ Icc 1 (j-1), tailHeight n (p+1) ≤ t ∧ t < tailHeight n p := by
  have hx : ∃ p, p ∈ Icc 1 (j-1) ∧ tailHeight n (p+1) ≤ t :=
    ⟨j-1, mem_Icc.mpr ⟨by omega,le_rfl⟩, by simpa [show j-1+1=j by omega] using hLow⟩
  let p := Nat.find hx
  have hp := Nat.find_spec hx
  refine ⟨p,hp.1,hp.2,?_⟩
  by_contra! h
  by_cases h1 : p=1
  · rw [h1,tail_one] at h
    omega
  · have hpL := (mem_Icc.mp hp.1).1
    apply Nat.find_min hx (show p-1 < Nat.find hx by omega)
    refine ⟨mem_Icc.mpr ⟨by omega, (Nat.sub_le p 1).trans (mem_Icc.mp hp.1).2⟩,?_⟩
    simpa [show p-1+1=p by omega] using h

/-- Exact area of the first graph component when the first zero width occurs in the upper
half of the Dyck diagram. -/
theorem first_area_leg_formula {n j : ℕ} (hn : 1 ≤ n) (hj : 2 ≤ j)
    (hjR : j ≤ rowLen n) (hZ : A249223 n j = 0)
    (hP : ∀ p ∈ Icc 1 (j-1), 0 < A249223 n p) :
    (firstPart n).ncard =
      ∑ p ∈ Icc 1 (j-1), seg n p * (A249223 n p).toNat := by
  let lower := tailHeight n j
  have hlow : 1 ≤ lower := by
    have htail := tail_eq_height (n := n) (k := j) (by omega) (by omega)
    have h := height_pos (n := n) (k := j) (by omega) hjR
    omega
  have hle : lower ≤ n-1 := by
    have h1 : tailHeight n 2 < n := by
      have hr : 1 ≤ rowLen n := by omega
      simpa [tail_one] using tail_height_strict (n := n) (p := 1) (by decide) hr
    have h := tail_anti n hj
    omega
  have hSep : boundary n (lower-1) = boundary (n-1) (lower-1) := by
    have hlt := tail_height_strict (n := n) (p := j) (by omega) hjR
    have h := boundary_width_band (n := n) (p := j) (t := lower-1) hn (by omega) hjR
      (by dsimp [lower]; omega) (by omega)
    omega
  have hPositive : ∀ t, lower ≤ t → t ≤ n-1 → boundary (n-1) t < boundary n t := by
    intro t htL htU
    obtain ⟨p,hp,hL,hU⟩ := before_first_zero_band (n := n) (j := j) hj htL (by omega)
    have h := hP p hp
    have hp' := mem_Icc.mp hp
    have he := boundary_width_band hn hp'.1 (by omega) hL hU
    omega
  rw [exact_first_part_card n lower hlow hle (boundary_top n hn) hPositive hSep]
  let bands := fun p => Ico (tailHeight n (p+1)) (tailHeight n p)
  have hPart : Icc lower (n-1) = (Icc 1 (j-1)).biUnion bands := by
    ext t
    constructor
    · intro ht
      obtain ⟨htL,htU⟩ := mem_Icc.mp ht
      obtain ⟨p,hp,hL,hU⟩ := before_first_zero_band (n := n) (j := j) hj htL (by omega)
      exact mem_biUnion.mpr ⟨p,hp,mem_Ico.mpr ⟨hL,hU⟩⟩
    · intro ht
      obtain ⟨p,hp,ht⟩ := mem_biUnion.mp ht
      obtain ⟨hpL,hpU⟩ := mem_Icc.mp hp
      obtain ⟨htL,htU⟩ := mem_Ico.mp ht
      change tailHeight n (p+1) ≤ t at htL
      change t < tailHeight n p at htU
      have hh := (tail_anti n) (show p+1 ≤ j by omega)
      have hT := (tail_anti n) hpL
      rw [tail_one] at hT
      exact mem_Icc.mpr ⟨hh.trans htL, by omega⟩
  have hdisj : ((Icc 1 (j-1) : Finset ℕ) : Set ℕ).PairwiseDisjoint bands := by
    intro p hp q hq hne
    change Disjoint (bands p) (bands q)
    rw [disjoint_left]
    intro t htp htq
    obtain ⟨hpL,hpU⟩ := mem_Ico.mp htp
    obtain ⟨hqL,hqU⟩ := mem_Ico.mp htq
    change tailHeight n (p+1) ≤ t at hpL
    change t < tailHeight n p at hpU
    change tailHeight n (q+1) ≤ t at hqL
    change t < tailHeight n q at hqU
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · have h := (tail_anti n) (show p+1 ≤ q by omega)
      omega
    · have h := (tail_anti n) (show q+1 ≤ p by omega)
      omega
  rw [hPart,sum_biUnion hdisj]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpL,hpU⟩ := mem_Icc.mp hp
  have hpr : p ≤ rowLen n := by omega
  have hconst : (∑ t ∈ bands p, (boundary n t - boundary (n-1) t)) =
      ∑ _ ∈ bands p, (A249223 n p).toNat := by
    apply sum_congr rfl
    intro t ht
    obtain ⟨htL,htU⟩ := mem_Ico.mp ht
    have he := boundary_width_band hn hpL hpr htL htU
    omega
  rw [hconst,sum_const,nsmul_eq_mul,Nat.card_Ico,tail_leg hpL hpr]
  rfl



private theorem family_marker {v k : ℕ} (hv : 13 ≤ v) (hOdd : ¬ 2 ∣ v)
    (h3dvd : ¬ 3 ∣ v) (h5 : ¬ 5 ∣ v) (h7 : ¬ 7 ∣ v) (h11 : ¬ 11 ∣ v)
    (hk : 1 ≤ k) (hK : k ≤ 12) :
    A237048 (6*v) k = if k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 12 then 1 else 0 := by
  interval_cases k <;> norm_num [A237048] <;> omega

private theorem family_width {v k : ℕ} (hv : 13 ≤ v) (hOdd : ¬ 2 ∣ v)
    (h3dvd : ¬ 3 ∣ v) (h5 : ¬ 5 ∣ v) (h7 : ¬ 7 ∣ v) (h11 : ¬ 11 ∣ v)
    (hk : 1 ≤ k) (hK : k ≤ 12) :
    A249223 (6*v) k = if k = 3 then 2 else if k = 12 then 0 else 1 := by
  unfold A249223
  calc
    _ = ∑ j ∈ Icc 1 k, (-1 : ℤ) ^ (j+1) *
        (if j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 12 then 1 else 0) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      rw [family_marker hv hOdd h3dvd h5 h7 h11 h1 (h2.trans hK)]
    _ = _ := by interval_cases k <;> decide

private theorem family_height {v : ℕ} (hOdd : ¬ 2 ∣ v) :
    A235791 (6*v) 1 = 6*v ∧ A235791 (6*v) 3 = 2*v-1 ∧
    A235791 (6*v) 4 = (3*v-3)/2 ∧ A235791 (6*v) 12 = ((v : ℤ)-11)/2 := by
  rw [height_ediv (k := 1) (by decide),height_ediv (k := 3) (by decide),
    height_ediv (k := 4) (by decide),height_ediv (k := 12) (by decide)]
  norm_num [triangular]
  omega

private theorem family_row {v : ℕ} (hv : 13 ≤ v) : 12 ≤ rowLen (6*v) := by
  rw [row_cutoff]
  omega

private theorem family_first_area {v : ℕ} (hv : 13 ≤ v) (hOdd : ¬ 2 ∣ v)
    (h3dvd : ¬ 3 ∣ v) (h5 : ¬ 5 ∣ v) (h7 : ¬ 7 ∣ v) (h11 : ¬ 11 ∣ v) :
    (firstPart (6*v)).ncard = 6*(v+1) := by
  have w := @family_width v
  have wr := family_row hv
  have ha := first_area_leg_formula (n := 6*v) (j := 12) (by omega) (by decide) wr
    (by rw [w hv hOdd h3dvd h5 h7 h11 (by decide) (by decide)]; decide)
    (by
      intro k hk
      obtain ⟨hl,hu⟩ := mem_Icc.mp hk
      rw [w hv hOdd h3dvd h5 h7 h11 hl (by omega)]
      split_ifs <;> omega)
  have hSum : (∑ k ∈ Icc 1 (12-1), seg (6*v) k * (A249223 (6*v) k).toNat) =
      ∑ k ∈ Icc 1 (12-1), seg (6*v) k * (if k = 3 then 2 else 1) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    rw [w hv hOdd h3dvd h5 h7 h11 hl (by omega)]
    have hne : k ≠ 12 := by omega
    by_cases h3 : k = 3 <;> simp only [if_pos,if_neg,h3,hne] <;> rfl
  rw [hSum] at ha
  have hTel : (∑ k ∈ Icc 1 (11 : ℕ), seg (6*v) k * (if k = 3 then 2 else 1)) =
      tailHeight (6*v) 1 - tailHeight (6*v) 12 + seg (6*v) 3 := by
    have hB : ∀ k ∈ Icc 1 (11 : ℕ), seg (6*v) k * (if k = 3 then 2 else 1) =
        seg (6*v) k + (if k = 3 then seg (6*v) 3 else 0) := by
      intro k hk
      split_ifs with h <;> simp [h, mul_two]
    rw [sum_congr rfl hB,sum_add_distrib,sum_ite_eq' _ _ _]
    norm_num
    -- Rewrite the interval of segment lengths using the exact height drops.
    have hseg : ∀ p ∈ Icc 1 (11 : ℕ), (seg (6*v) p : ℤ) =
        (tailHeight (6*v) p : ℤ) - tailHeight (6*v) (p+1) := by
      intro p hp
      obtain ⟨hl,hu⟩ := mem_Icc.mp hp
      rw [tail_leg (n := 6*v) hl (by omega),Nat.cast_sub ((tail_anti (6*v)) (by omega))]
    have hcast : ((∑ k ∈ Icc 1 (11 : ℕ), seg (6*v) k : ℕ) : ℤ) =
        (tailHeight (6*v) 1 : ℤ) - tailHeight (6*v) 12 := by
      rw [Nat.cast_sum,sum_congr rfl hseg]
      norm_num [show Icc 1 (11 : ℕ) = {1,2,3,4,5,6,7,8,9,10,11} by decide]
      ring
    omega
  change (firstPart (6*v)).ncard = _ at ha
  rw [hTel] at ha
  have hf := family_height hOdd
  have h1 := tail_eq_height (n := 6*v) (k := 1) (by decide) (by omega)
  have h3 := tail_eq_height (n := 6*v) (k := 3) (by decide) (by omega)
  have h4 := tail_eq_height (n := 6*v) (k := 4) (by decide) (by omega)
  have h12 := tail_eq_height (n := 6*v) (k := 12) (by decide) (by omega)
  rw [tail_leg (n := 6*v) (k := 3) (by decide) (by omega)] at ha
  change (firstPart (6*v)).ncard = tailHeight (6*v) 1 - tailHeight (6*v) 12 +
    (tailHeight (6*v) 3 - tailHeight (6*v) 4) at ha
  omega


/-- A rough solution of the divisor-sum equation yields a specific counterexample to A362809. -/
theorem divisor_sum_counterexample {v : ℕ} (hcop : Nat.Coprime 2310 v)
    (heq : 2 * ArithmeticFunction.sigma 1 v = 3 * (v + 1)) :
    1 ≤ 6*v ∧ 3 * (firstPart (6*v)).ncard = ArithmeticFunction.sigma 1 (6*v) ∧
      3 ∈ Icc 1 (rowLen (6*v)) ∧
      (∀ j ∈ Icc 1 3, A249223 (6*v) j ≠ 0) ∧ 1 < A249223 (6*v) 3 := by
  have prime_not_dvd (p : ℕ) (hp : p.Prime) (hd : p ∣ 2310) : ¬ p ∣ v :=
    hp.coprime_iff_not_dvd.mp (hcop.of_dvd_left hd)
  have hOdd := prime_not_dvd 2 (by decide) (by decide)
  have h3 := prime_not_dvd 3 (by decide) (by decide)
  have h5 := prime_not_dvd 5 (by decide) (by decide)
  have h7 := prime_not_dvd 7 (by decide) (by decide)
  have h11 := prime_not_dvd 11 (by decide) (by decide)
  have hv : 13 ≤ v := by
    by_contra! h
    interval_cases v <;> first | contradiction | exact (by decide : ¬ _) heq
  have hr := family_row hv
  have ha := family_first_area hv hOdd h3 h5 h7 h11
  have hs := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
    (hcop.of_dvd_left (by decide : 6 ∣ 2310))
  refine ⟨by omega, ?_, mem_Icc.mpr ⟨by decide,by omega⟩, ?_, ?_⟩
  · have h6 : ArithmeticFunction.sigma 1 6 = 12 := by decide
    rw [ha,hs,h6]
    omega
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    rw [family_width hv hOdd h3 h5 h7 h11 hl (by omega)]
    split_ifs <;> omega
  · rw [family_width hv hOdd h3 h5 h7 h11 (by decide) (by decide)]
    decide

private theorem odd_input_width_one {n k : ℕ} (hn : 1 ≤ n) (hOdd : ¬2 ∣ n)
    (hk : k ∈ Icc 1 (rowLen n)) (hBefore : ∀ j ∈ Icc 1 k, A249223 n j ≠ 0) :
    A249223 n k ≤ 1 := by
  have h2 : A249223 n 2 = 0 := by
    have hd : 2 ∣ n-1 := by omega
    unfold A249223
    rw [show Icc 1 (2 : ℕ) = {1,2} by decide]
    norm_num [A237048, hd]
  have hk := (mem_Icc.mp hk).1
  have hk1 : k = 1 := by
    by_contra hne
    exact hBefore 2 (mem_Icc.mpr ⟨by decide,by omega⟩) h2
  subst k
  simp [A249223,A237048]

/-- The first positive run has an upper-half separator, so only a numeric
inequality in the heights and widths remains. -/
def H1 : Prop :=
  ∀ n j : ℕ, 1 ≤ n → 2 ∣ n → 2 ≤ j → j ≤ rowLen n → A249223 n j = 0 →
    (∀ p ∈ Icc 1 (j-1), 0 < A249223 n p) →
    3 * (∑ p ∈ Icc 1 (j-1), seg n p * (A249223 n p).toNat) =
      ArithmeticFunction.sigma 1 n →
    ∀ p ∈ Icc 1 (j-1), A249223 n p ≤ 1

/-- Remaining even inputs, where the upper-half width profile has no zero
preceded by a strictly positive run. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 ∣ n →
    (¬ ∃ j, 2 ≤ j ∧ j ≤ rowLen n ∧ A249223 n j = 0 ∧
      ∀ p ∈ Icc 1 (j-1), 0 < A249223 n p) →
    3 * (firstPart n).ncard = ArithmeticFunction.sigma 1 n →
    ∀ k ∈ Icc 1 (rowLen n), (∀ j ∈ Icc 1 k, A249223 n j ≠ 0) → A249223 n k ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362809.main := by
  intro h1 h2 n hn hArea k hk hBefore
  by_cases hEven : 2 ∣ n
  · by_cases hCut : ∃ j, 2 ≤ j ∧ j ≤ rowLen n ∧ A249223 n j = 0 ∧
        ∀ p ∈ Icc 1 (j-1), 0 < A249223 n p
    · obtain ⟨j,hj,hjR,hz,hp⟩ := hCut
      have hk1 := (mem_Icc.mp hk).1
      have hkj : k < j := by
        by_contra! h
        exact hBefore j (mem_Icc.mpr ⟨by omega,h⟩) hz
      rw [first_area_leg_formula hn hj hjR hz hp] at hArea
      exact h1 n j hn hEven hj hjR hz hp hArea k (mem_Icc.mpr ⟨hk1,by omega⟩)
    · exact h2 n hn hEven hCut hArea k hk hBefore
  · exact odd_input_width_one hn hEven hk hBefore

end OMA.R_oeis_a362809_R1
