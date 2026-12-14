import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih
private lemma link (closes : List (ℕ × ℕ × Bool) → ℕ → ℕ → ℕ → Prop)
    (hcl : closes = fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False)
    (h1409 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1409,1,false)] 1411 2 (10^21))
    (h1423 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1423,1,false)] 1425 2 (10^21))
    (h1427 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1427,1,false)] 1429 2 (10^21))
    (h1429 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1429,1,false)] 1431 2 (10^21))
    (h1433 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1433,1,false)] 1435 2 (10^21))
    (h1439 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1439,1,false)] 1441 2 (10^21))
    (h1447 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1447,1,false)] 1449 2 (10^21))
    (h1451 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1451,1,false)] 1453 2 (10^21))
    (h1453 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1453,1,false)] 1455 2 (10^21))
    (hrest3 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false)] 1455 3 (10^21)) :
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false)] 1401 3 (10^21) := by
  subst hcl
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : 1455 ≤ q
  · exact hrest3 xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  have hq3 : q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429 ∨ q = 1433 ∨ q = 1439 ∨ q = 1447 ∨ q = 1451 ∨ q = 1453 := by
    obtain ⟨k, rfl⟩ := hqodd
    have hk1 : 700 ≤ k := by omega
    have hk2 : k ≤ 726 := by omega
    interval_cases k <;> first | (norm_num at hqp; done) | norm_num
  have hR : ∀ p : ℕ, p = q → (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (p, 1, false) (q, a) :=
    fun p hp => ⟨hqp, hp, ha, by intro h; cases h⟩
  have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
      (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.append_assoc]; exact hpp
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have key := h1409 (xs ++ [(1409, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1409 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1423 (xs ++ [(1423, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1423 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1427 (xs ++ [(1427, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1427 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1429 (xs ++ [(1429, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1429 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1433 (xs ++ [(1433, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1433 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1439 (xs ++ [(1439, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1439 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1447 (xs ++ [(1447, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1447 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1451 (xs ++ [(1451, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1451 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1453 (xs ++ [(1453, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1453 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1409,1,false)] 1411 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1423,1,false)] 1425 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1427,1,false)] 1429 2 (10^21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1429,1,false)] 1431 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1433,1,false)] 1435 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1439,1,false)] 1441 2 (10^21)

def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1447,1,false)] 1449 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1451,1,false)] 1453 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1327,1,false),(1453,1,false)] 1455 2 (10^21)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 hrest
  obtain ⟨b1409, b1423, b1427⟩ := h1
  obtain ⟨b1429, b1433, b1439⟩ := h2
  obtain ⟨b1447, b1451, b1453⟩ := h3
  have L := link _ rfl
  exact L b1409 b1423 b1427 b1429 b1433 b1439 b1447 b1451 b1453 hrest

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
