import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H3_R2

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1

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
    (h1277 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1277,1,false)] 1279 2 (10^21))
    (h1279 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1279,1,false)] 1281 2 (10^21))
    (h1283 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1283,1,false)] 1285 2 (10^21))
    (h1289 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1289,1,false)] 1291 2 (10^21))
    (h1291 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1291,1,false)] 1293 2 (10^21))
    (h1297 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1297,1,false)] 1299 2 (10^21))
    (h1301 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1301,1,false)] 1303 2 (10^21))
    (hrest3 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false)] 1303 3 (10^21)) :
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false)] 1261 3 (10^21) := by
  subst hcl
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : 1303 ≤ q
  · exact hrest3 xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  have hq3 : q = 1277 ∨ q = 1279 ∨ q = 1283 ∨ q = 1289 ∨ q = 1291 ∨ q = 1297 ∨ q = 1301 := by
    obtain ⟨k, rfl⟩ := hqodd
    have hk1 : 630 ≤ k := by omega
    have hk2 : k ≤ 650 := by omega
    interval_cases k <;> first | (norm_num at hqp; done) | norm_num
  have hR : ∀ p : ℕ, p = q → (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (p, 1, false) (q, a) :=
    fun p hp => ⟨hqp, hp, ha, by intro h; cases h⟩
  have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
      (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.append_assoc]; exact hpp
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have key := h1277 (xs ++ [(1277, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1277 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1279 (xs ++ [(1279, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1279 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1283 (xs ++ [(1283, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1283 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1289 (xs ++ [(1289, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1289 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1291 (xs ++ [(1291, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1291 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1297 (xs ++ [(1297, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1297 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1301 (xs ++ [(1301, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1301 rfl), hrest, rfl⟩ hpp'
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
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1283,1,false)] 1285 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1289,1,false)] 1291 2 (10^21)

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
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1291,1,false)] 1293 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1297,1,false)] 1299 2 (10^21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H3_R2.H1 := by
  intro h1 h2 hconj
  obtain ⟨h1277, h1279, h1301, hrest⟩ := hconj
  obtain ⟨h1283, h1289⟩ := h1
  obtain ⟨h1291, h1297⟩ := h2
  have L := link _ rfl
  exact L h1277 h1279 h1283 h1289 h1291 h1297 h1301 hrest

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1
