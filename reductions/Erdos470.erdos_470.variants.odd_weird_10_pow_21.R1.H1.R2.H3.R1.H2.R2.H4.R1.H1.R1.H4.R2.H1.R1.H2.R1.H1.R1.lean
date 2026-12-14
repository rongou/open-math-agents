import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1

/-! Split of the piece Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1 (odd weird numbers below 10^21, prefix 3^2*5*7, four more primes from 175)
by the first new prime q and its exponent. The premises of the piece already close q = 311 and q at least 319,
and, with the second prime at least 339, also q = 313 and q = 317. What is left is q from 179 to 307 (all exponents),
q = 313 with the second prime below 339, and q = 317 with the second prime below 339. These 47 cases (exponent
splits of the small q: exactly 1, exactly 2, at least 3, or exactly 1, at least 2) are grouped into H1..H4, each
in the same window form as the earlier reductions (closes with an upper limit for the first remaining prime).
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  let c := fun (p a : ℕ) (ex : Bool) (next upper : ℕ) =>
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] next upper 3 (10 ^ 21)
  c 197 2 true 199 0 ∧
    c 251 2 false 253 0 ∧
    c 307 1 false 309 0 ∧
    c 181 2 true 183 0 ∧
    c 239 2 false 241 0 ∧
    c 227 1 true 229 0 ∧
    c 191 1 true 193 0 ∧
    c 199 3 false 201 0 ∧
    c 293 1 false 295 0 ∧
    c 193 2 true 195 0 ∧
    c 269 1 false 271 0 ∧
    c 283 1 false 285 0

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  let c := fun (p a : ℕ) (ex : Bool) (next upper : ℕ) =>
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] next upper 3 (10 ^ 21)
  c 181 1 true 183 0 ∧
    c 197 3 false 199 0 ∧
    c 251 1 true 253 0 ∧
    c 179 2 true 181 0 ∧
    c 191 2 true 193 0 ∧
    c 229 1 true 231 0 ∧
    c 199 2 true 201 0 ∧
    c 211 1 true 213 0 ∧
    c 211 2 true 213 0 ∧
    c 179 1 true 181 0 ∧
    c 281 1 false 283 0

def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  let c := fun (p a : ℕ) (ex : Bool) (next upper : ℕ) =>
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] next upper 3 (10 ^ 21)
  c 263 1 false 265 0 ∧
    c 181 3 false 183 0 ∧
    c 257 2 false 259 0 ∧
    c 233 2 false 235 0 ∧
    c 241 2 false 243 0 ∧
    c 277 1 false 279 0 ∧
    c 229 2 false 231 0 ∧
    c 179 3 false 181 0 ∧
    c 233 1 true 235 0 ∧
    c 199 1 true 201 0 ∧
    c 223 1 true 225 0 ∧
    c 257 1 true 259 0

def H4 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  let c := fun (p a : ℕ) (ex : Bool) (next upper : ℕ) =>
    closes [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] next upper 3 (10 ^ 21)
  c 223 2 false 225 0 ∧
    c 191 3 false 193 0 ∧
    c 241 1 true 243 0 ∧
    c 193 1 true 195 0 ∧
    c 239 1 true 241 0 ∧
    c 227 2 false 229 0 ∧
    c 271 1 false 273 0 ∧
    c 211 3 false 213 0 ∧
    c 197 1 true 199 0 ∧
    c 193 3 false 195 0 ∧
    c 313 1 false 315 339 ∧
    c 317 1 false 319 339

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem toW :
    let W := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
        ∀ xs ys : List (ℕ × ℕ),
          (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
          List.Forall₂ (fun s x =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
          (ys.foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) next) ∧ ys.length = remaining →
          ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
          let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
          n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    let NU := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
        ∀ xs ys : List (ℕ × ℕ),
          List.Forall₂ (fun s x =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
          (ys.foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) next) ∧ ys.length = remaining →
          ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
          let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
          n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    ∀ (sl : List (ℕ × ℕ × Bool)) (s k b : ℕ), NU sl s k b → W sl s 0 k b := by
  intro W NU sl s k b h xs ys _ hF hP
  exact h xs ys hF hP

theorem mergeW :
    let W := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
        ∀ xs ys : List (ℕ × ℕ),
          (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
          List.Forall₂ (fun s x =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
          (ys.foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) next) ∧ ys.length = remaining →
          ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
          let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
          n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    ∀ (sl : List (ℕ × ℕ × Bool)) (s m u k b : ℕ), W sl s m k b → W sl m u k b → W sl s u k b := by
  intro W sl s m u k b h1 h2 xs ys hU ⟨hF, hys, hlen⟩ hP
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 xs [] (Or.inr (by simp)) ⟨hF, hys, hlen⟩ hP
  by_cases hq : q < m
  · exact h1 xs ((q, e) :: ys) (Or.inr (by simpa using hq)) ⟨hF, hys, hlen⟩ hP
  · have hys' := hys
    simp only [List.foldr_cons] at hys'
    exact h2 xs ((q, e) :: ys) hU
      ⟨hF, by simp only [List.foldr_cons]; exact ⟨by omega, hys'.2⟩, hlen⟩ hP

theorem dispW :
    let W := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
        ∀ xs ys : List (ℕ × ℕ),
          (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
          List.Forall₂ (fun s x =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
          (ys.foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) next) ∧ ys.length = remaining →
          ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
          let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
          n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    ∀ (sl : List (ℕ × ℕ × Bool)) (s u k b : ℕ), 0 < u →
      (∀ q, s ≤ q → q < u → q.Prime → W (sl ++ [(q, 1, false)]) (q + 2) 0 k b) →
      W sl s u (k + 1) b := by
  intro W sl s u k b hu h xs ys hU ⟨hF, hys, hlen⟩ hP
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · simp at hlen
  have hys0 := hys
  simp only [List.foldr_cons] at hys0
  obtain ⟨hq, _, hqp, _, he, hrest⟩ := hys0
  have hqu : q < u := by
    rcases hU with h0 | h0
    · omega
    · simpa using h0
  have hP' : (∀ x : ℕ × ℕ, x ∈ xs ++ [(q, e)] ++ ys → Nat.Prime x.1) ∧
      (xs ++ [(q, e)] ++ ys).Pairwise (fun x y : ℕ × ℕ => x.1 < y.1) := by
    rw [List.append_assoc]; exact hP
  have key := h q hq hqu hqp (xs ++ [(q, e)]) ys (Or.inl rfl)
    ⟨forall₂_snoc hF ⟨hqp, rfl, he, by intro h; cases h⟩, hrest, by simpa using hlen⟩ hP'
  rw [List.append_assoc] at key
  exact key

theorem esplitW :
    let W := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
        ∀ xs ys : List (ℕ × ℕ),
          (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
          List.Forall₂ (fun s x =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
          (ys.foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) next) ∧ ys.length = remaining →
          ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
          let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
          n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    ∀ (p a s u : ℕ), W [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, true)] s u 3 (10 ^ 21) →
      W [(3, 2, true), (5, 1, true), (7, 1, true), (p, a + 1, false)] s u 3 (10 ^ 21) →
      W [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, false)] s u 3 (10 ^ 21) := by
  intro W p a s u h1 h2 xs ys hU ⟨hF, hys, hlen⟩ hP
  rcases List.forall₂_cons_left_iff.mp hF with ⟨x0, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x1, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x2, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x3, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  obtain ⟨hp3, hpe, hle, _⟩ := hs3
  simp only at hpe hle
  by_cases hae : a = x3.2
  · exact h1 _ ys hU ⟨.cons hs0 (.cons hs1 (.cons hs2 (.cons ⟨hp3, hpe, hle, fun _ => hae⟩ .nil))), hys, hlen⟩ hP
  · exact h2 _ ys hU ⟨.cons hs0 (.cons hs1 (.cons hs2 (.cons ⟨hp3, hpe, (show a + 1 ≤ x3.2 by omega),
      fun h => by simp at h⟩ .nil))), hys, hlen⟩ hP

theorem fromW :
    let W := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) =>
        ∀ xs ys : List (ℕ × ℕ),
          (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
          List.Forall₂ (fun s x =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
          (ys.foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) next) ∧ ys.length = remaining →
          ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
          let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
          n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    let NU := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
        ∀ xs ys : List (ℕ × ℕ),
          List.Forall₂ (fun s x =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
          (ys.foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) next) ∧ ys.length = remaining →
          ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
          let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
          n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    ∀ (sl : List (ℕ × ℕ × Bool)) (s k b : ℕ), W sl s 0 k b → NU sl s k b := by
  intro W NU sl s k b h xs ys hF hP
  exact h xs ys (Or.inl rfl) hF hP

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨i1_0, i1_1, i1_2, i1_3, i1_4, i1_5, i1_6, i1_7, i1_8, i1_9, i1_10, i1_11⟩ := h1
  obtain ⟨i2_0, i2_1, i2_2, i2_3, i2_4, i2_5, i2_6, i2_7, i2_8, i2_9, i2_10⟩ := h2
  obtain ⟨i3_0, i3_1, i3_2, i3_3, i3_4, i3_5, i3_6, i3_7, i3_8, i3_9, i3_10, i3_11⟩ := h3
  obtain ⟨i4_0, i4_1, i4_2, i4_3, i4_4, i4_5, i4_6, i4_7, i4_8, i4_9, i4_10, i4_11⟩ := h4
  intro ⟨hA, hB, hC, hD⟩
  refine fromW [(3, 2, true), (5, 1, true), (7, 1, true)] 175 4 (10 ^ 21) (mergeW [(3, 2, true), (5, 1, true), (7, 1, true)] 175 319 0 4 (10 ^ 21)
    (dispW [(3, 2, true), (5, 1, true), (7, 1, true)] 175 319 3 (10 ^ 21) (by norm_num) ?_) (toW [(3, 2, true), (5, 1, true), (7, 1, true)] 319 4 (10 ^ 21) hB))
  intro q hq1 hq2 hqp
  interval_cases q <;> try (norm_num at hqp; done)
  · exact esplitW 179 1 181 0 i2_9 (esplitW 179 2 181 0 i2_3 i3_7)
  · exact esplitW 181 1 183 0 i2_0 (esplitW 181 2 183 0 i1_3 i3_1)
  · exact esplitW 191 1 193 0 i1_6 (esplitW 191 2 193 0 i2_4 i4_1)
  · exact esplitW 193 1 195 0 i4_3 (esplitW 193 2 195 0 i1_9 i4_9)
  · exact esplitW 197 1 199 0 i4_8 (esplitW 197 2 199 0 i1_0 i2_1)
  · exact esplitW 199 1 201 0 i3_9 (esplitW 199 2 201 0 i2_6 i1_7)
  · exact esplitW 211 1 213 0 i2_7 (esplitW 211 2 213 0 i2_8 i4_7)
  · exact esplitW 223 1 225 0 i3_10 i4_0
  · exact esplitW 227 1 229 0 i1_5 i4_5
  · exact esplitW 229 1 231 0 i2_5 i3_6
  · exact esplitW 233 1 235 0 i3_8 i3_3
  · exact esplitW 239 1 241 0 i4_4 i1_4
  · exact esplitW 241 1 243 0 i4_2 i3_4
  · exact esplitW 251 1 253 0 i2_2 i1_1
  · exact esplitW 257 1 259 0 i3_11 i3_2
  · exact i3_0
  · exact i1_10
  · exact i4_6
  · exact i3_5
  · exact i2_10
  · exact i1_11
  · exact i1_8
  · exact i1_2
  · exact toW [(3, 2, true), (5, 1, true), (7, 1, true), (311, 1, false)] 313 3 (10 ^ 21) hA
  · exact mergeW [(3, 2, true), (5, 1, true), (7, 1, true), (313, 1, false)] 315 339 0 3 (10 ^ 21) i4_10 (toW [(3, 2, true), (5, 1, true), (7, 1, true), (313, 1, false)] 339 3 (10 ^ 21) hD)
  · exact mergeW [(3, 2, true), (5, 1, true), (7, 1, true), (317, 1, false)] 319 339 0 3 (10 ^ 21) i4_11 (toW [(3, 2, true), (5, 1, true), (7, 1, true), (317, 1, false)] 339 3 (10 ^ 21) hC)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1
