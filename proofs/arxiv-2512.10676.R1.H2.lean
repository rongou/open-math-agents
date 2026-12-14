import OMAReductions.R_arxiv_2512_10676_R1

/-!
Large hosts for `k P₄ ∪ t P₂` with `t > k`.

Write `s = 2k+t`. Every coloring `c` of `K_n` with a rainbow `s`-matching and no rainbow
`k P₄ ∪ t P₂` uses at most `((s-2)(2n-s+1)+2)/2` colors, for the host orders of the target.
The proof is an induction on `n`.

* `base_arith`: the first host orders, from the canonical bound of the parent reduction.
* `deletion_step`: for `n ≥ 8k+2t` some vertex outside the matching has at most `s-2`
  private colors. Otherwise each outside vertex has `s-1` private edges, these edges and the
  matching form a rainbow graph, and a maximum packing of 4-vertex paths in that graph has
  at least `k` paths (`packing_core`). The paths meet at most `2k` matching edges, so `t`
  matching edges are left over.
* `delete_vertex`, `upper_bound`: delete such a vertex and use the bound for `n-1`.
-/

open OMA.S_arxiv_2512_10676

namespace OMA.P_arxiv_2512_10676_R1_H2

theorem fin4_cases (p : Fin 4 → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) :
    ∀ l, p l := by
  intro l
  fin_cases l
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem inj4 {V : Type} {a b c z : V} (hab : a ≠ b) (hac : a ≠ c) (haz : a ≠ z) (hbc : b ≠ c)
    (hbz : b ≠ z) (hcz : c ≠ z) : Function.Injective ![a, b, c, z] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h hab
    | exact absurd h hac
    | exact absurd h haz
    | exact absurd h hbc
    | exact absurd h hbz
    | exact absurd h hcz
    | exact absurd h.symm hab
    | exact absurd h.symm hac
    | exact absurd h.symm haz
    | exact absurd h.symm hbc
    | exact absurd h.symm hbz
    | exact absurd h.symm hcz

theorem emb_of_card {α : Type} (N : Finset α) (m : ℕ) (h : m ≤ N.card) :
    ∃ y : Fin m → α, Function.Injective y ∧ ∀ j, y j ∈ N := by
  refine ⟨fun j => (N.equivFin.symm (Fin.castLE h j)).1, ?_,
    fun j => (N.equivFin.symm (Fin.castLE h j)).2⟩
  intro i j hij
  exact Fin.castLE_injective h (N.equivFin.symm.injective (Subtype.val_injective hij))

theorem exists_max_card {α : Type} [Fintype α] [DecidableEq α] (good : Finset α → Prop)
    (h0 : good ∅) : ∃ P, good P ∧ ∀ P', good P' → P'.card ≤ P.card := by
  classical
  have hne : (Finset.univ.filter good).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨P, (Finset.mem_filter.mp hP).2,
    fun P' h' => hmax P' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)⟩

theorem insert_good {V : Type} [DecidableEq (Fin 4 → V)] (adj : V → V → Prop)
    (P : Finset (Fin 4 → V)) (r : Fin 4 → V)
    (hpath : ∀ Q ∈ P, Function.Injective Q ∧ adj (Q 0) (Q 1) ∧ adj (Q 1) (Q 2) ∧ adj (Q 2) (Q 3))
    (hdisj : ∀ Q ∈ P, ∀ Q' ∈ P, ∀ l l' : Fin 4, Q l = Q' l' → Q = Q')
    (hr : Function.Injective r ∧ adj (r 0) (r 1) ∧ adj (r 1) (r 2) ∧ adj (r 2) (r 3))
    (hnew : ∀ l, ∀ Q' ∈ P, ∀ l', r l ≠ Q' l') :
    ((∀ Q ∈ insert r P,
        Function.Injective Q ∧ adj (Q 0) (Q 1) ∧ adj (Q 1) (Q 2) ∧ adj (Q 2) (Q 3)) ∧
      (∀ Q ∈ insert r P, ∀ Q' ∈ insert r P, ∀ l l' : Fin 4, Q l = Q' l' → Q = Q')) ∧
      r ∉ P := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with h | h
    · rw [h]
      exact hr
    · exact hpath Q h
  · intro Q hQ Q' hQ' l l' h
    rcases Finset.mem_insert.mp hQ with h1 | h1 <;> rcases Finset.mem_insert.mp hQ' with h2 | h2
    · rw [h1, h2]
    · rw [h1] at h
      exact absurd h (hnew l Q' h2 l')
    · rw [h2] at h
      exact absurd h.symm (hnew l' Q h1 l)
    · exact hdisj Q h1 Q' h2 l l' h
  · intro hmem
    exact hnew 0 r hmem 0 rfl

theorem k44_pairs (B : Fin 4 → Fin 4 → Prop) (p : Fin 4 → Fin 4) (hp : Function.Injective p)
    (hm : ∀ j, B j (p j)) (a b a' b' : Fin 4)
    (hab : a ≠ b) (haa' : a ≠ a') (hab' : a ≠ b') (hba' : b ≠ a') (hbb' : b ≠ b')
    (ha'b' : a' ≠ b')
    (h1 : B b (p a) ∨ B a (p b)) (h2 : B b' (p a') ∨ B a' (p b')) :
    ∃ a b a' b' c d c' d' : Fin 4, a ≠ b ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' ∧ a' ≠ b' ∧
      c ≠ d ∧ c ≠ c' ∧ c ≠ d' ∧ d ≠ c' ∧ d ≠ d' ∧ c' ≠ d' ∧
      B a c ∧ B b c ∧ B b d ∧ B a' c' ∧ B b' c' ∧ B b' d' := by
  have i : ∀ x y : Fin 4, x ≠ y → p x ≠ p y := fun x y h e => h (hp e)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨a, b, a', b', p a, p b, p a', p b', hab, haa', hab', hba', hbb', ha'b',
      i _ _ hab, i _ _ haa', i _ _ hab', i _ _ hba', i _ _ hbb', i _ _ ha'b',
      hm a, h1, hm b, hm a', h2, hm b'⟩
  · exact ⟨a, b, b', a', p a, p b, p b', p a', hab, hab', haa', hbb', hba', ha'b'.symm,
      i _ _ hab, i _ _ hab', i _ _ haa', i _ _ hbb', i _ _ hba', i _ _ ha'b'.symm,
      hm a, h1, hm b, hm b', h2, hm a'⟩
  · exact ⟨b, a, a', b', p b, p a, p a', p b', hab.symm, hba', hbb', haa', hab', ha'b',
      i _ _ hab.symm, i _ _ hba', i _ _ hbb', i _ _ haa', i _ _ hab', i _ _ ha'b',
      hm b, h1, hm a, hm a', h2, hm b'⟩
  · exact ⟨b, a, b', a', p b, p a, p b', p a', hab.symm, hbb', hba', hab', haa', ha'b'.symm,
      i _ _ hab.symm, i _ _ hbb', i _ _ hba', i _ _ hab', i _ _ haa', i _ _ ha'b'.symm,
      hm b, h1, hm a, hm b', h2, hm a'⟩

theorem k44_perm (B : Fin 4 → Fin 4 → Prop) (cnt : Fin 4 → Fin 4 → ℕ)
    (hcnt : ∀ j l, cnt j l ≤ 1) (hB : ∀ j l, cnt j l = 1 → B j l)
    (p : Fin 4 → Fin 4) (hp : Function.Injective p) (hm : ∀ j, cnt j (p j) = 1)
    (hs : 9 ≤ cnt 1 (p 0) + cnt 0 (p 1) + cnt 2 (p 0) + cnt 0 (p 2) + cnt 3 (p 0) + cnt 0 (p 3)
      + cnt 2 (p 1) + cnt 1 (p 2) + cnt 3 (p 1) + cnt 1 (p 3) + cnt 3 (p 2) + cnt 2 (p 3)) :
    ∃ a b a' b' c d c' d' : Fin 4, a ≠ b ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' ∧ a' ≠ b' ∧
      c ≠ d ∧ c ≠ c' ∧ c ≠ d' ∧ d ≠ c' ∧ d ≠ d' ∧ c' ≠ d' ∧
      B a c ∧ B b c ∧ B b d ∧ B a' c' ∧ B b' c' ∧ B b' d' := by
  have c10 := hcnt 1 (p 0)
  have c01 := hcnt 0 (p 1)
  have c20 := hcnt 2 (p 0)
  have c02 := hcnt 0 (p 2)
  have c30 := hcnt 3 (p 0)
  have c03 := hcnt 0 (p 3)
  have c21 := hcnt 2 (p 1)
  have c12 := hcnt 1 (p 2)
  have c31 := hcnt 3 (p 1)
  have c13 := hcnt 1 (p 3)
  have c32 := hcnt 3 (p 2)
  have c23 := hcnt 2 (p 3)
  have hmB : ∀ j, B j (p j) := fun j => hB _ _ (hm j)
  by_cases k1 : (cnt 1 (p 0) = 1 ∨ cnt 0 (p 1) = 1) ∧ (cnt 3 (p 2) = 1 ∨ cnt 2 (p 3) = 1)
  · exact k44_pairs B p hp hmB 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (k1.1.imp (hB _ _) (hB _ _)) (k1.2.imp (hB _ _) (hB _ _))
  by_cases k2 : (cnt 2 (p 0) = 1 ∨ cnt 0 (p 2) = 1) ∧ (cnt 3 (p 1) = 1 ∨ cnt 1 (p 3) = 1)
  · exact k44_pairs B p hp hmB 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (k2.1.imp (hB _ _) (hB _ _)) (k2.2.imp (hB _ _) (hB _ _))
  by_cases k3 : (cnt 3 (p 0) = 1 ∨ cnt 0 (p 3) = 1) ∧ (cnt 2 (p 1) = 1 ∨ cnt 1 (p 2) = 1)
  · exact k44_pairs B p hp hmB 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (k3.1.imp (hB _ _) (hB _ _)) (k3.2.imp (hB _ _) (hB _ _))
  exfalso
  have b1 : cnt 1 (p 0) + cnt 0 (p 1) = 0 ∨ cnt 3 (p 2) + cnt 2 (p 3) = 0 := by
    by_contra hh
    exact k1 ⟨by omega, by omega⟩
  have b2 : cnt 2 (p 0) + cnt 0 (p 2) = 0 ∨ cnt 3 (p 1) + cnt 1 (p 3) = 0 := by
    by_contra hh
    exact k2 ⟨by omega, by omega⟩
  have b3 : cnt 3 (p 0) + cnt 0 (p 3) = 0 ∨ cnt 2 (p 1) + cnt 1 (p 2) = 0 := by
    by_contra hh
    exact k3 ⟨by omega, by omega⟩
  omega

theorem k44 (B : Fin 4 → Fin 4 → Prop) (cnt : Fin 4 → Fin 4 → ℕ)
    (hcnt : ∀ j l, cnt j l ≤ 1) (hB : ∀ j l, cnt j l = 1 → B j l)
    (h : 13 ≤ ∑ j : Fin 4, ∑ l : Fin 4, cnt j l) :
    ∃ a b a' b' c d c' d' : Fin 4, a ≠ b ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' ∧ a' ≠ b' ∧
      c ≠ d ∧ c ≠ c' ∧ c ≠ d' ∧ d ≠ c' ∧ d ≠ d' ∧ c' ≠ d' ∧
      B a c ∧ B b c ∧ B b d ∧ B a' c' ∧ B b' c' ∧ B b' d' := by
  simp only [Fin.sum_univ_four] at h
  have c00 := hcnt 0 0
  have c01 := hcnt 0 1
  have c02 := hcnt 0 2
  have c03 := hcnt 0 3
  have c10 := hcnt 1 0
  have c11 := hcnt 1 1
  have c12 := hcnt 1 2
  have c13 := hcnt 1 3
  have c20 := hcnt 2 0
  have c21 := hcnt 2 1
  have c22 := hcnt 2 2
  have c23 := hcnt 2 3
  have c30 := hcnt 3 0
  have c31 := hcnt 3 1
  have c32 := hcnt 3 2
  have c33 := hcnt 3 3
  by_cases g0 : cnt 0 0 = 1 ∧ cnt 1 1 = 1 ∧ cnt 2 2 = 1 ∧ cnt 3 3 = 1
  · refine k44_perm B cnt hcnt hB ![0, 1, 2, 3]
      (inj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin4_cases _ g0.1 g0.2.1 g0.2.2.1 g0.2.2.2) ?_
    show 9 ≤ cnt 1 0 + cnt 0 1 + cnt 2 0 + cnt 0 2 + cnt 3 0 + cnt 0 3 + cnt 2 1 + cnt 1 2
      + cnt 3 1 + cnt 1 3 + cnt 3 2 + cnt 2 3
    omega
  by_cases g1 : cnt 0 1 = 1 ∧ cnt 1 2 = 1 ∧ cnt 2 3 = 1 ∧ cnt 3 0 = 1
  · refine k44_perm B cnt hcnt hB ![1, 2, 3, 0]
      (inj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin4_cases _ g1.1 g1.2.1 g1.2.2.1 g1.2.2.2) ?_
    show 9 ≤ cnt 1 1 + cnt 0 2 + cnt 2 1 + cnt 0 3 + cnt 3 1 + cnt 0 0 + cnt 2 2 + cnt 1 3
      + cnt 3 2 + cnt 1 0 + cnt 3 3 + cnt 2 0
    omega
  by_cases g2 : cnt 0 2 = 1 ∧ cnt 1 3 = 1 ∧ cnt 2 0 = 1 ∧ cnt 3 1 = 1
  · refine k44_perm B cnt hcnt hB ![2, 3, 0, 1]
      (inj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin4_cases _ g2.1 g2.2.1 g2.2.2.1 g2.2.2.2) ?_
    show 9 ≤ cnt 1 2 + cnt 0 3 + cnt 2 2 + cnt 0 0 + cnt 3 2 + cnt 0 1 + cnt 2 3 + cnt 1 0
      + cnt 3 3 + cnt 1 1 + cnt 3 0 + cnt 2 1
    omega
  by_cases g3 : cnt 0 3 = 1 ∧ cnt 1 0 = 1 ∧ cnt 2 1 = 1 ∧ cnt 3 2 = 1
  · refine k44_perm B cnt hcnt hB ![3, 0, 1, 2]
      (inj4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fin4_cases _ g3.1 g3.2.1 g3.2.2.1 g3.2.2.2) ?_
    show 9 ≤ cnt 1 3 + cnt 0 0 + cnt 2 3 + cnt 0 1 + cnt 3 3 + cnt 0 2 + cnt 2 0 + cnt 1 1
      + cnt 3 0 + cnt 1 2 + cnt 3 1 + cnt 2 2
    omega
  exfalso
  have s0 : cnt 0 0 + cnt 1 1 + cnt 2 2 + cnt 3 3 ≤ 3 := by
    by_contra hh
    exact g0 ⟨by omega, by omega, by omega, by omega⟩
  have s1 : cnt 0 1 + cnt 1 2 + cnt 2 3 + cnt 3 0 ≤ 3 := by
    by_contra hh
    exact g1 ⟨by omega, by omega, by omega, by omega⟩
  have s2 : cnt 0 2 + cnt 1 3 + cnt 2 0 + cnt 3 1 ≤ 3 := by
    by_contra hh
    exact g2 ⟨by omega, by omega, by omega, by omega⟩
  have s3 : cnt 0 3 + cnt 1 0 + cnt 2 1 + cnt 3 2 ≤ 3 := by
    by_contra hh
    exact g3 ⟨by omega, by omega, by omega, by omega⟩
  omega

theorem touch_two {V : Type} (adj : V → V → Prop) (X : Finset V) (σ : V → V)
    (h1 : ∀ u v, adj u v → u ∉ X → v ∉ X → v = σ u)
    (hsym : ∀ u v, adj u v → adj v u)
    (Q : Fin 4 → V) (hQ : Function.Injective Q) (a01 : adj (Q 0) (Q 1))
    (a12 : adj (Q 1) (Q 2)) (a23 : adj (Q 2) (Q 3)) :
    ∃ u1 u2 : V, ∀ l, Q l ∉ X → (Q l = u1 ∨ Q l = σ u1 ∨ Q l = u2 ∨ Q l = σ u2) := by
  by_cases h1X : Q 1 ∈ X
  · by_cases h2X : Q 2 ∈ X
    · exact ⟨Q 0, Q 3, fin4_cases _ (fun _ => Or.inl rfl) (fun h => absurd h1X h)
        (fun h => absurd h2X h) (fun _ => Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨Q 2, Q 0, fin4_cases _ (fun _ => Or.inr (Or.inr (Or.inl rfl)))
        (fun h => absurd h1X h) (fun _ => Or.inl rfl)
        (fun h => Or.inr (Or.inl (h1 _ _ a23 h2X h)))⟩
  · by_cases h2X : Q 2 ∈ X
    · exact ⟨Q 1, Q 3, fin4_cases _ (fun h => Or.inr (Or.inl (h1 _ _ (hsym _ _ a01) h1X h)))
        (fun _ => Or.inl rfl) (fun h => absurd h2X h)
        (fun _ => Or.inr (Or.inr (Or.inl rfl)))⟩
    · have e12 : Q 2 = σ (Q 1) := h1 _ _ a12 h1X h2X
      have e21 : Q 1 = σ (Q 2) := h1 _ _ (hsym _ _ a12) h2X h1X
      have n02 : Q 0 ≠ Q 2 := fun e => absurd (hQ e) (by decide)
      have n31 : Q 3 ≠ Q 1 := fun e => absurd (hQ e) (by decide)
      exact ⟨Q 1, Q 1, fin4_cases _
        (fun h => absurd ((h1 _ _ (hsym _ _ a01) h1X h).trans e12.symm) n02)
        (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl e12))
        (fun h => absurd ((h1 _ _ a23 h2X h).trans e21.symm) n31)⟩

theorem packing_core {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    (X : Finset V) (σ : V → V)
    (hσW : ∀ u, u ∉ X → σ u ∉ X) (hσσ : ∀ u, u ∉ X → σ (σ u) = u)
    (hσadj : ∀ u, u ∉ X → adj u (σ u))
    (k d : ℕ) (hd : 3 * k ≤ d)
    (nb : V → Finset V) (hnb : ∀ x, x ∈ X → ∀ u, u ∈ nb x → adj x u)
    (hdeg : ∀ x, x ∈ X → d ≤ (nb x).card) (hX : 4 * k ≤ X.card) :
    ∃ P : Finset (Fin 4 → V), k ≤ P.card ∧
      (∀ Q ∈ P, Function.Injective Q ∧ adj (Q 0) (Q 1) ∧ adj (Q 1) (Q 2) ∧ adj (Q 2) (Q 3)) ∧
      (∀ Q ∈ P, ∀ Q' ∈ P, ∀ l l' : Fin 4, Q l = Q' l' → Q = Q') := by
  classical
  obtain ⟨P, ⟨hpath, hdisj⟩, hPmax⟩ := exists_max_card
    (fun P : Finset (Fin 4 → V) =>
      (∀ Q ∈ P, Function.Injective Q ∧ adj (Q 0) (Q 1) ∧ adj (Q 1) (Q 2) ∧ adj (Q 2) (Q 3)) ∧
      (∀ Q ∈ P, ∀ Q' ∈ P, ∀ l l' : Fin 4, Q l = Q' l' → Q = Q'))
    ⟨fun Q h => absurd h (by simp), fun Q h => absurd h (by simp)⟩
  by_contra hcon
  have hi : P.card + 1 ≤ k := by
    by_contra h
    exact hcon ⟨P, by omega, hpath, hdisj⟩
  have ne_of_adj : ∀ p q, adj p q → p ≠ q := by
    intro p q h e
    subst e
    exact hirr _ h
  obtain ⟨U, hUdef, hUcard⟩ : ∃ U : Finset V,
      (∀ u, u ∈ U ↔ ∃ Q ∈ P, ∃ l, Q l = u) ∧ U.card ≤ 4 * P.card := by
    refine ⟨P.biUnion (fun Q => Finset.univ.image Q), fun u => by simp, ?_⟩
    calc (P.biUnion (fun Q => Finset.univ.image Q)).card
        ≤ ∑ Q ∈ P, (Finset.univ.image Q).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ P, 4 := Finset.sum_le_sum (fun Q _ => by
          calc (Finset.univ.image Q).card ≤ (Finset.univ : Finset (Fin 4)).card :=
                Finset.card_image_le
            _ = 4 := by simp)
      _ = 4 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨out, hout⟩ : ∃ out : V → Finset V, ∀ x u, u ∈ out x ↔ (u ∈ nb x ∧ u ∉ U) :=
    ⟨fun x => (nb x).filter (fun u => u ∉ U), fun x u => by simp⟩
  -- no 4-vertex path outside `U`
  have F0 : ∀ a b c z : V, a ∉ U → b ∉ U → c ∉ U → z ∉ U → a ≠ b → a ≠ c → a ≠ z → b ≠ c →
      b ≠ z → c ≠ z → adj a b → adj b c → adj c z → False := by
    intro a b c z ha hb hc hz hab hac haz hbc hbz hcz h1 h2 h3
    have hQ : ∀ l, ∀ Q' ∈ P, ∀ l', ![a, b, c, z] l ≠ Q' l' := by
      intro l Q' hQ' l' heq
      exact fin4_cases (fun l => ![a, b, c, z] l ∈ U → False) ha hb hc hz l
        ((hUdef _).mpr ⟨Q', hQ', l', heq.symm⟩)
    obtain ⟨⟨g1, g2⟩, hnot⟩ := insert_good adj P ![a, b, c, z] hpath hdisj
      ⟨inj4 hab hac haz hbc hbz hcz, h1, h2, h3⟩ hQ
    have hle := hPmax (insert ![a, b, c, z] P) ⟨g1, g2⟩
    rw [Finset.card_insert_of_notMem hnot] at hle
    omega
  -- four fresh vertices with few outside neighbours enlarge the packing
  have F1 : ∀ x : Fin 4 → V, Function.Injective x → (∀ j, x j ∈ X ∧ x j ∉ U) →
      (out (x 0)).card + (out (x 1)).card + (out (x 2)).card + (out (x 3)).card ≤ 11 →
      False := by
    intro x hx hfresh hsum
    have hin : ∀ j, d ≤ (out (x j)).card +
        ∑ Q ∈ P, ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ) := by
      intro j
      have h1 := hdeg (x j) (hfresh j).1
      have h2 : nb (x j) ⊆ out (x j) ∪
          P.biUnion (fun Q => (Finset.univ.filter (fun l => Q l ∈ nb (x j))).image Q) := by
        intro u hu
        by_cases huU : u ∈ U
        · obtain ⟨Q, hQ, l, rfl⟩ := (hUdef u).mp huU
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q, hQ,
            Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩⟩)
        · exact Finset.mem_union_left _ ((hout _ _).mpr ⟨hu, huU⟩)
      have h3 : (P.biUnion
          (fun Q => (Finset.univ.filter (fun l => Q l ∈ nb (x j))).image Q)).card ≤
          ∑ Q ∈ P, ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ) := by
        calc (P.biUnion
              (fun Q => (Finset.univ.filter (fun l => Q l ∈ nb (x j))).image Q)).card
            ≤ ∑ Q ∈ P, ((Finset.univ.filter (fun l => Q l ∈ nb (x j))).image Q).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ Q ∈ P, ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ) :=
              Finset.sum_le_sum (fun Q _ => by
                calc ((Finset.univ.filter (fun l => Q l ∈ nb (x j))).image Q).card
                    ≤ (Finset.univ.filter (fun l => Q l ∈ nb (x j))).card :=
                      Finset.card_image_le
                  _ = ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ) :=
                      Finset.card_filter _ _)
      have h4 := Finset.card_le_card h2
      have h5 := Finset.card_union_le (out (x j))
        (P.biUnion (fun Q => (Finset.univ.filter (fun l => Q l ∈ nb (x j))).image Q))
      omega
    have h0 := hin 0
    have h1 := hin 1
    have h2 := hin 2
    have h3 := hin 3
    have htot : 12 * P.card + 1 ≤
        ∑ Q ∈ P, ∑ j : Fin 4, ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ) := by
      have e : ∑ Q ∈ P, ∑ j : Fin 4, ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ) =
          ∑ j : Fin 4, ∑ Q ∈ P, ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ) :=
        Finset.sum_comm
      rw [e, Fin.sum_univ_four]
      omega
    obtain ⟨Q, hQ, hQ13⟩ : ∃ Q ∈ P,
        13 ≤ ∑ j : Fin 4, ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ) := by
      by_contra hno
      push Not at hno
      have hle := Finset.sum_le_card_nsmul P
        (fun Q => ∑ j : Fin 4, ∑ l : Fin 4, (if Q l ∈ nb (x j) then 1 else 0 : ℕ)) 12
        (fun Q hQ => Nat.le_of_lt_succ (hno Q hQ))
      simp only [smul_eq_mul] at hle
      omega
    obtain ⟨hQinj, -, -, -⟩ := hpath Q hQ
    obtain ⟨a, b, a', b', c, z, c', z', hab, haa', hab', hba', hbb', ha'b', hcz, hcc', hcz',
        hzc', hzz', hc'z', B1, B2, B3, B4, B5, B6⟩ :=
      k44 (fun j l => Q l ∈ nb (x j)) (fun j l => if Q l ∈ nb (x j) then 1 else 0)
        (fun j l => by
          show (if Q l ∈ nb (x j) then 1 else 0 : ℕ) ≤ 1
          split_ifs <;> omega)
        (fun j l h => by
          show Q l ∈ nb (x j)
          have h' : (if Q l ∈ nb (x j) then 1 else 0 : ℕ) = 1 := h
          by_contra hc
          rw [if_neg hc] at h'
          omega)
        hQ13
    have hxU : ∀ j, x j ∉ U := fun j => (hfresh j).2
    have hQU : ∀ l, Q l ∈ U := fun l => (hUdef _).mpr ⟨Q, hQ, l, rfl⟩
    have hxQ : ∀ j l, x j ≠ Q l := by
      intro j l h
      apply hxU j
      rw [h]
      exact hQU l
    have ix : ∀ {j j' : Fin 4}, j ≠ j' → x j ≠ x j' := fun h e => h (hx e)
    have iQ : ∀ {l l' : Fin 4}, l ≠ l' → Q l ≠ Q l' := fun h e => h (hQinj e)
    have hpath0 : ∀ Q' ∈ P.erase Q, Function.Injective Q' ∧ adj (Q' 0) (Q' 1) ∧
        adj (Q' 1) (Q' 2) ∧ adj (Q' 2) (Q' 3) :=
      fun Q' h => hpath Q' (Finset.mem_of_mem_erase h)
    have hdisj0 : ∀ Q1 ∈ P.erase Q, ∀ Q2 ∈ P.erase Q, ∀ l l' : Fin 4,
        Q1 l = Q2 l' → Q1 = Q2 :=
      fun Q1 h1 Q2 h2 => hdisj Q1 (Finset.mem_of_mem_erase h1) Q2 (Finset.mem_of_mem_erase h2)
    have ox : ∀ j, ∀ Q' ∈ P.erase Q, ∀ l', x j ≠ Q' l' := fun j Q' h l' e =>
      hxU j ((hUdef _).mpr ⟨Q', Finset.mem_of_mem_erase h, l', e.symm⟩)
    have oQ : ∀ l, ∀ Q' ∈ P.erase Q, ∀ l', Q l ≠ Q' l' := fun l Q' h l' e =>
      (Finset.ne_of_mem_erase h) (hdisj Q hQ Q' (Finset.mem_of_mem_erase h) l l' e).symm
    obtain ⟨⟨p1, d1⟩, n1⟩ := insert_good adj (P.erase Q) ![x a', Q c', x b', Q z']
      hpath0 hdisj0
      ⟨inj4 (hxQ _ _) (ix ha'b') (hxQ _ _) (hxQ _ _).symm (iQ hc'z') (hxQ _ _),
        hnb _ (hfresh a').1 _ B4, hsym _ _ (hnb _ (hfresh b').1 _ B5),
        hnb _ (hfresh b').1 _ B6⟩
      (fin4_cases _ (ox a') (oQ c') (ox b') (oQ z'))
    obtain ⟨⟨p2, d2⟩, n2⟩ := insert_good adj
      (insert ![x a', Q c', x b', Q z'] (P.erase Q)) ![x a, Q c, x b, Q z] p1 d1
      ⟨inj4 (hxQ _ _) (ix hab) (hxQ _ _) (hxQ _ _).symm (iQ hcz) (hxQ _ _),
        hnb _ (hfresh a).1 _ B1, hsym _ _ (hnb _ (hfresh b).1 _ B2),
        hnb _ (hfresh b).1 _ B3⟩
      (by
        intro l Q' hQ'
        rcases Finset.mem_insert.mp hQ' with h | h
        · rw [h]
          revert l
          refine fin4_cases _ ?_ ?_ ?_ ?_
          · exact fin4_cases _ (ix haa') (hxQ _ _) (ix hab') (hxQ _ _)
          · exact fin4_cases _ (hxQ _ _).symm (iQ hcc') (hxQ _ _).symm (iQ hcz')
          · exact fin4_cases _ (ix hba') (hxQ _ _) (ix hbb') (hxQ _ _)
          · exact fin4_cases _ (hxQ _ _).symm (iQ hzc') (hxQ _ _).symm (iQ hzz')
        · revert l
          exact fin4_cases _ (ox a Q' h) (oQ c Q' h) (ox b Q' h) (oQ z Q' h))
    have hle := hPmax _ ⟨p2, d2⟩
    rw [Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1,
      Finset.card_erase_of_mem hQ] at hle
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨Q, hQ⟩
    omega
  have pick : ∀ (A : Finset V), 3 ≤ A.card → ∀ p q : V, ∃ y ∈ A, y ≠ p ∧ y ≠ q := by
    intro A hA p q
    by_contra hno
    push Not at hno
    have hsub : A ⊆ {p, q} := by
      intro y hy
      by_cases hyp : y = p
      · simp [hyp]
      · have hyq := hno y hy hyp
        simp [hyq]
    have h1 := Finset.card_le_card hsub
    have h2 : ({p, q} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨N, hN⟩ : ∃ N : Finset V, ∀ v, v ∈ N ↔ (v ∈ X ∧ v ∉ U ∧ (out v).card ≤ 2) :=
    ⟨X.filter (fun v => v ∉ U ∧ (out v).card ≤ 2), fun v => by simp⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ (v ∈ X ∧ v ∉ U ∧ 3 ≤ (out v).card) :=
    ⟨X.filter (fun v => v ∉ U ∧ 3 ≤ (out v).card), fun v => by simp⟩
  obtain ⟨L, hL⟩ : ∃ L : Finset V, ∀ u, u ∈ L ↔ (u ∉ X ∧ u ∉ U ∧ σ u ∈ U) :=
    ⟨Finset.univ.filter (fun u => u ∉ X ∧ u ∉ U ∧ σ u ∈ U), fun u => by simp⟩
  obtain ⟨UW, hUW⟩ : ∃ UW : Finset V, ∀ u, u ∈ UW ↔ (u ∈ U ∧ u ∉ X) :=
    ⟨U.filter (fun u => u ∉ X), fun u => by simp⟩
  obtain ⟨UX, hUX⟩ : ∃ UX : Finset V, ∀ u, u ∈ UX ↔ (u ∈ U ∧ u ∈ X) :=
    ⟨U.filter (fun u => u ∈ X), fun u => by simp⟩
  have hN3 : N.card ≤ 3 := by
    by_contra h
    obtain ⟨y, hy, hyN⟩ := emb_of_card N 4 (by omega)
    have a0 := ((hN _).mp (hyN 0)).2.2
    have a1 := ((hN _).mp (hyN 1)).2.2
    have a2 := ((hN _).mp (hyN 2)).2.2
    have a3 := ((hN _).mp (hyN 3)).2.2
    exact F1 y hy (fun j => ⟨((hN _).mp (hyN j)).1, ((hN _).mp (hyN j)).2.1⟩) (by omega)
  -- the outside neighbours of a star centre
  have C2 : ∀ v, v ∈ X → v ∉ U → 3 ≤ (out v).card → ∀ u, u ∈ out v →
      (u ∉ X ∧ u ∉ U ∧ σ u ∈ U) ∨ u ∈ N := by
    intro v hvX hvU hv3 u hu
    obtain ⟨hunb, huU⟩ := (hout v u).mp hu
    have avu := hnb v hvX u hunb
    by_cases huX : u ∈ X
    · right
      refine (hN u).mpr ⟨huX, huU, ?_⟩
      by_contra h3
      obtain ⟨y1, hy1, hy1v, -⟩ := pick (out u) (by omega) v v
      obtain ⟨y2, hy2, hy2u, hy2y⟩ := pick (out v) hv3 u y1
      obtain ⟨hy1nb, hy1U⟩ := (hout u y1).mp hy1
      obtain ⟨hy2nb, hy2U⟩ := (hout v y2).mp hy2
      have auy := hnb u huX y1 hy1nb
      have avy := hnb v hvX y2 hy2nb
      exact F0 y1 u v y2 hy1U huU hvU hy2U (ne_of_adj _ _ auy).symm hy1v (Ne.symm hy2y)
        (ne_of_adj _ _ avu).symm (Ne.symm hy2u) (ne_of_adj _ _ avy)
        (hsym _ _ auy) (hsym _ _ avu) avy
    · left
      refine ⟨huX, huU, ?_⟩
      by_contra hσU
      obtain ⟨y, hy, hyu, hyσ⟩ := pick (out v) hv3 u (σ u)
      obtain ⟨hynb, hyU⟩ := (hout v y).mp hy
      have avy := hnb v hvX y hynb
      have hvσ : v ≠ σ u := by
        intro e
        apply hσW u huX
        rw [← e]
        exact hvX
      exact F0 y v u (σ u) hyU hvU huU hσU (ne_of_adj _ _ avy).symm hyu hyσ
        (ne_of_adj _ _ avu) hvσ (ne_of_adj _ _ (hσadj u huX))
        (hsym _ _ avy) avu (hσadj u huX)
  have C3 : ∀ v v', v ∈ S → v' ∈ S → v ≠ v' → ∀ u, u ∈ out v → u ∈ out v' → False := by
    intro v v' hv hv' hne u hu hu'
    obtain ⟨hvX, hvU, -⟩ := (hS v).mp hv
    obtain ⟨hvX', hvU', hv3'⟩ := (hS v').mp hv'
    obtain ⟨hunb, huU⟩ := (hout v u).mp hu
    obtain ⟨hunb', -⟩ := (hout v' u).mp hu'
    obtain ⟨y, hy, hyu, hyv⟩ := pick (out v') hv3' u v
    obtain ⟨hynb, hyU⟩ := (hout v' y).mp hy
    have avu := hnb v hvX u hunb
    have av'u := hnb v' hvX' u hunb'
    have av'y := hnb v' hvX' y hynb
    exact F0 v u v' y hvU huU hvU' hyU (ne_of_adj _ _ avu) hne (Ne.symm hyv)
      (ne_of_adj _ _ av'u).symm (Ne.symm hyu) (ne_of_adj _ _ av'y) avu (hsym _ _ av'u) av'y
  have hLcard : L.card ≤ UW.card := by
    have hinj : Set.InjOn σ (L : Set V) := by
      intro u hu u' hu' e
      have h1 := ((hL u).mp (Finset.mem_coe.mp hu)).1
      have h2 := ((hL u').mp (Finset.mem_coe.mp hu')).1
      calc u = σ (σ u) := (hσσ u h1).symm
        _ = σ (σ u') := by rw [e]
        _ = u' := hσσ u' h2
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, -, h3⟩ := (hL u).mp hu
    exact (hUW _).mpr ⟨h3, hσW u h1⟩
  have houtsub : ∀ v, v ∈ S → out v ⊆ L ∪ N := by
    intro v hv u hu
    obtain ⟨hvX, hvU, hv3⟩ := (hS v).mp hv
    rcases C2 v hvX hvU hv3 u hu with h | h
    · exact Finset.mem_union_left _ ((hL u).mpr h)
    · exact Finset.mem_union_right _ h
  have hLN := Finset.card_union_le L N
  have hstar : 3 * S.card ≤ L.card + N.card := by
    have hdis : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → Disjoint (out v) (out v') := by
      intro v hv v' hv' hne
      rw [Finset.disjoint_left]
      intro u hu hu'
      exact C3 v v' hv hv' hne u hu hu'
    have h1 : (S.biUnion out).card = ∑ v ∈ S, (out v).card := Finset.card_biUnion hdis
    have h2 : S.card • 3 ≤ ∑ v ∈ S, (out v).card :=
      Finset.card_nsmul_le_sum S (fun v => (out v).card) 3 (fun v hv => ((hS v).mp hv).2.2)
    have h3 : S.biUnion out ⊆ L ∪ N := by
      intro u hu
      obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu
      exact houtsub v hv huv
    have h4 := Finset.card_le_card h3
    simp only [smul_eq_mul] at h2
    omega
  have hXle : X.card ≤ UX.card + S.card + N.card := by
    have hsub : X ⊆ UX ∪ S ∪ N := by
      intro v hv
      by_cases hvU : v ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hUX v).mpr ⟨hvU, hv⟩))
      · by_cases h3 : 3 ≤ (out v).card
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hS v).mpr ⟨hv, hvU, h3⟩))
        · exact Finset.mem_union_right _ ((hN v).mpr ⟨hv, hvU, by omega⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (UX ∪ S) N
    have h3 := Finset.card_union_le UX S
    omega
  have hUsplit : UX.card + UW.card ≤ U.card := by
    have hdj : Disjoint UX UW := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact ((hUW u).mp h2).2 ((hUX u).mp h1).2
    rw [← Finset.card_union_of_disjoint hdj]
    apply Finset.card_le_card
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact ((hUX u).mp h).1
    · exact ((hUW u).mp h).1
  have hb1 : S.card = 1 ∧ N.card = 3 ∧ UW.card = 0 := by omega
  obtain ⟨hS1, hN3', hW0⟩ := hb1
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y1, y2, y3, h12, h13, h23, hNeq⟩ := Finset.card_eq_three.mp hN3'
  obtain ⟨hvX, hvU, hv3⟩ := (hS v).mp hv
  have hy1 := (hN y1).mp (by rw [hNeq]; simp)
  have hy2 := (hN y2).mp (by rw [hNeq]; simp)
  have hy3 := (hN y3).mp (by rw [hNeq]; simp)
  have hov : (out v).card ≤ 3 := by
    have h4 := Finset.card_le_card (houtsub v hv)
    omega
  have hne : ∀ y, (out y).card ≤ 2 → v ≠ y := by
    intro y hy e
    subst e
    omega
  have b1 := hy1.2.2
  have b2 := hy2.2.2
  have b3 := hy3.2.2
  refine F1 ![v, y1, y2, y3] (inj4 (hne _ b1) (hne _ b2) (hne _ b3) h12 h13 h23)
    (fin4_cases _ ⟨hvX, hvU⟩ ⟨hy1.1, hy1.2.1⟩ ⟨hy2.1, hy2.2.1⟩ ⟨hy3.1, hy3.2.1⟩) ?_
  show (out v).card + (out y1).card + (out y2).card + (out y3).card ≤ 11
  omega

theorem endpoints_ne {k t : ℕ} (e : ForestEdge k t) : (endpoints e).1 ≠ (endpoints e).2 := by
  rcases e with ⟨i, j⟩ | i
  · intro h
    have h1 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inl (i, j.succ) := h
    have h2 : j.castSucc = j.succ := (Prod.mk.inj (Sum.inl.inj h1)).2
    have h3 := congrArg Fin.val h2
    simp at h3
  · intro h
    have h1 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inr (i, 1) := h
    have h2 : (0 : Fin 2) = 1 := (Prod.mk.inj (Sum.inr.inj h1)).2
    exact absurd h2 (by decide)

theorem edge_inj {k t : ℕ} (e e' : ForestEdge k t)
    (h : ((endpoints e).1 = (endpoints e').1 ∧ (endpoints e).2 = (endpoints e').2) ∨
      ((endpoints e).1 = (endpoints e').2 ∧ (endpoints e).2 = (endpoints e').1)) : e = e' := by
  rcases e with ⟨i, j⟩ | i <;> rcases e' with ⟨i', j'⟩ | i'
  · rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have h3 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inl (i', j'.castSucc) := h1
      have h4 := Prod.mk.inj (Sum.inl.inj h3)
      have h5 := Fin.castSucc_injective _ h4.2
      rw [h4.1, h5]
    · exfalso
      have h3 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inl (i', j'.succ) := h1
      have h4 : (Sum.inl (i, j.succ) : ForestVertex k t) = Sum.inl (i', j'.castSucc) := h2
      have h5 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h3)).2
      have h6 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h4)).2
      simp at h5 h6
      omega
  · exfalso
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h3 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inr (i', 0) := h1
      exact absurd h3 Sum.inl_ne_inr
    · have h3 : (Sum.inl (i, j.castSucc) : ForestVertex k t) = Sum.inr (i', 1) := h1
      exact absurd h3 Sum.inl_ne_inr
  · exfalso
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h3 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inl (i', j'.castSucc) := h1
      exact absurd h3 Sum.inr_ne_inl
    · have h3 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inl (i', j'.succ) := h1
      exact absurd h3 Sum.inr_ne_inl
  · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h3 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inr (i', 0) := h1
      rw [(Prod.mk.inj (Sum.inr.inj h3)).1]
    · exfalso
      have h3 : (Sum.inr (i, 0) : ForestVertex k t) = Sum.inr (i', 1) := h1
      exact absurd (Prod.mk.inj (Sum.inr.inj h3)).2 (by decide)

theorem partner_map (k t : ℕ) : ∃ τ : ForestVertex k t → ForestVertex k t,
    (∀ p, τ (τ p) = p) ∧
    (∀ p, ∃ e : ForestEdge k t, Retained Finset.univ e ∧
      ((p = (endpoints e).1 ∧ τ p = (endpoints e).2) ∨
        (p = (endpoints e).2 ∧ τ p = (endpoints e).1))) ∧
    (∀ e : ForestEdge k t, Retained Finset.univ e →
      τ (endpoints e).1 = (endpoints e).2 ∧ τ (endpoints e).2 = (endpoints e).1) := by
  refine ⟨Sum.elim (fun p => Sum.inl (p.1, ![1, 0, 3, 2] p.2))
    (fun p => Sum.inr (p.1, ![1, 0] p.2)), ?_, ?_, ?_⟩
  · rintro (⟨i, j⟩ | ⟨i, b⟩)
    · fin_cases j <;> rfl
    · fin_cases b <;> rfl
  · rintro (⟨i, j⟩ | ⟨i, b⟩)
    · fin_cases j
      · exact ⟨Sum.inl (i, 0), Or.inl (by decide), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inl (i, 0), Or.inl (by decide), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inl (i, 2), Or.inl (by decide), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inl (i, 2), Or.inl (by decide), Or.inr ⟨rfl, rfl⟩⟩
    · fin_cases b
      · exact ⟨Sum.inr i, trivial, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inr i, trivial, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (⟨i, j⟩ | i) hr
    · fin_cases j
      · exact ⟨rfl, rfl⟩
      · exfalso
        rcases hr with h | h
        · exact h rfl
        · exact h (Finset.mem_univ i)
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem retained_family (k t : ℕ) : ∃ ι : (Fin k × Fin 2) ⊕ Fin t → ForestEdge k t,
    Function.Injective ι ∧ ∀ m, Retained Finset.univ (ι m) := by
  refine ⟨Sum.elim (fun p => Sum.inl (p.1, ![0, 2] p.2)) Sum.inr, ?_, ?_⟩
  · rintro (⟨i, b⟩ | i) (⟨i', b'⟩ | i') h
    · have h1 : (Sum.inl (i, ![0, 2] b) : ForestEdge k t) = Sum.inl (i', ![0, 2] b') := h
      obtain ⟨h3, h4⟩ := Prod.mk.inj (Sum.inl.inj h1)
      subst h3
      fin_cases b <;> fin_cases b' <;> first | rfl | exact absurd h4 (by decide)
    · have h1 : (Sum.inl (i, ![0, 2] b) : ForestEdge k t) = Sum.inr i' := h
      exact absurd h1 Sum.inl_ne_inr
    · have h1 : (Sum.inr i : ForestEdge k t) = Sum.inl (i', ![0, 2] b') := h
      exact absurd h1 Sum.inr_ne_inl
    · have h1 : (Sum.inr i : ForestEdge k t) = Sum.inr i' := h
      rw [Sum.inr.inj h1]
  · rintro (⟨i, b⟩ | i)
    · show ![(0 : Fin 3), 2] b ≠ 1 ∨ i ∉ (Finset.univ : Finset (Fin k))
      left
      fin_cases b <;> decide
    · exact trivial

theorem deletion_step (n k t : ℕ) (hk : 1 ≤ k) (hkt : k < t) (hn : 8*k+2*t ≤ n)
    (c : Coloring n) (f : ForestVertex k t ↪ Fin n)
    (hf : ∀ e e' : ForestEdge k t, Retained Finset.univ e → Retained Finset.univ e' → e ≠ e' →
      c s(f (endpoints e).1, f (endpoints e).2) ≠
        c s(f (endpoints e').1, f (endpoints e').2))
    (hfree : ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k))) :
    ∃ v : Fin n, (∀ p : ForestVertex k t, f p ≠ v) ∧
      Nat.card {a : Fin (n.choose 2 + 1) //
        (∃ u : Fin n, u ≠ v ∧ c s(v, u) = a) ∧
          ∀ x y : Fin n, x ≠ y → c s(x, y) = a → x = v ∨ y = v} ≤ 2*k+t-2 := by
  classical
  by_contra hcon
  push Not at hcon
  -- one edge for each private color
  have hch : ∀ (v : Fin n) (a : Fin (n.choose 2 + 1)), ∃ u : Fin n,
      (∃ u' : Fin n, u' ≠ v ∧ c s(v, u') = a) → (u ≠ v ∧ c s(v, u) = a) := by
    intro v a
    by_cases h : ∃ u' : Fin n, u' ≠ v ∧ c s(v, u') = a
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, fun _ => hu⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose w hw using hch
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin n), ∀ v, v ∈ X ↔ ∀ p : ForestVertex k t, f p ≠ v :=
    ⟨Finset.univ.filter (fun v => ∀ p : ForestVertex k t, f p ≠ v), fun v => by simp⟩
  obtain ⟨priv, hpriv⟩ : ∃ priv : Fin n → Finset (Fin (n.choose 2 + 1)), ∀ v a, a ∈ priv v ↔
      ((∃ u : Fin n, u ≠ v ∧ c s(v, u) = a) ∧
        ∀ x y : Fin n, x ≠ y → c s(x, y) = a → x = v ∨ y = v) :=
    ⟨fun v => Finset.univ.filter (fun a => (∃ u : Fin n, u ≠ v ∧ c s(v, u) = a) ∧
      ∀ x y : Fin n, x ≠ y → c s(x, y) = a → x = v ∨ y = v), fun v a => by simp⟩
  have hprivcard : ∀ v, v ∈ X → 2*k+t-1 ≤ (priv v).card := by
    intro v hv
    have h1 := hcon v ((hX v).mp hv)
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h3 := lt_of_lt_of_le h1 (Finset.card_le_card
      (fun a ha => (hpriv v a).mpr (Finset.mem_filter.mp ha).2))
    omega
  have hwp : ∀ v a, a ∈ priv v → w v a ≠ v ∧ c s(v, w v a) = a :=
    fun v a ha => hw v a ((hpriv v a).mp ha).1
  obtain ⟨nb, hnbdef, hnbcard⟩ : ∃ nb : Fin n → Finset (Fin n),
      (∀ v u, u ∈ nb v ↔ ∃ a ∈ priv v, w v a = u) ∧ ∀ v, (nb v).card = (priv v).card := by
    refine ⟨fun v => (priv v).image (w v), fun v u => by simp, fun v => ?_⟩
    show ((priv v).image (w v)).card = (priv v).card
    apply Finset.card_image_of_injOn
    intro a ha a' ha' e
    have h1 := (hwp v a (Finset.mem_coe.mp ha)).2
    have h2 := (hwp v a' (Finset.mem_coe.mp ha')).2
    have e' : w v a = w v a' := e
    calc a = c s(v, w v a) := h1.symm
      _ = c s(v, w v a') := by rw [e']
      _ = a' := h2
  -- the rainbow graph: matching edges and private edges at outside vertices
  obtain ⟨GE, hGE⟩ : ∃ GE : Sym2 (Fin n) → Prop, ∀ z, GE z ↔
      ((∃ e : ForestEdge k t, Retained Finset.univ e ∧
          z = s(f (endpoints e).1, f (endpoints e).2)) ∨
        (∃ x ∈ X, ∃ a ∈ priv x, z = s(x, w x a))) := ⟨_, fun z => Iff.rfl⟩
  have rainbow : ∀ z z', GE z → GE z' → c z = c z' → z = z' := by
    intro z z' hz hz' hc
    rcases (hGE z).mp hz with ⟨e, he, rfl⟩ | ⟨x, hx, a, ha, rfl⟩ <;>
      rcases (hGE z').mp hz' with ⟨e', he', rfl⟩ | ⟨x', hx', a', ha', rfl⟩
    · by_contra hne
      have hee : e ≠ e' := fun h => hne (by rw [h])
      exact hf e e' he he' hee hc
    · exfalso
      have h1 := (hwp x' a' ha').2
      have h2 := ((hpriv x' a').mp ha').2 (f (endpoints e).1) (f (endpoints e).2)
        (fun h => endpoints_ne e (f.injective h)) (hc.trans h1)
      rcases h2 with h2 | h2
      · exact (hX x').mp hx' _ h2
      · exact (hX x').mp hx' _ h2
    · exfalso
      have h1 := (hwp x a ha).2
      have h2 := ((hpriv x a).mp ha).2 (f (endpoints e').1) (f (endpoints e').2)
        (fun h => endpoints_ne e' (f.injective h)) (hc.symm.trans h1)
      rcases h2 with h2 | h2
      · exact (hX x).mp hx _ h2
      · exact (hX x).mp hx _ h2
    · have h1 := hwp x a ha
      have h1' := hwp x' a' ha'
      have haa : a = a' := h1.2.symm.trans (hc.trans h1'.2)
      by_cases hxx : x = x'
      · subst hxx
        subst haa
        rfl
      · have p1 := ((hpriv x a).mp ha).2 x' (w x' a') (Ne.symm h1'.1) (h1'.2.trans haa.symm)
        have p2 := ((hpriv x' a').mp ha').2 x (w x a) (Ne.symm h1.1) (h1.2.trans haa)
        have q1 : w x' a' = x := by
          rcases p1 with h | h
          · exact absurd h.symm hxx
          · exact h
        have q2 : w x a = x' := by
          rcases p2 with h | h
          · exact absurd h hxx
          · exact h
        rw [q1, q2]
        exact Sym2.eq_swap
  obtain ⟨adj, hadj⟩ : ∃ adj : Fin n → Fin n → Prop,
      ∀ u v, adj u v ↔ (u ≠ v ∧ GE s(u, v)) := ⟨_, fun u v => Iff.rfl⟩
  have hsym : ∀ u v, adj u v → adj v u := by
    intro u v h
    obtain ⟨h1, h2⟩ := (hadj u v).mp h
    refine (hadj v u).mpr ⟨h1.symm, ?_⟩
    rw [Sym2.eq_swap]
    exact h2
  have hirr : ∀ u, ¬ adj u u := fun u h => ((hadj u u).mp h).1 rfl
  -- the matching partner of a matched vertex
  obtain ⟨τ, hττ, hτe, hτr⟩ := partner_map k t
  choose e0 he0 using hτe
  have hτne : ∀ p, τ p ≠ p := by
    intro p h
    rcases (he0 p).2 with h1 | h1
    · exact endpoints_ne (e0 p) (h1.1.symm.trans (h.symm.trans h1.2))
    · exact endpoints_ne (e0 p) (h1.2.symm.trans (h.trans h1.1))
  have he0p : ∀ p, (p = (endpoints (e0 p)).1 ∨ p = (endpoints (e0 p)).2) :=
    fun p => (he0 p).2.imp (fun h => h.1) (fun h => h.1)
  have he0τ : ∀ p, (τ p = (endpoints (e0 p)).1 ∨ τ p = (endpoints (e0 p)).2) :=
    fun p => (he0 p).2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  obtain ⟨σ, hσf, hσX⟩ : ∃ σ : Fin n → Fin n,
      (∀ p, σ (f p) = f (τ p)) ∧ ∀ v, v ∈ X → σ v = v := by
    refine ⟨fun v => if h : ∃ p, f p = v then f (τ h.choose) else v,
      fun p => ?_, fun v hv => ?_⟩
    · have h : ∃ q, f q = f p := ⟨p, rfl⟩
      have hc : h.choose = p := f.injective h.choose_spec
      show (if h : ∃ q, f q = f p then f (τ h.choose) else f p) = f (τ p)
      rw [dif_pos h, hc]
    · have h : ¬ ∃ p, f p = v := fun ⟨p, hp⟩ => (hX v).mp hv p hp
      show (if h : ∃ p, f p = v then f (τ h.choose) else v) = v
      rw [dif_neg h]
  obtain ⟨eo, heo⟩ : ∃ eo : Fin n → ForestEdge k t, ∀ p, eo (f p) = e0 p := by
    refine ⟨fun v => if h : ∃ p, f p = v then e0 h.choose else e0 (Sum.inl (⟨0, hk⟩, 0)),
      fun p => ?_⟩
    have h : ∃ q, f q = f p := ⟨p, rfl⟩
    have hc : h.choose = p := f.injective h.choose_spec
    show (if h : ∃ q, f q = f p then e0 h.choose else e0 (Sum.inl (⟨0, hk⟩, 0))) = e0 p
    rw [dif_pos h, hc]
  have hW : ∀ v, v ∉ X → ∃ p, f p = v := by
    intro v hv
    by_contra h
    exact hv ((hX v).mpr (fun p hp => h ⟨p, hp⟩))
  have hfX : ∀ p, f p ∉ X := fun p h => (hX _).mp h p rfl
  have hσW : ∀ u, u ∉ X → σ u ∉ X := by
    intro u hu
    obtain ⟨p, rfl⟩ := hW u hu
    rw [hσf]
    exact hfX _
  have hσσ : ∀ u, u ∉ X → σ (σ u) = u := by
    intro u hu
    obtain ⟨p, rfl⟩ := hW u hu
    rw [hσf, hσf, hττ]
  have hMadj : ∀ p, adj (f p) (f (τ p)) := by
    intro p
    refine (hadj _ _).mpr ⟨fun h => hτne p (f.injective h).symm, (hGE _).mpr (Or.inl ?_)⟩
    rcases (he0 p).2 with h1 | h1
    · exact ⟨e0 p, (he0 p).1, by rw [← h1.1, ← h1.2]⟩
    · refine ⟨e0 p, (he0 p).1, ?_⟩
      rw [← h1.1, ← h1.2]
      exact Sym2.eq_swap
  have hσadj : ∀ u, u ∉ X → adj u (σ u) := by
    intro u hu
    obtain ⟨p, rfl⟩ := hW u hu
    rw [hσf]
    exact hMadj p
  have hWW : ∀ u v, adj u v → u ∉ X → v ∉ X → v = σ u := by
    intro u v h hu hv
    obtain ⟨p, rfl⟩ := hW u hu
    obtain ⟨q, rfl⟩ := hW v hv
    rw [hσf]
    obtain ⟨-, hge⟩ := (hadj _ _).mp h
    rcases (hGE _).mp hge with ⟨e, he, heq⟩ | ⟨x, hx, a, -, heq⟩
    · obtain ⟨t1, t2⟩ := hτr e he
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := f.injective h1
        have e2 := f.injective h2
        rw [e2, e1, t1]
      · have e1 := f.injective h1
        have e2 := f.injective h2
        rw [e2, e1, t2]
    · exfalso
      rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨-, h2⟩
      · apply hfX p
        rw [h1]
        exact hx
      · apply hfX q
        rw [h2]
        exact hx
  have hnbadj : ∀ x, x ∈ X → ∀ u, u ∈ nb x → adj x u := by
    intro x hx u hu
    obtain ⟨a, ha, rfl⟩ := (hnbdef x u).mp hu
    exact (hadj _ _).mpr ⟨(hwp x a ha).1.symm, (hGE _).mpr (Or.inr ⟨x, hx, a, ha, rfl⟩)⟩
  have hdeg : ∀ x, x ∈ X → 2*k+t-1 ≤ (nb x).card := by
    intro x hx
    rw [hnbcard]
    exact hprivcard x hx
  have hXcard : 4 * k ≤ X.card := by
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ X ∪ Finset.univ.image f := by
      intro v _
      by_cases hv : v ∈ X
      · exact Finset.mem_union_left _ hv
      · obtain ⟨p, rfl⟩ := hW v hv
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le X (Finset.univ.image f)
    have h3 : (Finset.univ.image f).card ≤ Fintype.card (ForestVertex k t) :=
      Finset.card_image_le
    have h4 : Fintype.card (ForestVertex k t) = k*4 + t*2 := by simp
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- k disjoint 4-vertex paths
  obtain ⟨P, hPcard, hPpath, hPdisj⟩ := packing_core adj hsym hirr X σ hσW hσσ hσadj k
    (2*k+t-1) (by omega) nb hnbadj hdeg hXcard
  obtain ⟨pth, hpinj, hpmem⟩ := emb_of_card P k hPcard
  have hjoint : ∀ i i' l l', pth i l = pth i' l' → i = i' ∧ l = l' := by
    intro i i' l l' h
    have h1 := hpinj (hPdisj _ (hpmem i) _ (hpmem i') l l' h)
    subst h1
    exact ⟨rfl, (hPpath _ (hpmem i)).1 h⟩
  have hcover : ∀ i, ∃ u1 u2 : Fin n, ∀ l, pth i l ∉ X →
      (pth i l = u1 ∨ pth i l = σ u1 ∨ pth i l = u2 ∨ pth i l = σ u2) := by
    intro i
    obtain ⟨hinj, a01, a12, a23⟩ := hPpath _ (hpmem i)
    exact touch_two adj X σ hWW hsym (pth i) hinj a01 a12 a23
  choose u1 u2 hu using hcover
  -- two retained edges with a common endpoint are equal
  have share : ∀ e e' : ForestEdge k t, Retained Finset.univ e → Retained Finset.univ e' →
      ∀ a, (a = (endpoints e).1 ∨ a = (endpoints e).2) →
        (a = (endpoints e').1 ∨ a = (endpoints e').2) → e = e' := by
    intro e e' he he' a h h'
    obtain ⟨t1, t2⟩ := hτr e he
    obtain ⟨t1', t2'⟩ := hτr e' he'
    apply edge_inj
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl ⟨h.symm.trans h', by rw [← t1, ← t1', ← h, ← h']⟩
    · exact Or.inr ⟨h.symm.trans h', by rw [← t1, ← t2', ← h, ← h']⟩
    · exact Or.inr ⟨by rw [← t2, ← t1', ← h, ← h'], h.symm.trans h'⟩
    · exact Or.inl ⟨by rw [← t2, ← t2', ← h, ← h'], h.symm.trans h'⟩
  -- a retained edge that meets a path is one of at most 2k edges
  have htouch : ∀ e : ForestEdge k t, Retained Finset.univ e → ∀ a : ForestVertex k t,
      (a = (endpoints e).1 ∨ a = (endpoints e).2) → ∀ i l, pth i l = f a →
      (e = eo (u1 i) ∨ e = eo (u2 i)) := by
    intro e he a ha i l hl
    have key : ∀ u : Fin n, (f a = u ∨ f a = σ u) → e = eo u := by
      intro u hu'
      rcases hu' with h | h
      · rw [← h, heo]
        exact share e (e0 a) he (he0 a).1 a ha (he0p a)
      · by_cases hux : u ∈ X
        · exfalso
          rw [hσX u hux] at h
          apply hfX a
          rw [h]
          exact hux
        · obtain ⟨q, rfl⟩ := hW u hux
          rw [hσf] at h
          have haq : a = τ q := f.injective h
          rw [heo]
          refine share e (e0 q) he (he0 q).1 a ha ?_
          rw [haq]
          exact he0τ q
    have hc := hu i l (by rw [hl]; exact hfX a)
    rw [hl] at hc
    rcases hc with h | h | h | h
    · exact Or.inl (key _ (Or.inl h))
    · exact Or.inl (key _ (Or.inr h))
    · exact Or.inr (key _ (Or.inl h))
    · exact Or.inr (key _ (Or.inr h))
  obtain ⟨T, hTcard, hTmem⟩ : ∃ T : Finset (ForestEdge k t),
      T.card ≤ 2 * k ∧ ∀ i, eo (u1 i) ∈ T ∧ eo (u2 i) ∈ T := by
    refine ⟨Finset.univ.image (fun i => eo (u1 i)) ∪ Finset.univ.image (fun i => eo (u2 i)),
      ?_, fun i => ⟨?_, ?_⟩⟩
    · have h1 := Finset.card_union_le (Finset.univ.image (fun i => eo (u1 i)))
        (Finset.univ.image (fun i => eo (u2 i)))
      have h2 : (Finset.univ.image (fun i => eo (u1 i))).card ≤ k := by
        calc (Finset.univ.image (fun i => eo (u1 i))).card
            ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      have h3 : (Finset.univ.image (fun i => eo (u2 i))).card ≤ k := by
        calc (Finset.univ.image (fun i => eo (u2 i))).card
            ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      omega
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  -- t retained edges that miss every path
  obtain ⟨ι, hιinj, hιret⟩ := retained_family k t
  obtain ⟨A, hA⟩ : ∃ A : Finset ((Fin k × Fin 2) ⊕ Fin t), ∀ m, m ∈ A ↔ ι m ∉ T :=
    ⟨Finset.univ.filter (fun m => ι m ∉ T), fun m => by simp⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Finset ((Fin k × Fin 2) ⊕ Fin t), ∀ m, m ∈ A' ↔ ι m ∈ T :=
    ⟨Finset.univ.filter (fun m => ι m ∈ T), fun m => by simp⟩
  have hAcard : t ≤ A.card := by
    have h1 : A'.card ≤ T.card := by
      rw [← Finset.card_image_of_injective A' hιinj]
      apply Finset.card_le_card
      intro e he
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
      exact (hA' m).mp hm
    have h2 : (Finset.univ : Finset ((Fin k × Fin 2) ⊕ Fin t)) ⊆ A ∪ A' := by
      intro m _
      by_cases hm : ι m ∈ T
      · exact Finset.mem_union_right _ ((hA' m).mpr hm)
      · exact Finset.mem_union_left _ ((hA m).mpr hm)
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_union_le A A'
    have h5 : (Finset.univ : Finset ((Fin k × Fin 2) ⊕ Fin t)).card = k * 2 + t := by simp
    omega
  obtain ⟨y, hyinj, hyA⟩ := emb_of_card A t hAcard
  have hyT : ∀ i, ι (y i) ∉ T := fun i => (hA _).mp (hyA i)
  -- the embedding of the forest
  obtain ⟨g, hgl, hg0, hg1⟩ : ∃ g : ForestVertex k t → Fin n,
      (∀ i l, g (Sum.inl (i, l)) = pth i l) ∧
      (∀ i, g (Sum.inr (i, 0)) = f (endpoints (ι (y i))).1) ∧
      (∀ i, g (Sum.inr (i, 1)) = f (endpoints (ι (y i))).2) :=
    ⟨Sum.elim (fun p => pth p.1 p.2)
      (fun p => ![f (endpoints (ι (y p.1))).1, f (endpoints (ι (y p.1))).2] p.2),
      fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have gend : ∀ i (b : Fin 2), ∃ a, (a = (endpoints (ι (y i))).1 ∨
      a = (endpoints (ι (y i))).2) ∧ g (Sum.inr (i, b)) = f a := by
    intro i b
    fin_cases b
    · exact ⟨_, Or.inl rfl, hg0 i⟩
    · exact ⟨_, Or.inr rfl, hg1 i⟩
  have hmiss : ∀ i l i' (b : Fin 2), pth i l ≠ g (Sum.inr (i', b)) := by
    intro i l i' b h
    obtain ⟨a, ha, hga⟩ := gend i' b
    rcases htouch _ (hιret _) a ha i l (h.trans hga) with h' | h'
    · apply hyT i'
      rw [h']
      exact (hTmem i).1
    · apply hyT i'
      rw [h']
      exact (hTmem i).2
  have hginj : Function.Injective g := by
    rintro (⟨i, l⟩ | ⟨i, b⟩) (⟨i', l'⟩ | ⟨i', b'⟩) h
    · rw [hgl, hgl] at h
      obtain ⟨h1, h2⟩ := hjoint i i' l l' h
      rw [h1, h2]
    · exfalso
      rw [hgl] at h
      exact hmiss i l i' b' h
    · exfalso
      rw [hgl] at h
      exact hmiss i' l' i b h.symm
    · have hii : i = i' := by
        obtain ⟨a, ha, hga⟩ := gend i b
        obtain ⟨a', ha', hga'⟩ := gend i' b'
        have haa : a = a' := f.injective (hga.symm.trans (h.trans hga'))
        subst haa
        exact hyinj (hιinj (share _ _ (hιret _) (hιret _) a ha ha'))
      subst hii
      fin_cases b <;> fin_cases b'
      · rfl
      · exfalso
        have h' : g (Sum.inr (i, 0)) = g (Sum.inr (i, 1)) := h
        rw [hg0, hg1] at h'
        exact endpoints_ne _ (f.injective h')
      · exfalso
        have h' : g (Sum.inr (i, 1)) = g (Sum.inr (i, 0)) := h
        rw [hg0, hg1] at h'
        exact endpoints_ne _ (f.injective h').symm
      · rfl
  have hgedge : ∀ e : ForestEdge k t, GE s(g (endpoints e).1, g (endpoints e).2) := by
    rintro (⟨i, j⟩ | i)
    · obtain ⟨-, a01, a12, a23⟩ := hPpath _ (hpmem i)
      fin_cases j
      · show GE s(g (Sum.inl (i, 0)), g (Sum.inl (i, 1)))
        rw [hgl, hgl]
        exact ((hadj _ _).mp a01).2
      · show GE s(g (Sum.inl (i, 1)), g (Sum.inl (i, 2)))
        rw [hgl, hgl]
        exact ((hadj _ _).mp a12).2
      · show GE s(g (Sum.inl (i, 2)), g (Sum.inl (i, 3)))
        rw [hgl, hgl]
        exact ((hadj _ _).mp a23).2
    · show GE s(g (Sum.inr (i, 0)), g (Sum.inr (i, 1)))
      rw [hg0, hg1]
      exact (hGE _).mpr (Or.inl ⟨ι (y i), hιret _, rfl⟩)
  refine hfree ⟨⟨g, hginj⟩, fun e e' _ _ hne heq => hne (edge_inj e e' ?_)⟩
  have hz := rainbow _ _ (hgedge e) (hgedge e') heq
  rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hginj h1, hginj h2⟩
  · exact Or.inr ⟨hginj h1, hginj h2⟩

theorem base_arith {n k t μ q : ℕ}
    (hk : 1 ≤ k) (hkt : k < t) (hn : 4*k+2*t ≤ n)
    (hlarge : 8*k+2*t < n+4) (hnear : 2*t < n-(4*k+2*t)+5)
    (outside : 8*k+2*t < n ∨ 2*(2*k+t)^2 ≤ (2*k+t)+4*(n-(4*k+2*t))+16*k^2)
    (window : n+1 ≤ 8*k+2*t ∨ n+4 = 4*k+4*t)
    (hμ : 2*k+t ≤ μ) (bnd : 2*μ ≤ n) (count : q ≤ μ*(n-2*μ+4*k-2)) :
    2*q ≤ (2*k+t-2)*(2*n-(2*k+t)+1)+2 := by
  by_cases hbase : n+4 = 4*k+4*t
  · have hA : (n-2*μ+4*k-2) + 2*μ + 6 = 8*k+4*t := by omega
    have hB : (2*n-(2*k+t)+1) + 7 = 6*k+7*t := by omega
    have hC : (2*k+t-2) + 2 = 2*k+t := by omega
    generalize n-2*μ+4*k-2 = A at hA count
    generalize 2*n-(2*k+t)+1 = B at hB ⊢
    generalize 2*k+t-2 = C at hC ⊢
    have hA' : (A:ℤ) = 8*k+4*t-6-2*μ := by omega
    have hB' : (B:ℤ) = 6*k+7*t-7 := by omega
    have hC' : (C:ℤ) = 2*k+t-2 := by omega
    have hq : (q:ℤ) ≤ μ*A := by exact_mod_cast count
    have hj : (0:ℤ) ≤ (μ:ℤ) - (2*k+t) := by omega
    have hd : (0:ℤ) ≤ (t:ℤ) - k - 1 := by omega
    have hk0 : (0:ℤ) ≤ (k:ℤ) := by omega
    have goalz : 2*(q:ℤ) ≤ C*B+2 := by
      rw [hC', hB']
      rw [hA'] at hq
      nlinarith [mul_nonneg hj hj, mul_nonneg hk0 hd, sq_nonneg (2*(t:ℤ)-3), hj, hq]
    exact_mod_cast goalz
  · have hw : n+1 ≤ 8*k+2*t := by
      rcases window with h | h
      · exact h
      · exact absurd h hbase
    have reg : 2*(2*k+t)^2 ≤ (2*k+t)+4*(n-(4*k+2*t))+16*k^2 := by
      rcases outside with h | h
      · omega
      · exact h
    obtain ⟨h, rfl⟩ : ∃ h, n = 4*k+2*t+h := ⟨n-(4*k+2*t), by omega⟩
    have hsimp : 4*k+2*t+h-(4*k+2*t) = h := by omega
    rw [hsimp] at reg
    have hh : h + 1 ≤ 4*k := by omega
    have hk2 : k ≤ 2 := by
      by_contra hcon
      have regz : 2*(2*(k:ℤ)+t)^2 ≤ (2*k+t)+4*h+16*(k:ℤ)^2 := by exact_mod_cast reg
      have hd : (0:ℤ) ≤ (t:ℤ) - k - 1 := by omega
      have hf : (0:ℤ) ≤ 4*(k:ℤ) - 1 - h := by omega
      have hk0 : (0:ℤ) ≤ (k:ℤ) := by omega
      have hk3 : (0:ℤ) ≤ (k:ℤ) - 3 := by omega
      nlinarith [mul_nonneg hk3 hk3, mul_nonneg hk0 hd, mul_nonneg hd hd, hf, hd, hk3]
    interval_cases k
    · have ht : t = 2 := by
        by_contra hcon
        have h3 : 3 ≤ t := by omega
        nlinarith [Nat.mul_le_mul h3 h3]
      subst ht
      norm_num at reg
      have hμu : μ ≤ 5 := by omega
      have hμl : 4 ≤ μ := by omega
      interval_cases μ <;> omega
    · have ht : t = 3 := by
        by_contra hcon
        have h4 : 4 ≤ t := by omega
        nlinarith [Nat.mul_le_mul h4 h4]
      subst ht
      norm_num at reg
      have hμu : μ ≤ 10 := by omega
      have hμl : 7 ≤ μ := by omega
      interval_cases μ <;> omega

theorem delete_vertex {n k t : ℕ} (c : Coloring (n+1)) (v : Fin (n+1))
    (f : ForestVertex k t ↪ Fin (n+1)) (hfv : ∀ p : ForestVertex k t, f p ≠ v)
    (hf : ∀ e e' : ForestEdge k t, Retained Finset.univ e → Retained Finset.univ e' → e ≠ e' →
        c s(f (endpoints e).1, f (endpoints e).2) ≠
          c s(f (endpoints e').1, f (endpoints e').2))
    (hfree : ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k))) :
    ∃ c' : Coloring n, HasRainbow (t:=t) c' (Finset.univ : Finset (Fin k)) ∧
      ¬ HasRainbow (t:=t) c' (∅ : Finset (Fin k)) ∧
      usedColors c ≤ usedColors c' +
        Nat.card {a : Fin ((n+1).choose 2 + 1) //
          (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
            ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v} := by
  classical
  let ι : Fin n → Fin (n+1) := v.succAbove
  have hι : Function.Injective ι := Fin.succAbove_right_injective
  have hsurj : ∀ y : Fin (n+1), y ≠ v → ∃ x, ι x = y := fun y hy => Fin.exists_succAbove_eq hy
  let A : Finset (Fin ((n+1).choose 2 + 1)) :=
    Finset.univ.filter (fun a => ∃ x y : Fin n, x ≠ y ∧ c s(ι x, ι y) = a)
  have memA : ∀ {x y : Fin n}, x ≠ y → c s(ι x, ι y) ∈ A := by
    intro x y hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, hxy, rfl⟩
  have hA : A.card ≤ n.choose 2 := by
    let F : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Fin ((n+1).choose 2 + 1) :=
      fun e => c (e.1.map ι)
    have hsub : A ⊆ Finset.univ.image F := by
      intro a ha
      obtain ⟨x, y, hxy, rfl⟩ := (Finset.mem_filter.mp ha).2
      refine Finset.mem_image.mpr ⟨⟨s(x, y), ?_⟩, Finset.mem_univ _, ?_⟩
      · simpa using hxy
      · rfl
    calc A.card ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag}).card := Finset.card_image_le
      _ = n.choose 2 := by
        rw [Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin]
  obtain ⟨g⟩ : Nonempty ({a // a ∈ A} ↪ Fin (n.choose 2 + 1)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]; omega)
  let φ : Fin ((n+1).choose 2 + 1) → Fin (n.choose 2 + 1) :=
    fun a => if h : a ∈ A then g ⟨a, h⟩ else 0
  have φA : ∀ (a : Fin ((n+1).choose 2 + 1)) (ha : a ∈ A), φ a = g ⟨a, ha⟩ :=
    fun a ha => dif_pos ha
  have φinj : ∀ a ∈ A, ∀ b ∈ A, φ a = φ b → a = b := by
    intro a ha b hb hab
    rw [φA a ha, φA b hb] at hab
    exact congrArg Subtype.val (g.injective hab)
  let c' : Coloring n := fun e => φ (c (e.map ι))
  have c'pair : ∀ x y : Fin n, c' s(x, y) = φ (c s(ι x, ι y)) := fun x y => rfl
  refine ⟨c', ?_, ?_, ?_⟩
  · choose f0 hf0 using fun p => hsurj (f p) (hfv p)
    have f0inj : Function.Injective f0 := by
      intro p q hpq
      apply f.injective
      rw [← hf0 p, ← hf0 q, hpq]
    refine ⟨⟨f0, f0inj⟩, fun e e' he he' hne heq => hf e e' he he' hne ?_⟩
    have heq' : c' s(f0 (endpoints e).1, f0 (endpoints e).2) =
        c' s(f0 (endpoints e').1, f0 (endpoints e').2) := heq
    rw [c'pair, c'pair] at heq'
    have ne1 : f0 (endpoints e).1 ≠ f0 (endpoints e).2 :=
      fun h => endpoints_ne e (f0inj h)
    have ne2 : f0 (endpoints e').1 ≠ f0 (endpoints e').2 :=
      fun h => endpoints_ne e' (f0inj h)
    have key := φinj _ (memA ne1) _ (memA ne2) heq'
    simp only [hf0] at key
    exact key
  · rintro ⟨f', hf'⟩
    apply hfree
    refine ⟨f'.trans ⟨ι, hι⟩, fun e e' he he' hne heq => hf' e e' he he' hne ?_⟩
    have heq' : c s(ι (f' (endpoints e).1), ι (f' (endpoints e).2)) =
        c s(ι (f' (endpoints e').1), ι (f' (endpoints e').2)) := heq
    show c' s(f' (endpoints e).1, f' (endpoints e).2) =
      c' s(f' (endpoints e').1, f' (endpoints e').2)
    rw [c'pair, c'pair]
    exact congrArg φ heq'
  · have key : (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
          ∃ u w : Fin (n+1), u ≠ w ∧ c s(u, w) = a)).card ≤
        (Finset.univ.filter (fun a : Fin (n.choose 2 + 1) =>
          ∃ u w : Fin n, u ≠ w ∧ c' s(u, w) = a)).card +
        (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
          (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
            ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v)).card := by
      have hA' : A.card ≤ (Finset.univ.filter (fun a : Fin (n.choose 2 + 1) =>
          ∃ u w : Fin n, u ≠ w ∧ c' s(u, w) = a)).card := by
        rw [← Finset.card_image_of_injOn (f := φ) (s := A)
          (fun a ha b hb hab => φinj a ha b hb hab)]
        apply Finset.card_le_card
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨x, y, hxy, rfl⟩ := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, hxy, c'pair x y⟩
      have hU : (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
          ∃ u w : Fin (n+1), u ≠ w ∧ c s(u, w) = a)) ⊆
          A ∪ (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
            (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
              ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v)) := by
        intro a ha
        obtain ⟨u, w, huw, rfl⟩ := (Finset.mem_filter.mp ha).2
        by_cases hmem : c s(u, w) ∈ A
        · exact Finset.mem_union_left _ hmem
        · apply Finset.mem_union_right
          have only : ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = c s(u, w) → x = v ∨ y = v := by
            intro x y hxy hc
            by_contra hcon
            obtain ⟨hxv, hyv⟩ := not_or.mp hcon
            obtain ⟨x', hx'⟩ := hsurj x hxv
            obtain ⟨y', hy'⟩ := hsurj y hyv
            apply hmem
            rw [← hc, ← hx', ← hy']
            exact memA (fun h => hxy (by rw [← hx', ← hy', h]))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, only⟩
          rcases only u w huw rfl with h | h
          · exact ⟨w, fun hw => huw (h.trans hw.symm), by rw [← h]⟩
          · exact ⟨u, fun hu => huw (hu.trans h.symm), by rw [← h, Sym2.eq_swap]⟩
      calc (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
            ∃ u w : Fin (n+1), u ≠ w ∧ c s(u, w) = a)).card
          ≤ (A ∪ (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
            (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
              ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v))).card :=
            Finset.card_le_card hU
        _ ≤ A.card + (Finset.univ.filter (fun a : Fin ((n+1).choose 2 + 1) =>
            (∃ u : Fin (n+1), u ≠ v ∧ c s(v, u) = a) ∧
              ∀ x y : Fin (n+1), x ≠ y → c s(x, y) = a → x = v ∨ y = v)).card :=
            Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right hA' _
    unfold usedColors
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact key

theorem upper_bound (k t : ℕ) (hk : 1 ≤ k) (hkt : k < t) :
    ∀ n : ℕ, 8*k+2*t < n+4 → 4*k+4*t ≤ n+4 →
      ∀ c : Coloring n, HasRainbow (t:=t) c (Finset.univ : Finset (Fin k)) →
        ¬ HasRainbow (t:=t) c (∅ : Finset (Fin k)) →
        2*usedColors c ≤ (2*k+t-2)*(2*n-(2*k+t)+1)+2 := by
  intro n
  induction n with
  | zero =>
    intro h
    omega
  | succ m ih =>
    intro hlow hlow2 c hrain hfree
    by_cases window : m+1+1 ≤ 8*k+2*t ∨ m+1+4 = 4*k+4*t
    · by_cases outside :
          8*k+2*t < m+1 ∨ 2*(2*k+t)^2 ≤ (2*k+t)+4*(m+1-(4*k+2*t))+16*k^2
      · obtain ⟨μ, hμ, bnd, count⟩ :=
          OMA.R_arxiv_2512_10676_R1.canonical_graph_bound hk c hrain hfree
        exact base_arith hk hkt (by omega) hlow (by omega) outside window hμ bnd count
      · obtain ⟨o1, o2⟩ := not_or.mp outside
        obtain ⟨μ, hμ, bnd, count⟩ :=
          OMA.R_arxiv_2512_10676_R1.canonical_graph_bound hk c hrain hfree
        have strict := OMA.R_arxiv_2512_10676_R1.quadratic_comparison
          (s:=2*k+t) (h:=m+1-(4*k+2*t)) hk (by omega) (by omega) (by omega)
          (not_le.mp o2) hμ bnd count
        omega
    · obtain ⟨w1, w2⟩ := not_or.mp window
      have hm1 : 8*k+2*t < m+4 := by omega
      have hm2 : 4*k+4*t ≤ m+4 := by omega
      obtain ⟨f, hf⟩ := hrain
      obtain ⟨v, hv, hpriv⟩ := deletion_step (m+1) k t hk hkt (by omega) c f hf hfree
      obtain ⟨c', hr', hf', hcnt⟩ := delete_vertex c v f hv hf hfree
      have ih' := ih hm1 hm2 c' hr' hf'
      have e : 2*(m+1)-(2*k+t)+1 = (2*m-(2*k+t)+1)+2 := by omega
      have expand := Nat.mul_add (2*k+t-2) (2*m-(2*k+t)+1) 2
      rw [e, expand]
      omega

end OMA.P_arxiv_2512_10676_R1_H2

theorem OMA.solution : OMA.R_arxiv_2512_10676_R1.H2 := by
  intro n k t hk hkt hn hlarge hnear outside
  apply (OMA.R_arxiv_2512_10676_R1.neutrality_iff_endpoints n k t).mpr
  apply le_antisymm
    (OMA.R_arxiv_2512_10676_R1.antiRamsey_antitone n k t (Finset.empty_subset Finset.univ))
  change sSup _ ≤ antiRamsey n k t Finset.univ
  apply csSup_le'
  rintro _ ⟨c, rfl, free⟩
  by_contra! h
  have matching := OMA.R_arxiv_2512_10676_R1.rainbow_above_sup c Finset.univ h
  have up := OMA.P_arxiv_2512_10676_R1_H2.upper_bound k t hk hkt n hlarge (by omega) c matching free
  have bound := OMA.R_arxiv_2512_10676_R1.canonical_split_lower hk (by omega) hn
  omega
