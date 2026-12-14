import OMAReductions.R_arxiv_2310_20522_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2310.20522.R1.H1` (Kannan-Naor-Rudich 1992)

We prove `OMA.R_arxiv_2310_20522_R1.H1`: for every `d : ℕ`, the class of all `d`-degenerate
finite simple graphs admits a logarithmic adjacency labelling scheme with bit-length at most
`(d + 1) * (1 + Nat.log 2 n)` per vertex.

The proof has three self-contained components:
1. Exact fixed-width binary encoding `encodeNat b m` of length `b` (`encodeNat_length`,
   `encodeNat_inj`) and flat list serialization `encodeList` with fixed-width chunking `chunks`
   (`encodeList_length`, `chunks_encodeList`), recovering all `d + 1` fields without delimiters.
2. Acyclic `d`-out-degree orientation (`exists_bounded_out_orientation`): by induction on subset
   cardinality, every `d`-degenerate graph on `Fin n` admits `out : Fin n → Finset (Fin n)` with
   `(out v).card ≤ d` and `G.Adj u v ↔ v ∈ out u ∨ u ∈ out v`.
3. Zero-delimiter adjacency labelling (`hasLogarithmicLabels_degenerate`): pad each `out v` to
   exact length `d` using `v` itself (which never collides with any `u ≠ v`), encode
   `v :: padNbrs v` using bit-width `b = 1 + Nat.log 2 n`, and decode by dividing label length
   by `d + 1` to recover `b` and splitting into `d + 1` fixed-width chunks.
-/

namespace OMAProof.ImplicitLabel

open scoped Classical
open OMA.S_arxiv_2310_20522 (GraphClass HasLogarithmicLabels)
open OMA.R_arxiv_2310_20522_R1

/-! ### Part 1: Fixed-width binary encoding and zero-delimiter chunking -/

private def encodeNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | b + 1, m => (m % 2 == 1) :: encodeNat b (m / 2)

private lemma encodeNat_length (b m : ℕ) : (encodeNat b m).length = b := by
  induction b generalizing m with
  | zero => rfl
  | succ b ih => simp [encodeNat, ih]

private lemma encodeNat_inj : ∀ {b m₁ m₂ : ℕ},
    m₁ < 2 ^ b → m₂ < 2 ^ b → encodeNat b m₁ = encodeNat b m₂ → m₁ = m₂ := by
  intro b
  induction b with
  | zero =>
    intro m₁ m₂ h₁ h₂ _
    simp only [pow_zero] at h₁ h₂
    omega
  | succ b ih =>
    intro m₁ m₂ h₁ h₂ heq
    simp only [encodeNat, List.cons.injEq] at heq
    have h1' : m₁ / 2 < 2 ^ b := by
      rw [pow_succ'] at h₁
      omega
    have h2' : m₂ / 2 < 2 ^ b := by
      rw [pow_succ'] at h₂
      omega
    have hdiv : m₁ / 2 = m₂ / 2 := ih h1' h2' heq.2
    have hmod : m₁ % 2 = m₂ % 2 := by
      have hbit := heq.1
      have hm1 : m₁ % 2 = 0 ∨ m₁ % 2 = 1 := by omega
      have hm2 : m₂ % 2 = 0 ∨ m₂ % 2 = 1 := by omega
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp [h1, h2] at hbit ⊢
    omega

private lemma lt_two_pow_one_add_log (n : ℕ) : n < 2 ^ (1 + Nat.log 2 n) := by
  rw [Nat.add_comm]
  exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n

private def encodeList (b : ℕ) : List ℕ → List Bool
  | [] => []
  | x :: xs => encodeNat b x ++ encodeList b xs

private lemma encodeList_length (b : ℕ) (xs : List ℕ) :
    (encodeList b xs).length = xs.length * b := by
  induction xs with
  | nil => simp [encodeList]
  | cons x xs ih =>
    simp only [encodeList, List.length_append, encodeNat_length, ih, List.length_cons]
    ring

private def chunks (b : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | k + 1, l => l.take b :: chunks b k (l.drop b)

private lemma chunks_encodeList (b : ℕ) (xs : List ℕ) :
    chunks b xs.length (encodeList b xs) = xs.map (encodeNat b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, chunks, encodeList, List.map_cons]
    have hlen : (encodeNat b x).length = b := encodeNat_length b x
    rw [List.take_left' hlen, List.drop_left' hlen, ih]

private lemma mem_map_encodeNat_iff {n b : ℕ} (hb : n < 2 ^ b)
    (xs : List (Fin n)) (v : Fin n) :
    encodeNat b v.val ∈ (xs.map Fin.val).map (encodeNat b) ↔ v ∈ xs := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨m, ⟨w, hw, rfl⟩, heq⟩
    have hval : w.val = v.val :=
      encodeNat_inj (lt_trans w.isLt hb) (lt_trans v.isLt hb) heq
    exact Fin.ext hval ▸ hw
  · intro hv
    exact ⟨v.val, ⟨v, hv, rfl⟩, rfl⟩

/-! ### Part 2: Bounded out-degree orientation of `d`-degenerate graphs -/

private lemma exists_bounded_out_orientation_aux {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = k →
      ∃ out : Fin n → Finset (Fin n),
        (∀ v ∈ S, (out v).card ≤ d) ∧
        (∀ v ∈ S, ∀ u ∈ out v, G.Adj v u) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → v ∈ out u ∨ u ∈ out v) := by
  intro k
  induction k with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | succ k ih =>
    intro S hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀, hv₀deg⟩ := hdeg S hne
    have hcard' : (S.erase v₀).card = k := by
      rw [Finset.card_erase_of_mem hv₀, hcard]
      omega
    obtain ⟨out', hout'_card, hout'_adj, hout'_cov⟩ := ih (S.erase v₀) hcard'
    refine ⟨fun v => if v = v₀ then S.filter (fun u => G.Adj v₀ u) else out' v, ?_, ?_, ?_⟩
    · intro v hv
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        simpa using hv₀deg
      · simp only [if_neg hvv₀]
        exact hout'_card v (Finset.mem_erase.mpr ⟨hvv₀, hv⟩)
    · intro v hv u hu
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        dsimp only at hu
        rw [if_pos rfl, Finset.mem_filter] at hu
        exact hu.2
      · simp only [if_neg hvv₀] at hu
        exact hout'_adj v (Finset.mem_erase.mpr ⟨hvv₀, hv⟩) u hu
    · intro u hu v hv hadj
      by_cases huv₀ : u = v₀
      · subst huv₀
        left
        dsimp only
        rw [if_pos rfl, Finset.mem_filter]
        exact ⟨hv, hadj⟩
      · by_cases hvv₀ : v = v₀
        · subst hvv₀
          right
          dsimp only
          rw [if_pos rfl, Finset.mem_filter]
          exact ⟨hu, hadj.symm⟩
        · simp only [if_neg huv₀, if_neg hvv₀]
          exact hout'_cov u (Finset.mem_erase.mpr ⟨huv₀, hu⟩)
            v (Finset.mem_erase.mpr ⟨hvv₀, hv⟩) hadj

private theorem exists_bounded_out_orientation {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d) :
    ∃ out : Fin n → Finset (Fin n),
      (∀ v, (out v).card ≤ d) ∧
      (∀ u v, G.Adj u v ↔ v ∈ out u ∨ u ∈ out v) := by
  obtain ⟨out, hcard, hadj, hcov⟩ :=
    exists_bounded_out_orientation_aux hdeg (Finset.univ : Finset (Fin n)).card Finset.univ rfl
  refine ⟨out, fun v => hcard v (Finset.mem_univ v), fun u v => ?_⟩
  constructor
  · exact hcov u (Finset.mem_univ u) v (Finset.mem_univ v)
  · rintro (hv | hu)
    · exact hadj u (Finset.mem_univ u) v hv
    · exact (hadj v (Finset.mem_univ v) u hu).symm

/-! ### Part 3: Zero-delimiter Kannan-Naor-Rudich (1992) labelling scheme -/

private def decodeDeg (d : ℕ) (lu lv : List Bool) : Bool :=
  let b := lu.length / (d + 1)
  match chunks b (d + 1) lu, chunks b (d + 1) lv with
  | idu :: nbru, idv :: nbrv => decide (idv ∈ nbru ∨ idu ∈ nbrv)
  | _, _ => false

/-- Kannan-Naor-Rudich (1992): every `d`-degenerate graph class admits a logarithmic adjacency
labelling scheme with labels of exact length `(d + 1) * (1 + Nat.log 2 n)`. -/
private theorem hasLogarithmicLabels_degenerate (d : ℕ) :
    HasLogarithmicLabels
      (fun n => {G : SimpleGraph (Fin n) |
        ∀ S : Finset (Fin n), S.Nonempty →
          ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d}) := by
  refine ⟨d + 1, decodeDeg d, fun n G hdeg => ?_⟩
  obtain ⟨out, hcard, horient⟩ := exists_bounded_out_orientation hdeg
  let b : ℕ := 1 + Nat.log 2 n
  have hb : n < 2 ^ b := lt_two_pow_one_add_log n
  let padNbrs : Fin n → List (Fin n) := fun v =>
    (out v).toList ++ List.replicate (d - (out v).card) v
  have hpad_len : ∀ v : Fin n, (padNbrs v).length = d := by
    intro v
    have hle : (out v).card ≤ d := hcard v
    simp only [padNbrs, List.length_append, Finset.length_toList, List.length_replicate]
    omega
  have hpad_mem : ∀ u v : Fin n, u ≠ v → (u ∈ padNbrs v ↔ u ∈ out v) := by
    intro u v huv
    simp only [padNbrs, List.mem_append, Finset.mem_toList, List.mem_replicate]
    constructor
    · rintro (h | ⟨_, rfl⟩)
      · exact h
      · exact False.elim (huv rfl)
    · exact Or.inl
  let label : Fin n → List Bool := fun v =>
    encodeList b (v.val :: (padNbrs v).map Fin.val)
  have hlabel_len : ∀ v : Fin n, (label v).length = (d + 1) * b := by
    intro v
    simp only [label, encodeList_length, List.length_cons, List.length_map, hpad_len v]
  refine ⟨label, fun v => (hlabel_len v).le, fun u v huv => ?_⟩
  have hb_div : (label u).length / (d + 1) = b := by
    rw [hlabel_len u]
    exact Nat.mul_div_cancel_left b (Nat.succ_pos d)
  have hcu : chunks b (d + 1) (label u) =
      encodeNat b u.val :: ((padNbrs u).map Fin.val).map (encodeNat b) := by
    have hlen : (u.val :: (padNbrs u).map Fin.val).length = d + 1 := by
      simp [hpad_len u]
    have hch := chunks_encodeList b (u.val :: (padNbrs u).map Fin.val)
    rw [hlen] at hch
    simpa only [label, List.map_cons] using hch
  have hcv : chunks b (d + 1) (label v) =
      encodeNat b v.val :: ((padNbrs v).map Fin.val).map (encodeNat b) := by
    have hlen : (v.val :: (padNbrs v).map Fin.val).length = d + 1 := by
      simp [hpad_len v]
    have hch := chunks_encodeList b (v.val :: (padNbrs v).map Fin.val)
    rw [hlen] at hch
    simpa only [label, List.map_cons] using hch
  simp only [decodeDeg, hb_div, hcu, hcv, decide_eq_true_eq,
    mem_map_encodeNat_iff hb, hpad_mem v u huv.symm, hpad_mem u v huv]
  exact horient u v

/-- Corollary combining Kannan-Naor-Rudich with R1's complement invariance, union closure, and
subclass monotonicity: any class whose members are all `d`-degenerate or co-`d`-degenerate for
a fixed `d` admits logarithmic adjacency labels. -/
private theorem hasLogarithmicLabels_bounded_degeneracy_or_compl {C : GraphClass}
    (h : ∃ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ C n →
      (∀ S : Finset (Fin n), S.Nonempty →
        ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d) ∨
      (∀ S : Finset (Fin n), S.Nonempty →
        ∃ v ∈ S, (S.filter (fun u => Gᶜ.Adj v u)).card ≤ d)) :
    HasLogarithmicLabels C := by
  obtain ⟨d, hd⟩ := h
  have hD := hasLogarithmicLabels_degenerate d
  have hCD := hasLogarithmicLabels_compl_of hD
  refine hasLogarithmicLabels_mono (fun n G hG => ?_) (hasLogarithmicLabels_union hD hCD)
  rcases hd n G hG with h1 | h2
  · exact Or.inl h1
  · right
    intro S hS
    obtain ⟨v, hv, hcard⟩ := h2 S hS
    refine ⟨v, hv, ?_⟩
    convert hcard

end OMAProof.ImplicitLabel

theorem OMA.solution : OMA.R_arxiv_2310_20522_R1.H1 :=
  OMAProof.ImplicitLabel.hasLogarithmicLabels_degenerate
