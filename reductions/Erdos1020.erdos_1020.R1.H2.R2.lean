import OMAReductions.R_Erdos1020_erdos_1020_R1
import Mathlib

/-!
Averaging disjoint blocks over permutations gives the sharp bound at n = r*k.
A size-(k-1) vertex cover gives the star bound throughout the range.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R2

open Finset

/-- If every translate of a block list has total weight at most L, its length
times the total weight of the whole orbit is at most L times the orbit size. -/
theorem orbit_average {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [MulAction.IsPretransitive G X] {k L : ℕ} (hk : 0 < k) (b : Fin k → X) (w : X → ℕ)
    (cap : ∀ g : G, ∑ i : Fin k, w (g • b i) ≤ L) :
    k * (∑ x : X, w x) ≤ Fintype.card X * L := by
  classical
  let a := b ⟨0, hk⟩
  let C := ∑ g : G, w (g • a)
  have equal (x : X) : (∑ g : G, w (g • x)) = C := by
    obtain ⟨t, rfl⟩ := MulAction.exists_smul_eq G a x
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight t) (fun g : G => w (g • a))
  have total : Fintype.card X * C = Fintype.card G * ∑ x : X, w x := by
    calc
      _ = ∑ x : X, ∑ g : G, w (g • x) := by simp [equal]
      _ = ∑ g : G, ∑ x : X, w (g • x) := Finset.sum_comm
      _ = _ := by
        have per (g : G) : (∑ x : X, w (g • x)) = ∑ x : X, w x :=
          Equiv.sum_comp (MulAction.toPerm g) w
        simp [per]
  have bound : k * C ≤ Fintype.card G * L := by
    calc
      _ = ∑ i : Fin k, ∑ g : G, w (g • b i) := by simp [equal]
      _ = ∑ g : G, ∑ i : Fin k, w (g • b i) := Finset.sum_comm
      _ ≤ ∑ _g : G, L := Finset.sum_le_sum fun g _ => cap g
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card G) _ Fintype.card_pos
  calc
    Fintype.card G * (k * (∑ x : X, w x)) = k * (Fintype.card X * C) := by rw [total]; ring
    _ = Fintype.card X * (k * C) := by ring
    _ ≤ Fintype.card X * (Fintype.card G * L) := Nat.mul_le_mul_left _ bound
    _ = Fintype.card G * (Fintype.card X * L) := by ring


open scoped Pointwise

theorem family_density {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hn : r*k ≤ n)
    (H : Finset (Finset (Fin n))) (hu : ∀ e ∈ H, e.card = r)
    (no : ¬ H.HasHypergraphMatching k) : k * H.card ≤ n.choose r * (k-1) := by
  classical
  let X := Set.powersetCard (Fin n) r
  let G := Equiv.Perm (Fin n)
  let : Fintype X := Fintype.ofFinite X
  let : MulAction.IsPretransitive G X := Set.powersetCard.isPretransitive
  let E : Fin k × Fin r ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by simpa [mul_comm] using hn))
  let row (i : Fin k) : Fin r ↪ Fin n := (Function.Embedding.sectR i (Fin r)).trans E
  let B (i : Fin k) : X := ⟨Finset.univ.map (row i), by simp [X]⟩
  let A : Finset X := univ.filter (fun x : X => x.val ∈ H)
  have ma (x : X) : x ∈ A ↔ x.val ∈ H := by simp [A]
  have imageA : A.image Subtype.val = H := by
    ext e
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (ma x).mp hx
    · intro h
      exact mem_image.mpr ⟨⟨e, hu e h⟩, (ma _).mpr h, rfl⟩
  have cardA : A.card = H.card := by
    rw [← imageA, card_image_of_injective _ Subtype.val_injective]
  let w (x : X) : ℕ := if x ∈ A then 1 else 0
  have cap (g : G) : (∑ i : Fin k, w (g • B i)) ≤ k-1 := by
    let T (i : Fin k) : Finset (Fin n) := (g • B i : X).val
    have membership (i : Fin k) (v : Fin n) : v ∈ T i ↔ ∃ u : Fin r, g (E (i,u)) = v := by
      change v ∈ ((g • B i : X).val) ↔ _
      rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset]
      constructor
      · rintro ⟨z,hz,eq⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
        exact ⟨u,eq⟩
      · rintro ⟨u,rfl⟩
        exact ⟨row i u, Finset.mem_map.mpr ⟨u, mem_univ _, rfl⟩, rfl⟩
    have disj {i j : Fin k} (ne : i ≠ j) : Disjoint (T i) (T j) := by
      apply Finset.disjoint_left.mpr
      intro v hi hj
      obtain ⟨u, h⟩ := (membership i v).mp hi
      obtain ⟨w', h'⟩ := (membership j v).mp hj
      exact ne (congrArg Prod.fst (E.injective (g.injective (h.trans h'.symm))))
    have inj : Function.Injective T := by
      intro i j eq
      by_contra ne
      let u : Fin r := ⟨0, hr⟩
      have hi := (membership i (g (E (i,u)))).mpr ⟨u,rfl⟩
      exact (Finset.disjoint_left.mp (disj ne)) hi (eq ▸ hi)
    have missing : ∃ i : Fin k, T i ∉ H := by
      by_contra! allin
      apply no
      refine ⟨univ.image T, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact allin i
      · simp [card_image_of_injective _ inj]
      · intro e he f hf ne
        obtain ⟨i,_,rfl⟩ := mem_image.mp (show e ∈ univ.image T from he)
        obtain ⟨j,_,rfl⟩ := mem_image.mp (show f ∈ univ.image T from hf)
        exact disj (fun eq => ne (congrArg T eq))
    obtain ⟨i, hi⟩ := missing
    have hi' : g • B i ∉ A := fun h => hi ((ma _).mp h)
    have sub : (univ.filter (fun i : Fin k => g • B i ∈ A)) ⊂ univ :=
      Finset.ssubset_iff_of_subset (Finset.subset_univ _ ) |>.mpr ⟨i, mem_univ _, by simp [hi']⟩
    have lt := Finset.card_lt_card sub
    simp only [card_univ, Fintype.card_fin] at lt
    simpa [w] using (show (univ.filter (fun i : Fin k => g • B i ∈ A)).card ≤ k - 1 by omega)
  have bound := orbit_average hk B w cap
  have cX : Fintype.card X = n.choose r := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Set.powersetCard (Fin n) r) = n.choose r
    rw [Set.powersetCard.card]
    simp
  simpa [w,cardA,cX] using bound

theorem boundary {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (H : Finset (Finset (Fin (r*k)))) (hu : ∀ e ∈ H, e.card = r)
    (no : ¬ H.HasHypergraphMatching k) : H.card ≤ (r*k-1).choose r := by
  have bound := family_density hr hk (le_refl (r*k)) H hu no
  let N := r*k
  have hn : 0 < N := Nat.mul_pos hr hk
  have rle : r ≤ N := by dsimp [N]; nlinarith
  have rule := Nat.choose_mul_succ_eq (N-1) r
  rw [Nat.sub_add_cancel hn] at rule
  have sub : N - r = r * (k-1) := by dsimp [N]; rw [Nat.mul_sub, Nat.mul_one]
  rw [sub] at rule
  have identity : (r*k-1).choose r * k = (r*k).choose r * (k-1) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    change r * ((N-1).choose r * k) = r * (N.choose r * (k-1))
    calc
      _ = (N-1).choose r * N := by dsimp [N]; ring
      _ = _ := rule.trans (by ring)
  rw [← identity] at bound
  have bound' : k * H.card ≤ k * (r*k-1).choose r := bound.trans_eq (Nat.mul_comm _ _)
  exact Nat.le_of_mul_le_mul_left bound' hk

theorem cover_bound {n r k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (H : Finset (Finset (Fin n))) (hu : ∀ e ∈ H, e.card = r) (C : Finset (Fin n))
    (hc : C.card = k-1) (hit : ∀ e ∈ H, ¬ Disjoint e C) :
    H.card ≤ n.choose r - (n-k+1).choose r := by
  classical
  let F := (univ \ C).powersetCard r
  have disj : Disjoint H F := by
    apply Finset.disjoint_left.mpr
    intro e he ef
    apply hit e he
    apply Finset.disjoint_left.mpr
    intro x hx hC
    exact (mem_sdiff.mp ((mem_powersetCard.mp ef).1 hx)).2 hC
  have sub : H ∪ F ⊆ (univ : Finset (Fin n)).powersetCard r := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact mem_powersetCard.mpr ⟨subset_univ _, hu e h⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp h).2⟩
  have total := Finset.card_le_card sub
  rw [card_union_of_disjoint disj] at total
  have all_edges : ((univ : Finset (Fin n)).powersetCard r).card = n.choose r := by simp
  rw [all_edges] at total
  have cF : F.card = (n-k+1).choose r := by
    dsimp [F]
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hc]
    congr 1; omega
  omega


def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ n k : ℕ, 2 ≤ k → r*k < n →
    (n.choose r - (n-k+1).choose r) ≤ (r*k-1).choose r →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) → ¬ H.HasHypergraphMatching k →
    (∀ C : Finset (Fin n), C.card = k-1 → ∃ e ∈ H, Disjoint e C) →
    k * H.card ≤ n.choose r * (k-1) → H.card ≤ (r*k-1).choose r

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ n k : ℕ, 2 ≤ k → r*k < n →
    (r*k-1).choose r < (n.choose r - (n-k+1).choose r) →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) → ¬ H.HasHypergraphMatching k →
    (∀ C : Finset (Fin n), C.card = k-1 → ∃ e ∈ H, Disjoint e C) →
    k * H.card ≤ n.choose r * (k-1) → H.card ≤ (n.choose r - (n-k+1).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1.H2 := by
  classical
  intro clique star r hr n k hk hn
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))] at hH
  obtain ⟨sub, no⟩ := hH
  have hu (e) (he : e ∈ H) : e.card = r :=
    (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp sub he)).2
  by_cases eq : n = r*k
  · subst n
    exact (boundary (by omega) (by omega) H hu no).trans (le_max_left _ _)
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k (by omega : 0 < r)).trans hn
  by_cases cov : ∃ C : Finset (Fin n), C.card = k-1 ∧ ∀ e ∈ H, ¬ Disjoint e C
  · obtain ⟨C,hC,hit⟩ := cov
    exact (cover_bound (by omega) hkn H hu C hC hit).trans (le_max_right _ _)
  push_neg at cov
  have density := family_density (by omega) (by omega) hn H hu no
  by_cases cmp : (n.choose r - (n-k+1).choose r) ≤ (r*k-1).choose r
  · exact (clique r hr n k hk (by omega) cmp H hu no cov density).trans (le_max_left _ _)
  · exact (star r hr n k hk (by omega) (by omega) H hu no cov density).trans (le_max_right _ _)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R2
