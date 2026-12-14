import OMAReductions.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `opg-chords-of-longest-cycles.R2.H2.R1.H1.R1.H2`: Thomassen's Path-Rotation Parity Lemma

Proves that if `c` is a spanning cycle of a finite simple graph `G`, `B` is an independent set
containing the base vertex `a` such that every edge disjoint from `B` lies on `c`, and every
vertex outside `B` having a neighbor in `B` has odd degree in `G`, then there exists a second
spanning cycle `d` through the prescribed edge `(a, c.snd)` with `d.toSubgraph ≠ c.toSubgraph`.

Proof outline:
1. Parametrize `c` by an injective map `f₀ : Fin n → V` (`n = c.length ≥ 3`) with `f₀ 0 = a`,
   `f₀ 1 = c.snd`.
2. Consider the finite type `PSet` of spanning paths `f : Fin n → V` starting with `f 0 = a`,
   `f 1 = c.snd`. Counting edges touching the independent set `B ∩ S` shows that every `f ∈ PSet`
   ends at `f (n - 1) ∉ B` and uses every edge of `c` disjoint from `B`. Consequently every
   neighbor of `f (n - 1)` other than `f (n - 2)` lies in `B`, so `Odd (G.degree (f (n - 1)))`.
3. Equip `PSet` with the Pósa rotation graph `posaGraph` (reversing the suffix after any neighbor
   `f k` of `f (n - 1)` with `1 ≤ k < n - 2`). Then
   `posaGraph.degree f + 1 + (if G.Adj (f (n-1)) a then 1 else 0) = G.degree (f (n - 1))`,
   so `Odd (posaGraph.degree f) ↔ G.Adj (f (n - 1)) a`.
4. By the handshaking lemma (`SimpleGraph.even_card_odd_degree_vertices`), the number of closing
   paths is even; since `f₀` is one, there is a second closing path `f₁ ≠ f₀`, yielding a second
   spanning cycle `d` through `(a, c.snd)` with `d.toSubgraph ≠ c.toSubgraph`.
-/

namespace OMA_ThomassenH2

open SimpleGraph Finset

section CycleParam

variable {V : Type} {G : SimpleGraph V}

private lemma mem_edges_iff_exists_getVert {u v : V} (w : G.Walk u v) (e : Sym2 V) :
    e ∈ w.edges ↔ ∃ k : ℕ, k < w.length ∧ e = s(w.getVert k, w.getVert (k + 1)) := by
  induction w with
  | nil => simp
  | @cons x y z hxy p ih =>
    simp only [Walk.edges_cons, List.mem_cons, Walk.length_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simp [Walk.getVert]⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, by simp [Walk.getVert]⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl (by simp [Walk.getVert])
      | succ k => exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, by simp [Walk.getVert]⟩

private lemma getVert_eq_support_getElem {u v : V} (w : G.Walk u v) {k : ℕ} (hk : k ≤ w.length) :
    w.getVert k = w.support[k]'(by rw [Walk.length_support]; omega) := by
  induction w generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; rfl
  | @cons x y z hxy p ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Walk.length_cons] at hk
      exact ih (Nat.le_of_succ_le_succ hk)

private lemma getVert_one_eq_snd {u v : V} (w : G.Walk u v) (hw : 1 ≤ w.length) :
    w.getVert 1 = w.snd := by
  cases w with
  | nil => simp at hw
  | cons h p => rfl

private lemma cycle_getVert_inj {a : V} {c : G.Walk a a} (hc : c.IsCycle) :
    Function.Injective (fun i : Fin c.length => c.getVert i.val) := by
  have hc3 : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have htail : ∀ i : Fin c.length,
      c.getVert i.val = c.support.tail[(if i.val = 0 then c.length - 1 else i.val - 1)]'(by rw [hlen]; split_ifs <;> omega) := by
    intro i
    have hsup : ∀ k : ℕ, (hk : k < c.length) →
        c.support.tail[k]'(by rw [hlen]; exact hk) = c.getVert (k + 1) := by
      intro k hk
      rw [getVert_eq_support_getElem c (by omega)]
      simp [List.getElem_tail]
    by_cases hi : i.val = 0
    · simp only [if_pos hi]
      rw [hsup (c.length - 1) (by omega)]
      rw [show c.length - 1 + 1 = c.length by omega,
        c.getVert_length, hi, c.getVert_zero]
    · simp only [if_neg hi]
      rw [hsup (i.val - 1) (by omega), show i.val - 1 + 1 = i.val by omega]
  intro i j hij
  dsimp only at hij
  rw [htail i, htail j, List.Nodup.getElem_inj_iff hnodup] at hij
  ext
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · omega
  · simp only [if_pos hi, if_neg hj] at hij; omega
  · simp only [if_neg hi, if_pos hj] at hij; omega
  · simp only [if_neg hi, if_neg hj] at hij; omega

end CycleParam

section BuildCycle

variable {V : Type} {G : SimpleGraph V}

/-- Build a walk from `f (n - 1 - m)` to `a` following `f → ... → f (n-1) → a`. -/
private def walkToEnd {n : ℕ} (hn : 3 ≤ n) (a : V) (f : Fin n → V)
    (hadj : ∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hclose : G.Adj (f ⟨n - 1, by omega⟩) a) :
    (m : ℕ) → (hm : m < n) → G.Walk (f ⟨n - 1 - m, by omega⟩) a
  | 0, _ => Walk.cons hclose Walk.nil
  | m + 1, hm =>
    have hstep : G.Adj (f ⟨n - 1 - (m + 1), by omega⟩) (f ⟨n - 1 - m, by omega⟩) := by
      have h := hadj ⟨n - 1 - (m + 1), by omega⟩
      convert h using 2
      ext; dsimp; omega
    Walk.cons hstep (walkToEnd hn a f hadj hclose m (by omega))

private lemma walkToEnd_length {n : ℕ} (hn : 3 ≤ n) (a : V) (f : Fin n → V)
    (hadj : ∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hclose : G.Adj (f ⟨n - 1, by omega⟩) a) (m : ℕ) (hm : m < n) :
    (walkToEnd hn a f hadj hclose m hm).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [walkToEnd, ih]

private lemma walkToEnd_support {n : ℕ} (hn : 3 ≤ n) (a : V) (f : Fin n → V)
    (hadj : ∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hclose : G.Adj (f ⟨n - 1, by omega⟩) a) (m : ℕ) (hm : m < n) :
    (walkToEnd hn a f hadj hclose m hm).support =
      (List.ofFn fun j : Fin (m + 1) => f ⟨n - 1 - m + j.val, by omega⟩) ++ [a] := by
  induction m with
  | zero =>
    simp only [walkToEnd, Walk.support_cons, Walk.support_nil, List.ofFn_succ, List.ofFn_zero,
      Fin.val_zero, add_zero, List.cons_append, List.nil_append]
  | succ m ih =>
    simp only [walkToEnd, Walk.support_cons, ih (by omega)]
    conv_rhs => rw [List.ofFn_succ, List.cons_append]
    refine congrArg₂ List.cons rfl (congrArg (· ++ [a]) ?_)
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_ofFn]
    exact congrArg f (Fin.ext (by dsimp; omega))

private lemma walkToEnd_edges {n : ℕ} (hn : 3 ≤ n) (a : V) (f : Fin n → V)
    (hadj : ∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩))
    (hclose : G.Adj (f ⟨n - 1, by omega⟩) a) (m : ℕ) (hm : m < n) :
    (walkToEnd hn a f hadj hclose m hm).edges =
      (List.ofFn fun j : Fin m => s(f ⟨n - 1 - m + j.val, by omega⟩, f ⟨n - 1 - m + j.val + 1, by omega⟩)) ++
        [s(f ⟨n - 1, by omega⟩, a)] := by
  induction m with
  | zero => simp [walkToEnd]
  | succ m ih =>
    simp only [walkToEnd, Walk.edges_cons, ih (by omega)]
    rw [List.ofFn_succ, List.cons_append]
    refine congrArg₂ List.cons
      (congrArg₂ (fun u v => s(u, v))
        rfl
        (congrArg f (Fin.ext (by dsimp; omega))))
      (congrArg (· ++ [s(f ⟨n - 1, by omega⟩, a)]) ?_)
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_ofFn]
    exact congrArg₂ (fun u v => s(u, v))
      (congrArg f (Fin.ext (by dsimp; omega)))
      (congrArg f (Fin.ext (by dsimp; omega)))

end BuildCycle

section PosaRotation

variable {V : Type}

/-- Pósa suffix-reversal function on `Fin n → V` at index `k`. -/
private def rotFn {n : ℕ} (f : Fin n → V) (k : ℕ) (i : Fin n) : V :=
  if h : i.val ≤ k then f i else f ⟨n + k - i.val, by omega⟩

private lemma rotFn_invol {n : ℕ} (f : Fin n → V) {k : ℕ} (_hk : k < n) :
    rotFn (rotFn f k) k = f := by
  funext i
  dsimp only [rotFn]
  by_cases hi : i.val ≤ k
  · simp [hi]
  · have hj : ¬ (n + k - i.val ≤ k) := by omega
    simp only [dif_neg hi, dif_neg hj]
    exact congrArg f (Fin.ext (by dsimp; omega))

private lemma rotFn_inj {n : ℕ} {f : Fin n → V} (hf : Function.Injective f) {k : ℕ} (_hk : k < n) :
    Function.Injective (rotFn f k) := by
  intro i j hij
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
  · simp only [rotFn, dif_pos hi, dif_pos hj] at hij; exact hf hij
  · exfalso
    simp only [rotFn, dif_pos hi, dif_neg hj] at hij
    have := congrArg Fin.val (hf hij); dsimp at this; omega
  · exfalso
    simp only [rotFn, dif_neg hi, dif_pos hj] at hij
    have := congrArg Fin.val (hf hij); dsimp at this; omega
  · simp only [rotFn, dif_neg hi, dif_neg hj] at hij
    have := congrArg Fin.val (hf hij); dsimp at this
    exact Fin.ext (by omega)

private lemma sym2_adj_fin_inj {n : ℕ} {f : Fin n → V} (hf : Function.Injective f) :
    Function.Injective (fun i : Fin (n - 1) => s(f ⟨i.val, by omega⟩, f ⟨i.val + 1, by omega⟩)) := by
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa using congrArg Fin.val (hf h1))
  · have e1 := congrArg Fin.val (hf h1)
    have e2 := congrArg Fin.val (hf h2)
    dsimp at e1 e2; omega

private lemma sym2_cycle_fin_inj {n : ℕ} (hn : 3 ≤ n) {f : Fin n → V} (hf : Function.Injective f) :
    Function.Injective (fun i : Fin n => s(f i, f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hf h1
  · have e1 := congrArg Fin.val (hf h1)
    have e2 := congrArg Fin.val (hf h2)
    dsimp at e1 e2
    by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi] at e2; rw [Nat.mod_eq_of_lt hj] at e1; omega
    · have hj' : j.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi] at e2; rw [hj', Nat.mod_self] at e1; omega
    · have hi' : i.val + 1 = n := by omega
      rw [hi', Nat.mod_self] at e2; rw [Nat.mod_eq_of_lt hj] at e1; omega
    · omega

variable [DecidableEq V]

/-- Spanning paths `f : Fin n → V` in `G` covering `S` and starting with `a → b`. -/
private abbrev PSet (G : SimpleGraph V) (S : Finset V) (n : ℕ) (hn : 3 ≤ n) (a b : V) :=
  { f : Fin n → V //
    Function.Injective f ∧
    (∀ i, f i ∈ S) ∧
    f ⟨0, by omega⟩ = a ∧
    f ⟨1, by omega⟩ = b ∧
    (∀ i : Fin (n - 1), G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)) }

private lemma pset_image {G : SimpleGraph V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {a b : V}
    (hScard : S.card = n) (f : PSet G S n hn a b) :
    Finset.univ.image f.1 = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    exact f.2.2.1 i
  · rw [Finset.card_image_of_injective _ f.2.1, Finset.card_univ, Fintype.card_fin, hScard]

private lemma pset_surj {G : SimpleGraph V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {a b : V}
    (hScard : S.card = n) (f : PSet G S n hn a b) {x : V} (hx : x ∈ S) :
    ∃ i : Fin n, f.1 i = x := by
  rw [← pset_image hScard f] at hx
  rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
  exact ⟨i, rfl⟩

/-- Pósa rotation of a spanning path `f ∈ PSet` at index `k` (`1 ≤ k < n - 2`). -/
private def rotP {G : SimpleGraph V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {a b : V}
    (f : PSet G S n hn a b) (k : Fin n) (hk1 : 1 ≤ k.val) (hk2 : k.val + 2 < n)
    (hadj : G.Adj (f.1 ⟨n - 1, by omega⟩) (f.1 k)) : PSet G S n hn a b :=
  ⟨rotFn f.1 k.val,
    rotFn_inj f.2.1 k.isLt,
    fun i => by dsimp only [rotFn]; split_ifs <;> exact f.2.2.1 _,
    by dsimp only [rotFn]; rw [dif_pos (by omega)]; exact f.2.2.2.1,
    by dsimp only [rotFn]; rw [dif_pos (by omega)]; exact f.2.2.2.2.1,
    fun i => by
      dsimp only [rotFn]
      by_cases h1 : i.val + 1 ≤ k.val
      · have h0 : i.val ≤ k.val := by omega
        rw [dif_pos h0, dif_pos h1]; exact f.2.2.2.2.2 i
      · by_cases h0 : i.val ≤ k.val
        · have hik : i.val = k.val := by omega
          rw [dif_pos h0, dif_neg h1]
          have hL : f.1 ⟨i.val, by omega⟩ = f.1 k := congrArg f.1 (Fin.ext hik)
          have hR : f.1 ⟨n + k.val - (i.val + 1), by omega⟩ = f.1 ⟨n - 1, by omega⟩ :=
            congrArg f.1 (Fin.ext (by dsimp; omega))
          rw [hL, hR]; exact hadj.symm
        · rw [dif_neg h0, dif_neg h1]
          have hstep := f.2.2.2.2.2 ⟨n + k.val - (i.val + 1), by omega⟩
          have hL : f.1 ⟨n + k.val - i.val, by omega⟩ = f.1 ⟨n + k.val - (i.val + 1) + 1, by omega⟩ :=
            congrArg f.1 (Fin.ext (by dsimp; omega))
          rw [hL]; exact hstep.symm⟩

/-- Pósa rotation graph on `PSet`. -/
private def posaGraph (G : SimpleGraph V) (S : Finset V) (n : ℕ) (hn : 3 ≤ n) (a b : V) :
    SimpleGraph (PSet G S n hn a b) where
  Adj f g := ∃ k : Fin n, 1 ≤ k.val ∧ k.val + 2 < n ∧
    G.Adj (f.1 ⟨n - 1, by omega⟩) (f.1 k) ∧ g.1 = rotFn f.1 k.val
  symm := ⟨fun f g h => by
    rcases h with ⟨k, hk1, hk2, hadj, hg⟩
    refine ⟨k, hk1, hk2, ?_, ?_⟩
    · rw [hg]; dsimp only [rotFn]
      rw [dif_neg (by omega), dif_pos (le_refl k.val)]
      have hL : f.1 ⟨n + k.val - (n - 1), by omega⟩ = f.1 ⟨k.val + 1, by omega⟩ :=
        congrArg f.1 (Fin.ext (by dsimp; omega))
      rw [hL]
      exact (f.2.2.2.2.2 ⟨k.val, by omega⟩).symm
    · rw [hg, rotFn_invol f.1 k.isLt]⟩
  loopless := ⟨fun f h => by
    rcases h with ⟨k, -, hk2, -, heq⟩
    have hlast := congrFun heq ⟨n - 1, by omega⟩
    dsimp only [rotFn] at hlast
    rw [dif_neg (by omega)] at hlast
    have hfin := congrArg Fin.val (f.2.1 hlast)
    dsimp at hfin; omega⟩

/-- Every spanning path `f ∈ PSet` has endpoint outside `B` and odd degree in `G`. -/
private lemma path_endpoint_odd_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {c : G.Walk a a}
    (f₀ : Fin n → V) (hf₀_inj : Function.Injective f₀)
    (hf₀_mem : ∀ i, f₀ i ∈ S) (hf₀_surj : ∀ x ∈ S, ∃ i, f₀ i = x)
    (hScard : S.card = n)
    (hf₀_cyc_adj : ∀ i : Fin n, G.Adj (f₀ i) (f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (hc_adj_iff : ∀ x y : V, c.toSubgraph.Adj x y ↔
      ∃ i : Fin n, s(x, y) = s(f₀ i, f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (B : Finset V) (haB : a ∈ B)
    (hBind : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ B → y ∉ B)
    (hbase : ∀ ⦃x y : V⦄, G.Adj x y → x ∉ B → y ∉ B → c.toSubgraph.Adj x y)
    (hodd : ∀ x ∉ B, (∃ y ∈ B, G.Adj x y) → Odd (G.degree x))
    (f : PSet G S n hn a b) :
    Odd (G.degree (f.1 ⟨n - 1, by omega⟩)) := by
  set B₀ : Finset V := B ∩ S
  have hB₀_card_bij : ∀ (g : Fin n → V), Function.Injective g → (∀ i, g i ∈ S) →
      (∀ x ∈ S, ∃ i, g i = x) → (Finset.univ.filter fun i : Fin n => g i ∈ B).card = B₀.card := by
    intro g hginj hgmem hgsurj
    have hbij : ((Finset.univ.filter fun i : Fin n => g i ∈ B).image g) = B₀ := by
      ext x
      simp only [B₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨i, hiB, rfl⟩; exact ⟨hiB, hgmem i⟩
      · rintro ⟨hxB, hxS⟩; obtain ⟨i, rfl⟩ := hgsurj x hxS; exact ⟨i, hxB, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ hginj]
  let offC : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
    f₀ i ∉ B ∧ f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∉ B
  let Eoff : Finset (Sym2 V) := offC.image fun i =>
    s(f₀ i, f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
  have hoffC_sum : offC.card + 2 * B₀.card = n := by
    let nextFin : Fin n ≃ Fin n :=
      { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext; dsimp
          have hilt := i.isLt
          by_cases hlt : i.val + 1 < n
          · have hinner : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
            rw [hinner, show i.val + 1 + n - 1 = i.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
          · have hi : i.val + 1 = n := by omega
            have hinner : (i.val + 1) % n = 0 := by rw [hi, Nat.mod_self]
            rw [hinner, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun i => by
          ext; dsimp
          have hilt := i.isLt
          by_cases hi0 : i.val = 0
          · have hinner : (i.val + n - 1) % n = n - 1 := by
              rw [hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [hinner, show n - 1 + 1 = n by omega, Nat.mod_self, hi0]
          · have hinner : (i.val + n - 1) % n = i.val - 1 := by
              rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hinner, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hilt] }
    have hpt : ∀ i : Fin n,
        (if f₀ i ∉ B ∧ f₀ (nextFin i) ∉ B then (1 : ℕ) else 0) +
        (if f₀ i ∈ B then 1 else 0) +
        (if f₀ (nextFin i) ∈ B then 1 else 0) = 1 := by
      intro i
      by_cases h1 : f₀ i ∈ B
      · have h2 : f₀ (nextFin i) ∉ B := hBind (hf₀_cyc_adj i) h1
        simp [h1, h2]
      · by_cases h2 : f₀ (nextFin i) ∈ B <;> simp [h1, h2]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => hpt i)
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    have h1 : (Finset.univ.filter fun i : Fin n => f₀ i ∈ B).card = B₀.card :=
      hB₀_card_bij f₀ hf₀_inj hf₀_mem hf₀_surj
    have h2 : (Finset.univ.filter fun i : Fin n => f₀ (nextFin i) ∈ B).card = B₀.card := by
      have heq : (Finset.univ.filter fun i : Fin n => f₀ (nextFin i) ∈ B).card =
          (Finset.univ.filter fun j : Fin n => f₀ j ∈ B).card := by
        apply Finset.card_bij (fun i _ => nextFin i)
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i1 _ i2 _ h; exact nextFin.injective h
        · intro j hj; refine ⟨nextFin.symm j, ?_, nextFin.apply_symm_apply j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rwa [nextFin.apply_symm_apply]
      rw [heq, h1]
    have h3 : (Finset.univ.filter fun i : Fin n => f₀ i ∉ B ∧ f₀ (nextFin i) ∉ B).card = offC.card := rfl
    rw [h3, h1, h2] at hsum; omega
  let offF : Finset (Fin (n - 1)) := Finset.univ.filter fun i : Fin (n - 1) =>
    f.1 ⟨i.val, by omega⟩ ∉ B ∧ f.1 ⟨i.val + 1, by omega⟩ ∉ B
  let Ef : Finset (Sym2 V) := offF.image fun i =>
    s(f.1 ⟨i.val, by omega⟩, f.1 ⟨i.val + 1, by omega⟩)
  have hEf_sub : Ef ⊆ Eoff := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
    simp only [offF, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hcadj : c.toSubgraph.Adj (f.1 ⟨i.val, by omega⟩) (f.1 ⟨i.val + 1, by omega⟩) :=
      hbase (f.2.2.2.2.2 i) hi.1 hi.2
    obtain ⟨j, hj⟩ := (hc_adj_iff _ _).mp hcadj
    refine Finset.mem_image.mpr ⟨j, ?_, hj.symm⟩
    simp only [offC, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Sym2.eq_iff] at hj
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hi.1, h2 ▸ hi.2⟩
    · exact ⟨h2 ▸ hi.2, h1 ▸ hi.1⟩
  have hoffF_sum : offF.card + 2 * B₀.card = n + (if f.1 ⟨n - 1, by omega⟩ ∈ B then 1 else 0) := by
    have hpt : ∀ i : Fin (n - 1),
        (if f.1 ⟨i.val, by omega⟩ ∉ B ∧ f.1 ⟨i.val + 1, by omega⟩ ∉ B then (1 : ℕ) else 0) +
        (if f.1 ⟨i.val, by omega⟩ ∈ B then 1 else 0) +
        (if f.1 ⟨i.val + 1, by omega⟩ ∈ B then 1 else 0) = 1 := by
      intro i
      by_cases h1 : f.1 ⟨i.val, by omega⟩ ∈ B
      · have h2 : f.1 ⟨i.val + 1, by omega⟩ ∉ B := hBind (f.2.2.2.2.2 i) h1
        simp [h1, h2]
      · by_cases h2 : f.1 ⟨i.val + 1, by omega⟩ ∈ B <;> simp [h1, h2]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n - 1)))) rfl (fun i _ => hpt i)
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    have hB_tot : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) = B₀.card := by
      rw [Finset.sum_boole, Nat.cast_id]
      exact hB₀_card_bij f.1 f.2.1 f.2.2.1 (fun x hx => pset_surj hScard f hx)
    have hsplit_last : (Finset.univ.filter fun i : Fin (n - 1) => f.1 ⟨i.val, by omega⟩ ∈ B).card +
        (if f.1 ⟨n - 1, by omega⟩ ∈ B then 1 else 0) = B₀.card := by
      rw [← hB_tot]
      have hcast : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) =
          (∑ i : Fin (n - 1), (if f.1 ⟨i.val, by omega⟩ ∈ B then 1 else 0)) +
            (if f.1 ⟨n - 1, by omega⟩ ∈ B then 1 else 0) := by
        have := Fin.sum_univ_castSucc (n := n - 1)
          (fun i : Fin ((n - 1) + 1) => if f.1 ⟨i.val, by omega⟩ ∈ B then (1 : ℕ) else 0)
        have hlhs : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) =
            ∑ i : Fin ((n - 1) + 1), (if f.1 ⟨i.val, by omega⟩ ∈ B then 1 else 0) := by
          refine Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => ?_)
          exact congrArg (fun k => if f.1 k ∈ B then (1 : ℕ) else 0) (Fin.ext (by simp [finCongr]))
        rw [hlhs, this]; rfl
      rw [hcast, Finset.sum_boole, Nat.cast_id]
    have hsplit_first : (Finset.univ.filter fun i : Fin (n - 1) => f.1 ⟨i.val + 1, by omega⟩ ∈ B).card + 1 =
        B₀.card := by
      rw [← hB_tot]
      have hsucc : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) =
          (if f.1 ⟨0, by omega⟩ ∈ B then 1 else 0) +
            ∑ i : Fin (n - 1), (if f.1 ⟨i.val + 1, by omega⟩ ∈ B then 1 else 0) := by
        have := Fin.sum_univ_succ (n := n - 1)
          (fun i : Fin ((n - 1) + 1) => if f.1 ⟨i.val, by omega⟩ ∈ B then (1 : ℕ) else 0)
        have hlhs : ∑ i : Fin n, (if f.1 i ∈ B then (1 : ℕ) else 0) =
            ∑ i : Fin ((n - 1) + 1), (if f.1 ⟨i.val, by omega⟩ ∈ B then 1 else 0) := by
          refine Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => ?_)
          exact congrArg (fun k => if f.1 k ∈ B then (1 : ℕ) else 0) (Fin.ext (by simp [finCongr]))
        rw [hlhs, this]; rfl
      rw [hsucc, f.2.2.2.1, if_pos haB, Finset.sum_boole, Nat.cast_id]; omega
    have h3 : (Finset.univ.filter fun i : Fin (n - 1) =>
        f.1 ⟨i.val, by omega⟩ ∉ B ∧ f.1 ⟨i.val + 1, by omega⟩ ∉ B).card = offF.card := rfl
    rw [h3] at hsum; omega
  have hEf_card : Ef.card = offF.card :=
    Finset.card_image_of_injective _ (sym2_adj_fin_inj f.2.1)
  have hEoff_card : Eoff.card = offC.card :=
    Finset.card_image_of_injective _ (sym2_cycle_fin_inj hn hf₀_inj)
  have hle : offF.card ≤ offC.card := by
    rw [← hEf_card, ← hEoff_card]; exact Finset.card_le_card hEf_sub
  have hend_notB : f.1 ⟨n - 1, by omega⟩ ∉ B := by
    intro hmem; simp only [if_pos hmem] at hoffF_sum; omega
  have hEf_eq : Ef = Eoff := Finset.eq_of_subset_of_card_le hEf_sub (by
    rw [hEf_card, hEoff_card]; simp only [if_neg hend_notB] at hoffF_sum; omega)
  set x := f.1 ⟨n - 1, by omega⟩
  obtain ⟨j, hj⟩ := hf₀_surj x (f.2.2.1 ⟨n - 1, by omega⟩)
  let w1 := f₀ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let w2 := f₀ ⟨(j.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hw1_adj : G.Adj x w1 := by rw [← hj]; exact hf₀_cyc_adj j
  have hw2_adj : G.Adj x w2 := by
    rw [← hj]
    have hstep := hf₀_cyc_adj ⟨(j.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hmod : ((j.val + n - 1) % n + 1) % n = j.val := by
      have hjlt := j.isLt
      by_cases hj0 : j.val = 0
      · have hinner : (j.val + n - 1) % n = n - 1 := by
          rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hinner, show n - 1 + 1 = n by omega, Nat.mod_self, hj0]
      · have hinner : (j.val + n - 1) % n = j.val - 1 := by
          rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hinner, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hjlt]
    have heq : f₀ ⟨((j.val + n - 1) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ = f₀ j := by
      congr 1; ext; exact hmod
    rw [heq] at hstep; exact hstep.symm
  have hw12_ne : w1 ≠ w2 := fun heq => by
    have hfin := congrArg Fin.val (hf₀_inj heq); dsimp at hfin
    have hjlt := j.isLt
    by_cases hj0 : j.val = 0
    · rw [hj0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hfin; omega
    · by_cases hjl : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hjl, show j.val + n - 1 = (j.val - 1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hfin; omega
      · have hjeq : j.val + 1 = n := by omega
        rw [hjeq, Nat.mod_self, show j.val + n - 1 = (j.val - 1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hfin; omega
  have hnb_ne : ∃ w : V, G.Adj x w ∧ w ≠ f.1 ⟨n - 2, by omega⟩ := by
    by_cases h1 : w1 = f.1 ⟨n - 2, by omega⟩
    · exact ⟨w2, hw2_adj, fun h2 => hw12_ne (h1.trans h2.symm)⟩
    · exact ⟨w1, hw1_adj, h1⟩
  obtain ⟨w, hxw, hw_ne⟩ := hnb_ne
  have hwB : w ∈ B := by
    by_contra hw_notB
    have hcadj : c.toSubgraph.Adj x w := hbase hxw hend_notB hw_notB
    obtain ⟨k, hk⟩ := (hc_adj_iff x w).mp hcadj
    have hmem : s(x, w) ∈ Eoff := by
      refine Finset.mem_image.mpr ⟨k, ?_, hk.symm⟩
      simp only [offC, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Sym2.eq_iff] at hk
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hend_notB, h2 ▸ hw_notB⟩
      · exact ⟨h2 ▸ hw_notB, h1 ▸ hend_notB⟩
    rw [← hEf_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (f.2.1 h1); dsimp at this; omega
    · have he1 := congrArg Fin.val (f.2.1 h2); dsimp at he1
      apply hw_ne; exact h1.symm.trans (congrArg f.1 (Fin.ext (by dsimp; omega)))
  exact hodd x hend_notB ⟨w, hwB, hxw⟩

open Classical in
/-- Degree parity in the Pósa rotation graph: `Odd (H.degree f) ↔ G.Adj (f (n-1)) a`. -/
private lemma posa_degree_odd_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {a b : V}
    (hScard : S.card = n)
    (hspan : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (f : PSet G S n hn a b)
    (hGodd : Odd (G.degree (f.1 ⟨n - 1, by omega⟩))) :
    Odd ((posaGraph G S n hn a b).degree f) ↔ G.Adj (f.1 ⟨n - 1, by omega⟩) a := by
  let H := posaGraph G S n hn a b
  set x := f.1 ⟨n - 1, by omega⟩
  set prev := f.1 ⟨n - 2, by omega⟩
  let Rem : Finset V := (G.neighborFinset x).filter fun w => w ≠ prev ∧ w ≠ a
  have hH_card : H.degree f = Rem.card := by
    rw [← H.card_neighborFinset_eq_degree]
    symm
    let idxOf : (w : V) → w ∈ Rem → Fin n := fun w hw =>
      Classical.choose (pset_surj hScard f (hspan ((G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1)).2)
    have hidx_eq : ∀ w (hw : w ∈ Rem), f.1 (idxOf w hw) = w := fun w hw =>
      Classical.choose_spec (pset_surj hScard f (hspan ((G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1)).2)
    have hidx_ge1 : ∀ w (hw : w ∈ Rem), 1 ≤ (idxOf w hw).val := fun w hw => by
      by_contra h0; push Not at h0
      have hk0 : idxOf w hw = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      exact (Finset.mem_filter.mp hw).2.2 (by rw [← hidx_eq w hw, hk0, f.2.2.2.1])
    have hidx_lt : ∀ w (hw : w ∈ Rem), (idxOf w hw).val + 2 < n := fun w hw => by
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1
      have hne : w ≠ prev ∧ w ≠ a := (Finset.mem_filter.mp hw).2
      by_contra hge; push Not at hge
      by_cases h1 : (idxOf w hw).val = n - 1
      · have hkl : idxOf w hw = ⟨n - 1, by omega⟩ := Fin.ext h1
        exact G.ne_of_adj hxw ((congrArg f.1 hkl).symm.trans (hidx_eq w hw))
      · have hlt := (idxOf w hw).isLt
        have hkp : idxOf w hw = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hne.1 ((hidx_eq w hw).symm.trans (congrArg f.1 hkp))
    apply Finset.card_bij (fun w hw =>
      rotP f (idxOf w hw) (hidx_ge1 w hw) (hidx_lt w hw)
        (by rw [hidx_eq w hw]; exact (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1))
    · intro w hw
      rw [H.mem_neighborFinset]
      exact ⟨idxOf w hw, hidx_ge1 w hw, hidx_lt w hw,
        by rw [hidx_eq w hw]; exact (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1, rfl⟩
    · intro w1 hw1 w2 hw2 heq
      have hlast := congrFun (congrArg Subtype.val heq) ⟨n - 1, by omega⟩
      dsimp only [rotP, rotFn] at hlast
      rw [dif_neg (by have := hidx_lt w1 hw1; omega), dif_neg (by have := hidx_lt w2 hw2; omega)] at hlast
      have hfin := congrArg Fin.val (f.2.1 hlast); dsimp at hfin
      rw [← hidx_eq w1 hw1, ← hidx_eq w2 hw2]
      exact congrArg f.1 (Fin.ext (by omega))
    · intro g hg
      rw [H.mem_neighborFinset] at hg
      obtain ⟨k, hk1, hk2, hadj, hgeq⟩ := hg
      have hw_mem : f.1 k ∈ Rem := by
        simp only [Rem, Finset.mem_filter, G.mem_neighborFinset]
        refine ⟨hadj, fun hp => ?_, fun ha => ?_⟩
        · have := congrArg Fin.val (f.2.1 hp); dsimp at this; omega
        · have := congrArg Fin.val (f.2.1 (ha.trans f.2.2.2.1.symm)); dsimp at this; omega
      refine ⟨f.1 k, hw_mem, Subtype.ext ?_⟩
      have hkeq : idxOf (f.1 k) hw_mem = k := f.2.1 (hidx_eq (f.1 k) hw_mem)
      dsimp only [rotP]; rw [hkeq, hgeq]
  have hprev_mem : prev ∈ G.neighborFinset x := by
    rw [G.mem_neighborFinset]
    have hstep := f.2.2.2.2.2 ⟨n - 2, by omega⟩
    have hx_eq : f.1 ⟨n - 2 + 1, by omega⟩ = x := congrArg f.1 (Fin.ext (by dsimp; omega))
    exact (hx_eq ▸ hstep).symm
  have hprev_ne_a : prev ≠ a := fun h => by
    have := congrArg Fin.val (f.2.1 (h.trans f.2.2.2.1.symm)); dsimp at this; omega
  have hdeg_split : Rem.card + 1 + (if G.Adj x a then 1 else 0) = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    by_cases hxa : G.Adj x a
    · have ha_mem : a ∈ G.neighborFinset x := (G.mem_neighborFinset x a).mpr hxa
      have hrem_eq : Rem = ((G.neighborFinset x).erase prev).erase a := by
        ext w; simp only [Rem, Finset.mem_filter, Finset.mem_erase]; tauto
      rw [if_pos hxa, hrem_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hprev_ne_a.symm, ha_mem⟩),
        Finset.card_erase_of_mem hprev_mem]
      have h2 : 2 ≤ (G.neighborFinset x).card := by
        have hsub : ({prev, a} : Finset V) ⊆ G.neighborFinset x := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact hprev_mem; exact ha_mem
        have hcard2 : ({prev, a} : Finset V).card = 2 := Finset.card_pair hprev_ne_a
        exact hcard2 ▸ Finset.card_le_card hsub
      omega
    · have ha_nmem : a ∉ G.neighborFinset x := fun h => hxa ((G.mem_neighborFinset x a).mp h)
      have hrem_eq : Rem = (G.neighborFinset x).erase prev := by
        ext w; simp only [Rem, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hw, h1, _⟩ => ⟨h1, hw⟩, fun ⟨h1, hw⟩ => ⟨hw, h1, fun h => ha_nmem (h ▸ hw)⟩⟩
      rw [if_neg hxa, hrem_eq, Finset.card_erase_of_mem hprev_mem]
      have h1 : 1 ≤ (G.neighborFinset x).card := Finset.card_pos.mpr ⟨prev, hprev_mem⟩
      omega
  rw [show (posaGraph G S n hn a b).degree f = Rem.card from hH_card]
  by_cases hxa : G.Adj x a
  · simp only [if_pos hxa] at hdeg_split
    constructor
    · intro _; exact hxa
    · intro _; obtain ⟨k, hk⟩ := hGodd; exact ⟨k - 1, by omega⟩
  · simp only [if_neg hxa] at hdeg_split
    constructor
    · intro hRodd; obtain ⟨k, hk⟩ := hGodd; obtain ⟨m, hm⟩ := hRodd; omega
    · intro h; exact absurd h hxa

/-- Build a spanning cycle `d : G.Walk a a` from a closing path `f₁ ≠ f₀` and prove `d.toSubgraph ≠ c.toSubgraph`. -/
private lemma cycle_of_closing_path (G : SimpleGraph V)
    {a b : V} {S : Finset V} {n : ℕ} {hn : 3 ≤ n} {c : G.Walk a a}
    (f₀ : Fin n → V) (hf₀_inj : Function.Injective f₀)
    (hf₀_zero : f₀ ⟨0, by omega⟩ = a) (hf₀_one : f₀ ⟨1, by omega⟩ = b)
    (hScard : S.card = n)
    (hc_adj_iff : ∀ x y : V, c.toSubgraph.Adj x y ↔
      ∃ i : Fin n, s(x, y) = s(f₀ i, f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (f₁ : PSet G S n hn a b) (hf₁_close : G.Adj (f₁.1 ⟨n - 1, by omega⟩) a)
    (hf₁_ne : f₁.1 ≠ f₀) :
    ∃ d : G.Walk a a, d.IsCycle ∧ d.support.toFinset = S ∧
      d.toSubgraph.Adj a b ∧ d.toSubgraph ≠ c.toSubgraph := by
  let d0 : G.Walk (f₁.1 ⟨n - 1 - (n - 1), by omega⟩) a :=
    walkToEnd hn a f₁.1 f₁.2.2.2.2.2 hf₁_close (n - 1) (by omega)
  have hstart : f₁.1 ⟨n - 1 - (n - 1), by omega⟩ = a :=
    (congrArg f₁.1 (Fin.ext (by dsimp; omega))).trans f₁.2.2.2.1
  let d : G.Walk a a := d0.copy hstart rfl
  have hd_len : d.length = n := by
    simp only [d, Walk.length_copy, d0, walkToEnd_length]; omega
  have hd_sup : d.support = (List.ofFn f₁.1) ++ [a] := by
    simp only [d, Walk.support_copy, d0, walkToEnd_support]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      exact congrArg f₁.1 (Fin.ext (by dsimp; omega))
  have hd_edges : d.edges =
      (List.ofFn fun j : Fin (n - 1) => s(f₁.1 ⟨j.val, by omega⟩, f₁.1 ⟨j.val + 1, by omega⟩)) ++
        [s(f₁.1 ⟨n - 1, by omega⟩, a)] := by
    simp only [d, Walk.edges_copy, d0, walkToEnd_edges]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      exact congrArg₂ (fun u v => s(u, v))
        (congrArg f₁.1 (Fin.ext (by dsimp; omega)))
        (congrArg f₁.1 (Fin.ext (by dsimp; omega)))
  have hd_edge_iff : ∀ x y : V, d.toSubgraph.Adj x y ↔
      ∃ i : Fin n, s(x, y) = s(f₁.1 i, f₁.1 ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro x y
    rw [Walk.adj_toSubgraph_iff_mem_edges, hd_edges, List.mem_append, List.mem_ofFn, List.mem_singleton]
    constructor
    · rintro (⟨j, hj⟩ | hlast)
      · refine ⟨⟨j.val, by omega⟩, hj.symm.trans ?_⟩
        exact congrArg (fun z => s(f₁.1 ⟨j.val, by omega⟩, z))
          (congrArg f₁.1 (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm))
      · refine ⟨⟨n - 1, by omega⟩, hlast.trans ?_⟩
        refine congrArg (fun z => s(f₁.1 ⟨n - 1, by omega⟩, z)) ?_
        exact f₁.2.2.2.1.symm.trans (congrArg f₁.1 (Fin.ext (by
          dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])))
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val + 1 < n
      · left; refine ⟨⟨i.val, by omega⟩, ?_⟩
        exact (congrArg (fun z => s(f₁.1 i, z))
          (congrArg f₁.1 (Fin.ext (Nat.mod_eq_of_lt hlt).symm))).trans hi.symm
      · right; have hi' : i.val = n - 1 := by omega
        have hmod : (i.val + 1) % n = 0 := by rw [show i.val + 1 = n by omega, Nat.mod_self]
        rw [hi]
        have h1 : f₁.1 i = f₁.1 ⟨n - 1, by omega⟩ := congrArg f₁.1 (Fin.ext hi')
        have h2 : f₁.1 ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = a :=
          (congrArg f₁.1 (Fin.ext hmod)).trans f₁.2.2.2.1
        rw [h1, h2]
  have hd_cycle : d.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def, hd_edges, List.nodup_append]
      refine ⟨(List.nodup_ofFn).mpr (sym2_adj_fin_inj f₁.2.1), List.nodup_singleton _, ?_⟩
      intro e1 he1 e2 he2 heq
      rw [List.mem_singleton] at he2; subst he2; subst heq
      rcases List.mem_ofFn.mp he1 with ⟨j, hj⟩
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val (f₁.2.1 h1); dsimp at this; omega
      · have h0 := congrArg Fin.val (f₁.2.1 (h1.trans f₁.2.2.2.1.symm)); dsimp at h0
        have hn1 := congrArg Fin.val (f₁.2.1 h2); dsimp at hn1; omega
    · intro hnil; rw [hnil] at hd_len; simp at hd_len; omega
    · have htail_eq : d.support.tail =
          (List.ofFn fun j : Fin (n - 1) => f₁.1 ⟨j.val + 1, by omega⟩) ++ [a] := by
        rw [hd_sup]
        have hof : List.ofFn f₁.1 = a :: List.ofFn (fun j : Fin (n - 1) => f₁.1 ⟨j.val + 1, by omega⟩) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2
            cases i with
            | zero => simpa using f₁.2.2.2.1
            | succ i => simp
        rw [hof, List.cons_append, List.tail_cons]
      rw [htail_eq, List.nodup_append]
      refine ⟨(List.nodup_ofFn).mpr (fun i j h => Fin.ext (by
        have := congrArg Fin.val (f₁.2.1 h); dsimp at this; omega)),
        List.nodup_singleton _, ?_⟩
      intro x1 hx1 x2 hx2 hxeq
      rw [List.mem_singleton] at hx2; subst hx2; subst hxeq
      rcases List.mem_ofFn.mp hx1 with ⟨j, hj⟩
      have := congrArg Fin.val (f₁.2.1 (hj.trans f₁.2.2.2.1.symm)); dsimp at this; omega
  have hd_sup_eq : d.support.toFinset = S := by
    rw [← pset_image hScard f₁]
    ext x
    simp only [hd_sup, List.mem_toFinset, List.mem_append, List.mem_ofFn, List.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨i, rfl⟩
      · exact ⟨⟨0, by omega⟩, f₁.2.2.2.1⟩
    · rintro ⟨i, rfl⟩; exact Or.inl ⟨i, rfl⟩
  have hd_adj_ab : d.toSubgraph.Adj a b := by
    rw [hd_edge_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    have h1eq : f₁.1 ⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ = b := by
      calc f₁.1 ⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩
          = f₁.1 ⟨1, by omega⟩ := congrArg f₁.1 (Fin.ext (Nat.mod_eq_of_lt (by omega)))
        _ = b := f₁.2.2.2.2.1
    rw [f₁.2.2.2.1, h1eq]
  have hd_ne_c : d.toSubgraph ≠ c.toSubgraph := by
    intro hsub_eq
    apply hf₁_ne; funext i
    have hind : ∀ t : ℕ, (ht : t < n) → f₁.1 ⟨t, ht⟩ = f₀ ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t iht =>
        intro ht
        match t with
        | 0 => exact f₁.2.2.2.1.trans hf₀_zero.symm
        | 1 => exact f₁.2.2.2.2.1.trans hf₀_one.symm
        | s + 2 =>
          have hs1 := iht (s + 1) (by omega) (by omega)
          have hs0 := iht s (by omega) (by omega)
          have hadj_d : d.toSubgraph.Adj (f₁.1 ⟨s + 1, by omega⟩) (f₁.1 ⟨s + 2, ht⟩) := by
            rw [hd_edge_iff]
            refine ⟨⟨s + 1, by omega⟩, ?_⟩
            refine congrArg (fun z => s(f₁.1 ⟨s + 1, by omega⟩, z)) ?_
            exact congrArg f₁.1 (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
          have hadj_c : c.toSubgraph.Adj (f₀ ⟨s + 1, by omega⟩) (f₁.1 ⟨s + 2, ht⟩) := by
            rw [← hs1, ← hsub_eq]; exact hadj_d
          obtain ⟨j, hj⟩ := (hc_adj_iff _ _).mp hadj_c
          rw [Sym2.eq_iff] at hj
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hj_eq := congrArg Fin.val (hf₀_inj h1); dsimp at hj_eq
            rw [h2]; congr 1; ext; dsimp
            rw [← hj_eq, Nat.mod_eq_of_lt (by omega)]
          · have hj_eq := congrArg Fin.val (hf₀_inj h1); dsimp at hj_eq
            have hjval : j.val = s := by
              by_cases hlt : j.val + 1 < n
              · rw [Nat.mod_eq_of_lt hlt] at hj_eq; omega
              · have : j.val + 1 = n := by omega
                rw [this, Nat.mod_self] at hj_eq; omega
            have hcontra : f₁.1 ⟨s + 2, ht⟩ = f₁.1 ⟨s, by omega⟩ := by
              rw [h2, hs0]; congr 1; ext; exact hjval
            have := congrArg Fin.val (f₁.2.1 hcontra); dsimp at this; omega
    exact hind i.val i.isLt
  exact ⟨d, hd_cycle, hd_sup_eq, hd_adj_ab, hd_ne_c⟩

end PosaRotation

open Classical in
/-- Main theorem establishing `OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1.H2`. -/
lemma main_H2 : OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1.H2 := by
  intro V _ _ G _ a c hc B haB hBind hspan hbase hodd
  set S : Finset V := c.support.toFinset
  set n : ℕ := c.length
  have hn : 3 ≤ n := hc.three_le_length
  set b : V := c.snd
  let f₀ : Fin n → V := fun i => c.getVert i.val
  have hf₀_inj : Function.Injective f₀ := cycle_getVert_inj hc
  have hf₀_zero : f₀ ⟨0, by omega⟩ = a := c.getVert_zero
  have hf₀_one : f₀ ⟨1, by omega⟩ = b := getVert_one_eq_snd c (by omega)
  have hf₀_mem : ∀ i : Fin n, f₀ i ∈ S := fun i => List.mem_toFinset.mpr (c.getVert_mem_support i.val)
  have hf₀_surj : ∀ x ∈ S, ∃ i : Fin n, f₀ i = x := by
    intro x hx
    rw [List.mem_toFinset, Walk.mem_support_iff_exists_getVert] at hx
    obtain ⟨k, hk, hkle⟩ := hx
    by_cases hlt : k < n
    · exact ⟨⟨k, hlt⟩, hk⟩
    · have hkeq : k = n := by omega
      subst hkeq; exact ⟨⟨0, by omega⟩, by rw [← hk]; simp [f₀, n]⟩
  have hS_card : S.card = n := by
    have hS_eq : S = Finset.univ.image f₀ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hf₀_surj x, fun ⟨i, hi⟩ => hi ▸ hf₀_mem i⟩
    rw [hS_eq, Finset.card_image_of_injective _ hf₀_inj, Finset.card_univ, Fintype.card_fin]
  have hf₀_adj : ∀ i : Fin (n - 1), G.Adj (f₀ ⟨i.val, by omega⟩) (f₀ ⟨i.val + 1, by omega⟩) :=
    fun i => c.adj_getVert_succ (by omega)
  have hf₀_close : G.Adj (f₀ ⟨n - 1, by omega⟩) a := by
    have h := c.adj_getVert_succ (show n - 1 < c.length by omega)
    simpa [f₀, show n - 1 + 1 = c.length by omega] using h
  have hf₀_cyc_adj : ∀ i : Fin n,
      G.Adj (f₀ i) (f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlt : i.val + 1 < n
    · have h := hf₀_adj ⟨i.val, by omega⟩
      convert h using 2; ext; dsimp; exact Nat.mod_eq_of_lt hlt
    · have hi : i.val = n - 1 := by omega
      have hmod : (i.val + 1) % n = 0 := by rw [show i.val + 1 = n by omega, Nat.mod_self]
      have h1 : f₀ i = f₀ ⟨n - 1, by omega⟩ := by congr 1; ext; exact hi
      have h2 : f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = a := by
        calc f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
            = f₀ ⟨0, by omega⟩ := by congr 1; ext; exact hmod
          _ = a := hf₀_zero
      rw [h1, h2]; exact hf₀_close
  have hc_adj_iff : ∀ x y : V, c.toSubgraph.Adj x y ↔
      ∃ i : Fin n, s(x, y) = s(f₀ i, f₀ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro x y
    rw [Walk.adj_toSubgraph_iff_mem_edges, mem_edges_iff_exists_getVert]
    constructor
    · rintro ⟨k, hk, heq⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [heq]; congr 1
      by_cases hlt : k + 1 < n
      · simp [f₀, Nat.mod_eq_of_lt hlt]
      · have hk1 : k + 1 = n := by omega
        simp [f₀, hk1, n]
    · rintro ⟨i, heq⟩
      refine ⟨i.val, i.isLt, ?_⟩
      rw [heq]; congr 1
      by_cases hlt : i.val + 1 < n
      · simp [f₀, Nat.mod_eq_of_lt hlt]
      · have hi1 : i.val + 1 = n := by omega
        simp [f₀, hi1, n]
  let f₀P : PSet G S n hn a b := ⟨f₀, hf₀_inj, hf₀_mem, hf₀_zero, hf₀_one, hf₀_adj⟩
  have hH_deg : ∀ f : PSet G S n hn a b,
      Odd ((posaGraph G S n hn a b).degree f) ↔ G.Adj (f.1 ⟨n - 1, by omega⟩) a := fun f =>
    posa_degree_odd_iff G hS_card hspan f
      (path_endpoint_odd_degree G f₀ hf₀_inj hf₀_mem hf₀_surj hS_card hf₀_cyc_adj hc_adj_iff B haB hBind hbase hodd f)
  let CloseSet : Finset (PSet G S n hn a b) :=
    Finset.univ.filter fun f => G.Adj (f.1 ⟨n - 1, by omega⟩) a
  have hClose_even : Even CloseSet.card := by
    have hev := (posaGraph G S n hn a b).even_card_odd_degree_vertices
    have hset : (Finset.univ.filter fun f : PSet G S n hn a b =>
        Odd ((posaGraph G S n hn a b).degree f)) = CloseSet := by
      ext f; simp only [CloseSet, Finset.mem_filter, Finset.mem_univ, true_and, hH_deg]
    rwa [hset] at hev
  have hf₀_close_mem : f₀P ∈ CloseSet := by
    simp only [CloseSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hf₀_close
  have hClose_ge2 : 2 ≤ CloseSet.card := by
    have hpos : 1 ≤ CloseSet.card := Finset.card_pos.mpr ⟨f₀P, hf₀_close_mem⟩
    obtain ⟨k, hk⟩ := hClose_even; omega
  have hne_exists : ∃ f₁ ∈ CloseSet, f₁ ≠ f₀P := by
    by_contra hall; push Not at hall
    have hsub : CloseSet ⊆ {f₀P} := fun f hf => Finset.mem_singleton.mpr (hall f hf)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle; omega
  obtain ⟨f₁, hf₁_mem, hf₁_ne⟩ := hne_exists
  have hf₁_close : G.Adj (f₁.1 ⟨n - 1, by omega⟩) a := (Finset.mem_filter.mp hf₁_mem).2
  exact cycle_of_closing_path G f₀ hf₀_inj hf₀_zero hf₀_one hS_card hc_adj_iff f₁ hf₁_close
    (fun h => hf₁_ne (Subtype.ext h))

end OMA_ThomassenH2

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1.H2 :=
  OMA_ThomassenH2.main_H2
