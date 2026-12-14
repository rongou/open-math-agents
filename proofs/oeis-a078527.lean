import OMAStatements.S_oeis_a078527
import Mathlib

namespace OMA.Aux78527
open OMA.S_oeis_a078527

def nb4 (T : ℤ × ℤ → ℕ) (c : ℤ × ℤ) : ℕ :=
  (if T c < T (c.1 + 1, c.2) then 1 else 0) + (if T c < T (c.1 - 1, c.2) then 1 else 0) +
  (if T c < T (c.1, c.2 + 1) then 1 else 0) + (if T c < T (c.1, c.2 - 1) then 1 else 0)


def IsCert3 (n K : ℕ) (T : ℤ × ℤ → ℕ) (nx : ℤ × ℤ → ℤ × ℤ) (Th S : Finset (ℤ × ℤ)) : Prop :=
  T (0, 0) = 0 ∧ nx (0, 0) = (1, 0) ∧
  (∀ c, T c < n → nx c ∈ neighbors c ∧ T (nx c) = T c + 1) ∧
  (∀ c, T c ≤ n → c ∈ S) ∧ S.card ≤ n + 1 ∧
  (∀ c, 1 ≤ T c → T c < n → nb4 T c = 2 ∨ nb4 T c = 3) ∧
  (∀ c, T c = n → nb4 T c = 0) ∧
  (∀ c, 1 ≤ T c → T c < n → nb4 T c = 3 → c ∈ Th) ∧ Th.card ≤ K

def filt_card (v : ℤ × ℤ) (p : ℤ × ℤ → Prop) [DecidablePred p] :
    ((neighbors v).filter p).card =
      (if p (v.1 + 1, v.2) then 1 else 0) + (if p (v.1 - 1, v.2) then 1 else 0) +
      (if p (v.1, v.2 + 1) then 1 else 0) + (if p (v.1, v.2 - 1) then 1 else 0) := by
  obtain ⟨a, b⟩ := v
  rw [Finset.card_filter]
  unfold neighbors
  rw [Finset.sum_insert (by simp [Prod.ext_iff]; omega), Finset.sum_insert (by simp [Prod.ext_iff]),
    Finset.sum_insert (by simp [Prod.ext_iff]; omega), Finset.sum_singleton]
  ring

def of_cert3 (n K : ℕ) (T : ℤ × ℤ → ℕ) (nx : ℤ × ℤ → ℤ × ℤ) (Th S : Finset (ℤ × ℤ)) (hc : IsCert3 n K T nx Th S) :
    ∃ walk, Admissible n walk ∧ n - 1 - K ≤ constrained n walk := by
  obtain ⟨t0, n0, hstep, hS, hSc, hcnt, hlast, hth, hthc⟩ := hc
  let walk : ℕ → ℤ × ℤ := fun t => nx^[t] (0, 0)
  have L1 : ∀ t, t ≤ n → T (walk t) = t := by
    intro t
    induction t with
    | zero => intro _; simpa [walk] using t0
    | succ t ih =>
      intro ht
      have h := (hstep (walk t) (by rw [ih (by omega)]; omega)).2
      have e : walk (t + 1) = nx (walk t) := Function.iterate_succ_apply' nx t (0, 0)
      rw [e, h, ih (by omega)]
  have L2 : ∀ c, T c ≤ n → walk (T c) = c := by
    have himg : (Finset.range (n + 1)).image walk ⊆ S := by
      intro c hc
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
      exact hS _ (by rw [L1 t (by simp at ht; omega)]; simp at ht; omega)
    have hci : ((Finset.range (n + 1)).image walk).card = n + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i hi j hj hij
        have e := congrArg T hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        rwa [L1 i (by omega), L1 j (by omega)] at e
    have heq := Finset.eq_of_subset_of_card_le himg (by omega)
    intro c hc
    have hm : c ∈ (Finset.range (n + 1)).image walk := heq ▸ hS c hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    rw [L1 t (by simp at ht; omega)]
  have L3 : ∀ i, i ≤ n → ∀ c, c ∈ (Finset.range (i + 1)).image walk ↔ T c ≤ i := by
    intro i hi c
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; rw [L1 j (by omega)]; omega
    · intro h; exact ⟨T c, by omega, L2 c (by omega)⟩
  have L4 : ∀ i, i ≤ n → free walk i = (neighbors (walk i)).filter (fun c => i < T c) := by
    intro i hi
    ext c
    simp only [free, Finset.mem_sdiff, Finset.mem_filter, L3 i hi, not_le]
  have L5 : ∀ i, i ≤ n → (free walk i).card = nb4 T (walk i) := by
    intro i hi
    rw [L4 i hi, filt_card, nb4, L1 i hi]
  have w1 : walk 1 = (1, 0) := by simpa [walk] using n0
  refine ⟨walk, ⟨rfl, w1, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [L4 i (by omega), Finset.mem_filter]
    have h := hstep (walk i) (by rw [L1 i (by omega)]; exact hi)
    have e : walk (i + 1) = nx (walk i) := Function.iterate_succ_apply' nx i (0, 0)
    rw [e]
    refine ⟨h.1, ?_⟩
    rw [h.2, L1 i (by omega)]; omega
  · intro i h1 h2
    rw [L5 i (by omega)]
    rcases hcnt (walk i) (by rw [L1 i (by omega)]; exact h1) (by rw [L1 i (by omega)]; exact h2) with h | h <;>
      omega
  · have h := L5 n le_rfl
    rw [hlast _ (L1 n le_rfl)] at h
    exact Finset.card_eq_zero.mp h
  · unfold constrained
    set A := Finset.Ico 1 n
    have hA : ∀ i ∈ A, (free walk i).card = 2 ∨ (free walk i).card = 3 := by
      intro i hi
      simp only [A, Finset.mem_Ico] at hi
      rw [L5 i (by omega)]
      exact hcnt (walk i) (by rw [L1 i (by omega)]; exact hi.1) (by rw [L1 i (by omega)]; exact hi.2)
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := A) (fun i => (free walk i).card = 2)
    have h3 : (A.filter (fun i => ¬ (free walk i).card = 2)).card ≤ K := by
      refine le_trans (Finset.card_le_card_of_injOn walk ?_ ?_) hthc
      · intro i hi
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, A, Finset.mem_Ico] at hi
        have h3 : nb4 T (walk i) = 3 := by
          have a1 := hA i (by simp [A]; omega); have a2 := hi.2
          rw [L5 i (by omega)] at a1 a2; omega
        exact hth _ (by rw [L1 i (by omega)]; omega) (by rw [L1 i (by omega)]; omega) h3
      · intro i hi j hj hij
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, A, Finset.mem_Ico] at hi hj
        have e := congrArg T hij
        rwa [L1 i (by omega), L1 j (by omega)] at e
    have : A.card = n - 1 := by simp [A]
    omega


def U_ind (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

def U_E (S : Finset (ℤ × ℤ)) : ℕ :=
  ∑ v ∈ S, (U_ind ((v.1 + 1, v.2) ∈ S) + U_ind ((v.1, v.2 + 1) ∈ S))

def U_nb_card (v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    (neighbors v \ S).card + (U_ind ((v.1 + 1, v.2) ∈ S) + U_ind ((v.1 - 1, v.2) ∈ S) +
      U_ind ((v.1, v.2 + 1) ∈ S) + U_ind ((v.1, v.2 - 1) ∈ S)) = 4 := by
  obtain ⟨a, b⟩ := v
  rw [Finset.sdiff_eq_filter, Finset.card_filter]
  unfold neighbors
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
    Finset.sum_singleton]
  have k : ∀ x : ℤ × ℤ, (if x ∉ S then 1 else 0) + U_ind (x ∈ S) = 1 := fun x => by
    unfold U_ind; by_cases h : x ∈ S <;> simp [h]
  have k1 := k (a + 1, b)
  have k2 := k (a - 1, b)
  have k3 := k (a, b + 1)
  have k4 := k (a, b - 1)
  lia

def U_sum_eq (S : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    ∑ v ∈ S, U_ind (v = q) = U_ind (q ∈ S) := by
  unfold U_ind
  rw [Finset.sum_ite_eq']

def U_ins1 (S : Finset (ℤ × ℤ)) (p v : ℤ × ℤ) (hp : p ∉ S) :
    U_ind ((v.1 + 1, v.2) ∈ insert p S) = U_ind ((v.1 + 1, v.2) ∈ S) + U_ind (v = (p.1 - 1, p.2)) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := p
  unfold U_ind
  by_cases h : a = c - 1 ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h
    have e : (c - 1 + 1, b) = (c, b) := by simp
    simp [e, hp]
  · have e : (a + 1, b) ≠ (c, d) := by simp only [ne_eq, Prod.mk.injEq]; omega
    have h' : ¬ (a, b) = (c - 1, d) := by simp only [Prod.mk.injEq]; omega
    simp only [Finset.mem_insert, e, false_or, h', if_false, add_zero]

def U_ins2 (S : Finset (ℤ × ℤ)) (p v : ℤ × ℤ) (hp : p ∉ S) :
    U_ind ((v.1, v.2 + 1) ∈ insert p S) = U_ind ((v.1, v.2 + 1) ∈ S) + U_ind (v = (p.1, p.2 - 1)) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := p
  unfold U_ind
  by_cases h : a = c ∧ b = d - 1
  · obtain ⟨rfl, rfl⟩ := h
    have e : (a, d - 1 + 1) = (a, d) := by simp
    simp [e, hp]
  · have e : (a, b + 1) ≠ (c, d) := by simp only [ne_eq, Prod.mk.injEq]; omega
    have h' : ¬ (a, b) = (c, d - 1) := by simp only [Prod.mk.injEq]; omega
    simp only [Finset.mem_insert, e, false_or, h', if_false, add_zero]

def U_E_insert (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∉ S) :
    U_E (insert p S) = U_E S + (4 - (neighbors p \ S).card) := by
  have h4 := U_nb_card p S
  have A : ∑ v ∈ S, (U_ind ((v.1 + 1, v.2) ∈ insert p S) + U_ind ((v.1, v.2 + 1) ∈ insert p S)) =
      U_E S + (U_ind ((p.1 - 1, p.2) ∈ S) + U_ind ((p.1, p.2 - 1) ∈ S)) := by
    rw [Finset.sum_congr rfl (fun v _ => by rw [U_ins1 S p v hp, U_ins2 S p v hp])]
    unfold U_E
    simp only [Finset.sum_add_distrib]
    rw [U_sum_eq, U_sum_eq]
    omega
  have hpp1 : U_ind ((p.1 + 1, p.2) ∈ insert p S) = U_ind ((p.1 + 1, p.2) ∈ S) := by
    unfold U_ind; congr 1; simp [Finset.mem_insert, Prod.ext_iff]
  have hpp2 : U_ind ((p.1, p.2 + 1) ∈ insert p S) = U_ind ((p.1, p.2 + 1) ∈ S) := by
    unfold U_ind; congr 1; simp [Finset.mem_insert, Prod.ext_iff]
  have B : U_E (insert p S) = U_ind ((p.1 + 1, p.2) ∈ insert p S) + U_ind ((p.1, p.2 + 1) ∈ insert p S) +
      ∑ v ∈ S, (U_ind ((v.1 + 1, v.2) ∈ insert p S) + U_ind ((v.1, v.2 + 1) ∈ insert p S)) := by
    unfold U_E
    rw [Finset.sum_insert hp]
  rw [B, A, hpp1, hpp2]
  omega

def U_E_single (p : ℤ × ℤ) : U_E {p} = 0 := by
  unfold U_E U_ind
  simp [Prod.ext_iff]

/-- horizontal pairs plus number of rows is at most the size -/
def U_horiz (S : Finset (ℤ × ℤ)) :
    (S.filter (fun v => (v.1 + 1, v.2) ∈ S)).card + (S.image Prod.snd).card ≤ S.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun v => (v.1 + 1, v.2) ∈ S)
  have hsub : S.image Prod.snd ⊆ (S.filter (fun v => ¬ (v.1 + 1, v.2) ∈ S)).image Prod.snd := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have hne : ((S.filter (fun u => u.2 = v.2)).image Prod.fst).Nonempty :=
      ⟨v.1, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩⟩
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_image]
    refine ⟨u, Finset.mem_filter.mpr ⟨hu.1, ?_⟩, hu.2⟩
    intro hin
    have hm : u.1 + 1 ∈ (S.filter (fun u => u.2 = v.2)).image Prod.fst :=
      Finset.mem_image.mpr ⟨(u.1 + 1, u.2), Finset.mem_filter.mpr ⟨hin, hu.2⟩, rfl⟩
    have := Finset.le_max' _ _ hm
    omega
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

def U_vert (S : Finset (ℤ × ℤ)) :
    (S.filter (fun v => (v.1, v.2 + 1) ∈ S)).card + (S.image Prod.fst).card ≤ S.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun v => (v.1, v.2 + 1) ∈ S)
  have hsub : S.image Prod.fst ⊆ (S.filter (fun v => ¬ (v.1, v.2 + 1) ∈ S)).image Prod.fst := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have hne : ((S.filter (fun u => u.1 = v.1)).image Prod.snd).Nonempty :=
      ⟨v.2, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩⟩
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_image]
    refine ⟨u, Finset.mem_filter.mpr ⟨hu.1, ?_⟩, hu.2⟩
    intro hin
    have hm : u.2 + 1 ∈ (S.filter (fun u => u.1 = v.1)).image Prod.snd :=
      Finset.mem_image.mpr ⟨(u.1, u.2 + 1), Finset.mem_filter.mpr ⟨hin, hu.2⟩, rfl⟩
    have := Finset.le_max' _ _ hm
    omega
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

def U_E_bound (S : Finset (ℤ × ℤ)) :
    U_E S + (S.image Prod.snd).card + (S.image Prod.fst).card ≤ 2 * S.card := by
  have h1 := U_horiz S
  have h2 := U_vert S
  have e : U_E S = (S.filter (fun v => (v.1 + 1, v.2) ∈ S)).card +
      (S.filter (fun v => (v.1, v.2 + 1) ∈ S)).card := by
    unfold U_E U_ind
    rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
  omega

def U_prod (S : Finset (ℤ × ℤ)) : S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card Finset.subset_product

def upper (n : ℕ) (walk : ℕ → ℤ × ℤ) (hA : Admissible n walk) :
    constrained n walk + Nat.sqrt (4 * n + 1) + 2 ≤ n := by
  obtain ⟨h0, h1, hstep, hcnt, hlast⟩ := hA
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exfalso
    have : ((walk 0).1 + 1, (walk 0).2) ∈ free walk 0 := by
      simp [free, neighbors, Prod.ext_iff]
    rw [hlast] at this
    simp at this
  let V : ℕ → Finset (ℤ × ℤ) := fun i => (Finset.range (i + 1)).image walk
  have hV : ∀ i, V (i + 1) = insert (walk (i + 1)) (V i) := by
    intro i
    simp only [V]
    rw [Finset.range_add_one, Finset.image_insert]
  have hnot : ∀ i, i < n → walk (i + 1) ∉ V i := by
    intro i hi
    have := hstep i hi
    simp only [free, Finset.mem_sdiff] at this
    exact this.2
  have hfree : ∀ i, i < n → free walk (i + 1) = neighbors (walk (i + 1)) \ V i := by
    intro i hi
    simp only [free]
    change neighbors (walk (i + 1)) \ V (i + 1) = _
    rw [hV]
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, fun h => b (Or.inr h)⟩
    · rintro ⟨a, b⟩
      refine ⟨a, ?_⟩
      rintro (rfl | h)
      · exfalso
        simp [neighbors, Prod.ext_iff] at a
        omega
      · exact b h
  have hcard : ∀ i, i ≤ n → (V i).card = i + 1 := by
    intro i
    induction i with
    | zero => intro _; simp [V]
    | succ i ih =>
      intro hi
      rw [hV, Finset.card_insert_of_notMem (hnot i (by omega)), ih (by omega)]
  have hg4 : ∀ i, i < n → (free walk (i + 1)).card ≤ 4 := by
    intro i hi
    have := U_nb_card (walk (i + 1)) (V i)
    rw [hfree i hi]; omega
  have hE : ∀ i, i ≤ n → U_E (V i) + ∑ j ∈ Finset.range i, (free walk (j + 1)).card = 4 * i := by
    intro i
    induction i with
    | zero => intro _; simp [V, U_E_single]
    | succ i ih =>
      intro hi
      rw [hV, U_E_insert _ _ (hnot i (by omega)), Finset.sum_range_succ, ← hfree i (by omega)]
      have := ih (by omega)
      have := hg4 i (by omega)
      omega
  have hEn := hE n le_rfl
  -- split the sum
  have hsum : ∑ j ∈ Finset.range n, (free walk (j + 1)).card =
      ∑ i ∈ Finset.Ico 1 n, (free walk i).card := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hlastc : (free walk (k + 1)).card = 0 := by rw [hlast]; rfl
      rw [Finset.sum_range_succ, hlastc, add_zero, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr (by simp)
      intro j _
      rw [add_comm]
  have h23 : ∑ i ∈ Finset.Ico 1 n, (free walk i).card + constrained n walk = 3 * (n - 1) := by
    unfold constrained
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    have : ∀ i ∈ Finset.Ico 1 n,
        (free walk i).card + (if (free walk i).card = 2 then 1 else 0) = 3 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have := hcnt i hi.1 hi.2
      split_ifs <;> omega
    rw [Finset.sum_congr rfl this]
    simp [mul_comm]
  have hb := U_E_bound (V n)
  have hp := U_prod (V n)
  rw [hcard n le_rfl] at hb hp
  generalize ((V n).image Prod.snd).card = r at hb hp
  generalize ((V n).image Prod.fst).card = c at hb hp
  have hsq : Nat.sqrt (4 * n + 1) < r + c := by
    rw [Nat.sqrt_lt']
    zify at hp ⊢
    nlinarith [sq_nonneg ((r : ℤ) - c)]
  omega







def g1_hyp (W H L : ℤ) : Prop := 4 ≤ W ∧ 5 ≤ H ∧ H % 2 = 1 ∧ 0 ≤ L ∧ L + 2 ≤ W

noncomputable def g1_Tz (W H L : ℤ) (c : ℤ × ℤ) : ℤ :=
  if c.2 = 0 ∧ 0 ≤ c.1 ∧ c.1 + L ≤ W - 1 then c.1
  else if 1 ≤ c.2 ∧ c.2 ≤ H - 4 ∧ 0 ≤ c.1 + L ∧ c.1 + L ≤ W - 1 then
    (if c.2 % 2 = 1 then c.2 * W - L + W - 1 - (c.1 + L) else c.2 * W - L + (c.1 + L))
  else if c.2 = H - 3 ∧ 0 ≤ c.1 + L ∧ c.1 + L ≤ W - 3 then H * W - 3 * W - L + (c.1 + L)
  else if c.2 = H - 2 ∧ 0 ≤ c.1 + L ∧ c.1 + L ≤ W - 3 then H * W - W - L - 5 - (c.1 + L)
  else if c.2 = H - 1 ∧ 0 ≤ c.1 + L ∧ c.1 + L ≤ W - 2 then H * W - W - L - 4 + (c.1 + L)
  else if c.2 = H - 2 ∧ c.1 + L = W - 2 then H * W - L - 5
  else if c.2 = H - 2 ∧ c.1 + L = W - 1 then H * W - L - 4
  else if c.2 = H - 3 ∧ c.1 + L = W - 1 then H * W - L - 3
  else if c.2 = H - 3 ∧ c.1 + L = W - 2 then H * W - L - 2
  else H * W - L - 1

def g1_ev0 {W H L : ℤ} (_hp : g1_hyp W H L) (x y : ℤ) (h : y = 0 ∧ 0 ≤ x ∧ x + L ≤ W - 1) :
    g1_Tz W H L (x, y) = x := by
  dsimp only [g1_Tz]; rw [if_pos h]

def g1_evMo {W H L : ℤ} (_hp : g1_hyp W H L) (x y : ℤ) (h : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 1) :
    g1_Tz W H L (x, y) = y * W - L + W - 1 - (x + L) := by
  dsimp only [g1_Tz]; rw [if_neg (by lia), if_pos (by lia), if_pos h.2.2.2.2]

def g1_evMe {W H L : ℤ} (_hp : g1_hyp W H L) (x y : ℤ) (h : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 0) :
    g1_Tz W H L (x, y) = y * W - L + (x + L) := by
  dsimp only [g1_Tz]; rw [if_neg (by lia), if_pos (by lia), if_neg (by lia)]

def g1_evA {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (h : y = H - 3 ∧ 0 ≤ x + L ∧ x + L ≤ W - 3) :
    g1_Tz W H L (x, y) = H * W - 3 * W - L + (x + L) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  dsimp only [g1_Tz]; rw [if_neg (by lia), if_neg (by lia), if_pos h]

def g1_evB {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (h : y = H - 2 ∧ 0 ≤ x + L ∧ x + L ≤ W - 3) :
    g1_Tz W H L (x, y) = H * W - W - L - 5 - (x + L) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  dsimp only [g1_Tz]; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos h]

def g1_evC {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (h : y = H - 1 ∧ 0 ≤ x + L ∧ x + L ≤ W - 2) :
    g1_Tz W H L (x, y) = H * W - W - L - 4 + (x + L) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  dsimp only [g1_Tz]
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos h]

def g1_evD {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (h : y = H - 2 ∧ x + L = W - 2) :
    g1_Tz W H L (x, y) = H * W - L - 5 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  dsimp only [g1_Tz]
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_pos h]

def g1_evE {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (h : y = H - 2 ∧ x + L = W - 1) :
    g1_Tz W H L (x, y) = H * W - L - 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  dsimp only [g1_Tz]
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_pos h]

def g1_evF {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (h : y = H - 3 ∧ x + L = W - 1) :
    g1_Tz W H L (x, y) = H * W - L - 3 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  dsimp only [g1_Tz]
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_neg (by lia), if_pos h]

def g1_evG {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (h : y = H - 3 ∧ x + L = W - 2) :
    g1_Tz W H L (x, y) = H * W - L - 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  dsimp only [g1_Tz]
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos h]

def g1_evO {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ)
    (h : y < 0 ∨ H - 1 < y ∨ x + L < 0 ∨ W - 1 < x + L ∨ (y = 0 ∧ x < 0) ∨ (y = H - 1 ∧ x + L = W - 1)) :
    g1_Tz W H L (x, y) = H * W - L - 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  dsimp only [g1_Tz]
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia)]



def g1_rel (a b : ℤ) : ℕ → Prop
  | 0 => b = a + 1
  | 1 => b = a - 1
  | 2 => a + 2 ≤ b
  | 3 => b + 2 ≤ a
  | _ + 4 => False

noncomputable def g1_s1 (k : ℕ) : ℕ := if k = 0 then 1 else 0
noncomputable def g1_cA (k : ℕ) : ℕ := if k = 0 ∨ k = 2 then 1 else 0

noncomputable def g1_nbT (T : ℤ × ℤ → ℤ) (c : ℤ × ℤ) : ℕ :=
  (if T c < T (c.1 + 1, c.2) then 1 else 0) + (if T c < T (c.1 - 1, c.2) then 1 else 0) +
  (if T c < T (c.1, c.2 + 1) then 1 else 0) + (if T c < T (c.1, c.2 - 1) then 1 else 0)

noncomputable def g1_nxT (T : ℤ × ℤ → ℤ) (c : ℤ × ℤ) : ℤ × ℤ :=
  if T (c.1 + 1, c.2) = T c + 1 then (c.1 + 1, c.2)
  else if T (c.1 - 1, c.2) = T c + 1 then (c.1 - 1, c.2)
  else if T (c.1, c.2 + 1) = T c + 1 then (c.1, c.2 + 1) else (c.1, c.2 - 1)

def g1_pack (T : ℤ × ℤ → ℤ) (N : ℤ) (x y : ℤ) (k1 k2 k3 k4 : ℕ) : Prop :=
  0 ≤ T (x, y) ∧ T (x, y) ≤ N ∧ g1_rel (T (x, y)) (T (x + 1, y)) k1 ∧
  g1_rel (T (x, y)) (T (x - 1, y)) k2 ∧ g1_rel (T (x, y)) (T (x, y + 1)) k3 ∧
  g1_rel (T (x, y)) (T (x, y - 1)) k4

def g1_good (T : ℤ × ℤ → ℤ) (N : ℤ) (three : Prop) (x y : ℤ) : Prop :=
  0 ≤ T (x, y) ∧ T (x, y) ≤ N ∧
  (T (x, y) < N → g1_nxT T (x, y) ∈ neighbors (x, y) ∧ T (g1_nxT T (x, y)) = T (x, y) + 1 ∧
    ∀ d ∈ neighbors (x, y), T d = T (x, y) + 1 → d = g1_nxT T (x, y)) ∧
  (1 ≤ T (x, y) → ∃ d ∈ neighbors (x, y), T d = T (x, y) - 1) ∧
  (1 ≤ T (x, y) → T (x, y) < N → (g1_nbT T (x, y) = 2 ∨ (g1_nbT T (x, y) = 3 ∧ three))) ∧
  (T (x, y) = N → g1_nbT T (x, y) = 0) ∧ (T (x, y) = 0 → (x, y) = (0, 0))

def g1_rel_lt (a b : ℤ) (k : ℕ) (h : g1_rel a b k) : (if a < b then 1 else 0 : ℕ) = g1_cA k := by
  rcases k with _ | _ | _ | _ | k <;> dsimp only [g1_rel, g1_cA] at h ⊢
  · rw [if_pos (by lia), if_pos (by lia)]
  · rw [if_neg (by lia), if_neg (by lia)]
  · rw [if_pos (by lia), if_pos (by lia)]
  · rw [if_neg (by lia), if_neg (by lia)]

def g1_rel_eq (a b : ℤ) (k : ℕ) (h : g1_rel a b k) : b = a + 1 ↔ k = 0 := by
  rcases k with _ | _ | _ | _ | k <;> dsimp only [g1_rel] at h
  · exact ⟨fun _ => rfl, fun _ => h⟩
  · exact ⟨fun h' => by lia, fun h' => by lia⟩
  · exact ⟨fun h' => by lia, fun h' => by lia⟩
  · exact ⟨fun h' => by lia, fun h' => by lia⟩

def g1_mem (x y : ℤ) : (x + 1, y) ∈ neighbors (x, y) ∧ (x - 1, y) ∈ neighbors (x, y) ∧
    (x, y + 1) ∈ neighbors (x, y) ∧ (x, y - 1) ∈ neighbors (x, y) := by
  simp [neighbors]

def g1_mk (T : ℤ × ℤ → ℤ) (N : ℤ) (three : Prop) (x y : ℤ) (k1 k2 k3 k4 : ℕ)
    (A : g1_pack T N x y k1 k2 k3 k4)
    (hs : T (x, y) < N → g1_s1 k1 + g1_s1 k2 + g1_s1 k3 + g1_s1 k4 = 1)
    (hpr : 1 ≤ T (x, y) → k1 = 1 ∨ k2 = 1 ∨ k3 = 1 ∨ k4 = 1)
    (hc : 1 ≤ T (x, y) → T (x, y) < N → (g1_cA k1 + g1_cA k2 + g1_cA k3 + g1_cA k4 = 2 ∨
      (g1_cA k1 + g1_cA k2 + g1_cA k3 + g1_cA k4 = 3 ∧ three)))
    (hl : T (x, y) = N → g1_cA k1 + g1_cA k2 + g1_cA k3 + g1_cA k4 = 0)
    (hz : T (x, y) = 0 → (x, y) = (0, 0)) : g1_good T N three x y := by
  obtain ⟨h0, hN, r1, r2, r3, r4⟩ := A
  have hnb : g1_nbT T (x, y) = g1_cA k1 + g1_cA k2 + g1_cA k3 + g1_cA k4 := by
    dsimp only [g1_nbT]
    rw [g1_rel_lt _ _ _ r1, g1_rel_lt _ _ _ r2, g1_rel_lt _ _ _ r3, g1_rel_lt _ _ _ r4]
  have E1 := g1_rel_eq _ _ _ r1
  have E2 := g1_rel_eq _ _ _ r2
  have E3 := g1_rel_eq _ _ _ r3
  have E4 := g1_rel_eq _ _ _ r4
  obtain ⟨m1, m2, m3, m4⟩ := g1_mem x y
  refine ⟨h0, hN, fun h => ?_, fun h => ?_, fun h1 h2 => hnb ▸ hc h1 h2, fun h => hnb ▸ hl h, hz⟩
  · have s := hs h
    dsimp only [g1_s1] at s
    dsimp only [g1_nxT]
    split_ifs at s <;> (try lia)
    · rw [if_pos (E1.mpr ‹k1 = 0›)]
      refine ⟨m1, E1.mpr ‹k1 = 0›, fun d hd hd' => ?_⟩
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (E2.mp hd') ‹_›
      · exact absurd (E3.mp hd') ‹_›
      · exact absurd (E4.mp hd') ‹_›
    · rw [if_neg (fun h' => ‹¬k1 = 0› (E1.mp h')), if_pos (E2.mpr ‹k2 = 0›)]
      refine ⟨m2, E2.mpr ‹k2 = 0›, fun d hd hd' => ?_⟩
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact absurd (E1.mp hd') ‹_›
      · rfl
      · exact absurd (E3.mp hd') ‹_›
      · exact absurd (E4.mp hd') ‹_›
    · rw [if_neg (fun h' => ‹¬k1 = 0› (E1.mp h')), if_neg (fun h' => ‹¬k2 = 0› (E2.mp h')),
        if_pos (E3.mpr ‹k3 = 0›)]
      refine ⟨m3, E3.mpr ‹k3 = 0›, fun d hd hd' => ?_⟩
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact absurd (E1.mp hd') ‹_›
      · exact absurd (E2.mp hd') ‹_›
      · rfl
      · exact absurd (E4.mp hd') ‹_›
    · rw [if_neg (fun h' => ‹¬k1 = 0› (E1.mp h')), if_neg (fun h' => ‹¬k2 = 0› (E2.mp h')),
        if_neg (fun h' => ‹¬k3 = 0› (E3.mp h'))]
      refine ⟨m4, E4.mpr ‹k4 = 0›, fun d hd hd' => ?_⟩
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact absurd (E1.mp hd') ‹_›
      · exact absurd (E2.mp hd') ‹_›
      · exact absurd (E3.mp hd') ‹_›
      · rfl
  · rcases hpr h with a | a | a | a
    · subst a; exact ⟨_, m1, r1⟩
    · subst a; exact ⟨_, m2, r2⟩
    · subst a; exact ⟨_, m3, r3⟩
    · subst a; exact ⟨_, m4, r4⟩

def g1_three (W H L : ℤ) (c : ℤ × ℤ) : Prop :=
  (c.2 = 0 ∧ 0 < c.1 ∧ c.1 + L ≤ W - 1) ∨ (c.2 = 1 ∧ 0 ≤ c.1 + L ∧ c.1 < 0) ∨
  (1 ≤ c.2 ∧ c.2 ≤ H - 4 ∧ c.2 % 2 = 1 ∧ c.1 + L = W - 1) ∨
  (2 ≤ c.2 ∧ c.2 ≤ H - 4 ∧ c.2 % 2 = 0 ∧ c.1 + L = 0) ∨ (c.2 = H - 3 ∧ c.1 + L = 0) ∨
  (c.2 = H - 2 ∧ c.1 + L = W - 3) ∨ (c.2 = H - 1 ∧ c.1 + L = 0) ∨
  (c.2 = H - 1 ∧ c.1 + L = W - 2) ∨ (c.2 = H - 2 ∧ c.1 + L = W - 1)

-- T0: row 0
def g1_s0a {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = 0 ∧ x = 0) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q0 : y * W = 0 := by rw [hr.1, zero_mul]
  have e0 := g1_ev0 hp x y (by lia)
  have e1 := g1_ev0 hp (x + 1) y (by lia)
  have e2 := g1_evO hp (x - 1) y (by lia)
  have e3 := g1_evMo hp x (y + 1) (by lia)
  have e4 := g1_evO hp x (y - 1) (by lia)
  have A : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 0 2 2 2 := by
    dsimp only [g1_pack, g1_rel]; rw [e0, e1, e2, e3, e4]; lia
  exact g1_mk _ _ _ x y 0 2 2 2 A (fun _ => rfl) (fun h => absurd h (by lia))
    (fun h => absurd h (by lia)) (fun h => absurd h (by lia)) (fun _ => by rw [hr.1, hr.2])

def g1_s0b {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = 0 ∧ 0 < x ∧ x + L < W - 1) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q0 : y * W = 0 := by rw [hr.1, zero_mul]
  have e0 := g1_ev0 hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_ev0 hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_ev0 hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 0 1 2 2 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 0 1 2 2 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_s0c {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = 0 ∧ x + L = W - 1) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q0 : y * W = 0 := by rw [hr.1, zero_mul]
  have e0 := g1_ev0 hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_ev0 hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 2 1 0 2 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 2 1 0 2 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sM1 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 1 ∧ x + L = 0 ∧ (3 ≤ y ∨ L = 0)) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q2 : (y - 1) * W = y * W - W := sub_one_mul y W
  have hWy : W ≤ y * W := le_mul_of_one_le_left (by lia) hr.1
  have hPy : y * W ≤ (H - 4) * W := mul_le_mul_of_nonneg_right hr.2.1 (by lia)
  have q4 : (H - 4) * W = H * W - 4 * W := sub_mul H 4 W
  have e0 := g1_evMo hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 0 := by
    rcases (show (y < H - 4) ∨ (y = H - 4 ∧ x + L ≤ W - 3) by lia) with h | h
    · dsimp only [g1_rel]; rw [e0, g1_evMe hp x (y + 1) (by lia)] <;> lia
    · have hq : y * W = H * W - 4 * W := (by rw [h.1, sub_mul]); dsimp only [g1_rel]; rw [e0, g1_evA hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    rcases (show (3 ≤ y) ∨ (y = 1 ∧ 0 ≤ x) by lia) with h | h
    · dsimp only [g1_rel]; rw [e0, g1_evMe hp x (y - 1) (by lia)] <;> lia
    · have hq : y * W = W := (by rw [h.1, one_mul]); dsimp only [g1_rel]; rw [e0, g1_ev0 hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 1 2 0 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 1 2 0 3 AB.1 (fun _ => rfl) (fun _ => Or.inl rfl)
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sM2 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 1 ∧ x + L = 0 ∧ y = 1 ∧ 0 < L) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q2 : (y - 1) * W = y * W - W := sub_one_mul y W
  have hWy : W ≤ y * W := le_mul_of_one_le_left (by lia) hr.1
  have hPy : y * W ≤ (H - 4) * W := mul_le_mul_of_nonneg_right hr.2.1 (by lia)
  have q4 : (H - 4) * W = H * W - 4 * W := sub_mul H 4 W
  have e0 := g1_evMo hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 0 := by
    rcases (show (y < H - 4) ∨ (y = H - 4 ∧ x + L ≤ W - 3) by lia) with h | h
    · dsimp only [g1_rel]; rw [e0, g1_evMe hp x (y + 1) (by lia)] <;> lia
    · have hq : y * W = H * W - 4 * W := (by rw [h.1, sub_mul]); dsimp only [g1_rel]; rw [e0, g1_evA hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 1 2 0 2 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 1 2 0 2 AB.1 (fun _ => rfl) (fun _ => Or.inl rfl)
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sM3 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 1 ∧ 0 < x + L ∧ x + L < W - 1 ∧ (3 ≤ y ∨ 0 ≤ x)) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q2 : (y - 1) * W = y * W - W := sub_one_mul y W
  have hWy : W ≤ y * W := le_mul_of_one_le_left (by lia) hr.1
  have hPy : y * W ≤ (H - 4) * W := mul_le_mul_of_nonneg_right hr.2.1 (by lia)
  have q4 : (H - 4) * W = H * W - 4 * W := sub_mul H 4 W
  have e0 := g1_evMo hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    rcases (show (y < H - 4) ∨ (y = H - 4 ∧ x + L ≤ W - 3) ∨ (y = H - 4 ∧ x + L = W - 2) by lia) with h | h | h
    · dsimp only [g1_rel]; rw [e0, g1_evMe hp x (y + 1) (by lia)] <;> lia
    · have hq : y * W = H * W - 4 * W := (by rw [h.1, sub_mul]); dsimp only [g1_rel]; rw [e0, g1_evA hp x (y + 1) (by lia)] <;> lia
    · have hq : y * W = H * W - 4 * W := (by rw [h.1, sub_mul]); dsimp only [g1_rel]; rw [e0, g1_evG hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    rcases (show (3 ≤ y) ∨ (y = 1 ∧ 0 ≤ x) by lia) with h | h
    · dsimp only [g1_rel]; rw [e0, g1_evMe hp x (y - 1) (by lia)] <;> lia
    · have hq : y * W = W := (by rw [h.1, one_mul]); dsimp only [g1_rel]; rw [e0, g1_ev0 hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 1 0 2 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 1 0 2 3 AB.1 (fun _ => rfl) (fun _ => Or.inl rfl)
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sM4 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 1 ∧ 0 < x + L ∧ x + L < W - 1 ∧ y = 1 ∧ x < 0) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q2 : (y - 1) * W = y * W - W := sub_one_mul y W
  have hWy : W ≤ y * W := le_mul_of_one_le_left (by lia) hr.1
  have hPy : y * W ≤ (H - 4) * W := mul_le_mul_of_nonneg_right hr.2.1 (by lia)
  have q4 : (H - 4) * W = H * W - 4 * W := sub_mul H 4 W
  have e0 := g1_evMo hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    rcases (show (y < H - 4) ∨ (y = H - 4 ∧ x + L ≤ W - 3) ∨ (y = H - 4 ∧ x + L = W - 2) by lia) with h | h | h
    · dsimp only [g1_rel]; rw [e0, g1_evMe hp x (y + 1) (by lia)] <;> lia
    · have hq : y * W = H * W - 4 * W := (by rw [h.1, sub_mul]); dsimp only [g1_rel]; rw [e0, g1_evA hp x (y + 1) (by lia)] <;> lia
    · have hq : y * W = H * W - 4 * W := (by rw [h.1, sub_mul]); dsimp only [g1_rel]; rw [e0, g1_evG hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 1 0 2 2 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 1 0 2 2 AB.1 (fun _ => rfl) (fun _ => Or.inl rfl)
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sM5 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 1 ∧ x + L = W - 1) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q2 : (y - 1) * W = y * W - W := sub_one_mul y W
  have hWy : W ≤ y * W := le_mul_of_one_le_left (by lia) hr.1
  have hPy : y * W ≤ (H - 4) * W := mul_le_mul_of_nonneg_right hr.2.1 (by lia)
  have q4 : (H - 4) * W = H * W - 4 * W := sub_mul H 4 W
  have e0 := g1_evMo hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    rcases (show (y < H - 4) ∨ (y = H - 4 ∧ x + L = W - 1) by lia) with h | h
    · dsimp only [g1_rel]; rw [e0, g1_evMe hp x (y + 1) (by lia)] <;> lia
    · have hq : y * W = H * W - 4 * W := (by rw [h.1, sub_mul]); dsimp only [g1_rel]; rw [e0, g1_evF hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 1 := by
    rcases (show (3 ≤ y) ∨ (y = 1 ∧ 0 ≤ x) by lia) with h | h
    · dsimp only [g1_rel]; rw [e0, g1_evMe hp x (y - 1) (by lia)] <;> lia
    · have hq : y * W = W := (by rw [h.1, one_mul]); dsimp only [g1_rel]; rw [e0, g1_ev0 hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 2 0 2 1 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 2 0 2 1 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inr (Or.inr rfl)))
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sE1 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 0 ∧ x + L = 0) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q2 : (y - 1) * W = y * W - W := sub_one_mul y W
  have hWy : W ≤ y * W := le_mul_of_one_le_left (by lia) hr.1
  have hPy : y * W ≤ (H - 4) * W := mul_le_mul_of_nonneg_right hr.2.1 (by lia)
  have q4 : (H - 4) * W = H * W - 4 * W := sub_mul H 4 W
  have e0 := g1_evMe hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evMe hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 0 2 2 1 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 0 2 2 1 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inr (Or.inr rfl)))
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sE2 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 0 ∧ 0 < x + L ∧ x + L < W - 1) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q2 : (y - 1) * W = y * W - W := sub_one_mul y W
  have hWy : W ≤ y * W := le_mul_of_one_le_left (by lia) hr.1
  have hPy : y * W ≤ (H - 4) * W := mul_le_mul_of_nonneg_right hr.2.1 (by lia)
  have q4 : (H - 4) * W = H * W - 4 * W := sub_mul H 4 W
  have e0 := g1_evMe hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evMe hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evMe hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 0 1 2 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 0 1 2 3 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sE3 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : 1 ≤ y ∧ y ≤ H - 4 ∧ 0 ≤ x + L ∧ x + L ≤ W - 1 ∧ y % 2 = 0 ∧ x + L = W - 1) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have q1 : (y + 1) * W = y * W + W := add_one_mul y W
  have q2 : (y - 1) * W = y * W - W := sub_one_mul y W
  have hWy : W ≤ y * W := le_mul_of_one_le_left (by lia) hr.1
  have hPy : y * W ≤ (H - 4) * W := mul_le_mul_of_nonneg_right hr.2.1 (by lia)
  have q4 : (H - 4) * W = H * W - 4 * W := sub_mul H 4 W
  have e0 := g1_evMe hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evMe hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 2 1 0 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 2 1 0 3 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sA1 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 3 ∧ x + L = 0) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have qa : (y - 1) * W = H * W - 4 * W := by rw [sub_one_mul, hr.1, sub_mul]; lia
  have e0 := g1_evA hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evA hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 0 2 2 1 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 0 2 2 1 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inr (Or.inr rfl)))
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sA2 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 3 ∧ 0 < x + L ∧ x + L < W - 3) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have qa : (y - 1) * W = H * W - 4 * W := by rw [sub_one_mul, hr.1, sub_mul]; lia
  have e0 := g1_evA hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evA hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evA hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 0 1 2 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 0 1 2 3 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sA3 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 3 ∧ x + L = W - 3) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have qa : (y - 1) * W = H * W - 4 * W := by rw [sub_one_mul, hr.1, sub_mul]; lia
  have e0 := g1_evA hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evG hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evA hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 2 1 0 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 2 1 0 3 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sB1 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 2 ∧ x + L = 0) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have e0 := g1_evB hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evC hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evA hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 1 2 0 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 1 2 0 3 AB.1 (fun _ => rfl) (fun _ => Or.inl rfl)
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sB2 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 2 ∧ 0 < x + L ∧ x + L < W - 3) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have e0 := g1_evB hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evC hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evA hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 1 0 2 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 1 0 2 3 AB.1 (fun _ => rfl) (fun _ => Or.inl rfl)
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sB3 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 2 ∧ x + L = W - 3) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have e0 := g1_evB hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evD hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evC hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evA hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 2 0 2 1 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 2 0 2 1 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inr (Or.inr rfl)))
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sC1 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 1 ∧ x + L = 0) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have e0 := g1_evC hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evC hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 0 2 2 1 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 0 2 2 1 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inr (Or.inr rfl)))
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sC2 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 1 ∧ 0 < x + L ∧ x + L < W - 2) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have e0 := g1_evC hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evC hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evC hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 0 1 2 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 0 1 2 3 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sC3 {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 1 ∧ x + L = W - 2) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have e0 := g1_evC hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evC hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evD hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 2 1 2 0 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 2 1 2 0 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sD {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 2 ∧ x + L = W - 2) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have e0 := g1_evD hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evE hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evB hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evC hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evG hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 0 3 1 2 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 0 3 1 2 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inr (Or.inl rfl)))
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sEE {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 2 ∧ x + L = W - 1) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have e0 := g1_evE hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evD hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evF hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 2 1 2 0 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 2 1 2 0 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inr ⟨rfl, by dsimp only [g1_three]; lia⟩) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sF {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 3 ∧ x + L = W - 1) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have qa : (y - 1) * W = H * W - 4 * W := by rw [sub_one_mul, hr.1, sub_mul]; lia
  have e0 := g1_evF hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 2 := by
    dsimp only [g1_rel]; rw [e0, g1_evO hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 0 := by
    dsimp only [g1_rel]; rw [e0, g1_evG hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evE hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y - 1) (by lia)] <;> lia
  have hb : 1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 2 0 1 3 ∧ (1 ≤ g1_Tz W H L (x, y) ∧ g1_Tz W H L (x, y) < H * W - L - 2) := ⟨⟨le_trans zero_le_one hb.1, le_of_lt hb.2, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 2 0 1 3 AB.1 (fun _ => rfl) (fun _ => Or.inr (Or.inr (Or.inl rfl)))
    (fun _ _ => Or.inl rfl) (fun h => absurd h (ne_of_lt AB.2.2)) (fun h => absurd AB.2.1 (by rw [h]; decide))

def g1_sG {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hr : y = H - 3 ∧ x + L = W - 2) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  have qa : (y - 1) * W = H * W - 4 * W := by rw [sub_one_mul, hr.1, sub_mul]; lia
  have e0 := g1_evG hp x y (by lia)
  have r1 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x + 1, y)) 1 := by
    dsimp only [g1_rel]; rw [e0, g1_evF hp (x + 1) y (by lia)] <;> lia
  have r2 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x - 1, y)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evA hp (x - 1) y (by lia)] <;> lia
  have r3 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y + 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evD hp x (y + 1) (by lia)] <;> lia
  have r4 : g1_rel (g1_Tz W H L (x, y)) (g1_Tz W H L (x, y - 1)) 3 := by
    dsimp only [g1_rel]; rw [e0, g1_evMo hp x (y - 1) (by lia)] <;> lia
  have hb : g1_Tz W H L (x, y) = H * W - L - 2 := by rw [e0] <;> lia
  have AB : g1_pack (g1_Tz W H L) (H * W - L - 2) x y 1 3 3 3 ∧ (g1_Tz W H L (x, y) = H * W - L - 2) := ⟨⟨hb ▸ (by lia), le_of_eq hb, r1, r2, r3, r4⟩, hb⟩
  exact g1_mk _ _ _ x y 1 3 3 3 AB.1 (fun h => absurd AB.2 (ne_of_lt h)) (fun _ => Or.inl rfl)
    (fun _ h => absurd AB.2 (ne_of_lt h)) (fun _ => rfl) (fun h => absurd h (by lia))
def g1_all {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hv : g1_Tz W H L (x, y) ≤ H * W - L - 2) :
    g1_good (g1_Tz W H L) (H * W - L - 2) (g1_three W H L (x, y)) x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  rcases lt_or_ge y 0 with hy | hy
  · exact absurd hv (by rw [g1_evO hp x y (Or.inl hy)]; lia)
  rcases lt_or_ge (H - 1) y with hy' | hy'
  · exact absurd hv (by rw [g1_evO hp x y (Or.inr (Or.inl hy'))]; lia)
  rcases lt_or_ge (x + L) 0 with hx | hx
  · exact absurd hv (by rw [g1_evO hp x y (Or.inr (Or.inr (Or.inl hx)))]; lia)
  rcases lt_or_ge (W - 1) (x + L) with hx' | hx'
  · exact absurd hv (by rw [g1_evO hp x y (Or.inr (Or.inr (Or.inr (Or.inl hx'))))]; lia)
  rcases (show y = 0 ∨ (1 ≤ y ∧ y ≤ H - 4) ∨ y = H - 3 ∨ y = H - 2 ∨ y = H - 1 by lia) with
    hy0 | hym | hya | hyb | hyc
  · rcases lt_or_ge x 0 with hx0 | hx0
    · exact absurd hv (by
        rw [g1_evO hp x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hy0, hx0⟩)))))]; lia)
    rcases (show x = 0 ∨ (0 < x ∧ x + L < W - 1) ∨ x + L = W - 1 by lia) with a | a | a
    · exact g1_s0a hp x y ⟨hy0, a⟩
    · exact g1_s0b hp x y ⟨hy0, a⟩
    · exact g1_s0c hp x y ⟨hy0, a⟩
  · rcases Int.emod_two_eq_zero_or_one y with hpar | hpar
    · rcases (show x + L = 0 ∨ (0 < x + L ∧ x + L < W - 1) ∨ x + L = W - 1 by lia) with a | a | a
      · exact g1_sE1 hp x y ⟨hym.1, hym.2, hx, hx', hpar, a⟩
      · exact g1_sE2 hp x y ⟨hym.1, hym.2, hx, hx', hpar, a⟩
      · exact g1_sE3 hp x y ⟨hym.1, hym.2, hx, hx', hpar, a⟩
    · rcases (show x + L = 0 ∨ (0 < x + L ∧ x + L < W - 1) ∨ x + L = W - 1 by lia) with a | a | a
      · by_cases b : y = 1 ∧ 0 < L
        · exact g1_sM2 hp x y ⟨hym.1, hym.2, hx, hx', hpar, a, b⟩
        · exact g1_sM1 hp x y ⟨hym.1, hym.2, hx, hx', hpar, a, by lia⟩
      · by_cases b : y = 1 ∧ x < 0
        · exact g1_sM4 hp x y ⟨hym.1, hym.2, hx, hx', hpar, a.1, a.2, b⟩
        · exact g1_sM3 hp x y ⟨hym.1, hym.2, hx, hx', hpar, a.1, a.2, by lia⟩
      · exact g1_sM5 hp x y ⟨hym.1, hym.2, hx, hx', hpar, a⟩
  · rcases (show x + L = 0 ∨ (0 < x + L ∧ x + L < W - 3) ∨ x + L = W - 3 ∨ x + L = W - 2 ∨
      x + L = W - 1 by lia) with a | a | a | a | a
    · exact g1_sA1 hp x y ⟨hya, a⟩
    · exact g1_sA2 hp x y ⟨hya, a⟩
    · exact g1_sA3 hp x y ⟨hya, a⟩
    · exact g1_sG hp x y ⟨hya, a⟩
    · exact g1_sF hp x y ⟨hya, a⟩
  · rcases (show x + L = 0 ∨ (0 < x + L ∧ x + L < W - 3) ∨ x + L = W - 3 ∨ x + L = W - 2 ∨
      x + L = W - 1 by lia) with a | a | a | a | a
    · exact g1_sB1 hp x y ⟨hyb, a⟩
    · exact g1_sB2 hp x y ⟨hyb, a⟩
    · exact g1_sB3 hp x y ⟨hyb, a⟩
    · exact g1_sD hp x y ⟨hyb, a⟩
    · exact g1_sEE hp x y ⟨hyb, a⟩
  · rcases (show x + L = 0 ∨ (0 < x + L ∧ x + L < W - 2) ∨ x + L = W - 2 ∨ x + L = W - 1 by lia) with
      a | a | a | a
    · exact g1_sC1 hp x y ⟨hyc, a⟩
    · exact g1_sC2 hp x y ⟨hyc, a⟩
    · exact g1_sC3 hp x y ⟨hyc, a⟩
    · exact absurd hv (by
        rw [g1_evO hp x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hyc, a⟩)))))]; lia)

def g1_nonneg {W H L : ℤ} (hp : g1_hyp W H L) (c : ℤ × ℤ) : 0 ≤ g1_Tz W H L c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  have hHW : 5 * W ≤ H * W := mul_le_mul_of_nonneg_right h2 (by lia)
  obtain ⟨x, y⟩ := c
  by_cases hv : g1_Tz W H L (x, y) ≤ H * W - L - 2
  · exact (g1_all hp x y hv).1
  · lia

def g1_tlt {W H L : ℤ} (hp : g1_hyp W H L) (c d : ℤ × ℤ) :
    (g1_Tz W H L c).toNat < (g1_Tz W H L d).toNat ↔ g1_Tz W H L c < g1_Tz W H L d := by
  have := g1_nonneg hp c; have := g1_nonneg hp d; lia

def g1_nb4eq {W H L : ℤ} (hp : g1_hyp W H L) (c : ℤ × ℤ) :
    nb4 (fun c => (g1_Tz W H L c).toNat) c = g1_nbT (g1_Tz W H L) c := by
  dsimp only [nb4, g1_nbT]
  simp only [g1_tlt hp]

noncomputable def g1_S (W H L : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-L) (W - 1 - L) ×ˢ Finset.Icc 1 (H - 2) ∪ Finset.Icc 0 (W - 1 - L) ×ˢ {0}) ∪
    Finset.Icc (-L) (W - 2 - L) ×ˢ {H - 1}

def g1_inS {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (hv : g1_Tz W H L (x, y) ≤ H * W - L - 2) :
    (x, y) ∈ g1_S W H L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  rcases lt_or_ge y 0 with hy | hy
  · exact absurd hv (by rw [g1_evO hp x y (Or.inl hy)]; lia)
  rcases lt_or_ge (H - 1) y with hy' | hy'
  · exact absurd hv (by rw [g1_evO hp x y (Or.inr (Or.inl hy'))]; lia)
  rcases lt_or_ge (x + L) 0 with hx | hx
  · exact absurd hv (by rw [g1_evO hp x y (Or.inr (Or.inr (Or.inl hx)))]; lia)
  rcases lt_or_ge (W - 1) (x + L) with hx' | hx'
  · exact absurd hv (by rw [g1_evO hp x y (Or.inr (Or.inr (Or.inr (Or.inl hx'))))]; lia)
  rcases (show y = 0 ∨ (1 ≤ y ∧ y ≤ H - 2) ∨ y = H - 1 by lia) with a | a | a
  · rcases lt_or_ge x 0 with hx0 | hx0
    · exact absurd hv (by
        rw [g1_evO hp x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hx0⟩)))))]; lia)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hx0, by lia⟩, Finset.mem_singleton.mpr a⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, Finset.mem_Icc.mpr a⟩))
  · rcases lt_or_ge (x + L) (W - 1) with hx2 | hx2
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, Finset.mem_singleton.mpr a⟩)
    · exact absurd hv (by
        rw [g1_evO hp x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, by lia⟩)))))]; lia)

def g1_Scard (w h l : ℕ) (hw : 4 ≤ w) (hh : 5 ≤ h) (hl : l + 2 ≤ w) :
    (g1_S (w : ℤ) h l).card ≤ w * h - l - 2 + 1 := by
  have c1 : (Finset.Icc (-(l : ℤ)) (w - 1 - l)).card = w := by rw [Int.card_Icc]; omega
  have c2 : (Finset.Icc (1 : ℤ) (h - 2)).card = h - 2 := by rw [Int.card_Icc]; omega
  have c3 : (Finset.Icc (0 : ℤ) (w - 1 - l)).card = w - l := by rw [Int.card_Icc]; omega
  have c4 : (Finset.Icc (-(l : ℤ)) (w - 2 - l)).card = w - 1 := by rw [Int.card_Icc]; omega
  have m : w * (h - 2) + w * 2 = w * h := by rw [← Nat.mul_add, Nat.sub_add_cancel (by lia)]
  have u := Finset.card_union_le (Finset.Icc (-(l : ℤ)) (w - 1 - l) ×ˢ Finset.Icc 1 ((h : ℤ) - 2) ∪
    Finset.Icc 0 ((w : ℤ) - 1 - l) ×ˢ {0}) (Finset.Icc (-(l : ℤ)) (w - 2 - l) ×ˢ {(h : ℤ) - 1})
  have u2 := Finset.card_union_le (Finset.Icc (-(l : ℤ)) (w - 1 - l) ×ˢ Finset.Icc 1 ((h : ℤ) - 2))
    (Finset.Icc 0 ((w : ℤ) - 1 - l) ×ˢ {(0 : ℤ)})
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton, c1, c2, c3] at u2
  rw [Finset.card_product, Finset.card_singleton, c4] at u
  dsimp only [g1_S]
  lia

noncomputable def g1_mid (W L : ℤ) (y : ℤ) : ℤ × ℤ := if y % 2 = 1 then (W - 1 - L, y) else (-L, y)

noncomputable def g1_Th (W H L : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 1 (W - 1 - L) ×ˢ {0} ∪ Finset.Icc (-L) (-1) ×ˢ {1}) ∪
    (Finset.Icc 1 (H - 4)).image (g1_mid W L)) ∪
  insert (-L, H - 3) (insert (W - 3 - L, H - 2) (insert (-L, H - 1)
    (insert (W - 2 - L, H - 1) {(W - 1 - L, H - 2)})))

def g1_inTh {W H L : ℤ} (hp : g1_hyp W H L) (x y : ℤ) (h : g1_three W H L (x, y)) :
    (x, y) ∈ g1_Th W H L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := id hp
  dsimp only [g1_three] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, Finset.mem_singleton.mpr h.1⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, by lia⟩, Finset.mem_singleton.mpr h.1⟩)))
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨y, Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, ?_⟩))
    dsimp only [g1_mid]; rw [if_pos h.2.2.1]; exact Prod.ext (by lia) rfl
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨y, Finset.mem_Icc.mpr ⟨by lia, h.2.1⟩, ?_⟩))
    dsimp only [g1_mid]; rw [if_neg (by lia)]; exact Prod.ext (by lia) rfl
  · refine Finset.mem_union_right _ ?_
    rw [show (x, y) = (-L, H - 3) from Prod.ext (by lia) h.1]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
    rw [show (x, y) = (W - 3 - L, H - 2) from Prod.ext (by lia) h.1]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
    rw [show (x, y) = (-L, H - 1) from Prod.ext (by lia) h.1]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem ?_)))
    rw [show (x, y) = (W - 2 - L, H - 1) from Prod.ext (by lia) h.1]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))))
    rw [show (x, y) = (W - 1 - L, H - 2) from Prod.ext (by lia) h.1]
    exact Finset.mem_singleton_self _

def g1_Thcard (w h l : ℕ) (hw : 4 ≤ w) (hh : 5 ≤ h) (hl : l + 2 ≤ w) :
    (g1_Th (w : ℤ) h l).card ≤ w + h := by
  dsimp only [g1_Th]
  have c1 : (Finset.Icc (1 : ℤ) (w - 1 - l)).card = w - 1 - l := by rw [Int.card_Icc]; omega
  have c2 : (Finset.Icc (-(l : ℤ)) (-1)).card = l := by rw [Int.card_Icc]; omega
  have c3 : (Finset.Icc (1 : ℤ) (h - 4)).card = h - 4 := by rw [Int.card_Icc]; omega
  refine le_trans (Finset.card_union_le _ _) ?_
  refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton, c1, c2]
  have i1 := Finset.card_image_le (s := Finset.Icc (1 : ℤ) (h - 4)) (f := g1_mid (w : ℤ) l)
  rw [c3] at i1
  have k1 := Finset.card_insert_le ((-(l : ℤ)), (h : ℤ) - 3) (insert ((w : ℤ) - 3 - l, (h : ℤ) - 2)
    (insert (-(l : ℤ), (h : ℤ) - 1) (insert ((w : ℤ) - 2 - l, (h : ℤ) - 1) {((w : ℤ) - 1 - l, (h : ℤ) - 2)})))
  have k2 := Finset.card_insert_le ((w : ℤ) - 3 - l, (h : ℤ) - 2)
    (insert (-(l : ℤ), (h : ℤ) - 1) (insert ((w : ℤ) - 2 - l, (h : ℤ) - 1) {((w : ℤ) - 1 - l, (h : ℤ) - 2)}))
  have k3 := Finset.card_insert_le (-(l : ℤ), (h : ℤ) - 1)
    (insert ((w : ℤ) - 2 - l, (h : ℤ) - 1) {((w : ℤ) - 1 - l, (h : ℤ) - 2)})
  have k4 := Finset.card_insert_le ((w : ℤ) - 2 - l, (h : ℤ) - 1) {((w : ℤ) - 1 - l, (h : ℤ) - 2)}
  rw [Finset.card_singleton] at k4
  lia

def g1cert (w h l : ℕ) (hw : 4 ≤ w) (hh : 5 ≤ h) (ho : h % 2 = 1) (hl : l + 2 ≤ w) :
    ∃ (T : ℤ × ℤ → ℕ) (nx : ℤ × ℤ → ℤ × ℤ) (Th S : Finset (ℤ × ℤ)),
      IsCert3 (w * h - l - 2) (w + h) T nx Th S := by
  have hp : g1_hyp (w : ℤ) h l := ⟨by lia, by lia, by lia, by lia, by lia⟩
  have h1 : l + 2 ≤ w * h := le_trans hl (Nat.le_mul_of_pos_right w (by lia))
  have hN : ((w * h - l - 2 : ℕ) : ℤ) = (h : ℤ) * w - l - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub h1, Nat.cast_mul, mul_comm]; push_cast; ring
  have h5w : 5 * w ≤ h * w := Nat.mul_le_mul_right w hh
  have h5z : (5 : ℤ) * w ≤ (h : ℤ) * w := by exact_mod_cast h5w
  have hSc := g1_Scard w h l hw hh hl
  have hThc := g1_Thcard w h l hw hh hl
  generalize w * h - l - 2 = n at hN hSc ⊢
  have nn := g1_nonneg hp
  have G := g1_all hp
  refine ⟨fun c => (g1_Tz w h l c).toNat, g1_nxT (g1_Tz w h l), g1_Th w h l, g1_S w h l,
    ?_, ?_, ?_, ?_, hSc, ?_, ?_, ?_, hThc⟩
  · show (g1_Tz w h l (0, 0)).toNat = 0
    rw [g1_ev0 hp 0 0 (by lia)]; rfl
  · have g := G 0 0 (by rw [g1_ev0 hp 0 0 (by lia)]; lia)
    have e0 : g1_Tz w h l (0, 0) = 0 := g1_ev0 hp 0 0 (by lia)
    obtain ⟨m, v, u⟩ := g.2.2.1 (by lia)
    have e1 : g1_Tz w h l (0 + 1, 0) = 1 := by rw [g1_ev0 hp (0 + 1) 0 (by lia)]; rfl
    exact (u (0 + 1, 0) (g1_mem 0 0).1 (by rw [e1, e0]; rfl)).symm
  · rintro ⟨x, y⟩ hc
    have := nn (x, y)
    have g := G x y (by lia)
    obtain ⟨hm, he, -⟩ := g.2.2.1 (by lia)
    refine ⟨hm, ?_⟩
    have := nn (g1_nxT (g1_Tz w h l) (x, y))
    show (g1_Tz w h l (g1_nxT (g1_Tz w h l) (x, y))).toNat = (g1_Tz w h l (x, y)).toNat + 1
    lia
  · rintro ⟨x, y⟩ hc
    have := nn (x, y)
    exact g1_inS hp x y (by lia)
  · rintro ⟨x, y⟩ k1 k2
    have := nn (x, y)
    rw [g1_nb4eq hp]
    rcases (G x y (by lia)).2.2.2.2.1 (by lia) (by lia) with a | a
    · exact Or.inl a
    · exact Or.inr a.1
  · rintro ⟨x, y⟩ k1
    have := nn (x, y)
    rw [g1_nb4eq hp]
    exact (G x y (by lia)).2.2.2.2.2.1 (by lia)
  · rintro ⟨x, y⟩ k1 k2 k3
    have := nn (x, y)
    rw [g1_nb4eq hp] at k3
    rcases (G x y (by lia)).2.2.2.2.1 (by lia) (by lia) with a | a
    · lia
    · exact g1_inTh hp x y a.2






noncomputable def g3o_f (W Y : ℤ) : ℤ := (Y - 1) * (W - 2)

noncomputable def g3o_B (W H : ℤ) : ℤ := g3o_f W (H - 2)

/-- time of box cell (X, Y); box is [0, W-1] x [0, H-1], H odd -/
noncomputable def g3o_Tb (W H X Y : ℤ) : ℤ :=
  if X < 0 ∨ W - 1 < X ∨ Y < 0 ∨ H - 1 < Y then g3o_B W H + 3 * W + 2 * H - 6
  else if 1 ≤ Y ∧ Y ≤ H - 3 ∧ 1 ≤ X ∧ X ≤ W - 2 then
    g3o_f W Y + (if Y % 2 = 1 then X - 1 else W - 2 - X)
  else if Y = H - 2 ∧ 1 ≤ X ∧ X ≤ W - 3 then g3o_B W H + (X - 1)
  else if Y = H - 1 ∧ X ≤ W - 3 then g3o_B W H + (2 * W - 6 - X)
  else if X = 0 then g3o_B W H + (2 * W + H - 7 - Y)
  else if Y = 0 then g3o_B W H + (2 * W + H - 7 + X)
  else if X = W - 1 then g3o_B W H + (3 * W + H - 8 + Y)
  else if Y = H - 1 then g3o_B W H + 3 * W + 2 * H - 8
  else g3o_B W H + 3 * W + 2 * H - 7

/-- successor of box cell -/
noncomputable def g3o_Nb (W H X Y : ℤ) : ℤ × ℤ :=
  if 1 ≤ Y ∧ Y ≤ H - 3 ∧ 1 ≤ X ∧ X ≤ W - 2 then
    (if Y % 2 = 1 then (if X < W - 2 then (X + 1, Y) else (X, Y + 1))
     else (if 1 < X then (X - 1, Y) else (X, Y + 1)))
  else if Y = H - 2 ∧ 1 ≤ X ∧ X ≤ W - 3 then (if X < W - 3 then (X + 1, Y) else (W - 3, H - 1))
  else if Y = H - 1 ∧ X ≤ W - 3 then (if 0 < X then (X - 1, Y) else (0, H - 2))
  else if X = 0 then (if 0 < Y then (0, Y - 1) else (1, 0))
  else if Y = 0 then (if X < W - 1 then (X + 1, 0) else (W - 1, 1))
  else if X = W - 1 then (if Y < H - 1 then (W - 1, Y + 1) else (W - 2, H - 1))
  else (W - 2, H - 2)

noncomputable def g3o_T (W H : ℤ) (c : ℤ × ℤ) : ℕ := (g3o_Tb W H (c.1 + 1) (c.2 + 1)).toNat

noncomputable def g3o_nx (W H : ℤ) (c : ℤ × ℤ) : ℤ × ℤ :=
  ((g3o_Nb W H (c.1 + 1) (c.2 + 1)).1 - 1, (g3o_Nb W H (c.1 + 1) (c.2 + 1)).2 - 1)

def g3o_Three (W H X Y : ℤ) : Prop :=
  (Y = 1 ∧ 2 ≤ X ∧ X ≤ W - 2) ∨ (2 ≤ Y ∧ Y ≤ H - 3 ∧ ((Y % 2 = 1 ∧ X = 1) ∨ (Y % 2 = 0 ∧ X = W - 2))) ∨
  (Y = H - 2 ∧ X = 1) ∨ (Y = H - 1 ∧ X = W - 3) ∨ (X = 0 ∧ Y = H - 1) ∨ (X = 0 ∧ Y = 0) ∨
  (X = W - 1 ∧ Y = 0) ∨ (X = W - 1 ∧ Y = H - 2) ∨ (X = W - 1 ∧ Y = H - 1)

def g3o_fs (W Y : ℤ) : g3o_f W (Y + 1) = g3o_f W Y + (W - 2) := by unfold g3o_f; ring
def g3o_fp (W Y : ℤ) : g3o_f W (Y - 1) = g3o_f W Y - (W - 2) := by unfold g3o_f; ring
def g3o_fb (W H Y : ℤ) (hW : 4 ≤ W) (hH : 5 ≤ H) (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) :
    0 ≤ g3o_f W Y ∧ g3o_f W Y + (W - 2) ≤ g3o_B W H := by
  unfold g3o_B g3o_f; constructor <;> nlinarith
def g3o_fm (W Y Y' : ℤ) (hW : 4 ≤ W) (h : Y < Y') : g3o_f W Y + (W - 2) ≤ g3o_f W Y' := by
  unfold g3o_f; nlinarith
def g3o_fB (W H Y : ℤ) (h : Y = H - 3) : g3o_f W Y + (W - 2) = g3o_B W H := by
  subst h; unfold g3o_B g3o_f; ring
def g3o_B0 (W H : ℤ) (hW : 4 ≤ W) (hH : 5 ≤ H) : 4 ≤ g3o_B W H := by
  unfold g3o_B g3o_f; nlinarith
def g3o_f1 (W : ℤ) : g3o_f W 1 = 0 := by unfold g3o_f; ring

section
variable (W H X Y : ℤ) (hW : 4 ≤ W) (hH : 5 ≤ H)
include hW hH

theorem g3o_out (h : X < 0 ∨ W - 1 < X ∨ Y < 0 ∨ H - 1 < Y) :
    g3o_Tb W H X Y = g3o_B W H + 3 * W + 2 * H - 6 := by
  unfold g3o_Tb; rw [if_pos h]
theorem g3o_S1o (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3o_Tb W H X Y = g3o_f W Y + (X - 1) := by
  unfold g3o_Tb; rw [if_neg (by lia), if_pos ⟨h1, h2, h3, h4⟩, if_pos hp]
theorem g3o_S1e (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3o_Tb W H X Y = g3o_f W Y + (W - 2 - X) := by
  unfold g3o_Tb; rw [if_neg (by lia), if_pos ⟨h1, h2, h3, h4⟩, if_neg (by lia)]
theorem g3o_S2 (h1 : Y = H - 2) (h3 : 1 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y = g3o_B W H + (X - 1) := by
  unfold g3o_Tb; rw [if_neg (by lia), if_neg (by lia), if_pos ⟨h1, h3, h4⟩]
theorem g3o_S3 (h1 : Y = H - 1) (h3 : 0 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y = g3o_B W H + (2 * W - 6 - X) := by
  unfold g3o_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos ⟨h1, h4⟩]
theorem g3o_S4 (h1 : X = 0) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3o_Tb W H X Y = g3o_B W H + (2 * W + H - 7 - Y) := by
  unfold g3o_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos h1]
theorem g3o_S5 (h1 : Y = 0) (h3 : 1 ≤ X) (h4 : X ≤ W - 1) :
    g3o_Tb W H X Y = g3o_B W H + (2 * W + H - 7 + X) := by
  unfold g3o_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_pos h1]
theorem g3o_S6 (h1 : X = W - 1) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3o_Tb W H X Y = g3o_B W H + (3 * W + H - 8 + Y) := by
  unfold g3o_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_neg (by lia), if_pos h1]
theorem g3o_S7 (h1 : X = W - 2) (h3 : Y = H - 1) : g3o_Tb W H X Y = g3o_B W H + 3 * W + 2 * H - 8 := by
  unfold g3o_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos h3]
theorem g3o_S8 (h1 : X = W - 2) (h3 : Y = H - 2) : g3o_Tb W H X Y = g3o_B W H + 3 * W + 2 * H - 7 := by
  unfold g3o_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia)]

end

def g3o_nn (W H X Y : ℤ) (hW : 4 ≤ W) (hH : 5 ≤ H) : 0 ≤ g3o_Tb W H X Y := by
  have hB := g3o_B0 W H hW hH
  unfold g3o_Tb
  split_ifs with h1 h2 <;> try lia
  all_goals (have := (g3o_fb W H Y hW hH h2.1 h2.2.1).1; lia)

def g3o_tl (a b : ℤ) (ha : 0 ≤ a) : a.toNat < b.toNat ↔ a < b := by lia

noncomputable def g3o_N (W H X Y : ℤ) : ℕ :=
  (if g3o_Tb W H X Y < g3o_Tb W H (X + 1) Y then 1 else 0) + (if g3o_Tb W H X Y < g3o_Tb W H (X - 1) Y then 1 else 0) +
  (if g3o_Tb W H X Y < g3o_Tb W H X (Y + 1) then 1 else 0) + (if g3o_Tb W H X Y < g3o_Tb W H X (Y - 1) then 1 else 0)

def g3o_Concl (W H X Y : ℤ) : Prop :=
  g3o_Tb W H X Y = 0 ∨ (g3o_Tb W H X Y = g3o_B W H + 3 * W + 2 * H - 7 ∧ g3o_N W H X Y = 0) ∨
  (1 ≤ g3o_Tb W H X Y ∧ g3o_Tb W H X Y < g3o_B W H + 3 * W + 2 * H - 7 ∧
    ((g3o_N W H X Y = 2 ∧ ¬ g3o_Three W H X Y) ∨ (g3o_N W H X Y = 3 ∧ g3o_Three W H X Y)))

def g3o_mk2 (W H X Y : ℤ) (h1 : 1 ≤ g3o_Tb W H X Y) (h2 : g3o_Tb W H X Y < g3o_B W H + 3 * W + 2 * H - 7)
    (hN : g3o_N W H X Y = 2) (hT : ¬ g3o_Three W H X Y) : g3o_Concl W H X Y :=
  Or.inr (Or.inr ⟨h1, h2, Or.inl ⟨hN, hT⟩⟩)

def g3o_mk3 (W H X Y : ℤ) (h1 : 1 ≤ g3o_Tb W H X Y) (h2 : g3o_Tb W H X Y < g3o_B W H + 3 * W + 2 * H - 7)
    (hN : g3o_N W H X Y = 3) (hT : g3o_Three W H X Y) : g3o_Concl W H X Y :=
  Or.inr (Or.inr ⟨h1, h2, Or.inr ⟨hN, hT⟩⟩)

def g3o_Nv (W H X Y : ℤ) (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (ha : g3o_Tb W H X Y < g3o_Tb W H (X + 1) Y ↔ a) (hb : g3o_Tb W H X Y < g3o_Tb W H (X - 1) Y ↔ b)
    (hc : g3o_Tb W H X Y < g3o_Tb W H X (Y + 1) ↔ c) (hd : g3o_Tb W H X Y < g3o_Tb W H X (Y - 1) ↔ d) :
    g3o_N W H X Y = (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) := by
  unfold g3o_N
  by_cases h1 : a <;> by_cases h2 : b <;> by_cases h3 : c <;> by_cases h4 : d <;>
    simp only [h1, h2, h3, h4, ha, hb, hc, hd, if_true, if_false]

section
variable (W H X Y : ℤ) (hW : 4 ≤ W) (hH : 5 ≤ H) (ho : H % 2 = 1)
include hW hH ho

-- S1 odd row
def g3o_1oR (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3o_Tb W H X Y < g3o_Tb W H (X + 1) Y ↔ True := by
  have _ := ho
  have e0 := g3o_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3o_fb W H Y hW hH h1 h2
  simp only [iff_true]
  by_cases h : X ≤ W - 3
  · have := g3o_S1o W H (X + 1) Y hW hH h1 h2 (by lia) (by lia) hp; lia
  · have := g3o_S6 W H (X + 1) Y hW hH (by lia) (by lia) (by lia); lia
def g3o_1oL (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3o_Tb W H X Y < g3o_Tb W H (X - 1) Y ↔ X = 1 := by
  have _ := ho
  have e0 := g3o_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3o_fb W H Y hW hH h1 h2
  by_cases h : X = 1
  · have := g3o_S4 W H (X - 1) Y hW hH (by lia) (by lia) (by lia); lia
  · have := g3o_S1o W H (X - 1) Y hW hH h1 h2 (by lia) (by lia) hp; lia
def g3o_1oU (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y + 1) ↔ True := by
  have _ := ho
  have e0 := g3o_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have := g3o_S1e W H X (Y + 1) hW hH (by lia) (by lia) h3 h4 (by lia)
  have := g3o_fs W Y; simp only [iff_true]; lia
def g3o_1oD (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y - 1) ↔ Y = 1 := by
  have _ := ho
  have e0 := g3o_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3o_fb W H Y hW hH h1 h2
  by_cases h : Y = 1
  · have := g3o_S5 W H X (Y - 1) hW hH (by lia) h3 (by lia); lia
  · have := g3o_S1e W H X (Y - 1) hW hH (by lia) (by lia) h3 h4 (by lia)
    have := g3o_fp W Y; lia

def g3o_c1o (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3o_Concl W H X Y := by
  have _ := ho
  have hN := g3o_Nv W H X Y _ _ _ _ (g3o_1oR W H X Y hW hH ho h1 h2 h3 h4 hp) (g3o_1oL W H X Y hW hH ho h1 h2 h3 h4 hp)
    (g3o_1oU W H X Y hW hH ho h1 h2 h3 h4 hp) (g3o_1oD W H X Y hW hH ho h1 h2 h3 h4 hp)
  have e0 := g3o_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3o_fb W H Y hW hH h1 h2
  by_cases hy : Y = 1
  · have f0 : g3o_f W Y = 0 := by rw [hy]; exact g3o_f1 W
    by_cases hx : X = 1
    · left; clear hN; lia
    · exact g3o_mk3 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hx, hy, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd]) (Or.inl ⟨hy, by lia, h4⟩)
  · have f2 : W - 2 ≤ g3o_f W Y := by have := g3o_fm W 1 Y hW (by lia); have := g3o_f1 W; lia
    by_cases hx : X = 1
    · exact g3o_mk3 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hx, hy, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd])
        (Or.inr (Or.inl ⟨by lia, h2, Or.inl ⟨hp, hx⟩⟩))
    · exact g3o_mk2 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hx, hy, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd]) (by clear hN; unfold g3o_Three; rintro (h|h|h|h|h|h|h|h|h) <;> lia)

-- S1 even row
def g3o_1eR (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3o_Tb W H X Y < g3o_Tb W H (X + 1) Y ↔ X = W - 2 := by
  have _ := ho
  have e0 := g3o_S1e W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3o_fb W H Y hW hH h1 h2
  by_cases h : X ≤ W - 3
  · have := g3o_S1e W H (X + 1) Y hW hH h1 h2 (by lia) (by lia) hp; lia
  · have := g3o_S6 W H (X + 1) Y hW hH (by lia) (by lia) (by lia); lia
def g3o_1eL (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3o_Tb W H X Y < g3o_Tb W H (X - 1) Y ↔ True := by
  have _ := ho
  have e0 := g3o_S1e W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3o_fb W H Y hW hH h1 h2
  simp only [iff_true]
  by_cases h : X = 1
  · have := g3o_S4 W H (X - 1) Y hW hH (by lia) (by lia) (by lia); lia
  · have := g3o_S1e W H (X - 1) Y hW hH h1 h2 (by lia) (by lia) hp; lia
def g3o_1eU (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y + 1) ↔ True := by
  have _ := ho
  have e0 := g3o_S1e W H X Y hW hH h1 h2 h3 h4 hp
  simp only [iff_true]
  by_cases h : Y = H - 3
  · have fB := g3o_fB W H Y h
    by_cases hx : X = W - 2
    · have := g3o_S8 W H X (Y + 1) hW hH hx (by lia); lia
    · have := g3o_S2 W H X (Y + 1) hW hH (by lia) h3 (by lia); lia
  · have := g3o_S1o W H X (Y + 1) hW hH (by lia) (by lia) h3 h4 (by lia)
    have := g3o_fs W Y; lia
def g3o_1eD (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y - 1) ↔ False := by
  have _ := ho
  have e0 := g3o_S1e W H X Y hW hH h1 h2 h3 h4 hp
  have := g3o_S1o W H X (Y - 1) hW hH (by lia) (by lia) h3 h4 (by lia)
  have := g3o_fp W Y; simp only [iff_false]; lia

def g3o_c1e (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3o_Concl W H X Y := by
  have _ := ho
  have hN := g3o_Nv W H X Y _ _ _ _ (g3o_1eR W H X Y hW hH ho h1 h2 h3 h4 hp) (g3o_1eL W H X Y hW hH ho h1 h2 h3 h4 hp)
    (g3o_1eU W H X Y hW hH ho h1 h2 h3 h4 hp) (g3o_1eD W H X Y hW hH ho h1 h2 h3 h4 hp)
  have e0 := g3o_S1e W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3o_fb W H Y hW hH h1 h2
  have f2 : W - 2 ≤ g3o_f W Y := by have := g3o_fm W 1 Y hW (by lia); have := g3o_f1 W; lia
  by_cases hx : X = W - 2
  · exact g3o_mk3 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hx, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd])
      (Or.inr (Or.inl ⟨by lia, h2, Or.inr ⟨hp, hx⟩⟩))
  · exact g3o_mk2 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hx, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd]) (by clear hN; unfold g3o_Three; rintro (h|h|h|h|h|h|h|h|h) <;> lia)

-- S2: row H-2, 1 ≤ X ≤ W-3, eastward
def g3o_2R (h1 : Y = H - 2) (h3 : 1 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y < g3o_Tb W H (X + 1) Y ↔ True := by
  have _ := ho
  have e0 := g3o_S2 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : X ≤ W - 4
  · have := g3o_S2 W H (X + 1) Y hW hH h1 (by lia) (by lia); lia
  · have := g3o_S8 W H (X + 1) Y hW hH (by lia) h1; lia
def g3o_2L (h1 : Y = H - 2) (h3 : 1 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y < g3o_Tb W H (X - 1) Y ↔ X = 1 := by
  have _ := ho
  have e0 := g3o_S2 W H X Y hW hH h1 h3 h4
  by_cases h : X = 1
  · have := g3o_S4 W H (X - 1) Y hW hH (by lia) (by lia) (by lia); lia
  · have := g3o_S2 W H (X - 1) Y hW hH h1 (by lia) (by lia); lia
def g3o_2U (h1 : Y = H - 2) (h3 : 1 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y + 1) ↔ True := by
  have _ := ho
  have e0 := g3o_S2 W H X Y hW hH h1 h3 h4
  have := g3o_S3 W H X (Y + 1) hW hH (by lia) (by lia) h4; simp only [iff_true]; lia
def g3o_2D (h1 : Y = H - 2) (h3 : 1 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y - 1) ↔ False := by
  have _ := ho
  have e0 := g3o_S2 W H X Y hW hH h1 h3 h4
  have := g3o_S1e W H X (Y - 1) hW hH (by lia) (by lia) h3 (by lia) (by lia)
  have := g3o_fB W H (Y - 1) (by lia); simp only [iff_false]; lia

def g3o_c2 (h1 : Y = H - 2) (h3 : 1 ≤ X) (h4 : X ≤ W - 3) : g3o_Concl W H X Y := by
  have _ := ho
  have hN := g3o_Nv W H X Y _ _ _ _ (g3o_2R W H X Y hW hH ho h1 h3 h4) (g3o_2L W H X Y hW hH ho h1 h3 h4)
    (g3o_2U W H X Y hW hH ho h1 h3 h4) (g3o_2D W H X Y hW hH ho h1 h3 h4)
  have e0 := g3o_S2 W H X Y hW hH h1 h3 h4
  have hB := g3o_B0 W H hW hH
  by_cases hx : X = 1
  · exact g3o_mk3 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hx, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd])
      (Or.inr (Or.inr (Or.inl ⟨h1, hx⟩)))
  · exact g3o_mk2 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hx, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd]) (by clear hN; unfold g3o_Three; rintro (h|h|h|h|h|h|h|h|h) <;> lia)

-- S3: row H-1, 0 ≤ X ≤ W-3, westward
def g3o_3R (h1 : Y = H - 1) (h3 : 0 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y < g3o_Tb W H (X + 1) Y ↔ X = W - 3 := by
  have _ := ho
  have e0 := g3o_S3 W H X Y hW hH h1 h3 h4
  by_cases h : X ≤ W - 4
  · have := g3o_S3 W H (X + 1) Y hW hH h1 (by lia) (by lia); lia
  · have := g3o_S7 W H (X + 1) Y hW hH (by lia) h1; lia
def g3o_3L (h1 : Y = H - 1) (h3 : 0 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y < g3o_Tb W H (X - 1) Y ↔ True := by
  have _ := ho
  have e0 := g3o_S3 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : X = 0
  · have := g3o_out W H (X - 1) Y hW hH (by lia); lia
  · have := g3o_S3 W H (X - 1) Y hW hH h1 (by lia) (by lia); lia
def g3o_3U (h1 : Y = H - 1) (h3 : 0 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y + 1) ↔ True := by
  have _ := ho
  have e0 := g3o_S3 W H X Y hW hH h1 h3 h4
  have := g3o_out W H X (Y + 1) hW hH (by lia); simp only [iff_true]; lia
def g3o_3D (h1 : Y = H - 1) (h3 : 0 ≤ X) (h4 : X ≤ W - 3) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y - 1) ↔ X = 0 := by
  have _ := ho
  have e0 := g3o_S3 W H X Y hW hH h1 h3 h4
  by_cases h : X = 0
  · have := g3o_S4 W H X (Y - 1) hW hH h (by lia) (by lia); lia
  · have := g3o_S2 W H X (Y - 1) hW hH (by lia) (by lia) h4; lia

def g3o_c3 (h1 : Y = H - 1) (h3 : 0 ≤ X) (h4 : X ≤ W - 3) : g3o_Concl W H X Y := by
  have _ := ho
  have hN := g3o_Nv W H X Y _ _ _ _ (g3o_3R W H X Y hW hH ho h1 h3 h4) (g3o_3L W H X Y hW hH ho h1 h3 h4)
    (g3o_3U W H X Y hW hH ho h1 h3 h4) (g3o_3D W H X Y hW hH ho h1 h3 h4)
  have e0 := g3o_S3 W H X Y hW hH h1 h3 h4
  have hB := g3o_B0 W H hW hH
  by_cases hx : X = W - 3
  · have hx' : ¬ X = 0 := by lia
    exact g3o_mk3 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; split_ifs <;> lia)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hx⟩))))
  · by_cases hx' : X = 0
    · exact g3o_mk3 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; split_ifs <;> lia)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx', h1⟩)))))
    · exact g3o_mk2 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; split_ifs <;> lia) (by clear hN; unfold g3o_Three; rintro (h|h|h|h|h|h|h|h|h) <;> lia)

-- S4: column 0, 0 ≤ Y ≤ H-2, downward
def g3o_4R (h1 : X = 0) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3o_Tb W H X Y < g3o_Tb W H (X + 1) Y ↔ Y = 0 := by
  have _ := ho
  have e0 := g3o_S4 W H X Y hW hH h1 h3 h4
  have hB := g3o_B0 W H hW hH
  by_cases h : Y = 0
  · have := g3o_S5 W H (X + 1) Y hW hH h (by lia) (by lia); lia
  · by_cases h' : Y = H - 2
    · have := g3o_S2 W H (X + 1) Y hW hH h' (by lia) (by lia); lia
    · have := g3o_fb W H Y hW hH (by lia) (by lia)
      rcases Int.emod_two_eq_zero_or_one Y with hp | hp
      · have := g3o_S1e W H (X + 1) Y hW hH (by lia) (by lia) (by lia) (by lia) hp; lia
      · have := g3o_S1o W H (X + 1) Y hW hH (by lia) (by lia) (by lia) (by lia) hp; lia
def g3o_4L (h1 : X = 0) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3o_Tb W H X Y < g3o_Tb W H (X - 1) Y ↔ True := by
  have _ := ho
  have e0 := g3o_S4 W H X Y hW hH h1 h3 h4
  have := g3o_out W H (X - 1) Y hW hH (by lia); simp only [iff_true]; lia
def g3o_4U (h1 : X = 0) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y + 1) ↔ False := by
  have _ := ho
  have e0 := g3o_S4 W H X Y hW hH h1 h3 h4
  simp only [iff_false]
  by_cases h : Y = H - 2
  · have := g3o_S3 W H X (Y + 1) hW hH (by lia) (by lia) (by lia); lia
  · have := g3o_S4 W H X (Y + 1) hW hH h1 (by lia) (by lia); lia
def g3o_4D (h1 : X = 0) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y - 1) ↔ True := by
  have _ := ho
  have e0 := g3o_S4 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : Y = 0
  · have := g3o_out W H X (Y - 1) hW hH (by lia); lia
  · have := g3o_S4 W H X (Y - 1) hW hH h1 (by lia) (by lia); lia

def g3o_c4 (h1 : X = 0) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) : g3o_Concl W H X Y := by
  have _ := ho
  have hN := g3o_Nv W H X Y _ _ _ _ (g3o_4R W H X Y hW hH ho h1 h3 h4) (g3o_4L W H X Y hW hH ho h1 h3 h4)
    (g3o_4U W H X Y hW hH ho h1 h3 h4) (g3o_4D W H X Y hW hH ho h1 h3 h4)
  have e0 := g3o_S4 W H X Y hW hH h1 h3 h4
  have hB := g3o_B0 W H hW hH
  by_cases hy : Y = 0
  · exact g3o_mk3 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hy, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hy⟩))))))
  · exact g3o_mk2 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hy, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd]) (by clear hN; unfold g3o_Three; rintro (h|h|h|h|h|h|h|h|h) <;> lia)

-- S5: row 0, 1 ≤ X ≤ W-1, eastward
def g3o_5R (h1 : Y = 0) (h3 : 1 ≤ X) (h4 : X ≤ W - 1) :
    g3o_Tb W H X Y < g3o_Tb W H (X + 1) Y ↔ True := by
  have _ := ho
  have e0 := g3o_S5 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : X = W - 1
  · have := g3o_out W H (X + 1) Y hW hH (by lia); lia
  · have := g3o_S5 W H (X + 1) Y hW hH h1 (by lia) (by lia); lia
def g3o_5L (h1 : Y = 0) (h3 : 1 ≤ X) (h4 : X ≤ W - 1) :
    g3o_Tb W H X Y < g3o_Tb W H (X - 1) Y ↔ False := by
  have _ := ho
  have e0 := g3o_S5 W H X Y hW hH h1 h3 h4
  simp only [iff_false]
  by_cases h : X = 1
  · have := g3o_S4 W H (X - 1) Y hW hH (by lia) (by lia) (by lia); lia
  · have := g3o_S5 W H (X - 1) Y hW hH h1 (by lia) (by lia); lia
def g3o_5U (h1 : Y = 0) (h3 : 1 ≤ X) (h4 : X ≤ W - 1) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y + 1) ↔ X = W - 1 := by
  have _ := ho
  have e0 := g3o_S5 W H X Y hW hH h1 h3 h4
  by_cases h : X = W - 1
  · have := g3o_S6 W H X (Y + 1) hW hH h (by lia) (by lia); lia
  · have := g3o_S1o W H X (Y + 1) hW hH (by lia) (by lia) h3 (by lia) (by lia)
    have := g3o_fb W H (Y + 1) hW hH (by lia) (by lia); lia
def g3o_5D (h1 : Y = 0) (h3 : 1 ≤ X) (h4 : X ≤ W - 1) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y - 1) ↔ True := by
  have _ := ho
  have e0 := g3o_S5 W H X Y hW hH h1 h3 h4
  have := g3o_out W H X (Y - 1) hW hH (by lia); simp only [iff_true]; lia

def g3o_c5 (h1 : Y = 0) (h3 : 1 ≤ X) (h4 : X ≤ W - 1) : g3o_Concl W H X Y := by
  have _ := ho
  have hN := g3o_Nv W H X Y _ _ _ _ (g3o_5R W H X Y hW hH ho h1 h3 h4) (g3o_5L W H X Y hW hH ho h1 h3 h4)
    (g3o_5U W H X Y hW hH ho h1 h3 h4) (g3o_5D W H X Y hW hH ho h1 h3 h4)
  have e0 := g3o_S5 W H X Y hW hH h1 h3 h4
  have hB := g3o_B0 W H hW hH
  by_cases hx : X = W - 1
  · exact g3o_mk3 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hx, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, h1⟩)))))))
  · exact g3o_mk2 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hx, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd]) (by clear hN; unfold g3o_Three; rintro (h|h|h|h|h|h|h|h|h) <;> lia)

-- S6: column W-1, 1 ≤ Y ≤ H-1, upward
def g3o_6R (h1 : X = W - 1) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3o_Tb W H X Y < g3o_Tb W H (X + 1) Y ↔ True := by
  have _ := ho
  have e0 := g3o_S6 W H X Y hW hH h1 h3 h4
  have := g3o_out W H (X + 1) Y hW hH (by lia); simp only [iff_true]; lia
def g3o_6L (h1 : X = W - 1) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3o_Tb W H X Y < g3o_Tb W H (X - 1) Y ↔ H - 2 ≤ Y := by
  have _ := ho
  have e0 := g3o_S6 W H X Y hW hH h1 h3 h4
  have hB := g3o_B0 W H hW hH
  by_cases h : Y = H - 2
  · have := g3o_S8 W H (X - 1) Y hW hH (by lia) h; lia
  · by_cases h' : Y = H - 1
    · have := g3o_S7 W H (X - 1) Y hW hH (by lia) h'; lia
    · have := g3o_fb W H Y hW hH (by lia) (by lia)
      rcases Int.emod_two_eq_zero_or_one Y with hp | hp
      · have := g3o_S1e W H (X - 1) Y hW hH (by lia) (by lia) (by lia) (by lia) hp; lia
      · have := g3o_S1o W H (X - 1) Y hW hH (by lia) (by lia) (by lia) (by lia) hp; lia
def g3o_6U (h1 : X = W - 1) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y + 1) ↔ True := by
  have _ := ho
  have e0 := g3o_S6 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : Y = H - 1
  · have := g3o_out W H X (Y + 1) hW hH (by lia); lia
  · have := g3o_S6 W H X (Y + 1) hW hH h1 (by lia) (by lia); lia
def g3o_6D (h1 : X = W - 1) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3o_Tb W H X Y < g3o_Tb W H X (Y - 1) ↔ False := by
  have _ := ho
  have e0 := g3o_S6 W H X Y hW hH h1 h3 h4
  simp only [iff_false]
  by_cases h : Y = 1
  · have := g3o_S5 W H X (Y - 1) hW hH (by lia) (by lia) (by lia); lia
  · have := g3o_S6 W H X (Y - 1) hW hH h1 (by lia) (by lia); lia

def g3o_c6 (h1 : X = W - 1) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) : g3o_Concl W H X Y := by
  have _ := ho
  have hN := g3o_Nv W H X Y _ _ _ _ (g3o_6R W H X Y hW hH ho h1 h3 h4) (g3o_6L W H X Y hW hH ho h1 h3 h4)
    (g3o_6U W H X Y hW hH ho h1 h3 h4) (g3o_6D W H X Y hW hH ho h1 h3 h4)
  have e0 := g3o_S6 W H X Y hW hH h1 h3 h4
  have hB := g3o_B0 W H hW hH
  by_cases hy : H - 2 ≤ Y
  · refine g3o_mk3 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hy, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd]) ?_
    by_cases hy' : Y = H - 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hy'⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by lia⟩)))))))
  · exact g3o_mk2 W H X Y (by clear hN; lia) (by clear hN; lia) (by rw [hN]; simp only [hy, eq_self_iff_true, ↓reduceIte, Nat.reduceAdd]) (by clear hN; unfold g3o_Three; rintro (h|h|h|h|h|h|h|h|h) <;> lia)

def g3o_c7 (h1 : X = W - 2) (h3 : Y = H - 1) : g3o_Concl W H X Y := by
  have _ := ho
  have nt : ¬ g3o_Three W H X Y := by unfold g3o_Three; rintro (h|h|h|h|h|h|h|h|h) <;> lia
  have e0 := g3o_S7 W H X Y hW hH h1 h3
  have R := g3o_S6 W H (X + 1) Y hW hH (by lia) (by lia) (by lia)
  have L := g3o_S3 W H (X - 1) Y hW hH h3 (by lia) (by lia)
  have U := g3o_out W H X (Y + 1) hW hH (by lia)
  have D := g3o_S8 W H X (Y - 1) hW hH h1 (by lia)
  have hB := g3o_B0 W H hW hH
  refine g3o_mk2 W H X Y (by lia) (by lia) ?_ nt
  unfold g3o_N
  rw [if_neg (by lia), if_neg (by lia), if_pos (by lia), if_pos (by lia)]

def g3o_c8 (h1 : X = W - 2) (h3 : Y = H - 2) : g3o_Concl W H X Y := by
  have _ := ho
  have e0 := g3o_S8 W H X Y hW hH h1 h3
  have R := g3o_S6 W H (X + 1) Y hW hH (by lia) (by lia) (by lia)
  have L := g3o_S2 W H (X - 1) Y hW hH h3 (by lia) (by lia)
  have U := g3o_S7 W H X (Y + 1) hW hH h1 (by lia)
  have D := g3o_S1e W H X (Y - 1) hW hH (by lia) (by lia) (by lia) (by lia) (by lia)
  have fB := g3o_fB W H (Y - 1) (by lia)
  have hB := g3o_B0 W H hW hH
  refine Or.inr (Or.inl ⟨e0, ?_⟩)
  unfold g3o_N
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia)]

def g3o_cell (h0 : 0 ≤ X) (h1 : X ≤ W - 1) (h2 : 0 ≤ Y) (h3 : Y ≤ H - 1) : g3o_Concl W H X Y := by
  have _ := ho
  by_cases s1 : 1 ≤ Y ∧ Y ≤ H - 3 ∧ 1 ≤ X ∧ X ≤ W - 2
  · rcases Int.emod_two_eq_zero_or_one Y with hp | hp
    · exact g3o_c1e W H X Y hW hH ho s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 hp
    · exact g3o_c1o W H X Y hW hH ho s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 hp
  by_cases s2 : Y = H - 2 ∧ 1 ≤ X ∧ X ≤ W - 3
  · exact g3o_c2 W H X Y hW hH ho s2.1 s2.2.1 s2.2.2
  by_cases s3 : Y = H - 1 ∧ X ≤ W - 3
  · exact g3o_c3 W H X Y hW hH ho s3.1 h0 s3.2
  by_cases s4 : X = 0
  · exact g3o_c4 W H X Y hW hH ho s4 h2 (by lia)
  by_cases s5 : Y = 0
  · exact g3o_c5 W H X Y hW hH ho s5 (by lia) h1
  by_cases s6 : X = W - 1
  · exact g3o_c6 W H X Y hW hH ho s6 (by lia) h3
  by_cases s7 : Y = H - 1
  · exact g3o_c7 W H X Y hW hH ho (by lia) s7
  · exact g3o_c8 W H X Y hW hH ho (by lia) (by lia)

end

section
variable (W H X Y : ℤ) (hW : 4 ≤ W) (hH : 5 ≤ H) (ho : H % 2 = 1)
include hW hH ho

def g3o_step (h0 : 0 ≤ X) (h1 : X ≤ W - 1) (h2 : 0 ≤ Y) (h3 : Y ≤ H - 1)
    (hlt : g3o_Tb W H X Y < g3o_B W H + 3 * W + 2 * H - 7) :
    (((g3o_Nb W H X Y).1 = X + 1 ∧ (g3o_Nb W H X Y).2 = Y) ∨ ((g3o_Nb W H X Y).1 = X - 1 ∧ (g3o_Nb W H X Y).2 = Y) ∨
      ((g3o_Nb W H X Y).1 = X ∧ (g3o_Nb W H X Y).2 = Y + 1) ∨ ((g3o_Nb W H X Y).1 = X ∧ (g3o_Nb W H X Y).2 = Y - 1)) ∧
    g3o_Tb W H (g3o_Nb W H X Y).1 (g3o_Nb W H X Y).2 = g3o_Tb W H X Y + 1 := by
  have _ := ho
  unfold g3o_Nb
  by_cases c1 : 1 ≤ Y ∧ Y ≤ H - 3 ∧ 1 ≤ X ∧ X ≤ W - 2
  · rw [if_pos c1]
    by_cases hp : Y % 2 = 1
    · rw [if_pos hp]
      by_cases hx : X < W - 2
      · rw [if_pos hx]
        refine ⟨by lia, ?_⟩
        rw [g3o_S1o W H X Y hW hH c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 hp,
          g3o_S1o W H (X + 1) Y hW hH c1.1 c1.2.1 (by lia) (by lia) hp]
        ring
      · rw [if_neg hx]
        refine ⟨by lia, ?_⟩
        rw [g3o_S1o W H X Y hW hH c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 hp,
          g3o_S1e W H X (Y + 1) hW hH (by lia) (by lia) (by lia) (by lia) (by lia), g3o_fs]; lia
    · rw [if_neg hp]
      by_cases hx : 1 < X
      · rw [if_pos hx]
        refine ⟨by lia, ?_⟩
        rw [g3o_S1e W H X Y hW hH c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 (by lia),
          g3o_S1e W H (X - 1) Y hW hH c1.1 c1.2.1 (by lia) (by lia) (by lia)]
        ring
      · rw [if_neg hx]
        refine ⟨by lia, ?_⟩
        rw [g3o_S1e W H X Y hW hH c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 (by lia)]
        by_cases hy : Y = H - 3
        · rw [g3o_S2 W H X (Y + 1) hW hH (by lia) (by lia) (by lia)]
          have := g3o_fB W H Y hy; lia
        · rw [g3o_S1o W H X (Y + 1) hW hH (by lia) (by lia) (by lia) (by lia) (by lia), g3o_fs]; lia
  rw [if_neg c1]
  by_cases c2 : Y = H - 2 ∧ 1 ≤ X ∧ X ≤ W - 3
  · rw [if_pos c2]
    by_cases hx : X < W - 3
    · rw [if_pos hx]
      refine ⟨by lia, ?_⟩
      rw [g3o_S2 W H X Y hW hH c2.1 c2.2.1 c2.2.2, g3o_S2 W H (X + 1) Y hW hH c2.1 (by lia) (by lia)]; ring
    · rw [if_neg hx]
      refine ⟨by lia, ?_⟩
      rw [g3o_S2 W H X Y hW hH c2.1 c2.2.1 c2.2.2, g3o_S3 W H (W - 3) (H - 1) hW hH rfl (by lia) le_rfl]; lia
  rw [if_neg c2]
  by_cases c3 : Y = H - 1 ∧ X ≤ W - 3
  · rw [if_pos c3]
    by_cases hx : 0 < X
    · rw [if_pos hx]
      refine ⟨by lia, ?_⟩
      rw [g3o_S3 W H X Y hW hH c3.1 h0 c3.2, g3o_S3 W H (X - 1) Y hW hH c3.1 (by lia) (by lia)]; ring
    · rw [if_neg hx]
      refine ⟨by lia, ?_⟩
      rw [g3o_S3 W H X Y hW hH c3.1 h0 c3.2, g3o_S4 W H 0 (H - 2) hW hH rfl (by lia) le_rfl]; lia
  rw [if_neg c3]
  by_cases c4 : X = 0
  · rw [if_pos c4]
    by_cases hy : 0 < Y
    · rw [if_pos hy]
      refine ⟨by lia, ?_⟩
      rw [g3o_S4 W H X Y hW hH c4 h2 (by lia), g3o_S4 W H 0 (Y - 1) hW hH rfl (by lia) (by lia)]; ring
    · rw [if_neg hy]
      refine ⟨by lia, ?_⟩
      rw [g3o_S4 W H X Y hW hH c4 h2 (by lia), g3o_S5 W H 1 0 hW hH rfl le_rfl (by lia)]; lia
  rw [if_neg c4]
  by_cases c5 : Y = 0
  · rw [if_pos c5]
    by_cases hx : X < W - 1
    · rw [if_pos hx]
      refine ⟨by lia, ?_⟩
      rw [g3o_S5 W H X Y hW hH c5 (by lia) h1, g3o_S5 W H (X + 1) 0 hW hH rfl (by lia) (by lia)]; ring
    · rw [if_neg hx]
      refine ⟨by lia, ?_⟩
      rw [g3o_S5 W H X Y hW hH c5 (by lia) h1, g3o_S6 W H (W - 1) 1 hW hH rfl le_rfl (by lia)]; lia
  rw [if_neg c5]
  by_cases c6 : X = W - 1
  · rw [if_pos c6]
    by_cases hy : Y < H - 1
    · rw [if_pos hy]
      refine ⟨by lia, ?_⟩
      rw [g3o_S6 W H X Y hW hH c6 (by lia) h3, g3o_S6 W H (W - 1) (Y + 1) hW hH rfl (by lia) (by lia)]; ring
    · rw [if_neg hy]
      refine ⟨by lia, ?_⟩
      rw [g3o_S6 W H X Y hW hH c6 (by lia) h3, g3o_S7 W H (W - 2) (H - 1) hW hH rfl rfl]; lia
  rw [if_neg c6]
  by_cases hy : Y = H - 1
  · refine ⟨by lia, ?_⟩
    rw [g3o_S7 W H X Y hW hH (by lia) hy, g3o_S8 W H (W - 2) (H - 2) hW hH rfl rfl]; ring
  · rw [g3o_S8 W H X Y hW hH (by lia) (by lia)] at hlt; lia

end

def g3o_nbN (W H : ℤ) (hW : 4 ≤ W) (hH : 5 ≤ H) (c : ℤ × ℤ) :
    nb4 (g3o_T W H) c = g3o_N W H (c.1 + 1) (c.2 + 1) := by
  unfold nb4 g3o_T g3o_N
  dsimp only
  rw [show c.1 - 1 + 1 = c.1 + 1 - 1 by ring, show c.2 - 1 + 1 = c.2 + 1 - 1 by ring]
  simp only [g3o_tl _ _ (g3o_nn W H _ _ hW hH)]

noncomputable def g3o_Th (W H : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 1 (W - 3)).image (fun x => (x, (0 : ℤ))) ∪
    (Finset.Icc 1 (H - 3)).image (fun y => (if y % 2 = 0 then (0 : ℤ) else W - 3, y))) ∪
  [(W - 4, H - 2), (-1, H - 2), (-1, -1), (W - 2, -1), (W - 2, H - 3), (W - 2, H - 2)].toFinset

def g3o_thm (W H : ℤ) (hH : 5 ≤ H) (ho : H % 2 = 1) (c : ℤ × ℤ) (h : g3o_Three W H (c.1 + 1) (c.2 + 1)) :
    c ∈ g3o_Th W H := by
  unfold g3o_Three at h
  unfold g3o_Th
  rcases h with h|h|h|h|h|h|h|h|h
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c.1, ?_, ?_⟩))
    · rw [Finset.mem_Icc]; lia
    · exact Prod.ext rfl (by lia)
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c.2, ?_, ?_⟩))
    · rw [Finset.mem_Icc]; lia
    · rcases h.2.2 with h' | h'
      · rw [if_pos (by lia)]; exact Prod.ext (by lia) rfl
      · rw [if_neg (by lia)]; exact Prod.ext (by lia) rfl
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c.2, ?_, ?_⟩))
    · rw [Finset.mem_Icc]; lia
    · rw [if_pos (by lia)]; exact Prod.ext (by lia) rfl
  · have : c = (W - 4, H - 2) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (-1, H - 2) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (-1, -1) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (W - 2, -1) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (W - 2, H - 3) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (W - 2, H - 2) := Prod.ext (by lia) (by lia)
    rw [this]; simp

def g3o_thc (W H : ℤ) (hW : 4 ≤ W) (hH : 5 ≤ H) : ((g3o_Th W H).card : ℤ) ≤ W + H := by
  unfold g3o_Th
  have a1 := Finset.card_union_le ((Finset.Icc 1 (W - 3)).image (fun x => (x, (0 : ℤ))) ∪
    (Finset.Icc 1 (H - 3)).image (fun y => (if y % 2 = 0 then (0 : ℤ) else W - 3, y)))
    [(W - 4, H - 2), (-1, H - 2), (-1, -1), (W - 2, -1), (W - 2, H - 3), (W - 2, H - 2)].toFinset
  have a2 := Finset.card_union_le ((Finset.Icc 1 (W - 3)).image (fun x => (x, (0 : ℤ))))
    ((Finset.Icc 1 (H - 3)).image (fun y => (if y % 2 = 0 then (0 : ℤ) else W - 3, y)))
  have a3 := Finset.card_image_le (s := Finset.Icc 1 (W - 3)) (f := fun x => (x, (0 : ℤ)))
  have a4 := Finset.card_image_le (s := Finset.Icc 1 (H - 3))
    (f := fun y => (if y % 2 = 0 then (0 : ℤ) else W - 3, y))
  have a5 := List.toFinset_card_le
    [(W - 4, H - 2), (-1, H - 2), (-1, -1), (W - 2, -1), (W - 2, H - 3), (W - 2, H - 2)]
  rw [Int.card_Icc] at a3 a4
  simp only [List.length_cons, List.length_nil] at a5
  lia

def g3o_th (W H X Y : ℤ) (h : g3o_Concl W H X Y) (h1 : 1 ≤ g3o_Tb W H X Y)
    (h3 : g3o_N W H X Y = 3) : g3o_Three W H X Y := by
  rcases h with h | h | h
  · lia
  · lia
  · rcases h.2.2 with h' | h'
    · lia
    · exact h'.2

def g3ocert (w h : ℕ) (hw : 4 ≤ w) (hh : 5 ≤ h) (ho : h % 2 = 1) : ∃ (T : ℤ × ℤ → ℕ) (nx : ℤ × ℤ → ℤ × ℤ) (Th S : Finset (ℤ × ℤ)), IsCert3 (w * h - 1) (w + h) T nx Th S := by
  have hW : 4 ≤ (w : ℤ) := by exact_mod_cast hw
  have hH : 5 ≤ (h : ℤ) := by exact_mod_cast hh
  have hoH : (h : ℤ) % 2 = 1 := by lia
  generalize hWd : (w : ℤ) = W at hW
  generalize hHd : (h : ℤ) = H at hH hoH
  have hn : ((w * h - 1 : ℕ) : ℤ) = g3o_B W H + 3 * W + 2 * H - 7 := by
    have : 1 ≤ w * h := Nat.one_le_iff_ne_zero.mpr (by positivity)
    push_cast [this]; rw [hWd, hHd]; unfold g3o_B g3o_f; ring
  have hB := g3o_B0 W H hW hH
  have box : ∀ c : ℤ × ℤ, g3o_Tb W H (c.1 + 1) (c.2 + 1) ≤ g3o_B W H + 3 * W + 2 * H - 7 →
      0 ≤ c.1 + 1 ∧ c.1 + 1 ≤ W - 1 ∧ 0 ≤ c.2 + 1 ∧ c.2 + 1 ≤ H - 1 := by
    intro c hc
    by_contra hh
    have hd : c.1 + 1 < 0 ∨ W - 1 < c.1 + 1 ∨ c.2 + 1 < 0 ∨ H - 1 < c.2 + 1 := by lia
    rw [g3o_out W H _ _ hW hH hd] at hc; lia
  have tT : ∀ c, (g3o_T W H c : ℤ) = g3o_Tb W H (c.1 + 1) (c.2 + 1) := by
    intro c; unfold g3o_T; have := g3o_nn W H (c.1 + 1) (c.2 + 1) hW hH; lia
  refine ⟨g3o_T W H, g3o_nx W H, g3o_Th W H, (Finset.Icc (-1) (W - 2)) ×ˢ (Finset.Icc (-1) (H - 2)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold g3o_T; dsimp only
    rw [show (0 : ℤ) + 1 = 1 by norm_num, g3o_S1o W H 1 1 hW hH le_rfl (by lia) le_rfl (by lia) (by norm_num),
      g3o_f1]; rfl
  · have : g3o_Nb W H 1 1 = (2, 1) := by
      unfold g3o_Nb; rw [if_pos (by lia), if_pos (by norm_num), if_pos (by lia)]; norm_num
    unfold g3o_nx; rw [show (0 : ℤ) + 1 = 1 by norm_num, this]; norm_num
  · intro c hc
    have hc' : g3o_Tb W H (c.1 + 1) (c.2 + 1) < g3o_B W H + 3 * W + 2 * H - 7 := by
      have := tT c; lia
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    obtain ⟨hst, hv⟩ := g3o_step W H (c.1 + 1) (c.2 + 1) hW hH hoH b0 b1 b2 b3 hc'
    refine ⟨?_, ?_⟩
    · unfold g3o_nx neighbors
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      lia
    · unfold g3o_nx
      have e1 := tT ((g3o_Nb W H (c.1 + 1) (c.2 + 1)).1 - 1, (g3o_Nb W H (c.1 + 1) (c.2 + 1)).2 - 1)
      have e2 := tT c
      dsimp only at e1
      rw [sub_add_cancel, sub_add_cancel, hv] at e1
      lia
  · intro c hc
    have e1 := tT c
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    simp only [Finset.mem_product, Finset.mem_Icc]
    lia
  · rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have e1 : (W - 2 + 1 - -1).toNat = w := by lia
    have e2 : (H - 2 + 1 - -1).toNat = h := by lia
    rw [e1, e2]; lia
  · intro c h1 h2
    have e1 := tT c
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    rw [g3o_nbN W H hW hH]
    rcases g3o_cell W H _ _ hW hH hoH b0 b1 b2 b3 with h | h | h
    · lia
    · lia
    · rcases h.2.2 with h' | h'
      · exact Or.inl h'.1
      · exact Or.inr h'.1
  · intro c h1
    have e1 := tT c
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    rw [g3o_nbN W H hW hH]
    rcases g3o_cell W H _ _ hW hH hoH b0 b1 b2 b3 with h | h | h
    · lia
    · exact h.2
    · lia
  · intro c h1 h2 h3
    have e1 := tT c
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    rw [g3o_nbN W H hW hH] at h3
    exact g3o_thm W H hH hoH c (g3o_th W H _ _ (g3o_cell W H _ _ hW hH hoH b0 b1 b2 b3) (by lia) h3)
  · have := g3o_thc W H hW hH
    lia









noncomputable def g3_f (W H Y : ℤ) : ℤ := (Y - 1) * (W - 2)

noncomputable def g3_B (W H : ℤ) : ℤ := g3_f W H (H - 2)

noncomputable def g3_Tb (W H X Y : ℤ) : ℤ :=
  if X < 0 ∨ W - 1 < X ∨ Y < 0 ∨ H - 1 < Y then g3_B W H + 3 * W + 2 * H - 6
  else if 1 ≤ Y ∧ Y ≤ H - 3 ∧ 1 ≤ X ∧ X ≤ W - 2 then
    g3_f W H Y + (if Y % 2 = 1 then X - 1 else W - 2 - X)
  else if Y = H - 2 ∧ 2 ≤ X ∧ X ≤ W - 2 then g3_B W H + (W - 2 - X)
  else if Y = H - 1 ∧ 2 ≤ X then g3_B W H + (W - 3) + (X - 2)
  else if X = W - 1 then g3_B W H + (2 * W - 5) + (H - 2 - Y)
  else if Y = 0 then g3_B W H + (2 * W + H - 6) + (W - 2 - X)
  else if X = 0 then g3_B W H + (3 * W + H - 7) + (Y - 1)
  else if Y = H - 1 then g3_B W H + 3 * W + 2 * H - 8
  else g3_B W H + 3 * W + 2 * H - 7

/-- successor of box cell -/
noncomputable def g3_Nb (W H X Y : ℤ) : ℤ × ℤ :=
  if 1 ≤ Y ∧ Y ≤ H - 3 ∧ 1 ≤ X ∧ X ≤ W - 2 then
    (if Y % 2 = 1 then (if X < W - 2 then (X + 1, Y) else (X, Y + 1))
     else (if 1 < X then (X - 1, Y) else (X, Y + 1)))
  else if Y = H - 2 ∧ 2 ≤ X ∧ X ≤ W - 2 then (if 2 < X then (X - 1, Y) else (2, H - 1))
  else if Y = H - 1 ∧ 2 ≤ X then (if X < W - 1 then (X + 1, Y) else (W - 1, H - 2))
  else if X = W - 1 then (if 0 < Y then (X, Y - 1) else (W - 2, 0))
  else if Y = 0 then (if 0 < X then (X - 1, 0) else (0, 1))
  else if X = 0 then (if Y < H - 1 then (0, Y + 1) else (1, H - 1))
  else (1, H - 2)

noncomputable def g3_T (W H : ℤ) (c : ℤ × ℤ) : ℕ := (g3_Tb W H (c.1 + 1) (c.2 + 1)).toNat

noncomputable def g3_nx (W H : ℤ) (c : ℤ × ℤ) : ℤ × ℤ :=
  ((g3_Nb W H (c.1 + 1) (c.2 + 1)).1 - 1, (g3_Nb W H (c.1 + 1) (c.2 + 1)).2 - 1)

def g3_Three (W H X Y : ℤ) : Prop :=
  (Y = 1 ∧ 2 ≤ X ∧ X ≤ W - 2) ∨ (2 ≤ Y ∧ Y ≤ H - 3 ∧ ((Y % 2 = 1 ∧ X = 1) ∨ (Y % 2 = 0 ∧ X = W - 2))) ∨
  (Y = H - 2 ∧ X = W - 2) ∨ (Y = H - 1 ∧ X = 2) ∨ (X = W - 1 ∧ Y = H - 1) ∨ (X = W - 1 ∧ Y = 0) ∨
  (X = 0 ∧ Y = 0) ∨ (X = 0 ∧ Y = H - 2) ∨ (X = 0 ∧ Y = H - 1)

def g3_fs (W H Y : ℤ) : g3_f W H (Y + 1) = g3_f W H Y + (W - 2) := by unfold g3_f; ring
def g3_fp (W H Y : ℤ) : g3_f W H (Y - 1) = g3_f W H Y - (W - 2) := by unfold g3_f; ring
def g3_fb (W H Y : ℤ) (hW : 4 ≤ W) (hH : 4 ≤ H) (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) :
    0 ≤ g3_f W H Y ∧ g3_f W H Y + (W - 2) ≤ g3_B W H := by
  unfold g3_B g3_f; constructor <;> nlinarith
def g3_fm (W H Y Y' : ℤ) (hW : 4 ≤ W) (hH : 4 ≤ H) (h : Y < Y') : g3_f W H Y + (W - 2) ≤ g3_f W H Y' := by
  unfold g3_f; nlinarith
def g3_B0 (W H : ℤ) (hW : 4 ≤ W) (hH : 4 ≤ H) : 2 ≤ g3_B W H := by unfold g3_B g3_f; nlinarith

section
variable (W H X Y : ℤ) (hW : 4 ≤ W) (hH : 4 ≤ H)
include hW hH

theorem g3_out (h : X < 0 ∨ W - 1 < X ∨ Y < 0 ∨ H - 1 < Y) : g3_Tb W H X Y = g3_B W H + 3 * W + 2 * H - 6 := by
  unfold g3_Tb; rw [if_pos h]
theorem g3_S1o (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3_Tb W H X Y = g3_f W H Y + (X - 1) := by
  unfold g3_Tb; rw [if_neg (by lia), if_pos ⟨h1, h2, h3, h4⟩, if_pos hp]
theorem g3_S1e (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3_Tb W H X Y = g3_f W H Y + (W - 2 - X) := by
  unfold g3_Tb; rw [if_neg (by lia), if_pos ⟨h1, h2, h3, h4⟩, if_neg (by lia)]
theorem g3_S2 (h1 : Y = H - 2) (h3 : 2 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y = g3_B W H + (W - 2 - X) := by
  unfold g3_Tb; rw [if_neg (by lia), if_neg (by lia), if_pos ⟨h1, h3, h4⟩]
theorem g3_S3 (h1 : Y = H - 1) (h3 : 2 ≤ X) (h4 : X ≤ W - 1) :
    g3_Tb W H X Y = g3_B W H + (W - 3) + (X - 2) := by
  unfold g3_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos ⟨h1, h3⟩]
theorem g3_S4 (h1 : X = W - 1) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3_Tb W H X Y = g3_B W H + (2 * W - 5) + (H - 2 - Y) := by
  unfold g3_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos h1]
theorem g3_S5 (h1 : Y = 0) (h3 : 0 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y = g3_B W H + (2 * W + H - 6) + (W - 2 - X) := by
  unfold g3_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_pos h1]
theorem g3_S6 (h1 : X = 0) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3_Tb W H X Y = g3_B W H + (3 * W + H - 7) + (Y - 1) := by
  unfold g3_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_neg (by lia), if_pos h1]
theorem g3_S7 (h1 : X = 1) (h3 : Y = H - 1) : g3_Tb W H X Y = g3_B W H + 3 * W + 2 * H - 8 := by
  unfold g3_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos h3]
theorem g3_S8 (h1 : X = 1) (h3 : Y = H - 2) : g3_Tb W H X Y = g3_B W H + 3 * W + 2 * H - 7 := by
  unfold g3_Tb; rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia),
    if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia)]

end


def g3_f1 (W H : ℤ) : g3_f W H 1 = 0 := by unfold g3_f; ring

def g3_nn (W H X Y : ℤ) (hW : 4 ≤ W) (hH : 4 ≤ H) : 0 ≤ g3_Tb W H X Y := by
  have hB := g3_B0 W H hW hH
  unfold g3_Tb
  split_ifs with h1 h2 <;> try lia
  all_goals (have := (g3_fb W H Y hW hH h2.1 h2.2.1).1; lia)

def g3_tl (a b : ℤ) (ha : 0 ≤ a) : a.toNat < b.toNat ↔ a < b := by lia

noncomputable def g3_N (W H X Y : ℤ) : ℕ :=
  (if g3_Tb W H X Y < g3_Tb W H (X + 1) Y then 1 else 0) + (if g3_Tb W H X Y < g3_Tb W H (X - 1) Y then 1 else 0) +
  (if g3_Tb W H X Y < g3_Tb W H X (Y + 1) then 1 else 0) + (if g3_Tb W H X Y < g3_Tb W H X (Y - 1) then 1 else 0)

def g3_Concl (W H X Y : ℤ) : Prop :=
  g3_Tb W H X Y = 0 ∨ (g3_Tb W H X Y = g3_B W H + 3 * W + 2 * H - 7 ∧ g3_N W H X Y = 0) ∨
  (1 ≤ g3_Tb W H X Y ∧ g3_Tb W H X Y < g3_B W H + 3 * W + 2 * H - 7 ∧
    ((g3_N W H X Y = 2 ∧ ¬ g3_Three W H X Y) ∨ (g3_N W H X Y = 3 ∧ g3_Three W H X Y)))

def g3_mk2 (W H X Y : ℤ) (h1 : 1 ≤ g3_Tb W H X Y) (h2 : g3_Tb W H X Y < g3_B W H + 3 * W + 2 * H - 7)
    (hN : g3_N W H X Y = 2) (hT : ¬ g3_Three W H X Y) : g3_Concl W H X Y :=
  Or.inr (Or.inr ⟨h1, h2, Or.inl ⟨hN, hT⟩⟩)

def g3_mk3 (W H X Y : ℤ) (h1 : 1 ≤ g3_Tb W H X Y) (h2 : g3_Tb W H X Y < g3_B W H + 3 * W + 2 * H - 7)
    (hN : g3_N W H X Y = 3) (hT : g3_Three W H X Y) : g3_Concl W H X Y :=
  Or.inr (Or.inr ⟨h1, h2, Or.inr ⟨hN, hT⟩⟩)

def g3_Nv (W H X Y : ℤ) (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (ha : g3_Tb W H X Y < g3_Tb W H (X + 1) Y ↔ a) (hb : g3_Tb W H X Y < g3_Tb W H (X - 1) Y ↔ b)
    (hc : g3_Tb W H X Y < g3_Tb W H X (Y + 1) ↔ c) (hd : g3_Tb W H X Y < g3_Tb W H X (Y - 1) ↔ d) :
    g3_N W H X Y = (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) := by
  unfold g3_N
  by_cases h1 : a <;> by_cases h2 : b <;> by_cases h3 : c <;> by_cases h4 : d <;>
    simp only [h1, h2, h3, h4, ha, hb, hc, hd, if_true, if_false]

section
variable (W H X Y : ℤ) (hW : 4 ≤ W) (hH : 4 ≤ H) (he : H % 2 = 0)
include hW hH he

-- S1 odd row
def g3_1oR (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3_Tb W H X Y < g3_Tb W H (X + 1) Y ↔ True := by
  have e0 := g3_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3_fb W H Y hW hH h1 h2
  by_cases h : X ≤ W - 3
  · have := g3_S1o W H (X + 1) Y hW hH h1 h2 (by lia) (by lia) hp; simp only [iff_true]; lia
  · have := g3_S4 W H (X + 1) Y hW hH (by lia) (by lia) (by lia); simp only [iff_true]; lia
def g3_1oL (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3_Tb W H X Y < g3_Tb W H (X - 1) Y ↔ X = 1 := by
  have e0 := g3_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3_fb W H Y hW hH h1 h2
  by_cases h : X = 1
  · have := g3_S6 W H (X - 1) Y hW hH (by lia) h1 (by lia); lia
  · have := g3_S1o W H (X - 1) Y hW hH h1 h2 (by lia) (by lia) hp; lia
def g3_1oU (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3_Tb W H X Y < g3_Tb W H X (Y + 1) ↔ True := by
  have e0 := g3_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3_fb W H Y hW hH h1 h2
  simp only [iff_true]
  by_cases h : Y ≤ H - 4
  · have := g3_S1e W H X (Y + 1) hW hH (by lia) (by lia) h3 h4 (by lia)
    have := g3_fs W H Y; lia
  · by_cases hx : X = 1
    · have := g3_S8 W H X (Y + 1) hW hH hx (by lia); lia
    · have := g3_S2 W H X (Y + 1) hW hH (by lia) (by lia) h4; lia
def g3_1oD (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3_Tb W H X Y < g3_Tb W H X (Y - 1) ↔ Y = 1 := by
  have e0 := g3_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3_fb W H Y hW hH h1 h2
  by_cases h : Y = 1
  · have := g3_S5 W H X (Y - 1) hW hH (by lia) (by lia) h4; lia
  · have := g3_S1e W H X (Y - 1) hW hH (by lia) (by lia) h3 h4 (by lia)
    have := g3_fp W H Y; lia

def g3_c1o (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 1) :
    g3_Concl W H X Y := by
  have hN := g3_Nv W H X Y _ _ _ _ (g3_1oR W H X Y hW hH he h1 h2 h3 h4 hp) (g3_1oL W H X Y hW hH he h1 h2 h3 h4 hp)
    (g3_1oU W H X Y hW hH he h1 h2 h3 h4 hp) (g3_1oD W H X Y hW hH he h1 h2 h3 h4 hp)
  have e0 := g3_S1o W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3_fb W H Y hW hH h1 h2
  by_cases hy : Y = 1
  · have f0 : g3_f W H Y = 0 := by rw [hy]; exact g3_f1 W H
    by_cases hx : X = 1
    · left; lia
    · exact g3_mk3 W H X Y (by lia) (by lia) (by rw [hN]; simp [hx, hy]) (Or.inl ⟨hy, by lia, h4⟩)
  · have f2 : W - 2 ≤ g3_f W H Y := by have := g3_fm W H 1 Y hW hH (by lia); have := g3_f1 W H; lia
    by_cases hx : X = 1
    · exact g3_mk3 W H X Y (by lia) (by lia) (by rw [hN]; simp [hx, hy])
        (Or.inr (Or.inl ⟨by lia, h2, Or.inl ⟨hp, hx⟩⟩))
    · exact g3_mk2 W H X Y (by lia) (by lia) (by rw [hN]; simp [hx, hy])
        (by unfold g3_Three; clear hN e0 fb he; rintro (h|h|h|h|h|h|h|h|h) <;> lia)

def g3_nT (h0 : ¬ (Y = 1 ∧ 2 ≤ X ∧ X ≤ W - 2))
    (h1 : ¬ (2 ≤ Y ∧ Y ≤ H - 3 ∧ ((Y % 2 = 1 ∧ X = 1) ∨ (Y % 2 = 0 ∧ X = W - 2))))
    (h2 : ¬ (Y = H - 2 ∧ X = W - 2)) (h3 : ¬ (Y = H - 1 ∧ X = 2)) (h4 : ¬ (X = W - 1 ∧ Y = H - 1))
    (h5 : ¬ (X = W - 1 ∧ Y = 0)) (h6 : ¬ (X = 0 ∧ Y = 0)) (h7 : ¬ (X = 0 ∧ Y = H - 2))
    (h8 : ¬ (X = 0 ∧ Y = H - 1)) : ¬ g3_Three W H X Y := by
  unfold g3_Three
  rintro (h|h|h|h|h|h|h|h|h)
  exacts [h0 h, h1 h, h2 h, h3 h, h4 h, h5 h, h6 h, h7 h, h8 h]

def g3_1eR (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3_Tb W H X Y < g3_Tb W H (X + 1) Y ↔ X = W - 2 := by
  have e0 := g3_S1e W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3_fb W H Y hW hH h1 h2
  by_cases h : X ≤ W - 3
  · have := g3_S1e W H (X + 1) Y hW hH h1 h2 (by lia) (by lia) hp; lia
  · have := g3_S4 W H (X + 1) Y hW hH (by lia) (by lia) (by lia); lia
def g3_1eL (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3_Tb W H X Y < g3_Tb W H (X - 1) Y ↔ True := by
  have e0 := g3_S1e W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3_fb W H Y hW hH h1 h2
  simp only [iff_true]
  by_cases h : X = 1
  · have := g3_S6 W H (X - 1) Y hW hH (by lia) h1 (by lia); lia
  · have := g3_S1e W H (X - 1) Y hW hH h1 h2 (by lia) (by lia) hp; lia
def g3_1eU (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3_Tb W H X Y < g3_Tb W H X (Y + 1) ↔ True := by
  have e0 := g3_S1e W H X Y hW hH h1 h2 h3 h4 hp
  have := g3_S1o W H X (Y + 1) hW hH (by lia) (by lia) h3 h4 (by lia)
  have := g3_fs W H Y; simp only [iff_true]; lia
def g3_1eD (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3_Tb W H X Y < g3_Tb W H X (Y - 1) ↔ False := by
  have e0 := g3_S1e W H X Y hW hH h1 h2 h3 h4 hp
  have := g3_S1o W H X (Y - 1) hW hH (by lia) (by lia) h3 h4 (by lia)
  have := g3_fp W H Y; simp only [iff_false]; lia

def g3_c1e (h1 : 1 ≤ Y) (h2 : Y ≤ H - 3) (h3 : 1 ≤ X) (h4 : X ≤ W - 2) (hp : Y % 2 = 0) :
    g3_Concl W H X Y := by
  have hN := g3_Nv W H X Y _ _ _ _ (g3_1eR W H X Y hW hH he h1 h2 h3 h4 hp) (g3_1eL W H X Y hW hH he h1 h2 h3 h4 hp)
    (g3_1eU W H X Y hW hH he h1 h2 h3 h4 hp) (g3_1eD W H X Y hW hH he h1 h2 h3 h4 hp)
  have e0 := g3_S1e W H X Y hW hH h1 h2 h3 h4 hp
  have fb := g3_fb W H Y hW hH h1 h2
  have f2 : W - 2 ≤ g3_f W H Y := by have := g3_fm W H 1 Y hW hH (by lia); have := g3_f1 W H; lia
  by_cases hx : X = W - 2
  · exact g3_mk3 W H X Y (by lia) (by lia) (by rw [hN]; simp [hx])
      (Or.inr (Or.inl ⟨by lia, h2, Or.inr ⟨hp, hx⟩⟩))
  · exact g3_mk2 W H X Y (by lia) (by lia) (by rw [hN]; simp [hx])
      (g3_nT W H X Y (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
        (by lia) (by lia))

def g3_2R (h1 : Y = H - 2) (h3 : 2 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y < g3_Tb W H (X + 1) Y ↔ X = W - 2 := by
  have e0 := g3_S2 W H X Y hW hH h1 h3 h4
  by_cases h : X ≤ W - 3
  · have := g3_S2 W H (X + 1) Y hW hH h1 (by lia) (by lia); lia
  · have := g3_S4 W H (X + 1) Y hW hH (by lia) (by lia) (by lia); lia
def g3_2L (h1 : Y = H - 2) (h3 : 2 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y < g3_Tb W H (X - 1) Y ↔ True := by
  have e0 := g3_S2 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : X = 2
  · have := g3_S8 W H (X - 1) Y hW hH (by lia) h1; lia
  · have := g3_S2 W H (X - 1) Y hW hH h1 (by lia) (by lia); lia
def g3_2U (h1 : Y = H - 2) (h3 : 2 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y < g3_Tb W H X (Y + 1) ↔ True := by
  have e0 := g3_S2 W H X Y hW hH h1 h3 h4
  have := g3_S3 W H X (Y + 1) hW hH (by lia) h3 (by lia); simp only [iff_true]; lia
def g3_2D (h1 : Y = H - 2) (h3 : 2 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y < g3_Tb W H X (Y - 1) ↔ False := by
  have e0 := g3_S2 W H X Y hW hH h1 h3 h4
  have := g3_S1o W H X (Y - 1) hW hH (by lia) (by lia) (by lia) h4 (by lia)
  have := g3_fb W H (Y - 1) hW hH (by lia) (by lia); simp only [iff_false]; lia

def g3_c2 (h1 : Y = H - 2) (h3 : 2 ≤ X) (h4 : X ≤ W - 2) : g3_Concl W H X Y := by
  have hN := g3_Nv W H X Y _ _ _ _ (g3_2R W H X Y hW hH he h1 h3 h4) (g3_2L W H X Y hW hH he h1 h3 h4)
    (g3_2U W H X Y hW hH h1 h3 h4) (g3_2D W H X Y hW hH he h1 h3 h4)
  have e0 := g3_S2 W H X Y hW hH h1 h3 h4
  have hB := g3_B0 W H hW hH
  by_cases hx : X = W - 2
  · exact g3_mk3 W H X Y (by lia) (by lia) (by rw [hN]; simp [hx])
      (Or.inr (Or.inr (Or.inl ⟨h1, hx⟩)))
  · exact g3_mk2 W H X Y (by lia) (by lia) (by rw [hN]; simp [hx])
      (g3_nT W H X Y (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
        (by lia) (by lia))

def g3_3R (h1 : Y = H - 1) (h3 : 2 ≤ X) (h4 : X ≤ W - 1) :
    g3_Tb W H X Y < g3_Tb W H (X + 1) Y ↔ True := by
  have e0 := g3_S3 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : X ≤ W - 2
  · have := g3_S3 W H (X + 1) Y hW hH h1 (by lia) (by lia); lia
  · have := g3_out W H (X + 1) Y (by lia); lia
def g3_3L (h1 : Y = H - 1) (h3 : 2 ≤ X) (h4 : X ≤ W - 1) :
    g3_Tb W H X Y < g3_Tb W H (X - 1) Y ↔ X = 2 := by
  have e0 := g3_S3 W H X Y hW hH h1 h3 h4
  by_cases h : X = 2
  · have := g3_S7 W H (X - 1) Y hW hH (by lia) h1; lia
  · have := g3_S3 W H (X - 1) Y hW hH h1 (by lia) (by lia); lia
def g3_3U (h1 : Y = H - 1) (h3 : 2 ≤ X) (h4 : X ≤ W - 1) :
    g3_Tb W H X Y < g3_Tb W H X (Y + 1) ↔ True := by
  have e0 := g3_S3 W H X Y hW hH h1 h3 h4
  have := g3_out W H X (Y + 1) (by lia); simp only [iff_true]; lia
def g3_3D (h1 : Y = H - 1) (h3 : 2 ≤ X) (h4 : X ≤ W - 1) :
    g3_Tb W H X Y < g3_Tb W H X (Y - 1) ↔ X = W - 1 := by
  have e0 := g3_S3 W H X Y hW hH h1 h3 h4
  by_cases h : X = W - 1
  · have := g3_S4 W H X (Y - 1) hW hH h (by lia) (by lia); lia
  · have := g3_S2 W H X (Y - 1) hW hH (by lia) h3 (by lia); lia

def g3_c3 (h1 : Y = H - 1) (h3 : 2 ≤ X) (h4 : X ≤ W - 1) : g3_Concl W H X Y := by
  have hN := g3_Nv W H X Y _ _ _ _ (g3_3R W H X Y hW hH he h1 h3 h4) (g3_3L W H X Y hW hH he h1 h3 h4)
    (g3_3U W H X Y hW hH he h1 h3 h4) (g3_3D W H X Y hW hH he h1 h3 h4)
  have e0 := g3_S3 W H X Y hW hH h1 h3 h4
  have hB := g3_B0 W H hW hH
  by_cases hx : X = 2
  · have hx' : ¬ X = W - 1 := by lia
    exact g3_mk3 W H X Y (by lia) (by lia) (by rw [hN]; split_ifs <;> lia)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hx⟩))))
  · by_cases hx' : X = W - 1
    · exact g3_mk3 W H X Y (by lia) (by lia) (by rw [hN]; split_ifs <;> lia)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx', h1⟩)))))
    · exact g3_mk2 W H X Y (by lia) (by lia) (by rw [hN]; split_ifs <;> lia)
        (g3_nT W H X Y (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
          (by lia) (by lia))

def g3_4R (h1 : X = W - 1) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3_Tb W H X Y < g3_Tb W H (X + 1) Y ↔ True := by
  have e0 := g3_S4 W H X Y hW hH h1 h3 h4
  have := g3_out W H (X + 1) Y (by lia); simp only [iff_true]; lia
def g3_4L (h1 : X = W - 1) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3_Tb W H X Y < g3_Tb W H (X - 1) Y ↔ Y = 0 := by
  have e0 := g3_S4 W H X Y hW hH h1 h3 h4
  by_cases h : Y = 0
  · have := g3_S5 W H (X - 1) Y hW hH h (by lia) (by lia); lia
  · by_cases h' : Y = H - 2
    · have := g3_S2 W H (X - 1) Y hW hH h' (by lia) (by lia); lia
    · have := g3_fb W H Y hW hH (by lia) (by lia)
      rcases Int.emod_two_eq_zero_or_one Y with hp | hp
      · have := g3_S1e W H (X - 1) Y hW hH (by lia) (by lia) (by lia) (by lia) hp; lia
      · have := g3_S1o W H (X - 1) Y hW hH (by lia) (by lia) (by lia) (by lia) hp; lia
def g3_4U (h1 : X = W - 1) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3_Tb W H X Y < g3_Tb W H X (Y + 1) ↔ False := by
  have e0 := g3_S4 W H X Y hW hH h1 h3 h4
  simp only [iff_false]
  by_cases h : Y = H - 2
  · have := g3_S3 W H X (Y + 1) hW hH (by lia) (by lia) (by lia); lia
  · have := g3_S4 W H X (Y + 1) hW hH h1 (by lia) (by lia); lia
def g3_4D (h1 : X = W - 1) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) :
    g3_Tb W H X Y < g3_Tb W H X (Y - 1) ↔ True := by
  have e0 := g3_S4 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : Y = 0
  · have := g3_out W H X (Y - 1) (by lia); lia
  · have := g3_S4 W H X (Y - 1) hW hH h1 (by lia) (by lia); lia

def g3_c4 (h1 : X = W - 1) (h3 : 0 ≤ Y) (h4 : Y ≤ H - 2) : g3_Concl W H X Y := by
  have hN := g3_Nv W H X Y _ _ _ _ (g3_4R W H X Y hW hH he h1 h3 h4) (g3_4L W H X Y hW hH he h1 h3 h4)
    (g3_4U W H X Y hW hH he h1 h3 h4) (g3_4D W H X Y hW hH he h1 h3 h4)
  have e0 := g3_S4 W H X Y hW hH h1 h3 h4
  have hB := g3_B0 W H hW hH
  by_cases hy : Y = 0
  · exact g3_mk3 W H X Y (by lia) (by lia) (by rw [hN]; simp [hy])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hy⟩))))))
  · exact g3_mk2 W H X Y (by lia) (by lia) (by rw [hN]; simp [hy])
      (g3_nT W H X Y (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
        (by lia) (by lia))

def g3_5R (h1 : Y = 0) (h3 : 0 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y < g3_Tb W H (X + 1) Y ↔ False := by
  have e0 := g3_S5 W H X Y hW hH h1 h3 h4
  simp only [iff_false]
  by_cases h : X = W - 2
  · have := g3_S4 W H (X + 1) Y hW hH (by lia) (by lia) (by lia); lia
  · have := g3_S5 W H (X + 1) Y hW hH h1 (by lia) (by lia); lia
def g3_5L (h1 : Y = 0) (h3 : 0 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y < g3_Tb W H (X - 1) Y ↔ True := by
  have e0 := g3_S5 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : X = 0
  · have := g3_out W H (X - 1) Y (by lia); lia
  · have := g3_S5 W H (X - 1) Y hW hH h1 (by lia) (by lia); lia
def g3_5U (h1 : Y = 0) (h3 : 0 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y < g3_Tb W H X (Y + 1) ↔ X = 0 := by
  have e0 := g3_S5 W H X Y hW hH h1 h3 h4
  by_cases h : X = 0
  · have := g3_S6 W H X (Y + 1) hW hH h (by lia) (by lia); lia
  · have := g3_S1o W H X (Y + 1) hW hH (by lia) (by lia) (by lia) h4 (by lia)
    have := g3_fb W H (Y + 1) hW hH (by lia) (by lia); lia
def g3_5D (h1 : Y = 0) (h3 : 0 ≤ X) (h4 : X ≤ W - 2) :
    g3_Tb W H X Y < g3_Tb W H X (Y - 1) ↔ True := by
  have e0 := g3_S5 W H X Y hW hH h1 h3 h4
  have := g3_out W H X (Y - 1) (by lia); simp only [iff_true]; lia

def g3_c5 (h1 : Y = 0) (h3 : 0 ≤ X) (h4 : X ≤ W - 2) : g3_Concl W H X Y := by
  have hN := g3_Nv W H X Y _ _ _ _ (g3_5R W H X Y hW hH he h1 h3 h4) (g3_5L W H X Y hW hH he h1 h3 h4)
    (g3_5U W H X Y hW hH he h1 h3 h4) (g3_5D W H X Y hW hH he h1 h3 h4)
  have e0 := g3_S5 W H X Y hW hH h1 h3 h4
  have hB := g3_B0 W H hW hH
  by_cases hx : X = 0
  · exact g3_mk3 W H X Y (by lia) (by lia) (by rw [hN]; simp [hx])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, h1⟩)))))))
  · exact g3_mk2 W H X Y (by lia) (by lia) (by rw [hN]; simp [hx])
      (g3_nT W H X Y (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
        (by lia) (by lia))

def g3_6R (h1 : X = 0) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3_Tb W H X Y < g3_Tb W H (X + 1) Y ↔ H - 2 ≤ Y := by
  have e0 := g3_S6 W H X Y hW hH h1 h3 h4
  by_cases h : Y = H - 2
  · have := g3_S8 W H (X + 1) Y hW hH (by lia) h; lia
  · by_cases h' : Y = H - 1
    · have := g3_S7 W H (X + 1) Y hW hH (by lia) h'; lia
    · have := g3_fb W H Y hW hH (by lia) (by lia)
      rcases Int.emod_two_eq_zero_or_one Y with hp | hp
      · have := g3_S1e W H (X + 1) Y hW hH (by lia) (by lia) (by lia) (by lia) hp; lia
      · have := g3_S1o W H (X + 1) Y hW hH (by lia) (by lia) (by lia) (by lia) hp; lia
def g3_6L (h1 : X = 0) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3_Tb W H X Y < g3_Tb W H (X - 1) Y ↔ True := by
  have e0 := g3_S6 W H X Y hW hH h1 h3 h4
  have := g3_out W H (X - 1) Y (by lia); simp only [iff_true]; lia
def g3_6U (h1 : X = 0) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3_Tb W H X Y < g3_Tb W H X (Y + 1) ↔ True := by
  have e0 := g3_S6 W H X Y hW hH h1 h3 h4
  simp only [iff_true]
  by_cases h : Y = H - 1
  · have := g3_out W H X (Y + 1) (by lia); lia
  · have := g3_S6 W H X (Y + 1) hW hH h1 (by lia) (by lia); lia
def g3_6D (h1 : X = 0) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) :
    g3_Tb W H X Y < g3_Tb W H X (Y - 1) ↔ False := by
  have e0 := g3_S6 W H X Y hW hH h1 h3 h4
  simp only [iff_false]
  by_cases h : Y = 1
  · have := g3_S5 W H X (Y - 1) hW hH (by lia) (by lia) (by lia); lia
  · have := g3_S6 W H X (Y - 1) hW hH h1 (by lia) (by lia); lia

def g3_c6 (h1 : X = 0) (h3 : 1 ≤ Y) (h4 : Y ≤ H - 1) : g3_Concl W H X Y := by
  have hN := g3_Nv W H X Y _ _ _ _ (g3_6R W H X Y hW hH he h1 h3 h4) (g3_6L W H X Y hW hH he h1 h3 h4)
    (g3_6U W H X Y hW hH he h1 h3 h4) (g3_6D W H X Y hW hH he h1 h3 h4)
  have e0 := g3_S6 W H X Y hW hH h1 h3 h4
  have hB := g3_B0 W H hW hH
  by_cases hy : H - 2 ≤ Y
  · refine g3_mk3 W H X Y (by lia) (by lia) (by rw [hN]; simp [hy]) ?_
    by_cases hy' : Y = H - 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hy'⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by lia⟩)))))))
  · exact g3_mk2 W H X Y (by lia) (by lia) (by rw [hN]; simp [hy])
      (g3_nT W H X Y (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
        (by lia) (by lia))

def g3_c7 (h1 : X = 1) (h3 : Y = H - 1) : g3_Concl W H X Y := by
  have e0 := g3_S7 W H X Y hW hH h1 h3
  have R := g3_S3 W H (X + 1) Y hW hH h3 (by lia) (by lia)
  have L := g3_S6 W H (X - 1) Y hW hH (by lia) (by lia) (by lia)
  have U := g3_out W H X (Y + 1) (by lia)
  have D := g3_S8 W H X (Y - 1) hW hH h1 (by lia)
  have hB := g3_B0 W H hW hH
  refine g3_mk2 W H X Y (by lia) (by lia) ?_
    (g3_nT W H X Y (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
      (by lia) (by lia))
  unfold g3_N
  rw [if_neg (by lia), if_neg (by lia), if_pos (by lia), if_pos (by lia)]

def g3_c8 (h1 : X = 1) (h3 : Y = H - 2) : g3_Concl W H X Y := by
  have e0 := g3_S8 W H X Y hW hH h1 h3
  have R := g3_S2 W H (X + 1) Y hW hH h3 (by lia) (by lia)
  have L := g3_S6 W H (X - 1) Y hW hH (by lia) (by lia) (by lia)
  have U := g3_S7 W H X (Y + 1) hW hH h1 (by lia)
  have D := g3_S1o W H X (Y - 1) hW hH (by lia) (by lia) (by lia) (by lia) (by lia)
  have fb := g3_fb W H (Y - 1) hW hH (by lia) (by lia)
  refine Or.inr (Or.inl ⟨e0, ?_⟩)
  unfold g3_N
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia)]

def g3_cell (h0 : 0 ≤ X) (h1 : X ≤ W - 1) (h2 : 0 ≤ Y) (h3 : Y ≤ H - 1) : g3_Concl W H X Y := by
  by_cases s1 : 1 ≤ Y ∧ Y ≤ H - 3 ∧ 1 ≤ X ∧ X ≤ W - 2
  · rcases Int.emod_two_eq_zero_or_one Y with hp | hp
    · exact g3_c1e W H X Y hW hH he s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 hp
    · exact g3_c1o W H X Y hW hH he s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 hp
  by_cases s2 : Y = H - 2 ∧ 2 ≤ X ∧ X ≤ W - 2
  · exact g3_c2 W H X Y hW hH he s2.1 s2.2.1 s2.2.2
  by_cases s3 : Y = H - 1 ∧ 2 ≤ X
  · exact g3_c3 W H X Y hW hH he s3.1 s3.2 (by lia)
  by_cases s4 : X = W - 1
  · exact g3_c4 W H X Y hW hH he s4 h2 (by lia)
  by_cases s5 : Y = 0
  · exact g3_c5 W H X Y hW hH he s5 h0 (by lia)
  by_cases s6 : X = 0
  · exact g3_c6 W H X Y hW hH he s6 (by lia) h3
  by_cases s7 : Y = H - 1
  · exact g3_c7 W H X Y hW hH he (by lia) s7
  · exact g3_c8 W H X Y hW hH he (by lia) (by lia)


end

section
variable (W H X Y : ℤ) (hW : 4 ≤ W) (hH : 4 ≤ H) (he : H % 2 = 0)
include hW hH he

def g3_step (h0 : 0 ≤ X) (h1 : X ≤ W - 1) (h2 : 0 ≤ Y) (h3 : Y ≤ H - 1)
    (hlt : g3_Tb W H X Y < g3_B W H + 3 * W + 2 * H - 7) :
    (((g3_Nb W H X Y).1 = X + 1 ∧ (g3_Nb W H X Y).2 = Y) ∨ ((g3_Nb W H X Y).1 = X - 1 ∧ (g3_Nb W H X Y).2 = Y) ∨
      ((g3_Nb W H X Y).1 = X ∧ (g3_Nb W H X Y).2 = Y + 1) ∨ ((g3_Nb W H X Y).1 = X ∧ (g3_Nb W H X Y).2 = Y - 1)) ∧
    g3_Tb W H (g3_Nb W H X Y).1 (g3_Nb W H X Y).2 = g3_Tb W H X Y + 1 := by
  have hB : g3_B W H = g3_f W H (H - 3) + (W - 2) := by
    unfold g3_B; rw [show H - 2 = H - 3 + 1 by ring, g3_fs]
  unfold g3_Nb
  by_cases c1 : 1 ≤ Y ∧ Y ≤ H - 3 ∧ 1 ≤ X ∧ X ≤ W - 2
  · rw [if_pos c1]
    by_cases hp : Y % 2 = 1
    · rw [if_pos hp]
      by_cases hx : X < W - 2
      · rw [if_pos hx]
        refine ⟨by lia, ?_⟩
        rw [g3_S1o W H X Y hW hH c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 hp,
          g3_S1o W H (X + 1) Y hW hH c1.1 c1.2.1 (by lia) (by lia) hp]
        ring
      · rw [if_neg hx]
        refine ⟨by lia, ?_⟩
        rw [g3_S1o W H X Y hW hH c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 hp]
        by_cases hy : Y ≤ H - 4
        · rw [g3_S1e W H X (Y + 1) hW hH (by lia) (by lia) (by lia) (by lia) (by omega), g3_fs]; lia
        · rw [g3_S2 W H X (Y + 1) hW hH (by lia) (by lia) (by lia)]
          have : Y = H - 3 := by lia
          subst this; lia
    · rw [if_neg hp]
      by_cases hx : 1 < X
      · rw [if_pos hx]
        refine ⟨by lia, ?_⟩
        rw [g3_S1e W H X Y hW hH c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 (by omega),
          g3_S1e W H (X - 1) Y hW hH c1.1 c1.2.1 (by lia) (by lia) (by omega)]
        ring
      · rw [if_neg hx]
        refine ⟨by lia, ?_⟩
        rw [g3_S1e W H X Y hW hH c1.1 c1.2.1 c1.2.2.1 c1.2.2.2 (by omega),
          g3_S1o W H X (Y + 1) hW hH (by lia) (by omega) (by lia) (by lia) (by omega), g3_fs]
        lia
  rw [if_neg c1]
  by_cases c2 : Y = H - 2 ∧ 2 ≤ X ∧ X ≤ W - 2
  · rw [if_pos c2]
    by_cases hx : 2 < X
    · rw [if_pos hx]
      refine ⟨by lia, ?_⟩
      rw [g3_S2 W H X Y hW hH c2.1 c2.2.1 c2.2.2, g3_S2 W H (X - 1) Y hW hH c2.1 (by lia) (by lia)]; ring
    · rw [if_neg hx]
      refine ⟨by lia, ?_⟩
      rw [g3_S2 W H X Y hW hH c2.1 c2.2.1 c2.2.2, g3_S3 W H 2 (H - 1) hW hH rfl (by lia) (by lia)]; lia
  rw [if_neg c2]
  by_cases c3 : Y = H - 1 ∧ 2 ≤ X
  · rw [if_pos c3]
    by_cases hx : X < W - 1
    · rw [if_pos hx]
      refine ⟨by lia, ?_⟩
      rw [g3_S3 W H X Y hW hH c3.1 c3.2 (by lia), g3_S3 W H (X + 1) Y hW hH c3.1 (by lia) (by lia)]; ring
    · rw [if_neg hx]
      refine ⟨by lia, ?_⟩
      rw [g3_S3 W H X Y hW hH c3.1 c3.2 (by lia), g3_S4 W H (W - 1) (H - 2) hW hH rfl (by lia) (by lia)]; lia
  rw [if_neg c3]
  by_cases c4 : X = W - 1
  · rw [if_pos c4]
    by_cases hy : 0 < Y
    · rw [if_pos hy]
      refine ⟨by lia, ?_⟩
      rw [g3_S4 W H X Y hW hH c4 h2 (by lia), g3_S4 W H X (Y - 1) hW hH c4 (by lia) (by lia)]; ring
    · rw [if_neg hy]
      refine ⟨by lia, ?_⟩
      rw [g3_S4 W H X Y hW hH c4 h2 (by lia), g3_S5 W H (W - 2) 0 hW hH rfl (by lia) (by lia)]; lia
  rw [if_neg c4]
  by_cases c5 : Y = 0
  · rw [if_pos c5]
    by_cases hx : 0 < X
    · rw [if_pos hx]
      refine ⟨by lia, ?_⟩
      rw [g3_S5 W H X Y hW hH c5 h0 (by lia), g3_S5 W H (X - 1) 0 hW hH rfl (by lia) (by lia)]; ring
    · rw [if_neg hx]
      refine ⟨by lia, ?_⟩
      rw [g3_S5 W H X Y hW hH c5 h0 (by lia), g3_S6 W H 0 1 hW hH rfl (by lia) (by lia)]; lia
  rw [if_neg c5]
  by_cases c6 : X = 0
  · rw [if_pos c6]
    by_cases hy : Y < H - 1
    · rw [if_pos hy]
      refine ⟨by lia, ?_⟩
      rw [g3_S6 W H X Y hW hH c6 (by lia) h3, g3_S6 W H 0 (Y + 1) hW hH rfl (by lia) (by lia)]; ring
    · rw [if_neg hy]
      refine ⟨by lia, ?_⟩
      rw [g3_S6 W H X Y hW hH c6 (by lia) h3, g3_S7 W H 1 (H - 1) hW hH rfl rfl]; lia
  rw [if_neg c6]
  by_cases hy : Y = H - 1
  · refine ⟨by lia, ?_⟩
    rw [g3_S7 W H X Y hW hH (by lia) hy, g3_S8 W H 1 (H - 2) hW hH rfl rfl]; ring
  · rw [g3_S8 W H X Y hW hH (by lia) (by lia)] at hlt; lia

end


def g3_nbN (W H : ℤ) (hW : 4 ≤ W) (hH : 4 ≤ H) (c : ℤ × ℤ) : nb4 (g3_T W H) c = g3_N W H (c.1 + 1) (c.2 + 1) := by
  unfold nb4 g3_T g3_N
  dsimp only
  rw [show c.1 - 1 + 1 = c.1 + 1 - 1 by ring, show c.2 - 1 + 1 = c.2 + 1 - 1 by ring]
  simp only [g3_tl _ _ (g3_nn W H _ _ hW hH)]

noncomputable def g3_Th (W H : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 1 (W - 3)).image (fun x => (x, (0 : ℤ))) ∪
    (Finset.Icc 1 (H - 4)).image (fun y => (if y % 2 = 0 then (0 : ℤ) else W - 3, y))) ∪
  [(W - 3, H - 3), (1, H - 2), (W - 2, H - 2), (W - 2, -1), (-1, -1), (-1, H - 3), (-1, H - 2)].toFinset

def g3_thm (W H : ℤ) (c : ℤ × ℤ) (h : g3_Three W H (c.1 + 1) (c.2 + 1)) : c ∈ g3_Th W H := by
  unfold g3_Three at h
  unfold g3_Th
  rcases h with h|h|h|h|h|h|h|h|h
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c.1, ?_, ?_⟩))
    · rw [Finset.mem_Icc]; lia
    · exact Prod.ext rfl (by lia)
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c.2, ?_, ?_⟩))
    · rw [Finset.mem_Icc]; lia
    · rcases h.2.2 with h' | h'
      · rw [if_pos (by omega)]; exact Prod.ext (by lia) rfl
      · rw [if_neg (by omega)]; exact Prod.ext (by lia) rfl
  · have : c = (W - 3, H - 3) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (1, H - 2) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (W - 2, H - 2) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (W - 2, -1) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (-1, -1) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (-1, H - 3) := Prod.ext (by lia) (by lia)
    rw [this]; simp
  · have : c = (-1, H - 2) := Prod.ext (by lia) (by lia)
    rw [this]; simp

def g3_thc (W H : ℤ) (hW : 4 ≤ W) (hH : 4 ≤ H) : ((g3_Th W H).card : ℤ) ≤ W + H := by
  unfold g3_Th
  have a1 := Finset.card_union_le ((Finset.Icc 1 (W - 3)).image (fun x => (x, (0 : ℤ))) ∪
    (Finset.Icc 1 (H - 4)).image (fun y => (if y % 2 = 0 then (0 : ℤ) else W - 3, y)))
    [(W - 3, H - 3), (1, H - 2), (W - 2, H - 2), (W - 2, -1), (-1, -1), (-1, H - 3), (-1, H - 2)].toFinset
  have a2 := Finset.card_union_le ((Finset.Icc 1 (W - 3)).image (fun x => (x, (0 : ℤ))))
    ((Finset.Icc 1 (H - 4)).image (fun y => (if y % 2 = 0 then (0 : ℤ) else W - 3, y)))
  have a3 := Finset.card_image_le (s := Finset.Icc 1 (W - 3)) (f := fun x => (x, (0 : ℤ)))
  have a4 := Finset.card_image_le (s := Finset.Icc 1 (H - 4))
    (f := fun y => (if y % 2 = 0 then (0 : ℤ) else W - 3, y))
  have a5 := List.toFinset_card_le
    [(W - 3, H - 3), (1, H - 2), (W - 2, H - 2), (W - 2, -1), (-1, -1), (-1, H - 3), (-1, H - 2)]
  rw [Int.card_Icc] at a3 a4
  simp only [List.length_cons, List.length_nil] at a5
  lia

def g3_th (W H X Y : ℤ) (n : ℤ) (hn : n = g3_B W H + 3 * W + 2 * H - 7) (h : g3_Concl W H X Y) (h1 : 1 ≤ g3_Tb W H X Y)
    (h3 : g3_N W H X Y = 3) : g3_Three W H X Y := by
  rcases h with h | h | h
  · lia
  · lia
  · rcases h.2.2 with h' | h'
    · lia
    · exact h'.2

def g3cert (w h : ℕ) (hw : 4 ≤ w) (hh : 4 ≤ h) (he : h % 2 = 0) : ∃ (T : ℤ × ℤ → ℕ) (nx : ℤ × ℤ → ℤ × ℤ) (Th S : Finset (ℤ × ℤ)), IsCert3 (w * h - 1) (w + h) T nx Th S := by
  have hW : 4 ≤ (w : ℤ) := by exact_mod_cast hw
  have hH : 4 ≤ (h : ℤ) := by exact_mod_cast hh
  have heK : (h : ℤ) % 2 = 0 := by omega
  generalize hWdef : (w : ℤ) = W at hW
  generalize hHdef : (h : ℤ) = H at hH heK
  have hn : ((w * h - 1 : ℕ) : ℤ) = g3_B W H + 3 * W + 2 * H - 7 := by
    have : 1 ≤ w * h := Nat.one_le_iff_ne_zero.mpr (by positivity)
    push_cast [this]; rw [hWdef, hHdef]; unfold g3_B g3_f; ring
  have hB := g3_B0 W H hW hH
  have box : ∀ c : ℤ × ℤ, g3_Tb W H (c.1 + 1) (c.2 + 1) ≤ g3_B W H + 3 * W + 2 * H - 7 →
      0 ≤ c.1 + 1 ∧ c.1 + 1 ≤ W - 1 ∧ 0 ≤ c.2 + 1 ∧ c.2 + 1 ≤ H - 1 := by
    intro c hc
    by_contra hh
    have hd : c.1 + 1 < 0 ∨ W - 1 < c.1 + 1 ∨ c.2 + 1 < 0 ∨ H - 1 < c.2 + 1 := by omega
    rw [g3_out W H _ _ hW hH hd] at hc; omega
  have tT : ∀ c, (g3_T W H c : ℤ) = g3_Tb W H (c.1 + 1) (c.2 + 1) := by
    intro c; unfold g3_T; have := g3_nn W H (c.1 + 1) (c.2 + 1) hW hH; lia
  refine ⟨g3_T W H, g3_nx W H, g3_Th W H, (Finset.Icc (-1) (W - 2)) ×ˢ (Finset.Icc (-1) (H - 2)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold g3_T; dsimp only
    rw [show (0 : ℤ) + 1 = 1 by norm_num, g3_S1o W H 1 1 hW hH le_rfl (by lia) le_rfl (by lia) (by norm_num),
      g3_f1]; rfl
  · have : g3_Nb W H 1 1 = (2, 1) := by
      unfold g3_Nb; rw [if_pos (by lia), if_pos (by norm_num), if_pos (by lia)]; norm_num
    unfold g3_nx; rw [show (0 : ℤ) + 1 = 1 by norm_num, this]; norm_num
  · intro c hc
    have hc' : g3_Tb W H (c.1 + 1) (c.2 + 1) < g3_B W H + 3 * W + 2 * H - 7 := by
      have := tT c; lia
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    obtain ⟨hst, hv⟩ := g3_step W H (c.1 + 1) (c.2 + 1) hW hH heK b0 b1 b2 b3 hc'
    refine ⟨?_, ?_⟩
    · unfold g3_nx neighbors
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      lia
    · unfold g3_nx
      have e1 := tT ((g3_Nb W H (c.1 + 1) (c.2 + 1)).1 - 1, (g3_Nb W H (c.1 + 1) (c.2 + 1)).2 - 1)
      have e2 := tT c
      dsimp only at e1
      rw [sub_add_cancel, sub_add_cancel, hv] at e1
      omega
  · intro c hc
    have e1 := tT c
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    simp only [Finset.mem_product, Finset.mem_Icc]
    lia
  · rw [Finset.card_product, Int.card_Icc]
    have e1 : (W - 2 + 1 - -1).toNat = w := by lia
    have e2 : (H - 2 + 1 - -1).toNat = h := by lia
    rw [e1, Int.card_Icc, e2]; lia
  · intro c h1 h2
    have e1 := tT c
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    rw [g3_nbN W H hW hH]
    rcases g3_cell W H _ _ hW hH heK b0 b1 b2 b3 with h | h | h
    · lia
    · lia
    · rcases h.2.2 with h' | h'
      · exact Or.inl h'.1
      · exact Or.inr h'.1
  · intro c h1
    have e1 := tT c
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    rw [g3_nbN W H hW hH]
    rcases g3_cell W H _ _ hW hH heK b0 b1 b2 b3 with h | h | h
    · lia
    · exact h.2
    · lia
  · intro c h1 h2 h3
    have e1 := tT c
    obtain ⟨b0, b1, b2, b3⟩ := box c (by lia)
    rw [g3_nbN W H hW hH] at h3
    exact g3_thm W H c (g3_th W H _ _ _ hn (g3_cell W H _ _ hW hH heK b0 b1 b2 b3) (by lia) h3)
  · have := g3_thc W H hW hH
    lia


def sw (L : List (ℤ × ℤ)) : ℕ → ℤ × ℤ := fun t => L.getD t (0, 0)

def L7 : List (ℤ × ℤ) := [(0, 0), (1, 0), (1, 1), (1, 2), (0, 2), (-1, 2), (-1, 1), (0, 1)]
def s7 : Admissible 7 (sw L7) ∧ constrained 7 (sw L7) = 7 - Nat.sqrt (4 * 7 + 1) - 2 := by
  have hs : Nat.sqrt (4 * 7 + 1) = 5 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  rw [hs]
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  have : ∀ i < 7, 1 ≤ i → 2 ≤ (free (sw L7) i).card ∧ (free (sw L7) i).card ≤ 3 := by decide +kernel
  intro i h1 h2; exact this i h2 h1

def L8 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1), (1, 1)]
def s8 : Admissible 8 (sw L8) ∧ constrained 8 (sw L8) = 8 - Nat.sqrt (4 * 8 + 1) - 2 := by
  have hs : Nat.sqrt (4 * 8 + 1) = 5 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  rw [hs]
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  have : ∀ i < 8, 1 ≤ i → 2 ≤ (free (sw L8) i).card ∧ (free (sw L8) i).card ≤ 3 := by decide +kernel
  intro i h1 h2; exact this i h2 h1

def L9 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (2, 2), (1, 2), (1, 1), (2, 1)]
def s9 : Admissible 9 (sw L9) ∧ constrained 9 (sw L9) = 9 - Nat.sqrt (4 * 9 + 1) - 2 := by
  have hs : Nat.sqrt (4 * 9 + 1) = 6 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  rw [hs]
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  have : ∀ i < 9, 1 ≤ i → 2 ≤ (free (sw L9) i).card ∧ (free (sw L9) i).card ≤ 3 := by decide +kernel
  intro i h1 h2; exact this i h2 h1

def L10 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1), (1, 1)]
def s10 : Admissible 10 (sw L10) ∧ constrained 10 (sw L10) = 10 - Nat.sqrt (4 * 10 + 1) - 2 := by
  have hs : Nat.sqrt (4 * 10 + 1) = 6 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  rw [hs]
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  have : ∀ i < 10, 1 ≤ i → 2 ≤ (free (sw L10) i).card ∧ (free (sw L10) i).card ≤ 3 := by decide +kernel
  intro i h1 h2; exact this i h2 h1

def L11 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (2, 2), (1, 2)]
def s11 : Admissible 11 (sw L11) ∧ constrained 11 (sw L11) = 11 - Nat.sqrt (4 * 11 + 1) - 2 := by
  have hs : Nat.sqrt (4 * 11 + 1) = 6 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  rw [hs]
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  have : ∀ i < 11, 1 ≤ i → 2 ≤ (free (sw L11) i).card ∧ (free (sw L11) i).card ≤ 3 := by decide +kernel
  intro i h1 h2; exact this i h2 h1

def L12 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (3, 1), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1), (1, 1)]
def s12 : Admissible 12 (sw L12) ∧ constrained 12 (sw L12) = 12 - Nat.sqrt (4 * 12 + 1) - 2 := by
  have hs : Nat.sqrt (4 * 12 + 1) = 7 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  rw [hs]
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  have : ∀ i < 12, 1 ≤ i → 2 ≤ (free (sw L12) i).card ∧ (free (sw L12) i).card ≤ 3 := by decide +kernel
  intro i h1 h2; exact this i h2 h1

def L13 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (2, 1), (1, 1), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (2, 2), (1, 2)]
def s13 : Admissible 13 (sw L13) ∧ constrained 13 (sw L13) = 13 - Nat.sqrt (4 * 13 + 1) - 2 := by
  have hs : Nat.sqrt (4 * 13 + 1) = 7 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  rw [hs]
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  have : ∀ i < 13, 1 ≤ i → 2 ≤ (free (sw L13) i).card ∧ (free (sw L13) i).card ≤ 3 := by decide +kernel
  intro i h1 h2; exact this i h2 h1

def L14 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (2, 1), (1, 1), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 3), (3, 2), (2, 2)]
def s14 : Admissible 14 (sw L14) ∧ constrained 14 (sw L14) = 14 - Nat.sqrt (4 * 14 + 1) - 2 := by
  have hs : Nat.sqrt (4 * 14 + 1) = 7 := (Nat.eq_sqrt.mpr (by norm_num)).symm
  rw [hs]
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩, by decide +kernel⟩
  have : ∀ i < 14, 1 ≤ i → 2 ≤ (free (sw L14) i).card ∧ (free (sw L14) i).card ≤ 3 := by decide +kernel
  intro i h1 h2; exact this i h2 h1

def small_all (n : ℕ) (h7 : 7 ≤ n) (h13 : n ≤ 14) :
    ∃ walk, Admissible n walk ∧ constrained n walk = n - Nat.sqrt (4 * n + 1) - 2 := by
  interval_cases n
  · exact ⟨_, s7⟩
  · exact ⟨_, s8⟩
  · exact ⟨_, s9⟩
  · exact ⟨_, s10⟩
  · exact ⟨_, s11⟩
  · exact ⟨_, s12⟩
  · exact ⟨_, s13⟩
  · exact ⟨_, s14⟩

def GoodW (n w h : ℕ) : Prop :=
  ∃ walk, Admissible n walk ∧ n - 1 - (w + h) ≤ constrained n walk

def fG1 (n w h l : ℕ) (hw : 4 ≤ w) (hh : 5 ≤ h) (ho : h % 2 = 1) (hl : l + 2 ≤ w)
    (hn : n + l + 2 = w * h) : GoodW n w h := by
  obtain ⟨T, nx, Th, S, hc⟩ := g1cert w h l hw hh ho hl
  have e : w * h - l - 2 = n := by omega
  rw [e] at hc; exact of_cert3 n (w + h) T nx Th S hc

def fG3 (n w h : ℕ) (hw : 4 ≤ w) (hh : 4 ≤ h) (he : h % 2 = 0)
    (hn : n + 1 = w * h) : GoodW n w h := by
  obtain ⟨T, nx, Th, S, hc⟩ := g3cert w h hw hh he
  have e : w * h - 1 = n := by omega
  rw [e] at hc; exact of_cert3 n (w + h) T nx Th S hc

def fG3o (n w h : ℕ) (hw : 4 ≤ w) (hh : 5 ≤ h) (ho : h % 2 = 1)
    (hn : n + 1 = w * h) : GoodW n w h := by
  obtain ⟨T, nx, Th, S, hc⟩ := g3ocert w h hw hh ho
  have e : w * h - 1 = n := by omega
  rw [e] at hc; exact of_cert3 n (w + h) T nx Th S hc

def large (n : ℕ) (hn : 15 ≤ n) :
    ∃ w h, GoodW n w h ∧ (w + h) * (w + h) ≤ 4 * n + 2 * (w + h) := by
  have hk1 : Nat.sqrt (n + 1) * Nat.sqrt (n + 1) ≤ n + 1 := Nat.sqrt_le (n + 1)
  have hk2 : n + 1 < (Nat.sqrt (n + 1) + 1) * (Nat.sqrt (n + 1) + 1) := Nat.lt_succ_sqrt (n + 1)
  generalize Nat.sqrt (n + 1) = k at hk1 hk2
  have k4 : 4 ≤ k := by
    by_contra hc
    have : k * k ≤ 9 := Nat.mul_le_mul (show k ≤ 3 by lia) (show k ≤ 3 by lia)
    lia
  have e2 : (k + k) * (k + k) = 4 * (k * k) := by ring
  have e3 : (k + (k + 1)) * (k + (k + 1)) = 4 * (k * k) + 4 * k + 1 := by ring
  have e4 : (k + 1 + k) * (k + 1 + k) = 4 * (k * k) + 4 * k + 1 := by ring
  have e5 : (k + 1 + (k + 1)) * (k + 1 + (k + 1)) = 4 * (k * k) + 8 * k + 4 := by ring
  have e6 : (k + 2 + k) * (k + 2 + k) = 4 * (k * k) + 8 * k + 4 := by ring
  have m1 : k * (k + 1) = k * k + k := by ring
  have m2 : (k + 1) * k = k * k + k := by ring
  have m3 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
  have m4 : (k + 2) * k = k * k + 2 * k := by ring
  rw [m3] at hk2
  generalize k * k = a at *
  rcases Nat.lt_or_ge (a + k) (n + 1) with hc | hc
  · rcases Nat.mod_two_eq_zero_or_one k with hp | hp
    · exact ⟨k + 1, k + 1, fG1 n (k + 1) (k + 1) (a + 2 * k - n - 1) (by lia) (by lia) (by lia)
        (by lia) (by lia), by lia⟩
    · have k5 : 5 ≤ k := by lia
      rcases Nat.lt_or_ge (n + 1) (a + 2 * k) with hd | hd
      · exact ⟨k + 2, k, fG1 n (k + 2) k (a + 2 * k - n - 2) (by lia) k5 hp (by lia) (by lia), by lia⟩
      · exact ⟨k + 2, k, fG3o n (k + 2) k (by lia) k5 hp (by lia), by lia⟩
  · rcases Nat.lt_or_ge a (n + 1) with hc2 | hc2
    · rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · rcases Nat.lt_or_ge (n + 1) (a + k) with hd | hd
        · exact ⟨k, k + 1, fG1 n k (k + 1) (a + k - n - 2) k4 (by lia) (by lia) (by lia) (by lia), by lia⟩
        · exact ⟨k + 1, k, fG3 n (k + 1) k (by lia) k4 hp (by lia), by lia⟩
      · rcases Nat.lt_or_ge (n + 1) (a + k) with hd | hd
        · exact ⟨k + 1, k, fG1 n (k + 1) k (a + k - n - 2) (by lia) (by lia) hp (by lia) (by lia), by lia⟩
        · exact ⟨k, k + 1, fG3 n k (k + 1) k4 (by lia) (by lia) (by lia), by lia⟩
    · rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · exact ⟨k, k, fG3 n k k k4 k4 hp (by lia), by lia⟩
      · exact ⟨k, k, fG3o n k k k4 (by lia) hp (by lia), by lia⟩

def exists_good (n : ℕ) (hn : 7 ≤ n) :
    ∃ walk, Admissible n walk ∧ constrained n walk = n - Nat.sqrt (4 * n + 1) - 2 := by
  rcases Nat.lt_or_ge n 15 with h | h
  · exact small_all n hn (by omega)
  obtain ⟨w, h', ⟨walk, hA, hc⟩, hs⟩ := large n h
  refine ⟨walk, hA, ?_⟩
  have u := upper n walk hA
  have hsq : w + h' - 1 ≤ Nat.sqrt (4 * n + 1) := by
    rw [Nat.le_sqrt]
    rcases Nat.eq_zero_or_pos (w + h') with h0 | h0
    · rw [h0]; omega
    · obtain ⟨s, hs'⟩ : ∃ s, w + h' = s + 1 := ⟨w + h' - 1, by omega⟩
      rw [hs'] at hs ⊢
      simp only [Nat.add_sub_cancel]
      nlinarith
  omega

end OMA.Aux78527

theorem OMA.solution : type_of% @OMA.S_oeis_a078527.main := by
  intro n hn
  obtain ⟨walk, hA, hc⟩ := OMA.Aux78527.exists_good n hn
  refine ⟨⟨walk, hA, hc⟩, ?_⟩
  rintro m ⟨walk', hA', rfl⟩
  have := OMA.Aux78527.upper n walk' hA'
  omega
