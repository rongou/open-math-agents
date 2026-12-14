import OMAStatements.S_oeis_a350415
import Mathlib

open Finset


namespace DGR

open Classical

def q1 {V : Type} (G : V → V → Prop) : Prop := ∀ v, ¬ Relation.TransGen G v v

def Acy (n : ℕ) (G : Fin n → Fin n → Prop) : Prop := ∀ v, ¬ Relation.TransGen G v v

noncomputable def D (n : ℕ) : ℕ := Nat.card {G : Fin n → Fin n → Prop // Acy n G}

noncomputable def Rn (n : ℕ) : ℕ := Nat.card {G : Fin n → Fin n → Prop // OMA.S_oeis_a350415.P n G}

noncomputable def Dc (V : Type) : ℕ := Nat.card {G : V → V → Prop // q1 G}

lemma q2 {α β : Type} (r : α → α → Prop) (p : β → β → Prop) (f : α → β)
    (h : ∀ a b, r a b → p (f a) (f b)) {a b : α} (hab : Relation.TransGen r a b) :
    Relation.TransGen p (f a) (f b) :=
  Relation.TransGen.lift f (fun a b h' => h a b h') a b hab

lemma q3 {V W : Type} (e : V ≃ W) : Dc V = Dc W := by
  unfold Dc
  apply Nat.card_congr
  refine ⟨fun G => ⟨fun a b => G.1 (e.symm a) (e.symm b), ?_⟩, fun G => ⟨fun a b => G.1 (e a) (e b), ?_⟩, ?_, ?_⟩
  · intro w h
    apply G.2 (e.symm w)
    exact q2 _ G.1 e.symm (fun a b h => h) h
  · intro v h
    apply G.2 (e v)
    exact q2 _ G.1 e (fun a b h => h) h
  · intro G; apply Subtype.ext; funext a b; simp
  · intro G; apply Subtype.ext; funext a b; simp

lemma q4 {V : Type} [Fintype V] : Dc V = D (Fintype.card V) := by
  have e := Fintype.equivFin V
  rw [q3 e]; rfl


lemma q5 {V : Type} (T : Finset V) :
    ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card = if T = ∅ then 1 else 0 := by
  rw [sum_powerset_neg_one_pow_card]

lemma q6 (s : ℕ) :
    ∑ j ∈ range (s + 2), (-1 : ℤ) ^ (j + 1) * (j : ℤ) * ((s + 1).choose j : ℤ)
      = if s = 0 then 1 else 0 := by
  rw [sum_range_succ']
  have h : ∀ i ∈ range (s + 1),
      (-1 : ℤ) ^ (i + 1 + 1) * ((i + 1 : ℕ) : ℤ) * ((s + 1).choose (i + 1) : ℤ)
        = (s + 1 : ℤ) * (-1) ^ i * (s.choose i : ℤ) := by
    intro i _
    have := Nat.add_one_mul_choose_eq s i
    have h2 : ((s + 1 : ℕ) : ℤ) * (s.choose i : ℤ) = ((s + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) := by
      exact_mod_cast this
    rw [pow_succ, pow_succ]
    push_cast at h2 ⊢
    linear_combination (-(-1:ℤ)^i) * h2
  rw [sum_congr rfl h]
  have h3 : ∑ i ∈ range (s + 1), (s + 1 : ℤ) * (-1) ^ i * (s.choose i : ℤ)
      = (s + 1 : ℤ) * ∑ i ∈ range (s + 1), (-1 : ℤ) ^ i * (s.choose i : ℤ) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [h3]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have := Int.alternating_sum_range_choose (n := s)
    rw [this]; simp [hs.ne']

lemma q7 {V : Type} (T : Finset V) :
    ∑ S ∈ T.powerset, (-1 : ℤ) ^ (S.card + 1) * (S.card : ℤ) = if T.card = 1 then 1 else 0 := by
  rw [sum_powerset_apply_card (fun m => (-1 : ℤ) ^ (m + 1) * (m : ℤ))]
  simp only [nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos T.card with h | h
  · rw [h]; simp
  · obtain ⟨s, hs⟩ : ∃ s, T.card = s + 1 := ⟨T.card - 1, by omega⟩
    rw [hs]
    have := q6 s
    have e : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) * ((-1 : ℤ) ^ (m + 1) * (m : ℤ))
        = ∑ j ∈ range (s + 2), (-1 : ℤ) ^ (j + 1) * (j : ℤ) * ((s + 1).choose j : ℤ) := by
      apply sum_congr rfl; intro i _; ring
    rw [e, this]
    simp

lemma q8 {V : Type} [Finite V] [Nonempty V] (G : V → V → Prop) (hG : q1 G) :
    ∃ v, ∀ u, ¬ G u v := by
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  obtain ⟨v⟩ := ‹Nonempty V›
  have key : ∀ i m : ℕ, Relation.TransGen G (f^[i + m + 1] v) (f^[i] v) := by
    intro i m
    induction m with
    | zero =>
      have : f^[i + 0 + 1] v = f (f^[i] v) := by rw [add_zero, Function.iterate_succ_apply']
      rw [this]; exact Relation.TransGen.single (hf _)
    | succ m ih =>
      have : f^[i + (m + 1) + 1] v = f (f^[i + m + 1] v) := by
        rw [← Function.iterate_succ_apply' f]; congr 1
      rw [this]
      exact Relation.TransGen.head (hf _) ih
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] v)
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, j = i + m + 1 := ⟨j - i - 1, by omega⟩
    have := key i m
    rw [← heq] at this
    exact hG _ this
  · obtain ⟨m, rfl⟩ : ∃ m, i = j + m + 1 := ⟨i - j - 1, by omega⟩
    have := key j m
    rw [heq] at this
    exact hG _ this


lemma q9 {V : Type} (S : Finset V) (G : V → V → Prop) (hS : ∀ s ∈ S, ∀ u, ¬ G u s) :
    q1 G ↔ q1 (fun (y z : {x // x ∉ S}) => G y.1 z.1) := by
  constructor
  · intro h v hv
    exact h v.1 (q2 _ G Subtype.val (fun a b h => h) hv)
  · intro h v hv
    have hvS : v ∉ S := by
      intro hvS
      obtain ⟨u, hu⟩ := (Relation.transGen_iff _ _ _ |>.1 hv |> fun h => by
        rcases h with h | ⟨b, _, hb⟩
        · exact ⟨v, h⟩
        · exact ⟨b, hb⟩ : ∃ u, G u v)
      exact hS v hvS u hu
    have key : ∀ b, Relation.TransGen G v b → ∃ hb : b ∉ S,
        Relation.TransGen (fun (y z : {x // x ∉ S}) => G y.1 z.1) ⟨v, hvS⟩ ⟨b, hb⟩ := by
      intro b hb
      induction hb with
      | single hc =>
        have hcS : _ ∉ S := fun hh => hS _ hh _ hc
        exact ⟨hcS, Relation.TransGen.single hc⟩
      | tail _ hc ih =>
        obtain ⟨hbS, hbt⟩ := ih
        have hcS : _ ∉ S := fun hh => hS _ hh _ hc
        exact ⟨hcS, Relation.TransGen.tail hbt hc⟩
    obtain ⟨hb, hb2⟩ := key v hv
    exact h ⟨v, hvS⟩ hb2

noncomputable def q10 {V : Type} (S : Finset V) :
    {G : V → V → Prop // q1 G ∧ ∀ s ∈ S, ∀ u, ¬ G u s} ≃
      ({x // x ∈ S} → {x // x ∉ S} → Prop) × {H : {x // x ∉ S} → {x // x ∉ S} → Prop // q1 H} where
  toFun G := (fun s t => G.1 s.1 t.1, ⟨fun y z => G.1 y.1 z.1, (q9 S G.1 G.2.2).1 G.2.1⟩)
  invFun FH := ⟨fun u v => if hu : u ∈ S then (if hv : v ∉ S then FH.1 ⟨u, hu⟩ ⟨v, hv⟩ else False)
      else (if hv : v ∉ S then FH.2.1 ⟨u, hu⟩ ⟨v, hv⟩ else False), by
    have hS : ∀ s ∈ S, ∀ u, ¬ (fun u v => if hu : u ∈ S then (if hv : v ∉ S then FH.1 ⟨u, hu⟩ ⟨v, hv⟩ else False)
      else (if hv : v ∉ S then FH.2.1 ⟨u, hu⟩ ⟨v, hv⟩ else False)) u s := by
      intro s hs u
      simp [hs]
    refine ⟨?_, hS⟩
    rw [q9 S _ hS]
    have : (fun (y z : {x // x ∉ S}) => (fun u v => if hu : u ∈ S then (if hv : v ∉ S then FH.1 ⟨u, hu⟩ ⟨v, hv⟩ else False)
      else (if hv : v ∉ S then FH.2.1 ⟨u, hu⟩ ⟨v, hv⟩ else False)) y.1 z.1) = FH.2.1 := by
      funext y z
      simp [y.2, z.2]
    rw [this]; exact FH.2.2⟩
  left_inv G := by
    apply Subtype.ext
    funext u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have := G.2.2 v hv u; simp [hu, hv, this]
    · simp [hu, hv]
    · have := G.2.2 v hv u; simp [hu, hv, this]
    · simp [hu, hv]
  right_inv FH := by
    apply Prod.ext
    · funext s t; simp [s.2, t.2]
    · apply Subtype.ext; funext y z; simp [y.2, z.2]

lemma q11 {V : Type} [Fintype V] (S : Finset V) :
    Nat.card {G : V → V → Prop // q1 G ∧ ∀ s ∈ S, ∀ u, ¬ G u s}
      = 2 ^ (S.card * (Fintype.card V - S.card)) * Dc {x // x ∉ S} := by
  rw [Nat.card_congr (q10 S), Nat.card_prod]
  unfold Dc
  congr 1
  rw [Nat.card_fun, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [← pow_mul, mul_comm]


noncomputable def q12 {V : Type} [Fintype V] (G : V → V → Prop) : Finset V :=
  univ.filter (fun v => ∀ u, ¬ G u v)

noncomputable def q13 (V : Type) [Fintype V] : Finset (V → V → Prop) :=
  univ.filter (fun G => q1 G)

lemma q14 {V : Type} [Fintype V] (S : Finset V) :
    Nat.card {G : V → V → Prop // q1 G ∧ ∀ s ∈ S, ∀ u, ¬ G u s}
      = ∑ G ∈ q13 V, if S ⊆ q12 G then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  rw [q13, sum_filter]
  apply sum_congr rfl
  intro G _
  by_cases h1 : q1 G
  · by_cases h2 : S ⊆ q12 G
    · have : ∀ s ∈ S, ∀ u, ¬ G u s := fun s hs u => (mem_filter.1 (h2 hs)).2 u
      rw [if_pos (And.intro h1 this), if_pos h1, if_pos h2]
    · have : ¬ ∀ s ∈ S, ∀ u, ¬ G u s := by
        intro hh; apply h2; intro s hs; simp [q12, hh s hs]
      simp [h1, h2, this]
  · simp [h1]

lemma q15 {V : Type} [Fintype V] (w : ℕ → ℤ) :
    ∑ S ∈ (univ : Finset V).powerset,
        w S.card * (Nat.card {G : V → V → Prop // q1 G ∧ ∀ s ∈ S, ∀ u, ¬ G u s} : ℤ)
      = ∑ G ∈ q13 V, ∑ S ∈ (q12 G).powerset, w S.card := by
  have h : ∀ S : Finset V, w S.card * (Nat.card {G : V → V → Prop // q1 G ∧ ∀ s ∈ S, ∀ u, ¬ G u s} : ℤ)
      = ∑ G ∈ q13 V, if S ⊆ q12 G then w S.card else 0 := by
    intro S
    rw [q14, Nat.cast_sum, mul_sum]
    apply sum_congr rfl; intro G _
    split_ifs <;> simp
  rw [sum_congr rfl (fun S _ => h S), sum_comm]
  apply sum_congr rfl; intro G _
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext S; simp [mem_powerset]

lemma q16 {V : Type} [Fintype V] [Nonempty V] (G) (hG : G ∈ q13 V) : q12 G ≠ ∅ := by
  have h : q1 G := (mem_filter.1 hG).2
  obtain ⟨v, hv⟩ := q8 G h
  intro he
  have : v ∈ q12 G := by simp [q12, hv]
  rw [he] at this; simp at this

theorem rob (n : ℕ) : ∑ k ∈ range (n+1), (-1:ℤ)^k * (n.choose k) * 2^(k*(n-k)) * D (n-k)
    = if n = 0 then 1 else 0 := by
  have h := q15 (V := Fin n) (fun k => (-1 : ℤ) ^ k)
  have hl : ∑ S ∈ (univ : Finset (Fin n)).powerset,
        (fun k => (-1 : ℤ) ^ k) S.card * (Nat.card {G : Fin n → Fin n → Prop // q1 G ∧ ∀ s ∈ S, ∀ u, ¬ G u s} : ℤ)
      = ∑ k ∈ range (n+1), (-1:ℤ)^k * (n.choose k) * 2^(k*(n-k)) * D (n-k) := by
    have : ∀ S ∈ (univ : Finset (Fin n)).powerset,
        (fun k => (-1 : ℤ) ^ k) S.card * (Nat.card {G : Fin n → Fin n → Prop // q1 G ∧ ∀ s ∈ S, ∀ u, ¬ G u s} : ℤ)
        = (fun k => (-1:ℤ)^k * 2^(k*(n-k)) * D (n-k)) S.card := by
      intro S _
      rw [q11, q4]
      simp [Fintype.card_fin]
      ring
    rw [sum_congr rfl this, sum_powerset_apply_card (fun k => (-1:ℤ)^k * 2^(k*(n-k)) * D (n-k))]
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply sum_congr rfl; intro k _; ring
  rw [← hl, h]
  simp only [q5]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∀ G ∈ q13 (Fin 0), q12 G = ∅ := by
      intro G _; simp [q12]
    rw [sum_congr rfl (fun G hG => by rw [this G hG])]
    simp only [if_true, sum_const, nsmul_eq_mul, mul_one]
    have : q13 (Fin 0) = univ := by
      ext G; simp [q13, q1]
    rw [this]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [sum_congr rfl (fun G hG => by rw [if_neg (q16 G hG)])]
    simp [hn.ne']


lemma q17 (n : ℕ) : Rn n = ((q13 (Fin n)).filter (fun G => (q12 G).card = 1)).card := by
  unfold Rn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg card
  ext G
  rw [mem_filter, mem_filter, q13, mem_filter]
  simp only [mem_univ, true_and, OMA.S_oeis_a350415.P, card_eq_one]
  constructor
  · rintro ⟨h1, v, hv, hu⟩
    refine ⟨h1, v, ?_⟩
    ext w
    simp only [q12, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => hu w h, fun h => h ▸ hv⟩
  · rintro ⟨h1, v, hv⟩
    have hmem : ∀ w, (∀ u, ¬ G u w) ↔ w = v := by
      intro w
      have := Finset.ext_iff.1 hv w
      simpa [q12] using this
    exact ⟨h1, v, (hmem v).2 rfl, fun w hw => (hmem w).1 hw⟩

theorem rob1 (n : ℕ) : ∑ k ∈ range (n+1), (-1:ℤ)^(k+1) * k * (n.choose k) * 2^(k*(n-k)) * D (n-k)
    = Rn n := by
  have h := q15 (V := Fin n) (fun k : ℕ => (-1 : ℤ) ^ (k + 1) * (k : ℤ))
  have hl : ∑ S ∈ (univ : Finset (Fin n)).powerset,
        (fun k : ℕ => (-1 : ℤ) ^ (k + 1) * (k : ℤ)) S.card * (Nat.card {G : Fin n → Fin n → Prop // q1 G ∧ ∀ s ∈ S, ∀ u, ¬ G u s} : ℤ)
      = ∑ k ∈ range (n+1), (-1:ℤ)^(k+1) * k * (n.choose k) * 2^(k*(n-k)) * D (n-k) := by
    have : ∀ S ∈ (univ : Finset (Fin n)).powerset,
        (fun k : ℕ => (-1 : ℤ) ^ (k + 1) * (k : ℤ)) S.card * (Nat.card {G : Fin n → Fin n → Prop // q1 G ∧ ∀ s ∈ S, ∀ u, ¬ G u s} : ℤ)
        = (fun k : ℕ => (-1:ℤ)^(k+1) * k * 2^(k*(n-k)) * D (n-k)) S.card := by
      intro S _
      rw [q11, q4]
      simp [Fintype.card_fin]
      ring
    rw [sum_congr rfl this, sum_powerset_apply_card (fun k : ℕ => (-1:ℤ)^(k+1) * k * 2^(k*(n-k)) * D (n-k))]
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply sum_congr rfl; intro k _; ring
  rw [← hl, h]
  simp only [q7]
  rw [q17, card_filter]
  push_cast
  rfl

end DGR



namespace DGB
open Classical
open OMA.S_oeis_a350415

abbrev Rel (n : ℕ) := Fin n → Fin n → Prop

noncomputable def Rn (n : ℕ) : ℕ := Nat.card {G : Fin n → Fin n → Prop // P n G}

/-- ancestors rank -/
noncomputable def rk {n : ℕ} (G : Rel n) (u : Fin n) : ℕ :=
  (univ.filter (fun w => Relation.TransGen G w u)).card

theorem q18 {n : ℕ} (G : Rel n) (hG : ∀ v, ¬ Relation.TransGen G v v) {u v : Fin n}
    (h : G u v) : rk G u < rk G v := by
  unfold rk
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨u, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact Relation.TransGen.single h
    · simp only [mem_filter, mem_univ, true_and]
      exact hG u
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact hw.tail h

theorem q19 {n : ℕ} (G : Rel n) (hG : ∀ v, ¬ Relation.TransGen G v v) :
    ∃ τ : Equiv.Perm (Fin n), ∀ u v, G u v → τ u < τ v := by
  let κ : Fin n → ℕ := fun u => rk G u * n + u
  have hκ : ∀ u v, G u v → κ u < κ v := by
    intro u v h
    have := q18 G hG h
    have hu := u.2
    show rk G u * n + u < rk G v * n + v
    nlinarith
  have hinj : Function.Injective κ := by
    intro u v h
    have h1 : rk G u * n + u = rk G v * n + v := h
    have hu := u.2
    have hv := v.2
    have : rk G u = rk G v := by
      rcases lt_trichotomy (rk G u) (rk G v) with h3 | h3 | h3
      · exfalso; nlinarith
      · exact h3
      · exfalso; nlinarith
    rw [this] at h1
    exact Fin.ext (by omega)
  have hmono : StrictMono (κ ∘ Tuple.sort κ) :=
    (Tuple.monotone_sort κ).strictMono_of_injective (hinj.comp (Tuple.sort κ).injective)
  refine ⟨(Tuple.sort κ)⁻¹, fun u v h => ?_⟩
  have := hκ u v h
  have e1 : κ u = (κ ∘ Tuple.sort κ) ((Tuple.sort κ)⁻¹ u) := by simp
  have e2 : κ v = (κ ∘ Tuple.sort κ) ((Tuple.sort κ)⁻¹ v) := by simp
  rw [e1, e2] at this
  exact hmono.lt_iff_lt.mp this

/-- support of a relation as unordered pairs -/
noncomputable def q20 {n : ℕ} (G : Rel n) : Finset (Sym2 (Fin n)) :=
  univ.filter (fun p => ∃ u v, p = s(u, v) ∧ G u v)

theorem q21 {n : ℕ} (G : Rel n) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ u v, G u v → τ u < τ v) (u v : Fin n) :
    G u v ↔ s(u, v) ∈ q20 G ∧ τ u < τ v := by
  constructor
  · intro h
    exact ⟨by simp only [q20, mem_filter, mem_univ, true_and]; exact ⟨u, v, rfl, h⟩,
      hτ u v h⟩
  · rintro ⟨h1, h2⟩
    simp only [q20, mem_filter, mem_univ, true_and] at h1
    obtain ⟨a, b, hab, hG⟩ := h1
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hG
    · exact absurd (hτ _ _ hG) (not_lt.mpr h2.le)


def Inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : Rel n) : Prop := ∀ u v, G (σ u) (σ v) ↔ G u v

noncomputable def Fx {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Rel n) :=
  univ.filter (fun G => P n G ∧ Inv σ G)

noncomputable def q22 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
  univ.filter (fun E => (∀ p ∈ E, ¬ p.IsDiag) ∧ ∀ p, p ∈ E ↔ Sym2.map σ p ∈ E)

theorem q23 {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : Rel n)
    (hG : ∀ v, ¬ Relation.TransGen G v v) (hI : Inv σ G) : q20 G ∈ q22 σ := by
  simp only [q22, mem_filter, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [q20, mem_filter, mem_univ, true_and] at hp
    obtain ⟨u, v, rfl, h⟩ := hp
    simp only [Sym2.mk_isDiag_iff]
    rintro rfl
    exact hG u (Relation.TransGen.single h)
  · intro p
    induction p using Sym2.ind with
    | _ u v =>
      simp only [q20, mem_filter, mem_univ, true_and, Sym2.map_mk]
      constructor
      · rintro ⟨x, y, hab, h⟩
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨σ u, σ v, rfl, (hI u v).2 h⟩
        · exact ⟨σ v, σ u, Sym2.eq_swap, (hI v u).2 h⟩
      · rintro ⟨x, y, hab, h⟩
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨u, v, rfl, by rw [← hI u v, h1, h2]; exact h⟩
        · exact ⟨v, u, Sym2.eq_swap, by rw [← hI v u, h2, h1]; exact h⟩

theorem q24 {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fx σ).card ≤ n.factorial * (q22 σ).card := by
  have key : ∀ G : Rel n, ∃ τ : Equiv.Perm (Fin n), (∀ v, ¬ Relation.TransGen G v v) →
      ∀ u v, G u v → τ u < τ v := by
    intro G
    by_cases h : ∀ v, ¬ Relation.TransGen G v v
    · obtain ⟨τ, hτ⟩ := q19 G h
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose τ hτ using key
  have : (Fx σ).card ≤ (univ ×ˢ q22 σ : Finset (Equiv.Perm (Fin n) × Finset (Sym2 (Fin n)))).card := by
    apply card_le_card_of_injOn (fun G => (τ G, q20 G))
    · intro G hG
      simp only [Fx, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hG
      simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and,
        mem_coe]
      exact q23 σ G hG.1.1 hG.2
    · intro G hG H hH hGH
      simp only [Fx, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hG hH
      simp only [Prod.mk.injEq] at hGH
      obtain ⟨h1, h2⟩ := hGH
      funext u v
      apply propext
      rw [q21 G (τ G) (hτ G hG.1.1) u v, q21 H (τ H) (hτ H hH.1.1) u v, h1, h2]
  simpa [card_product, Fintype.card_perm] using this


theorem q25 {α : Type} [Fintype α] (f : α → α) (hf : Function.Injective f)
    (Pf : Finset α)
    (hd : ∀ p q, Relation.EqvGen (fun p q => q = f p) p q → (p ∈ Pf ↔ q ∈ Pf)) :
    ∃ r : ℕ, (univ.filter (fun E : Finset α => E ⊆ Pf ∧ ∀ p, p ∈ E ↔ f p ∈ E)).card ≤ 2 ^ r ∧
      2 * r ≤ Pf.card + (Pf.filter (fun p => f p = p)).card := by
  let S : Setoid α := Relation.EqvGen.setoid (fun p q => q = f p)
  let rep : α → α := fun p => (Quotient.mk S p).out
  have hrep1 : ∀ p, Relation.EqvGen (fun p q => q = f p) (rep p) p := fun p =>
    Quotient.mk_out (s := S) p
  have hrep2 : ∀ p q, Relation.EqvGen (fun p q => q = f p) p q → rep p = rep q := by
    intro p q h
    have : Quotient.mk S p = Quotient.mk S q := Quotient.sound h
    simp only [rep, this]
  have hfr : ∀ p, Relation.EqvGen (fun p q => q = f p) p (f p) := fun p =>
    Relation.EqvGen.rel _ _ rfl
  let R : Finset α := Pf.image rep
  have hRP : ∀ r ∈ R, r ∈ Pf := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    exact (hd _ _ (hrep1 p)).2 hp
  have hrr : ∀ r ∈ R, rep r = r := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    exact hrep2 _ _ (hrep1 p)
  refine ⟨R.card, ?_, ?_⟩
  · have : (univ.filter (fun E : Finset α => E ⊆ Pf ∧ ∀ p, p ∈ E ↔ f p ∈ E)).card ≤
        R.powerset.card := by
      apply card_le_card_of_injOn (fun E => E.filter (fun p => p ∈ R))
      · intro E hE
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff]
        intro x hx
        simp only [coe_filter] at hx
        exact hx.2
      · intro E hE E' hE' h
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hE hE'
        have inv : ∀ (E : Finset α), (∀ p, p ∈ E ↔ f p ∈ E) → ∀ p q,
            Relation.EqvGen (fun p q => q = f p) p q → (p ∈ E ↔ q ∈ E) := by
          intro E hE p q hpq
          induction hpq with
          | rel x y h => rw [h]; exact hE x
          | refl x => exact Iff.rfl
          | symm x y _ ih => exact ih.symm
          | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
        ext p
        by_cases hp : p ∈ Pf
        · have hR : rep p ∈ R := mem_image_of_mem _ hp
          have e1 := inv E hE.2 _ _ (hrep1 p)
          have e2 := inv E' hE'.2 _ _ (hrep1 p)
          have e3 : rep p ∈ E ↔ rep p ∈ E' := by
            have := congrArg (fun F => rep p ∈ F) h
            simpa [hR] using this
          rw [← e1, ← e2, e3]
        · exact ⟨fun h1 => absurd (hE.1 h1) hp, fun h1 => absurd (hE'.1 h1) hp⟩
    simpa [card_powerset] using this
  · -- counting orbits
    have hsplit := card_filter_add_card_filter_not (s := R) (fun r => f r = r)
    have h1 : (R.filter (fun r => f r = r)).card ≤ (Pf.filter (fun p => f p = p)).card := by
      apply card_le_card
      intro r hr
      simp only [mem_filter] at hr ⊢
      exact ⟨hRP r hr.1, hr.2⟩
    have h2 : 2 * (R.filter (fun r => ¬ f r = r)).card ≤
        (Pf.filter (fun p => ¬ f p = p)).card := by
      have : ((R.filter (fun r => ¬ f r = r)) ×ˢ (univ : Finset Bool)).card ≤
          (Pf.filter (fun p => ¬ f p = p)).card := by
        apply card_le_card_of_injOn (fun x => if x.2 then f x.1 else x.1)
        · intro x hx
          simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_setOf_eq,
            coe_univ, Set.mem_univ, and_true] at hx
          simp only [coe_filter, Set.mem_setOf_eq]
          obtain ⟨hx1, hx2⟩ := hx
          cases hb : x.2
          · simp only [Bool.false_eq_true, if_false]
            exact ⟨hRP _ hx1, hx2⟩
          · simp only [if_true]
            refine ⟨(hd _ _ (hfr _)).1 (hRP _ hx1), fun h => hx2 (hf h)⟩
        · rintro ⟨r, b⟩ hx ⟨r', b'⟩ hx' h
          simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_setOf_eq,
            coe_univ, Set.mem_univ, and_true] at hx hx'
          have hrep : ∀ r ∈ R, rep (f r) = r := fun r hr =>
            ((hrep2 _ _ (hfr r)).symm).trans (hrr r hr)
          cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at h
          · simp [h]
          · exfalso
            have e1 := hrep r' hx'.1
            rw [← h, hrr r hx.1] at e1
            subst e1
            exact hx'.2 h.symm
          · exfalso
            have e1 := hrep r hx.1
            rw [h, hrr r' hx'.1] at e1
            subst e1
            exact hx.2 h
          · simp [hf h]
      rw [card_product, card_univ, Fintype.card_bool] at this
      omega
    have hsplitP := card_filter_add_card_filter_not (s := Pf) (fun p => f p = p)
    omega


noncomputable def q26 (n : ℕ) : Finset (Sym2 (Fin n)) := univ.filter (fun p => ¬ p.IsDiag)

noncomputable def q27 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Sym2 (Fin n)) :=
  (q26 n).filter (fun p => Sym2.map σ p = p)

noncomputable def q28 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter (fun x => ¬ σ x = x)

theorem q29 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ r : ℕ, (q22 σ).card ≤ 2 ^ r ∧ 2 * r ≤ (q26 n).card + (q27 σ).card := by
  have hinj : Function.Injective (Sym2.map σ) := Sym2.map.injective σ.injective
  obtain ⟨r, h1, h2⟩ := q25 (Sym2.map σ) hinj (q26 n) (by
    intro p q h
    induction h with
    | rel x y h => rw [h]; simp only [q26, mem_filter, mem_univ, true_and]
                   rw [Sym2.isDiag_map σ.injective]
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2)
  refine ⟨r, le_trans (card_le_card ?_) h1, by unfold q27; convert h2⟩
  intro E hE
  simp only [q22, mem_filter, mem_univ, true_and] at hE
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun p hp => ?_, hE.2⟩
  simp only [q26, mem_filter, mem_univ, true_and]
  exact hE.1 p hp

theorem q30 (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

theorem q31 (n : ℕ) : (q26 n).card = n.choose 2 := by
  have := Sym2.card_subtype_not_diag (α := Fin n)
  rw [Fintype.card_subtype] at this
  simpa [q26] using this

theorem q32 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    2 * (q27 σ).card ≤ (n - (q28 σ).card) * (n - (q28 σ).card - 1) + (q28 σ).card := by
  have hk0 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun x => σ x = x)
  simp only [card_univ, Fintype.card_fin] at hk0
  set Fd : Finset (Fin n) := univ.filter (fun x => σ x = x) with hFd
  have hk : Fd.card = n - (q28 σ).card := by
    simp only [q28]
    omega
  set M2 : Finset (Fin n) := univ.filter (fun u => σ u ≠ u ∧ σ (σ u) = u) with hM2
  have hM2le : M2.card ≤ (q28 σ).card := by
    apply card_le_card
    intro u hu
    simp only [hM2, q28, mem_filter, mem_univ, true_and] at hu ⊢
    exact hu.1
  have hsub : q27 σ ⊆ Fd.offDiag.image Sym2.mk.uncurry ∪ M2.image (fun u => s(u, σ u)) := by
    intro p hp
    simp only [q27, q26, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hnd, hfix⟩ := hp
    induction p using Sym2.ind with
    | _ u v =>
      simp only [Sym2.mk_isDiag_iff] at hnd
      simp only [Sym2.map_mk, Sym2.eq_iff] at hfix
      simp only [mem_union, mem_image, mem_offDiag]
      rcases hfix with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨(u, v), ⟨by simp [hFd, h1], by simp [hFd, h2], hnd⟩, rfl⟩
      · right
        refine ⟨u, ?_, by rw [h1]⟩
        simp only [hM2, mem_filter, mem_univ, true_and]
        refine ⟨fun h => hnd (by rw [← h1, h]), ?_⟩
        rw [h1, h2]
  have c1 : 2 * (Fd.offDiag.image Sym2.mk.uncurry).card = Fd.offDiag.card :=
    Sym2.two_mul_card_image_offDiag Fd
  have c2 : 2 * (M2.image (fun u => s(u, σ u))).card ≤ M2.card := by
    apply mul_card_image_le_card
    intro b hb
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
    simp only [hM2, mem_filter, mem_univ, true_and] at hu
    have hne : u ≠ σ u := fun h => hu.1 h.symm
    have hsub2 : ({u, σ u} : Finset (Fin n)) ⊆ M2.filter (fun a => s(a, σ a) = s(u, σ u)) := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      simp only [hM2, mem_filter, mem_univ, true_and]
      rcases ha with rfl | rfl
      · exact ⟨hu, rfl⟩
      · refine ⟨⟨fun h => hne (by rw [hu.2] at h; exact h), ?_⟩, ?_⟩
        · exact congrArg σ hu.2
        · rw [hu.2]; exact Sym2.eq_swap
    have := card_le_card hsub2
    rwa [card_pair hne] at this
  have c3 : Fd.offDiag.card = Fd.card * Fd.card - Fd.card := offDiag_card Fd
  have c4 := card_le_card hsub
  have c5 := card_union_le (Fd.offDiag.image Sym2.mk.uncurry) (M2.image (fun u => s(u, σ u)))
  rw [hk] at c3
  have e : (n - (q28 σ).card) * (n - (q28 σ).card - 1) =
      (n - (q28 σ).card) * (n - (q28 σ).card) - (n - (q28 σ).card) := by
    rw [Nat.mul_sub_one]
  generalize (n - (q28 σ).card) * (n - (q28 σ).card) = A at c3 e
  generalize (n - (q28 σ).card) * (n - (q28 σ).card - 1) = B at e ⊢
  omega

theorem q33 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Fx σ).card : ℝ) ≤ (n.factorial : ℝ) *
      (2:ℝ) ^ (((n.choose 2 : ℝ) + (((n - (q28 σ).card).choose 2 : ℕ) : ℝ) +
        ((q28 σ).card : ℝ) / 2) / 2) := by
  obtain ⟨r, h1, h2⟩ := q29 σ
  have h3 := q24 σ
  have h4 := q32 σ
  have h5 := q30 (n - (q28 σ).card)
  have h6 := q31 n
  have hc : (Fx σ).card ≤ n.factorial * 2 ^ r := h3.trans (Nat.mul_le_mul_left _ h1)
  have hr : (r : ℝ) ≤ ((n.choose 2 : ℝ) + (((n - (q28 σ).card).choose 2 : ℕ) : ℝ) +
        ((q28 σ).card : ℝ) / 2) / 2 := by
    have : 2 * r ≤ n.choose 2 + (n - (q28 σ).card).choose 2 +
        ((q28 σ).card + 1) / 2 + 1 := by omega
    have h7 : 4 * r ≤ 2 * n.choose 2 + 2 * (n - (q28 σ).card).choose 2 + (q28 σ).card := by
      omega
    have h8 : (4 * r : ℝ) ≤ 2 * (n.choose 2 : ℝ) + 2 * (((n - (q28 σ).card).choose 2 : ℕ) : ℝ) +
        ((q28 σ).card : ℝ) := by exact_mod_cast h7
    linarith
  calc ((Fx σ).card : ℝ) ≤ ((n.factorial * 2 ^ r : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (n.factorial : ℝ) * (2:ℝ) ^ (r : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr

theorem q34 {n : ℕ} (S : Finset (Fin n)) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ a, a ∉ S → σ a = a)).card =
      S.card.factorial := by
  have h1 := Fintype.card_subtype (α := Equiv.Perm (Fin n))
    (fun σ => ∀ a, a ∉ S → σ a = a)
  rw [← h1]
  have e := Equiv.Perm.subtypeEquivSubtypePerm (fun a : Fin n => a ∈ S)
  rw [← Fintype.card_congr e, Fintype.card_perm]
  simp

theorem q35 {n : ℕ} (m : ℕ) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => (q28 σ).card = m)).card ≤ n ^ m := by
  have hsub : univ.filter (fun σ : Equiv.Perm (Fin n) => (q28 σ).card = m) ⊆
      (powersetCard m (univ : Finset (Fin n))).biUnion
        (fun S => univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ a, a ∉ S → σ a = a)) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and,
      mem_filter, mem_univ]
    refine ⟨q28 σ, hσ, fun a ha => ?_⟩
    by_contra h
    exact ha (by simp [q28, h])
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ S ∈ powersetCard m (univ : Finset (Fin n)),
        (univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ a, a ∉ S → σ a = a)).card :=
        card_biUnion_le
    _ = ∑ S ∈ powersetCard m (univ : Finset (Fin n)), m.factorial := by
        apply sum_congr rfl
        intro S hS
        rw [q34, (mem_powersetCard.mp hS).2]
    _ = n.descFactorial m := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin,
          Nat.descFactorial_eq_factorial_mul_choose, smul_eq_mul, mul_comm]
    _ ≤ n ^ m := Nat.descFactorial_le_pow n m

theorem q36 {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ ≠ 1) :
    2 ≤ (q28 σ).card ∧ (q28 σ).card ≤ n := by
  refine ⟨?_, by simpa using card_le_univ (q28 σ)⟩
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra hc
    push_neg at hc
    exact h (Equiv.ext hc)
  have hy : σ x ≠ σ (σ x) := fun e => hx (σ.injective e).symm
  have : ({x, σ x} : Finset (Fin n)) ⊆ q28 σ := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    simp only [q28, mem_filter, mem_univ, true_and]
    rcases ha with rfl | rfl
    · exact hx
    · exact fun e => hy e.symm
  have h2 := card_le_card this
  rwa [card_pair (Ne.symm hx)] at h2

instance relAct (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Rel n) where
  smul σ G := fun u v => G (σ⁻¹ u) (σ⁻¹ v)
  one_smul G := by
    funext u v
    change G ((1 : Equiv.Perm (Fin n))⁻¹ u) ((1 : Equiv.Perm (Fin n))⁻¹ v) = G u v
    simp
  mul_smul σ τ G := by
    funext u v
    change G ((σ * τ)⁻¹ u) ((σ * τ)⁻¹ v) = G (τ⁻¹ (σ⁻¹ u)) (τ⁻¹ (σ⁻¹ v))
    simp [mul_inv_rev]

theorem q37 {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : Rel n) (u v : Fin n) :
    (σ • G) u v = G (σ⁻¹ u) (σ⁻¹ v) := rfl

theorem q38 {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : Rel n) (h : P n G) : P n (σ • G) := by
  obtain ⟨h1, v, hv, hv2⟩ := h
  refine ⟨fun w hw => ?_, σ v, fun u => ?_, fun w hw => ?_⟩
  · have := Relation.TransGen.lift (p := G) (fun x : Fin n => σ⁻¹ x) (fun _ _ hab => hab) _ _ hw
    exact h1 _ this
  · rw [q37]; simpa using hv (σ⁻¹ u)
  · have := hv2 (σ⁻¹ w) (fun u => by
      have := hw (σ u)
      rw [q37] at this
      simpa using this)
    rw [← this]; simp

theorem q39 {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : Rel n) : σ • G = G ↔ Inv σ G := by
  constructor
  · intro h u v
    have := congrFun (congrFun h (σ u)) (σ v)
    rw [q37] at this
    exact (by simpa using this : G u v ↔ G (σ u) (σ v)).symm
  · intro h
    funext u v
    apply propext
    rw [q37]
    have := h (σ⁻¹ u) (σ⁻¹ v)
    exact (by simpa using this : G u v ↔ G (σ⁻¹ u) (σ⁻¹ v)).symm

def TT (n : ℕ) : SubMulAction (Equiv.Perm (Fin n)) (Rel n) where
  carrier := {G | P n G}
  smul_mem' σ G h := q38 σ G h

noncomputable instance (n : ℕ) : Fintype (TT n) := Fintype.ofFinite _

theorem q40 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fintype.card (MulAction.fixedBy (TT n) σ) = (Fx σ).card := by
  rw [← Fintype.card_coe (Fx σ)]
  apply Fintype.card_congr
  exact
    { toFun := fun x => ⟨x.1.1, by
        have h1 : σ • x.1 = x.1 := x.2
        have h2 : σ • x.1.1 = x.1.1 := congrArg Subtype.val h1
        simp only [Fx, mem_filter, mem_univ, true_and]
        exact ⟨x.1.2, (q39 σ _).1 h2⟩⟩
      invFun := fun G => ⟨⟨G.1, by
          have := G.2
          simp only [Fx, mem_filter, mem_univ, true_and] at this
          exact this.1⟩, by
          have := G.2
          simp only [Fx, mem_filter, mem_univ, true_and] at this
          show σ • (⟨G.1, _⟩ : TT n) = _
          apply Subtype.ext
          exact (q39 σ _).2 this.2⟩
      left_inv := fun x => rfl
      right_inv := fun G => rfl }

theorem q41 {n : ℕ} (G : Rel n) :
    orbit n G = MulAction.orbit (Equiv.Perm (Fin n)) G := by
  ext H
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    funext u v
    rw [q37]
    simp only [inv_inv]
    exact (propext (hσ u v)).symm
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun u v => ?_⟩
    rw [← hσ, q37]

theorem q42 (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (TT n)) = a n := by
  let ψ : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (TT n) → Set (Rel n) :=
    fun x => Subtype.val '' x.orbit
  have hinj : Function.Injective ψ := by
    intro x y h
    apply MulAction.orbitRel.Quotient.orbit_injective
    exact Set.image_injective.mpr Subtype.val_injective h
  have hrange : Set.range ψ = {s | ∃ G, P n G ∧ s = orbit n G} := by
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨G, rfl⟩ := Quotient.exists_rep x
      refine ⟨G.1, G.2, ?_⟩
      simp only [ψ]
      rw [q41]
      change Subtype.val '' MulAction.orbitRel.Quotient.orbit (Quotient.mk'' G) = _
      rw [MulAction.orbitRel.Quotient.orbit_mk]
      ext H
      simp only [Set.mem_image, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨K, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, rfl⟩
      · rintro ⟨g, rfl⟩
        exact ⟨g • G, ⟨g, rfl⟩, rfl⟩
    · rintro ⟨G, hG, rfl⟩
      refine ⟨Quotient.mk'' (⟨G, hG⟩ : TT n), ?_⟩
      simp only [ψ]
      rw [q41, MulAction.orbitRel.Quotient.orbit_mk]
      ext H
      simp only [Set.mem_image, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨K, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, rfl⟩
      · rintro ⟨g, rfl⟩
        exact ⟨g • (⟨G, hG⟩ : TT n), ⟨g, rfl⟩, rfl⟩
  unfold a
  rw [← hrange, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofInjective ψ hinj)

theorem q43 (n : ℕ) : ∑ σ : Equiv.Perm (Fin n), (Fx σ).card = n.factorial * a n := by
  classical
  have := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n)) (TT n)
  simp only [q40, Fintype.card_perm, Fintype.card_fin] at this
  rw [this, ← q42, Nat.card_eq_fintype_card, mul_comm]

theorem q44 (n : ℕ) : Rn n = (Fx (1 : Equiv.Perm (Fin n))).card := by
  unfold Rn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext G
  simp only [Fx, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h, fun u v => Iff.rfl⟩, fun h => h.1⟩

theorem burn (n : ℕ) (hn : 1 ≤ n) : Rn n ≤ n.factorial * a n ∧
    ((n.factorial * a n : ℕ) : ℝ) ≤ Rn n + ∑ m ∈ Icc 2 n, (n:ℝ)^m * n.factorial *
      (2:ℝ) ^ (((n.choose 2 : ℝ) + ((n-m).choose 2 : ℝ) + (m:ℝ)/2) / 2) := by
  have hb := q43 n
  have hsplit : ∑ σ : Equiv.Perm (Fin n), (Fx σ).card =
      (Fx (1 : Equiv.Perm (Fin n))).card +
        ∑ σ ∈ univ.erase (1 : Equiv.Perm (Fin n)), (Fx σ).card :=
    (add_sum_erase _ _ (mem_univ _)).symm
  refine ⟨?_, ?_⟩
  · rw [q44, ← hb, hsplit]; omega
  · rw [← hb, hsplit, q44]
    push_cast
    apply add_le_add le_rfl
    have hmaps : ∀ σ ∈ univ.erase (1 : Equiv.Perm (Fin n)), (q28 σ).card ∈ Icc 2 n := by
      intro σ hσ
      have := q36 σ (ne_of_mem_erase hσ)
      simp only [mem_Icc]; exact this
    rw [← sum_fiberwise_of_maps_to hmaps]
    push_cast
    apply sum_le_sum
    intro m hm
    have hm2 := mem_Icc.mp hm
    have hbound : ∀ σ ∈ (univ.erase (1 : Equiv.Perm (Fin n))).filter
        (fun σ => (q28 σ).card = m), ((Fx σ).card : ℝ) ≤ (n.factorial : ℝ) *
        (2:ℝ) ^ (((n.choose 2 : ℝ) + ((n-m).choose 2 : ℝ) + (m:ℝ)/2) / 2) := by
      intro σ hσ
      have h1 := q33 σ
      rw [(mem_filter.mp hσ).2] at h1
      exact h1
    have := sum_le_card_nsmul _ _ _ hbound
    refine this.trans ?_
    rw [nsmul_eq_mul]
    have hc : (((univ.erase (1 : Equiv.Perm (Fin n))).filter
        (fun σ => (q28 σ).card = m)).card : ℝ) ≤ (n:ℝ)^m := by
      have h1 : ((univ.erase (1 : Equiv.Perm (Fin n))).filter
          (fun σ => (q28 σ).card = m)).card ≤ n ^ m :=
        le_trans (card_le_card (fun σ hσ => by
          simp only [mem_filter, mem_univ, true_and] at hσ ⊢
          exact hσ.2)) (q35 m)
      exact_mod_cast h1
    have hpos : (0:ℝ) ≤ (n.factorial : ℝ) *
        (2:ℝ) ^ (((n.choose 2 : ℝ) + ((n-m).choose 2 : ℝ) + (m:ℝ)/2) / 2) := by positivity
    calc _ ≤ (n:ℝ)^m * ((n.factorial : ℝ) *
        (2:ℝ) ^ (((n.choose 2 : ℝ) + ((n-m).choose 2 : ℝ) + (m:ℝ)/2) / 2)) :=
          mul_le_mul_of_nonneg_right hc hpos
      _ = _ := by ring

end DGB


section
open Finset Filter Topology

namespace DGA

noncomputable def la (k : ℕ) : ℝ := (-1) ^ k / ((2:ℝ) ^ (k * (k - 1) / 2) * k.factorial)
noncomputable def lam (x : ℝ) : ℝ := OMA.S_oeis_a350415.lam x

lemma q45 (k : ℕ) : |la k| ≤ 1 / k.factorial := by
  unfold la
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

lemma q46 (x : ℝ) : Summable (fun k => |la k * x ^ k|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (Real.summable_pow_div_factorial |x|)
  rw [abs_mul, abs_pow, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left (q45 k) (by positivity)

lemma q47 (x : ℝ) : HasSum (fun k => la k * x ^ k) (lam x) := by
  have h := (q46 x).of_abs.hasSum
  have e : lam x = ∑' k, la k * x ^ k := by
    unfold lam OMA.S_oeis_a350415.lam
    refine tsum_congr fun k => ?_
    unfold la; ring
  rw [e]; exact h

/-- the size of the terms -/
noncomputable def tt (x : ℝ) (k : ℕ) : ℝ := |la k| * x ^ k

lemma q48 (k : ℕ) : |la (k + 1)| * (((k:ℝ) + 1) * 2 ^ k) = |la k| := by
  unfold la
  rw [abs_div, abs_div, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have e : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
    have h1 : (k + 1) * (k + 1 - 1) = k * (k - 1) + k * 2 := by
      rcases k with _ | k
      · rfl
      · simp only [Nat.add_sub_cancel]; ring
    rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]
  rw [e, pow_add, Nat.factorial_succ]
  push_cast
  field_simp

lemma q49 (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2) (k : ℕ) (hk : 3 ≤ k) : tt x (k + 1) ≤ tt x k * (1 / 8) := by
  unfold tt
  have h := q48 k
  have h8 : (8:ℝ) ≤ 2 ^ k := by
    calc (8:ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h32 : (32:ℝ) ≤ ((k:ℝ) + 1) * 2 ^ k := by nlinarith
  have h0 := abs_nonneg (la (k + 1))
  have h1 : |la (k + 1)| * 32 ≤ |la k| := by rw [← h]; exact mul_le_mul_of_nonneg_left h32 h0
  have hp : 0 ≤ x ^ k := by positivity
  rw [pow_succ]
  have : |la (k + 1)| * (x ^ k * x) ≤ |la (k + 1)| * (x ^ k * 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2 hp) h0
  have h3 := mul_le_mul_of_nonneg_right h1 hp
  nlinarith

lemma q50 (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2) (k : ℕ) (hk : 3 ≤ k) (j : ℕ) : tt x (k + j) ≤ tt x k * (1 / 8) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := q49 x hx hx2 (k + j) (by omega)
    rw [← add_assoc, pow_succ]; nlinarith

/-- tails -/
lemma q51 (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2) (k : ℕ) (hk : 2 ≤ k) : |lam x - ∑ j ∈ range (k + 1), la j * x ^ j| ≤ 8 / 7 * tt x (k + 1) := by
  have h := q47 x
  have h2 := (hasSum_nat_add_iff' (k + 1)).2 h
  have hg : HasSum (fun j : ℕ => tt x (k + 1) * (1 / 8 : ℝ) ^ j) (tt x (k + 1) * (1 - 1 / 8)⁻¹) := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ j, ‖la (j + (k + 1)) * x ^ (j + (k + 1))‖ ≤ tt x (k + 1) * (1 / 8) ^ j := by
    intro j
    have := q50 x hx hx2 (k + 1) (by omega) j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ (j + (k + 1))), add_comm j]
    exact this
  have := tsum_of_norm_bounded hg hle
  rw [h2.tsum_eq] at this
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  norm_num; ring

lemma q52 : la 0 = 1 ∧ la 1 = -1 ∧ la 2 = 1 / 4 ∧ la 3 = -1 / 48 := by
  unfold la
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Nat.factorial]

lemma q53 (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2) : |lam x - (1 - x + x ^ 2 / 4)| ≤ 8 / 7 * (x ^ 3 / 48) := by
  have h := q51 x hx hx2 2 le_rfl
  obtain ⟨l0, l1, l2, l3⟩ := q52
  simp only [sum_range_succ, sum_range_zero, l0, l1, l2, tt, l3] at h
  have e1 : |(-1:ℝ) / 48| = 1 / 48 := by rw [abs_div, abs_neg, abs_one]; norm_num
  norm_num at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1; ring
  · ring

lemma q54 (x : ℝ) : HasDerivAt lam (-lam (x / 2)) x := by
  have e : lam = fun x => ∑' k, la k * x ^ k := funext fun x => (q47 x).tsum_eq.symm
  have hb : ∀ k, ∀ y ∈ Metric.ball (0:ℝ) (|x| + 1), ‖la k * (k * y ^ (k - 1))‖ ≤ (if k = 0 then 0 else (|x| + 1) ^ (k - 1) / (k - 1).factorial) := by
    intro k y hy
    rcases k with _ | k
    · simp
    · rw [if_neg (by omega), Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      have hy' : |y| ≤ |x| + 1 := by rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy; exact hy.le
      have h1 := q45 (k + 1)
      calc |la (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k) ≤ 1 / (k + 1).factorial * (((k + 1 : ℕ) : ℝ) * (|x| + 1) ^ k) := by gcongr
        _ = (|x| + 1) ^ k / k.factorial := by rw [Nat.factorial_succ]; push_cast; field_simp
  have hsum : Summable (fun k : ℕ => if k = 0 then 0 else (|x| + 1) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa using Real.summable_pow_div_factorial (|x| + 1)
  have hx : x ∈ Metric.ball (0:ℝ) (|x| + 1) := by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
  have h := hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball (convex_ball (0:ℝ) (|x| + 1)).isPreconnected
    (g := fun k y => la k * y ^ k) (g' := fun k y => la k * (k * y ^ (k - 1))) (fun k y _ => (hasDerivAt_pow k y).const_mul _) hb
    (Metric.mem_ball_self (by positivity)) ((q46 0).of_abs) hx
  rw [e]
  refine h.congr_deriv ?_
  have h2 := (q47 (x / 2)).neg
  rw [← e]
  have h3 : HasSum (fun k : ℕ => la k * (k * x ^ (k - 1))) (-lam (x / 2)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    refine h2.congr_fun fun k => ?_
    rw [Nat.add_sub_cancel]
    unfold la
    have e2 : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
      have h1 : (k + 1) * (k + 1 - 1) = k * (k - 1) + k * 2 := by
        rcases k with _ | k
        · rfl
        · simp only [Nat.add_sub_cancel]; ring
      rw [h1, Nat.add_mul_div_right _ _ (by norm_num)]
    rw [e2, pow_add (2:ℝ), Nat.factorial_succ, div_pow, pow_succ (-1:ℝ) k]
    push_cast
    field_simp
  exact h3.tsum_eq

lemma q55 : Continuous lam := continuous_iff_continuousAt.2 fun x => (q54 x).continuousAt

lemma q56 (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 < lam x := by
  have h := (abs_le.1 (q53 x hx (by linarith))).1
  nlinarith [pow_le_one₀ hx hx1 (n := 3), sq_nonneg (1 - x / 2), pow_nonneg hx 3]

lemma q57 : StrictAntiOn lam (Set.Icc 0 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 2) q55.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(q54 x).deriv]
  have := q56 (x / 2) (by linarith [hx.1]) (by linarith [hx.2])
  linarith

/-- the q58 -/
lemma q58 : ∃ c : ℝ, 7/5 < c ∧ c < 3/2 ∧ lam c = 0 ∧ IsLeast {x : ℝ | 0 < x ∧ OMA.S_oeis_a350415.lam x = 0} c := by
  have h1 : 0 < lam (7/5) := by
    have h := (abs_le.1 (q53 (7/5) (by norm_num) (by norm_num))).1
    norm_num at h; linarith
  have h2 : lam (3/2) < 0 := by
    have h := (abs_le.1 (q51 (3/2) (by norm_num) (by norm_num) 3 (by norm_num))).2
    obtain ⟨l0, l1, l2, l3⟩ := q52
    have l4 : |la 4| ≤ 1 / 1536 := by unfold la; norm_num [Nat.factorial, abs_of_pos]
    simp only [sum_range_succ, sum_range_zero, l0, l1, l2, l3, tt] at h
    norm_num at h
    have : |la 4| * (81 / 16) ≤ 1 / 1536 * (81 / 16) := mul_le_mul_of_nonneg_right l4 (by norm_num)
    norm_num at this
    linarith
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (by norm_num : (7/5:ℝ) ≤ 3/2) q55.continuousOn ⟨h2.le, h1.le⟩
  have hc1 : 7/5 < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hc2 : c < 3/2 := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  refine ⟨c, hc1, hc2, hc0, ⟨by linarith, hc0⟩, fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  have := q57 ⟨hx.1.le, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
  have h0 : lam x = 0 := hx.2
  linarith

/-! ### the expansion -/

section
variable (c : ℝ) (hc1 : 7/5 < c) (hc2 : c < 3/2) (hc : lam c = 0)

noncomputable def ss (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), la j * c ^ j

include hc1 hc2 hc

lemma q59 (k : ℕ) (hk : 2 ≤ k) : |ss c k| ≤ 8 / 7 * tt c (k + 1) := by
  have h := q51 c (by linarith) (by linarith) k hk
  rw [hc, zero_sub, abs_neg] at h; exact h

lemma tt3 : tt c 3 ≤ 9 / 128 := by
  unfold tt
  obtain ⟨_, _, _, l3⟩ := q52
  rw [l3, show |(-1 / 48 : ℝ)| = 1 / 48 by rw [abs_div, abs_neg, abs_one]; norm_num]
  have : c ^ 3 ≤ (3/2) ^ 3 := pow_le_pow_left₀ (by linarith) hc2.le 3
  norm_num at this ⊢; linarith

lemma q60 (k : ℕ) : |ss c (k + 2)| ≤ 9 / 112 * (1 / 8) ^ k := by
  have h := q59 c hc1 hc2 hc (k + 2) (by omega)
  have h2 := q50 c (by linarith) (by linarith) 3 le_rfl k
  have h3 := tt3 c hc1 hc2 hc
  rw [show k + 2 + 1 = 3 + k by ring] at h
  have h4 : (0:ℝ) < (1/8) ^ k := by positivity
  nlinarith

lemma q61 : ss c 0 = 1 := by unfold ss; simp [q52.1]
lemma q62 : ss c 1 = 1 - c := by unfold ss; obtain ⟨l0, l1, _, _⟩ := q52; simp [sum_range_succ, l0, l1]; ring

lemma q63 : Summable (fun k => |ss c k|) := by
  rw [← summable_nat_add_iff 2]
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => q60 c hc1 hc2 hc k) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

lemma q64 (N : ℕ) : ∑ k ∈ Icc 1 N, |ss c k| ≤ 3 / 5 := by
  have hs := q63 c hc1 hc2 hc
  have h1 : ∑ k ∈ Icc 1 N, |ss c k| ≤ ∑ k ∈ range (N + 2), |ss c k| - 1 := by
    have e : ∑ k ∈ range (N + 2), |ss c k| = ∑ k ∈ range (N + 1), |ss c (k + 1)| + |ss c 0| := sum_range_succ' _ _
    rw [e, q61 c hc1 hc2 hc, abs_one, add_sub_cancel_right]
    have e2 : ∀ N, ∑ k ∈ Icc 1 N, |ss c k| = ∑ k ∈ range N, |ss c (k + 1)| := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    rw [e2]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => abs_nonneg _
  have h2 : ∑ k ∈ range (N + 2), |ss c k| ≤ 1 + |ss c 1| + 9 / 98 := by
    have e : ∑ k ∈ range (N + 2), |ss c k| = ∑ k ∈ range N, |ss c (k + 2)| + (|ss c 0| + |ss c 1|) := by
      rw [sum_range_succ' _ (N + 1), sum_range_succ' _ N]; ring
    rw [e, q61 c hc1 hc2 hc, abs_one]
    have h3 : ∑ k ∈ range N, |ss c (k + 2)| ≤ 9 / 98 := by
      calc _ ≤ ∑ k ∈ range N, 9 / 112 * (1 / 8 : ℝ) ^ k := sum_le_sum fun k _ => q60 c hc1 hc2 hc k
        _ = 9 / 112 * ∑ k ∈ range N, (1 / 8 : ℝ) ^ k := by rw [mul_sum]
        _ ≤ 9 / 112 * (1 - 1 / 8)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [← tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ fun _ _ => by positivity
        _ = 9 / 98 := by norm_num
    linarith
  have h3 : |ss c 1| ≤ 1 / 2 := by rw [q62 c hc1 hc2 hc, abs_le]; constructor <;> linarith
  linarith

end

section
variable (c : ℝ) (hc1 : 7/5 < c) (hc2 : c < 3/2) (hc : lam c = 0)

noncomputable def Sp (c : ℝ) : PowerSeries ℝ := PowerSeries.mk (ss c)
noncomputable def Lp (c : ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => la k * c ^ k

lemma q65 : Lp c = (1 - PowerSeries.X) * Sp c := by
  ext n
  unfold Lp Sp
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, sub_zero]; unfold ss; simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    unfold ss
    rw [sum_range_succ _ (n + 1)]; ring

lemma q66 (n : ℕ) (F : ℕ → ℝ) : ∑ k ∈ Icc 1 n, F k = ∑ k ∈ range n, F (k + 1) := by
  induction n with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

noncomputable def vv (c : ℝ) : PowerSeries ℝ := (Sp c)⁻¹

include hc1 hc2 hc

lemma Sv : Sp c * vv c = 1 := by
  refine PowerSeries.mul_inv_cancel _ ?_
  unfold Sp
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, q61 c hc1 hc2 hc]; norm_num

lemma q67 (n : ℕ) : |PowerSeries.coeff n (vv c)| ≤ (if n = 0 then 1 else 0) + ∑ k ∈ Icc 1 n, |ss c k| * |PowerSeries.coeff (n - k) (vv c)| := by
  have h := congrArg (PowerSeries.coeff n) (Sv c hc1 hc2 hc)
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (Sp c) * PowerSeries.coeff j (vv c)), sum_range_succ', PowerSeries.coeff_one] at h
  unfold Sp at h
  simp only [PowerSeries.coeff_mk, Nat.sub_zero, q61 c hc1 hc2 hc, one_mul] at h
  rw [q66]
  have h2 : PowerSeries.coeff n (vv c) = (if n = 0 then 1 else 0) - ∑ k ∈ range n, ss c (k + 1) * PowerSeries.coeff (n - (k + 1)) (vv c) := by linarith
  rw [h2]
  refine (abs_sub _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => abs_mul _ _))))
  split_ifs <;> simp

lemma q68 (N : ℕ) : ∑ n ∈ range (N + 1), |PowerSeries.coeff n (vv c)| ≤ 5 / 2 := by
  set X := ∑ n ∈ range (N + 1), |PowerSeries.coeff n (vv c)| with hX
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : X ≤ 1 + ∑ n ∈ range (N + 1), ∑ k ∈ Icc 1 n, |ss c k| * |PowerSeries.coeff (n - k) (vv c)| := by
    calc X ≤ ∑ n ∈ range (N + 1), ((if n = 0 then (1:ℝ) else 0) + ∑ k ∈ Icc 1 n, |ss c k| * |PowerSeries.coeff (n - k) (vv c)|) := sum_le_sum fun n _ => q67 c hc1 hc2 hc n
      _ = _ := by rw [sum_add_distrib, sum_ite_eq', if_pos (by simp)]
  have h2 : ∑ n ∈ range (N + 1), ∑ k ∈ Icc 1 n, |ss c k| * |PowerSeries.coeff (n - k) (vv c)| ≤ (∑ k ∈ Icc 1 N, |ss c k|) * X := by
    rw [hX, sum_mul_sum, sum_sigma', ← sum_product']
    have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (x.2, x.1 - x.2)) ((range (N + 1)).sigma (fun n => Icc 1 n) : Finset _) := by
      rintro ⟨n, l⟩ h ⟨n', l'⟩ h' e
      rw [mem_coe, mem_sigma, mem_Icc] at h h'
      simp only [Prod.mk.injEq] at e h h'
      obtain ⟨rfl, e2⟩ := e
      have : n = n' := by omega
      subst this; rfl
    have e1 : ∑ x ∈ (range (N + 1)).sigma (fun n => Icc 1 n), |ss c x.2| * |PowerSeries.coeff (x.1 - x.2) (vv c)| = ∑ y ∈ ((range (N + 1)).sigma (fun n => Icc 1 n)).image (fun x : (_ : ℕ) × ℕ => (x.2, x.1 - x.2)), |ss c y.1| * |PowerSeries.coeff y.2 (vv c)| := by
      rw [sum_image hinj]
    rw [e1]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    intro y hy
    rw [mem_image] at hy
    obtain ⟨⟨n, l⟩, h, rfl⟩ := hy
    rw [mem_sigma, mem_range, mem_Icc] at h
    rw [mem_product, mem_Icc, mem_range]
    simp only at h ⊢
    omega
  have h3 := mul_le_mul_of_nonneg_right (q64 c hc1 hc2 hc N) hX0
  linarith

lemma q69 : Summable (fun n => |PowerSeries.coeff n (vv c)|) := by
  refine summable_of_sum_range_le (c := 5 / 2) (fun _ => abs_nonneg _) fun n => ?_
  refine le_trans ?_ (q68 c hc1 hc2 hc n)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => abs_nonneg _

lemma VS : (∑' n, ss c n) * (∑' n, PowerSeries.coeff n (vv c)) = 1 := by
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := ss c) (g := fun n => PowerSeries.coeff n (vv c)) (q63 c hc1 hc2 hc) (q69 c hc1 hc2 hc)
  rw [h]
  have e : ∀ n, ∑ kl ∈ antidiagonal n, ss c kl.1 * PowerSeries.coeff kl.2 (vv c) = if n = 0 then 1 else 0 := by
    intro n
    have h2 := congrArg (PowerSeries.coeff n) (Sv c hc1 hc2 hc)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h2
    rw [← h2]
    unfold Sp
    simp only [PowerSeries.coeff_mk]
  simp_rw [e]
  exact tsum_ite_eq 0 _

/-- `Σ s_k = -Σ k λ_k c^k` -/
lemma q70 : HasSum (fun k : ℕ => -((k:ℝ) * (la k * c ^ k))) (∑' n, ss c n) := by
  have hsum := (q63 c hc1 hc2 hc).of_abs.hasSum.tendsto_sum_nat
  have hk : Summable (fun k : ℕ => -((k:ℝ) * (la k * c ^ k))) := by
    have h := (q47 (2 * c)).summable
    refine Summable.of_norm_bounded ((q46 (2 * c))) fun k => ?_
    rw [norm_neg, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul, abs_two, mul_pow]
    have h2 : (k:ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have h3 : 0 ≤ |la k| * |c| ^ k := by positivity
    nlinarith
  have hpart : ∀ N : ℕ, ∑ k ∈ range N, ss c k = ∑ k ∈ range N, -((k:ℝ) * (la k * c ^ k)) + N * ss c (N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, ih, Nat.add_sub_cancel]
      rcases N with _ | N
      · simp
      · have : ss c (N + 1) = ss c N + la (N + 1) * c ^ (N + 1) := by unfold ss; rw [sum_range_succ _ (N + 1)]
        rw [Nat.add_sub_cancel, this]; push_cast; ring
  have hlast : Tendsto (fun N : ℕ => (N:ℝ) * ss c (N - 1)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 3]
    have hz : Tendsto (fun N : ℕ => (9 / 112) * ((N:ℝ) ^ 1 * (1 / 8 : ℝ) ^ N + 3 * (1 / 8 : ℝ) ^ N)) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (1 / 8 : ℝ)) (by rw [abs_of_pos] <;> norm_num)
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
      have := (h1.add (h2.const_mul 3)).const_mul (9 / 112)
      simpa using this
    refine squeeze_zero_norm (fun N => ?_) hz
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, show N + 3 - 1 = N + 2 by omega]
    have h := q60 c hc1 hc2 hc N
    push_cast
    have : (0:ℝ) ≤ (N:ℝ) + 3 := by positivity
    have := mul_le_mul_of_nonneg_left h this
    refine this.trans (le_of_eq ?_); ring
  have h2 := hk.hasSum.tendsto_sum_nat.add hlast
  simp_rw [← hpart] at h2
  rw [add_zero] at h2
  have := tendsto_nhds_unique h2 hsum
  rw [← this]; exact hk.hasSum

/-- The main limit for sequences satisfying the two identities. -/
theorem lim (f ρ : ℕ → ℝ) (h0 : ∀ n, ∑ k ∈ range (n + 1), la k * f (n - k) = if n = 0 then 1 else 0)
    (h1 : ∀ n, ρ n = ∑ k ∈ range (n + 1), -((k:ℝ) * la k) * f (n - k)) : Tendsto (fun n => ρ n * c ^ n) atTop (𝓝 1) := by
  set up : PowerSeries ℝ := PowerSeries.mk fun n => f n * c ^ n with hup
  set V := ∑' n, PowerSeries.coeff n (vv c) with hV
  have hLu : Lp c * up = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ← h0 n, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (Lp c) * PowerSeries.coeff j up)]
    have e0 : (if n = 0 then (1:ℝ) else 0) = (if n = 0 then (1:ℝ) else 0) * c ^ n := by
      split_ifs with h
      · subst h; simp
      · simp
    have h := h0 n
    rw [h, e0, ← h, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    unfold Lp
    rw [hup, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have : c ^ n = c ^ k * c ^ (n - k) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have huv : (1 - PowerSeries.X) * up = vv c := by
    have h2 := Sv c hc1 hc2 hc
    rw [q65] at hLu
    calc (1 - PowerSeries.X) * up = (Sp c * vv c) * ((1 - PowerSeries.X) * up) := by rw [h2, one_mul]
      _ = vv c * ((1 - PowerSeries.X) * Sp c * up) := by ring
      _ = vv c := by rw [hLu, mul_one]
  have hun : ∀ n, f n * c ^ n = ∑ j ∈ range (n + 1), PowerSeries.coeff j (vv c) := by
    intro n
    induction n with
    | zero =>
      have h := congrArg (PowerSeries.coeff 0) huv
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, hup, PowerSeries.coeff_mk] at h
      rw [sum_range_one, ← h]
    | succ n ih =>
      have h := congrArg (PowerSeries.coeff (n + 1)) huv
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, hup, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h
      rw [sum_range_succ, ← ih, ← h]; ring
  have hu : Tendsto (fun n => f n * c ^ n) atTop (𝓝 V) := by
    have := ((q69 c hc1 hc2 hc).of_abs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact this.congr fun n => (hun n).symm
  have hub : ∀ n, |f n * c ^ n| ≤ 5 / 2 := fun n => by rw [hun n]; exact (abs_sum_le_sum_abs _ _).trans (q68 c hc1 hc2 hc n)
  have hS := q70 c hc1 hc2 hc
  set W := ∑' n, ss c n with hW
  have hWV : W * V = 1 := VS c hc1 hc2 hc
  have hconv : ∀ n, ρ n * c ^ n = ∑' k, if k ≤ n then -((k:ℝ) * (la k * c ^ k)) * (f (n - k) * c ^ (n - k)) else 0 := by
    intro n
    rw [tsum_eq_sum (s := range (n + 1)), h1, sum_mul]
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [if_pos (by omega)]
      have : c ^ n = c ^ k * c ^ (n - k) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    · intro k hk
      rw [mem_range, not_lt] at hk
      rw [if_neg (by omega)]
  simp_rw [hconv]
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun (n k : ℕ) => if k ≤ n then -((k:ℝ) * (la k * c ^ k)) * (f (n - k) * c ^ (n - k)) else 0)
    (g := fun k : ℕ => -((k:ℝ) * (la k * c ^ k)) * V) (bound := fun k : ℕ => |-((k:ℝ) * (la k * c ^ k))| * (5 / 2)) (hS.summable.abs.mul_right _) ?_ ?_
  · have e : ∑' k : ℕ, -((k:ℝ) * (la k * c ^ k)) * V = 1 := by rw [tsum_mul_right, hS.tsum_eq, hWV]
    rwa [e] at hlim
  · intro k
    have h := (hu.comp (tendsto_sub_atTop_nat k)).const_mul (-((k:ℝ) * (la k * c ^ k)))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [if_pos hn]; rfl
  · refine Eventually.of_forall fun n k => ?_
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hub _) (norm_nonneg _)
    · rw [norm_zero]; positivity

end

/-! ### the symmetry error -/

noncomputable def Err (n : ℕ) : ℝ := ∑ m ∈ Icc 2 n, (n:ℝ) ^ m * n.factorial * (2:ℝ) ^ (((n.choose 2 : ℝ) + ((n-m).choose 2 : ℝ) + (m:ℝ)/2) / 2)

lemma ch2 (n : ℕ) : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n

lemma q71 (n m : ℕ) (hn : 6 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (2:ℝ) ^ (((n.choose 2 : ℝ) + ((n-m).choose 2 : ℝ) + (m:ℝ)/2) / 2) ≤ 2 ^ (n.choose 2) * ((2:ℝ) ^ (-((n:ℝ) - 2)) * ((2:ℝ) ^ (-(((n:ℝ) - 2) / 8))) ^ (m - 2)) := by
  rw [← Real.rpow_natCast 2 (n.choose 2), ← Real.rpow_natCast _ (m - 2), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [ch2, ch2, Nat.cast_sub hmn, Nat.cast_sub hm]
  push_cast
  have h1 : (6:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h3 : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have h4 : 0 ≤ ((m:ℝ) - 2) * (3 * ((n:ℝ) - 2) / 8 - m / 4) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma q72 : ∀ᶠ n : ℕ in atTop, Err n / (n.factorial * 2 ^ (n.choose 2)) ≤ 8 * ((n:ℝ) ^ 2 * (1 / 2) ^ n) := by
  have hq : Tendsto (fun n : ℕ => (n:ℝ) * (2:ℝ) ^ (-(((n:ℝ) - 2) / 8))) atTop (𝓝 0) := by
    have hr : (0:ℝ) < (2:ℝ) ^ (-(1:ℝ) / 8) := by positivity
    have hr1 : (2:ℝ) ^ (-(1:ℝ) / 8) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (2:ℝ) ^ (-(1:ℝ) / 8)) (by rwa [abs_of_pos hr])).mul_const ((2:ℝ) ^ ((1:ℝ) / 4))
    rw [zero_mul] at h1
    refine h1.congr fun n => ?_
    rw [pow_one, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 2; ring
  filter_upwards [hq.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)), eventually_ge_atTop 6] with n h1 hn
  have hf : (0:ℝ) < n.factorial := by positivity
  set q := (2:ℝ) ^ (-(((n:ℝ) - 2) / 8)) with hqd
  have hq0 : 0 < q := by positivity
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ (by positivity)]
  unfold Err
  calc _ ≤ ∑ m ∈ Icc 2 n, ((n.factorial : ℝ) * 2 ^ (n.choose 2) * (n:ℝ) ^ 2 * (2:ℝ) ^ (-((n:ℝ) - 2))) * (1 / 2 : ℝ) ^ (m - 2) := by
        refine sum_le_sum fun m hm => ?_
        rw [mem_Icc] at hm
        have h2 := q71 n m hn hm.1 hm.2
        rw [← hqd] at h2
        have h3 : (n:ℝ) ^ m = (n:ℝ) ^ 2 * (n:ℝ) ^ (m - 2) := by rw [← pow_add]; congr 1; omega
        have h4 : ((n:ℝ) * q) ^ (m - 2) ≤ (1 / 2) ^ (m - 2) := pow_le_pow_left₀ (by positivity) h1.le _
        calc (n:ℝ) ^ m * n.factorial * (2:ℝ) ^ (((n.choose 2 : ℝ) + ((n-m).choose 2 : ℝ) + (m:ℝ)/2) / 2) ≤ (n:ℝ) ^ m * n.factorial * (2 ^ (n.choose 2) * ((2:ℝ) ^ (-((n:ℝ) - 2)) * q ^ (m - 2))) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ((n.factorial : ℝ) * 2 ^ (n.choose 2) * (n:ℝ) ^ 2 * (2:ℝ) ^ (-((n:ℝ) - 2))) * ((n:ℝ) * q) ^ (m - 2) := by rw [h3, mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = ((n.factorial : ℝ) * 2 ^ (n.choose 2) * (n:ℝ) ^ 2 * (2:ℝ) ^ (-((n:ℝ) - 2))) * ∑ m ∈ Icc 2 n, (1 / 2 : ℝ) ^ (m - 2) := by rw [mul_sum]
    _ ≤ ((n.factorial : ℝ) * 2 ^ (n.choose 2) * (n:ℝ) ^ 2 * (2:ℝ) ^ (-((n:ℝ) - 2))) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have e : ∑ m ∈ Icc 2 n, (1 / 2 : ℝ) ^ (m - 2) = ∑ j ∈ range (n - 1), (1 / 2 : ℝ) ^ j := by
          refine sum_nbij' (fun m => m - 2) (fun j => j + 2) ?_ ?_ ?_ ?_ ?_
          · intro m hm; rw [mem_Icc] at hm; rw [mem_range]; omega
          · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
          · intro m hm; rw [mem_Icc] at hm; omega
          · intro j _; omega
          · intro m _; rfl
        rw [e]
        have := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).sum_le_tsum (range (n - 1)) fun _ _ => by positivity
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
        refine this.trans (by norm_num)
    _ = 8 * ((n:ℝ) ^ 2 * (1 / 2) ^ n) * (n.factorial * 2 ^ (n.choose 2)) := by
        have : (2:ℝ) ^ (-((n:ℝ) - 2)) = 4 * (1 / 2) ^ n := by
          rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_natCast, one_div, inv_pow]
          norm_num; ring
        rw [this]; ring

/-- Everything together, from the three combinatorial facts. -/
theorem main' (D Rn : ℕ → ℕ) (a : ℕ → ℕ)
    (hrob : ∀ n, ∑ k ∈ range (n + 1), (-1:ℤ) ^ k * (n.choose k) * 2 ^ (k * (n - k)) * D (n - k) = if n = 0 then 1 else 0)
    (hrob1 : ∀ n, ∑ k ∈ range (n + 1), (-1:ℤ) ^ (k + 1) * k * (n.choose k) * 2 ^ (k * (n - k)) * D (n - k) = Rn n)
    (hburn : ∀ n, 1 ≤ n → Rn n ≤ n.factorial * a n ∧ ((n.factorial * a n : ℕ) : ℝ) ≤ Rn n + Err n) :
    ∃ c : ℝ, IsLeast {x : ℝ | 0 < x ∧ OMA.S_oeis_a350415.lam x = 0} c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (2 : ℝ) ^ (n * (n - 1) / 2) / c ^ n) := by
  obtain ⟨c, hc1, hc2, hc, hleast⟩ := q58
  have hc0 : 0 < c := by linarith
  refine ⟨c, hleast, ?_⟩
  set w : ℕ → ℝ := fun n => n.factorial * 2 ^ (n.choose 2) with hw
  have hw0 : ∀ n, 0 < w n := fun n => by simp only [hw]; positivity
  have hkey : ∀ n k, k ≤ n → ((n.choose k : ℕ) : ℝ) * 2 ^ (k * (n - k)) / w n = 1 / ((2:ℝ) ^ (k * (k - 1) / 2) * k.factorial) * (1 / w (n - k)) := by
    intro n k hk
    have h1 : ((n.choose k : ℕ) : ℝ) * k.factorial * (n - k).factorial = n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have h2 : n.choose 2 = k.choose 2 + (n - k).choose 2 + k * (n - k) := by
      have h3 : ((n.choose 2 : ℕ) : ℝ) = ((k.choose 2 + (n - k).choose 2 + k * (n - k) : ℕ) : ℝ) := by
        push_cast; rw [ch2, ch2, ch2, Nat.cast_sub hk]; ring
      exact_mod_cast h3
    simp only [hw]
    rw [← Nat.choose_two_right k, h2, pow_add, pow_add, ← h1]
    have : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
    field_simp
  have h0 : ∀ n, ∑ k ∈ range (n + 1), la k * ((D (n - k) : ℝ) / w (n - k)) = if n = 0 then 1 else 0 := by
    intro n
    have h := hrob n
    have h' : ∑ k ∈ range (n + 1), (-1:ℝ) ^ k * (n.choose k) * 2 ^ (k * (n - k)) * D (n - k) = if n = 0 then 1 else 0 := by exact_mod_cast h
    have e : (if n = 0 then (1:ℝ) else 0) = (if n = 0 then (1:ℝ) else 0) / w n := by
      split_ifs with hn
      · subst hn; simp [hw]
      · simp
    rw [e, ← h', sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have h2 := hkey n k (by omega)
    calc la k * ((D (n - k) : ℝ) / w (n - k)) = (-1) ^ k * (1 / ((2:ℝ) ^ (k * (k - 1) / 2) * k.factorial) * (1 / w (n - k))) * D (n - k) := by unfold la; ring
      _ = _ := by rw [← h2]; ring
  have h1 : ∀ n, (Rn n : ℝ) / w n = ∑ k ∈ range (n + 1), -((k:ℝ) * la k) * ((D (n - k) : ℝ) / w (n - k)) := by
    intro n
    have h := hrob1 n
    have h' : ∑ k ∈ range (n + 1), (-1:ℝ) ^ (k + 1) * k * (n.choose k) * 2 ^ (k * (n - k)) * D (n - k) = Rn n := by exact_mod_cast h
    rw [← h', sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have h2 := hkey n k (by omega)
    symm
    calc -((k:ℝ) * la k) * ((D (n - k) : ℝ) / w (n - k)) = (-1) ^ (k + 1) * k * (1 / ((2:ℝ) ^ (k * (k - 1) / 2) * k.factorial) * (1 / w (n - k))) * D (n - k) := by unfold la; rw [pow_succ]; ring
      _ = _ := by rw [← h2]; ring
  have hlim := lim c hc1 hc2 hc (fun n => (D n : ℝ) / w n) (fun n => (Rn n : ℝ) / w n) h0 h1
  have herr : Tendsto (fun n : ℕ => Err n / w n * c ^ n) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => 8 * ((n:ℝ) ^ 2 * (c / 2) ^ n)) atTop (𝓝 0) := by
      have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := c / 2) (by rw [abs_of_pos (by positivity)]; linarith)).const_mul 8
      rwa [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hz
    · have : 0 ≤ Err n := sum_nonneg fun _ _ => by positivity
      have := hw0 n
      positivity
    · filter_upwards [q72] with n hn
      calc Err n / w n * c ^ n ≤ 8 * ((n:ℝ) ^ 2 * (1 / 2) ^ n) * c ^ n := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by rw [div_pow, div_pow, one_pow]; ring
  have hup := hlim.add herr
  rw [add_zero] at hup
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hfin : Tendsto (fun n : ℕ => (n.factorial * a n : ℝ) / w n * c ^ n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h2 : (Rn n : ℝ) ≤ n.factorial * a n := by exact_mod_cast (hburn n hn).1
      have := hw0 n
      gcongr
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h2 := (hburn n hn).2
      push_cast at h2
      have := hw0 n
      rw [← add_mul, ← add_div]
      gcongr
  refine hfin.congr fun n => ?_
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply, hw]
  rw [Nat.choose_two_right]
  field_simp

end DGA
end

theorem OMA.solution : type_of% @OMA.S_oeis_a350415.main := by
  refine DGA.main' DGR.D DGR.Rn OMA.S_oeis_a350415.a DGR.rob DGR.rob1 fun n hn => ?_
  have h := DGB.burn n hn
  exact h
