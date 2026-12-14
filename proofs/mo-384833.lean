import OMAStatements.S_mo_384833
import Mathlib

namespace OMA.W215

open Nat in
lemma fac_swap (e m : ℕ) : ∀ j, e + 2 * j ≤ m → (e + j)! * (m - j)! ≤ e ! * m ! := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    have ih' := ih (by omega)
    have h1 : (e + (j + 1))! = (e + j + 1) * (e + j)! := by
      rw [show e + (j + 1) = (e + j) + 1 by omega, Nat.factorial_succ]
    have h2 : (m - j)! = (m - j) * (m - (j + 1))! := by
      rw [show m - j = (m - (j + 1)) + 1 by omega, Nat.factorial_succ]
    rw [h1]
    have h3 : (e + j + 1) * (m - (j + 1))! ≤ (m - j) * (m - (j + 1))! :=
      Nat.mul_le_mul_right _ (by omega)
    calc (e + j + 1) * (e + j)! * (m - (j + 1))! = (e + j)! * ((e + j + 1) * (m - (j + 1))!) := by ring
      _ ≤ (e + j)! * ((m - j) * (m - (j + 1))!) := Nat.mul_le_mul_left _ h3
      _ = (e + j)! * (m - j)! := by rw [h2]
      _ ≤ e ! * m ! := ih'

open Nat in
lemma fac_pair (k r m e : ℕ) (hk : k ≤ m) (hr : r ≤ m) (hs : k + r = m + e) :
    k ! * r ! ≤ m ! * e ! := by
  rcases le_total k r with h | h
  · have := fac_swap e m (k - e) (by omega)
    rw [show e + (k - e) = k by omega, show m - (k - e) = r by omega] at this
    linarith [mul_comm (e !) (m !)]
  · have := fac_swap e m (r - e) (by omega)
    rw [show e + (r - e) = r by omega, show m - (r - e) = k by omega] at this
    linarith [mul_comm (e !) (m !), mul_comm (k !) (r !)]

def FF (m n : ℕ) : ℕ := m.factorial ^ (n / m) * (n % m).factorial

open Nat in
lemma fac_step (m n k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (hkn : k ≤ n) :
    k ! * FF m (n - k) ≤ FF m n := by
  unfold FF
  set N := n - k
  have hN := Nat.div_add_mod N m
  have hr := Nat.mod_lt N (by omega : m > 0)
  set q := N / m
  set r := N % m
  rcases lt_or_ge (r + k) m with h | h
  · have hq : n / m = q := by
      rw [show n = (r + k) + m * q by omega, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt h]; simp
    have hmod : n % m = r + k := by
      rw [show n = (r + k) + m * q by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [hq, hmod]
    have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add r k)
    calc k ! * (m ! ^ q * r !) = m ! ^ q * (r ! * k !) := by ring
      _ ≤ m ! ^ q * (r + k)! := Nat.mul_le_mul_left _ this
  · have hq : n / m = q + 1 := by
      rw [show n = (r + k - m) + m * (q + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega)]; simp
    have hmod : n % m = r + k - m := by
      rw [show n = (r + k - m) + m * (q + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hq, hmod]
    have := fac_pair k r m (r + k - m) hk hr.le (by omega)
    calc k ! * (m ! ^ q * r !) = m ! ^ q * (k ! * r !) := by ring
      _ ≤ m ! ^ q * (m ! * (r + k - m)!) := Nat.mul_le_mul_left _ this
      _ = m ! ^ (q + 1) * (r + k - m)! := by ring

lemma perm_onto {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (R : Finset α)
    (h : ∀ x ∈ R, π x ∈ R) : ∀ x, π x ∈ R ↔ x ∈ R := by
  have hsub : R.map π.toEmbedding ⊆ R := by
    intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  have heq : R.map π.toEmbedding = R := Finset.eq_of_subset_of_card_le hsub (by simp)
  intro x
  constructor
  · intro hx
    rw [← heq, Finset.mem_map] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have : y = x := π.injective hxy
    exact this ▸ hy
  · exact h x

lemma count (m : ℕ) (hm : 1 ≤ m) : ∀ (N : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Rs : List (Finset α)), Rs.length ≤ N → (∀ R ∈ Rs, R.card ≤ m) → (∀ x, ∃ R ∈ Rs, x ∈ R) →
    (Finset.univ.filter (fun π : Equiv.Perm α => ∀ R ∈ Rs, ∀ x ∈ R, π x ∈ R)).card ≤
      FF m (Fintype.card α) := by
  intro N
  induction N with
  | zero =>
    intro α _ _ Rs hl _ hc
    have : Rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have hα : Fintype.card α = 0 := by
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun x => by simpa using hc x⟩
    calc _ ≤ (Finset.univ : Finset (Equiv.Perm α)).card := Finset.card_filter_le _ _
      _ = 1 := by rw [Finset.card_univ, Fintype.card_perm, hα]; rfl
      _ = FF m (Fintype.card α) := by rw [hα]; simp [FF]
  | succ N ih =>
    intro α _ _ Rs hl hcard hc
    rcases Rs with _ | ⟨R, Rs'⟩
    · exact ih α [] (by simp) hcard hc
    · set β := {x : α // x ∉ R}
      let Rs'' : List (Finset β) := Rs'.map (fun R' => R'.subtype (fun x => x ∉ R))
      have hl'' : Rs''.length ≤ N := by simp [Rs'']; simp at hl; omega
      have hcard'' : ∀ R'' ∈ Rs'', R''.card ≤ m := by
        intro R'' hR''
        simp only [Rs'', List.mem_map] at hR''
        obtain ⟨R', hR', rfl⟩ := hR''
        rw [Finset.card_subtype]; exact (Finset.card_filter_le _ _).trans (hcard R' (by simp [hR']))
      have hc'' : ∀ y : β, ∃ R'' ∈ Rs'', y ∈ R'' := by
        intro y
        obtain ⟨R', hR', hy⟩ := hc y.1
        rcases List.mem_cons.1 hR' with h | h
        · subst h; exact absurd hy y.2
        · exact ⟨R'.subtype (fun x => x ∉ R), List.mem_map.2 ⟨R', h, rfl⟩,
            by rw [Finset.mem_subtype]; exact hy⟩
      have IH := ih β Rs'' hl'' hcard'' hc''
      set H := Finset.univ.filter (fun π : Equiv.Perm α => ∀ S ∈ R :: Rs', ∀ x ∈ S, π x ∈ S)
      set H'' := Finset.univ.filter (fun π : Equiv.Perm β => ∀ R ∈ Rs'', ∀ x ∈ R, π x ∈ R)
      let Φ : Equiv.Perm α → Equiv.Perm {x // x ∈ R} × Equiv.Perm β := fun π =>
        if h : (∀ x, π x ∈ R ↔ x ∈ R) then
          (π.subtypePerm h, π.subtypePerm (p := fun x => x ∉ R) (fun x => not_congr (h x)))
        else (1, 1)
      have hmaps : Set.MapsTo Φ H (↑((Finset.univ : Finset (Equiv.Perm {x // x ∈ R})) ×ˢ H'') : Set (Equiv.Perm {x // x ∈ R} × Equiv.Perm β)) := by
        intro π hπ
        simp only [H, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hπ
        have hR := perm_onto π R (hπ R (by simp))
        simp only [Φ, dif_pos hR, Finset.coe_product, Finset.coe_univ, Set.mem_prod,
          Set.mem_univ, true_and, H'', Finset.coe_filter, Set.mem_ofPred_eq]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro R'' hR'' y hy
        simp only [Rs'', List.mem_map] at hR''
        obtain ⟨R', hR', rfl⟩ := hR''
        rw [Finset.mem_subtype] at hy ⊢
        exact hπ R' (by simp [hR']) y.1 hy
      have hinj : Set.InjOn Φ H := by
        intro π1 h1 π2 h2 heq
        simp only [H, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
        have hR1 := perm_onto π1 R (h1 R (by simp))
        have hR2 := perm_onto π2 R (h2 R (by simp))
        simp only [Φ, dif_pos hR1, dif_pos hR2, Prod.mk.injEq] at heq
        obtain ⟨e1, e2⟩ := heq
        ext x
        by_cases hx : x ∈ R
        · have := congrArg (fun σ => (σ ⟨x, hx⟩ : α)) e1
          exact this
        · have := congrArg (fun σ => (σ ⟨x, hx⟩ : α)) e2
          exact this
      have hle := Finset.card_le_card_of_injOn Φ hmaps hinj
      rw [Finset.card_product, Finset.card_univ, Fintype.card_perm] at hle
      have hβ : Fintype.card β = Fintype.card α - R.card := by
        simp only [β]
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      rw [Fintype.card_coe] at hle
      rw [hβ] at IH
      have hk : R.card ≤ m := hcard R (by simp)
      exact le_trans hle (le_trans (Nat.mul_le_mul_left _ IH)
        (fac_step m _ _ hm hk (Finset.card_le_univ R)))

end OMA.W215

namespace OMA.W215

open OMA.S_mo_384833

def Amat {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) : IntMatrix n :=
  Matrix.of fun i j => if i = σ j ∧ b j = true then 1 else 0

def cond {n m : ℕ} (g : Gate n m) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ c, ∃ a, g.rows a = σ (g.cols c)

def colsIn {n m : ℕ} (g : Gate n m) (b : Fin n → Bool) : Prop :=
  ∀ c, b (g.cols c) = true

lemma prodA {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
    ∏ i, Amat σ b (τ i) i = if (τ = σ ∧ ∀ j, b j = true) then 1 else 0 := by
  simp only [Amat, Matrix.of_apply]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨Equiv.ext fun i => (h i (Finset.mem_univ _)).1, fun j => (h j (Finset.mem_univ _)).2⟩
  · rintro ⟨rfl, h⟩ i _
    exact ⟨rfl, h i⟩

lemma promised {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1) (b : Fin n → Bool) :
    Promised (Amat σ b) ∧ (Amat σ b).det = if (∀ j, b j = true) then 1 else 0 := by
  have hdet : (Amat σ b).det = if (∀ j, b j = true) then 1 else 0 := by
    rw [Matrix.det_apply]
    simp only [prodA]
    rw [Finset.sum_eq_single σ]
    · simp [hσ]
    · intro τ _ hτ; simp [hτ]
    · simp
  have hperm : (Amat σ b).permanent = if (∀ j, b j = true) then 1 else 0 := by
    unfold Matrix.permanent
    simp only [prodA]
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ; simp [hτ]
    · simp
  refine ⟨⟨?_, ?_, ?_⟩, hdet⟩
  · intro i j
    simp only [Amat, Matrix.of_apply]
    split_ifs <;> simp
  · rw [hdet, hperm]
  · rw [hdet]; split_ifs <;> simp

lemma cond_surj {n m : ℕ} (g : Gate n m) (σ : Equiv.Perm (Fin n)) (h : cond g σ) :
    ∃ τ : Equiv.Perm (Fin g.order), ∀ c, g.rows (τ c) = σ (g.cols c) := by
  choose f hf using h
  have hinj : Function.Injective f := by
    intro c c' hcc
    have := hf c
    rw [hcc, hf c'] at this
    exact g.cols.injective (σ.injective this.symm)
  exact ⟨Equiv.ofBijective f hinj.bijective_of_finite, fun c => hf c⟩

lemma units_smul_one (u : ℤˣ) : u • (1 : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rfl

open Classical in
lemma gate_eval {n m : ℕ} (g : Gate n m) (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
    g.eval (Amat σ b) = if (cond g σ ∧ colsIn g b) then 1 else 0 := by
  unfold Gate.eval modTwo
  rw [Matrix.det_apply]
  have hterm : ∀ τ : Equiv.Perm (Fin g.order),
      ∏ c, ((Amat σ b).map (fun a => (a : ZMod 2))).submatrix g.rows g.cols (τ c) c =
      if (∀ c, g.rows (τ c) = σ (g.cols c) ∧ b (g.cols c) = true) then 1 else 0 := by
    intro τ
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Amat, Matrix.of_apply, Int.cast_ite,
      Int.cast_one, Int.cast_zero]
    rw [Finset.prod_boole]
    simp
  simp only [hterm]
  by_cases h : cond g σ ∧ colsIn g b
  · rw [if_pos h]
    obtain ⟨τ0, hτ0⟩ := cond_surj g σ h.1
    rw [Finset.sum_eq_single τ0]
    · rw [if_pos (fun c => ⟨hτ0 c, h.2 c⟩)]
      exact units_smul_one _
    · intro τ _ hτ
      rw [if_neg]
      · simp
      · intro hall
        apply hτ
        ext c
        have := (hall c).1
        rw [← hτ0 c] at this
        exact congrArg Fin.val (g.rows.injective this)
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro τ _
    rw [if_neg]
    · simp
    · intro hall
      exact h ⟨fun c => ⟨τ c, (hall c).1⟩, fun c => (hall c).2⟩

open Classical in
lemma term_eval {n m : ℕ} (L : List (Gate n m)) (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
    (L.map (fun g => g.eval (Amat σ b))).prod =
      if ((∀ g ∈ L, cond g σ) ∧ ∀ g ∈ L, colsIn g b) then 1 else 0 := by
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [List.map_cons, List.prod_cons, ih, gate_eval]
    by_cases h1 : cond g σ <;> by_cases h2 : colsIn g b <;>
      by_cases h3 : (∀ g ∈ L, cond g σ) <;> by_cases h4 : (∀ g ∈ L, colsIn g b) <;>
      simp [h1, h2, h3, h4]

lemma sum_bool {n : ℕ} (U : Finset (Fin n)) :
    ∑ b : Fin n → Bool, (if (∀ r ∈ U, b r = true) then (1 : ZMod 2) else 0) =
      if (∀ r, r ∈ U) then 1 else 0 := by
  have h1 : ∀ b : Fin n → Bool, (if (∀ r ∈ U, b r = true) then (1 : ZMod 2) else 0) =
      ∏ r, (if r ∈ U then (if b r = true then 1 else 0) else 1) := by
    intro b
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_boole]
    simp
  simp only [h1]
  rw [← Fintype.prod_sum (fun r (x : Bool) => if r ∈ U then (if x = true then (1 : ZMod 2) else 0) else 1)]
  have h2 : ∀ r, (∑ x : Bool, if r ∈ U then (if x = true then (1 : ZMod 2) else 0) else 1) =
      if r ∈ U then 1 else 0 := by
    intro r
    by_cases hr : r ∈ U
    · simp [hr]
    · simp [hr]; rfl
  simp only [h2]
  rw [Finset.prod_boole]
  simp

end OMA.W215

namespace OMA.W215

open OMA.S_mo_384833

lemma cover_card {n m : ℕ} (L : List (Gate n m)) :
    (Finset.univ.filter (fun r => ∃ g ∈ L, ∃ c, g.cols c = r)).card ≤ m * L.length := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have hsub : Finset.univ.filter (fun r => ∃ g' ∈ g :: L, ∃ c, g'.cols c = r) ⊆
        (Finset.univ.map g.cols) ∪ Finset.univ.filter (fun r => ∃ g ∈ L, ∃ c, g.cols c = r) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hr
      obtain ⟨g', hg', c, rfl⟩ := hr
      rcases hg' with rfl | hg'
      · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_union_right _ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨g', hg', c, rfl⟩)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ m + m * L.length := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
        exact Nat.add_le_add g.le_bound ih
      _ = m * (g :: L).length := by simp [mul_add, add_comm]

end OMA.W215

open OMA.S_mo_384833 OMA.W215 Classical in
theorem OMA.solution : type_of% @OMA.S_mo_384833.main := by
  intro n m s hn hm1 hmn F hF
  have key : ∀ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 →
      ∃ t : Fin s, (∀ g ∈ F t, cond g σ) ∧ (∀ r, ∃ g ∈ F t, ∃ c, g.cols c = r) := by
    intro σ hσ
    by_contra hne
    push Not at hne
    have hsum : ∑ b : Fin n → Bool, F.eval (Amat σ b) = 1 := by
      have : ∀ b, F.eval (Amat σ b) =
          if (∀ r ∈ (Finset.univ : Finset (Fin n)), b r = true) then 1 else 0 := by
        intro b
        rw [hF _ (promised σ hσ b).1, (promised σ hσ b).2]
        by_cases hb : ∀ j, b j = true <;> simp [hb]
      simp only [this]; rw [sum_bool]; simp
    have hzero : ∑ b : Fin n → Bool, F.eval (Amat σ b) = 0 := by
      unfold Formula.eval
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t _
      simp only [term_eval]
      let U := Finset.univ.filter (fun r => ∃ g ∈ F t, ∃ c, g.cols c = r)
      have hU : ∀ b : Fin n → Bool, (if ((∀ g ∈ F t, cond g σ) ∧ ∀ g ∈ F t, colsIn g b)
          then (1 : ZMod 2) else 0) =
          if (∀ g ∈ F t, cond g σ) then (if (∀ r ∈ U, b r = true) then 1 else 0) else 0 := by
        intro b
        have e : (∀ g ∈ F t, colsIn g b) ↔ (∀ r ∈ U, b r = true) := by
          constructor
          · intro h r hr
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            obtain ⟨g, hg, c, rfl⟩ := hr
            exact h g hg c
          · intro h g hg c
            exact h _ (by
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨g, hg, c, rfl⟩)
        by_cases hc : (∀ g ∈ F t, cond g σ)
        · by_cases hb : (∀ r ∈ U, b r = true)
          · rw [if_pos ⟨hc, e.2 hb⟩, if_pos hc, if_pos hb]
          · rw [if_neg (fun h => hb (e.1 h.2)), if_pos hc, if_neg hb]
        · rw [if_neg (fun h => hc h.1), if_neg hc]
      simp only [hU]
      by_cases hc : (∀ g ∈ F t, cond g σ)
      · simp only [if_pos hc]
        rw [sum_bool, if_neg]
        intro hall
        obtain ⟨r, hr⟩ := hne t hc
        have := hall r
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at this
        obtain ⟨g, hg, c, hgc⟩ := this
        exact hr g hg c hgc
      · simp [hc]
    rw [hsum] at hzero
    exact one_ne_zero hzero
  refine ⟨?_, ?_⟩
  · -- counting
    set E := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1)
    have hE : 2 * E.card = n.factorial := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      have := two_mul_card_alternatingGroup (α := Fin n)
      rw [Fintype.card_perm, Fintype.card_fin] at this
      rw [← this]
      congr 1
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun σ => by
        simp [E, Equiv.Perm.mem_alternatingGroup]))
    set G := fun t : Fin s => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      (∀ g ∈ F t, cond g σ) ∧ (∀ r, ∃ g ∈ F t, ∃ c, g.cols c = r))
    have hG : ∀ t, (G t).card ≤ FF m n := by
      intro t
      rcases (G t).eq_empty_or_nonempty with h0 | ⟨σ0, hσ0⟩
      · rw [h0]; simp
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ0
      let Rs := (F t).map (fun g => Finset.univ.map g.cols)
      have hcnt := count m hm1 Rs.length (Fin n) Rs le_rfl
        (by
          intro R hR
          simp only [Rs, List.mem_map] at hR
          obtain ⟨g, _, rfl⟩ := hR
          rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]; exact g.le_bound)
        (by
          intro x
          obtain ⟨g, hg, c, rfl⟩ := hσ0.2 x
          exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, Finset.mem_map_of_mem _ (Finset.mem_univ c)⟩)
      rw [Fintype.card_fin] at hcnt
      refine le_trans (Finset.card_le_card_of_injOn (fun σ => σ0⁻¹ * σ) ?_ ?_) hcnt
      · intro σ hσ
        simp only [G, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        intro R hR x hx
        simp only [Rs, List.mem_map] at hR
        obtain ⟨g, hg, rfl⟩ := hR
        rw [Finset.mem_map] at hx
        obtain ⟨c, _, rfl⟩ := hx
        obtain ⟨a, ha⟩ := hσ.1 g hg c
        obtain ⟨τ0, hτ0⟩ := cond_surj g σ0 (hσ0.1 g hg)
        have h1 : σ (g.cols c) = σ0 (g.cols (τ0.symm a)) := by
          rw [← ha, ← hτ0, Equiv.apply_symm_apply]
        rw [Finset.mem_map]
        refine ⟨τ0.symm a, Finset.mem_univ _, ?_⟩
        simp only [Equiv.Perm.mul_apply, h1]
        simp
      · intro σ1 _ σ2 _ h
        exact mul_left_cancel h
    have hsub : E ⊆ Finset.univ.biUnion G := by
      intro σ hσ
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨t, ht⟩ := key σ hσ
      rw [Finset.mem_biUnion]
      exact ⟨t, Finset.mem_univ _, by simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht⟩
    have hEc : E.card ≤ s * FF m n := by
      calc E.card ≤ (Finset.univ.biUnion G).card := Finset.card_le_card hsub
        _ ≤ ∑ t, (G t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t : Fin s, FF m n := Finset.sum_le_sum (fun t _ => hG t)
        _ = s * FF m n := by simp
    unfold FF at hEc
    calc n.factorial = 2 * E.card := hE.symm
      _ ≤ 2 * (s * (m.factorial ^ (n / m) * (n % m).factorial)) := Nat.mul_le_mul_left _ hEc
      _ = _ := by ring
  · intro d hd
    have hn1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) = 1 := by simp
    obtain ⟨t, -, hcov⟩ := key 1 hn1
    have hfull : Finset.univ.filter (fun r => ∃ g ∈ F t, ∃ c, g.cols c = r) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hcov r
    have := cover_card (F t)
    rw [hfull, Finset.card_univ, Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (hd t))
