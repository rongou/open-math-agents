import OMAStatements.S_mo_357594

namespace OMA.P_mo_357594

open OMA.S_mo_357594

/-! ### Part 0: Elementary `List`, `countVerts`, and `sumInt` lemmas (zero `Classical.choice`) -/

private lemma dec_em (P : Prop) [Decidable P] : P ∨ ¬ P :=
  match inferInstanceAs (Decidable P) with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

private lemma length_filter_mono {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ x, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter]
    cases hPa : P a
    · cases Q a <;> simp only [List.length_cons] <;> omega
    · have hQa := h a hPa
      rw [hQa]
      simp only [List.length_cons]
      omega

private lemma countVerts_mono {n : Nat} {P Q : Fin n → Bool}
    (h : ∀ u, P u = true → Q u = true) :
    countVerts P ≤ countVerts Q :=
  length_filter_mono (List.finRange n) P Q h

private lemma countVerts_le_n {n : Nat} (P : Fin n → Bool) :
    countVerts P ≤ n := by
  calc countVerts P ≤ (List.finRange n).length := List.length_filter_le P (List.finRange n)
    _ = n := List.length_finRange

private lemma length_filter_add_not {α : Type} (l : List α) (P : α → Bool) :
    (l.filter P).length + (l.filter (fun x => !P x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter]
    cases P a <;> simp only [Bool.not_false, Bool.not_true, List.length_cons] <;> omega

private lemma countVerts_add_not {n : Nat} (P : Fin n → Bool) :
    countVerts P + countVerts (fun u => !P u) = n := by
  simpa [countVerts, List.length_finRange] using length_filter_add_not (List.finRange n) P

private lemma length_filter_or_disjoint {α : Type} (l : List α) (P Q : α → Bool)
    (hdisj : ∀ x, P x = true → Q x = false) :
    (l.filter (fun x => P x || Q x)).length = (l.filter P).length + (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter]
    cases hPa : P a
    · cases hQa : Q a <;> simp only [Bool.false_or, List.length_cons] <;> omega
    · have hQa := hdisj a hPa
      rw [hQa]
      simp only [Bool.true_or, List.length_cons]
      omega

private lemma countVerts_or_disjoint {n : Nat} (P Q : Fin n → Bool)
    (hdisj : ∀ u, P u = true → Q u = false) :
    countVerts (fun u => P u || Q u) = countVerts P + countVerts Q :=
  length_filter_or_disjoint (List.finRange n) P Q hdisj

private lemma countVerts_congr {n : Nat} {P Q : Fin n → Bool} (h : ∀ u, P u = Q u) :
    countVerts P = countVerts Q := by
  have heq : P = Q := funext h
  rw [heq]

private lemma filter_eq_of_sub_eq_len {α : Type} (l : List α) (P Q : α → Bool)
    (hsub : ∀ x, P x = true → Q x = true)
    (hlen : (l.filter P).length = (l.filter Q).length) :
    ∀ x, x ∈ l → Q x = true → P x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    intro x hx hQx
    have hle := length_filter_mono xs P Q hsub
    simp only [List.filter] at hlen
    cases hPa : P a
    · cases hQa : Q a
      · rw [hPa, hQa] at hlen
        cases hx with
        | head => rw [hQa] at hQx; cases hQx
        | tail _ hmem => exact ih hlen x hmem hQx
      · rw [hPa, hQa] at hlen
        simp only [List.length_cons] at hlen
        omega
    · have hQa := hsub a hPa
      rw [hPa, hQa] at hlen
      simp only [List.length_cons] at hlen
      cases hx with
      | head => exact hPa
      | tail _ hmem => exact ih (by omega) x hmem hQx

private lemma countVerts_eq_imp {n : Nat} {P Q : Fin n → Bool}
    (hsub : ∀ u, P u = true → Q u = true) (hlen : countVerts P = countVerts Q) :
    ∀ u, Q u = true → P u = true :=
  fun u hQu => filter_eq_of_sub_eq_len (List.finRange n) P Q hsub hlen u (List.mem_finRange u) hQu

private lemma countVerts_pos_of_mem {n : Nat} {P : Fin n → Bool} {u : Fin n} (hu : P u = true) :
    1 ≤ countVerts P := by
  have hmem : u ∈ (List.finRange n).filter P :=
    List.mem_filter.mpr ⟨List.mem_finRange u, hu⟩
  cases h : (List.finRange n).filter P with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => simp [countVerts, h]

private lemma sum_map_le_nat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a
    omega

private lemma sum_map_add_nat {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private lemma sum_map_ite_one_nat {α : Type} (l : List α) (P : α → Bool) :
    (l.map (fun x => if P x then (1 : Nat) else 0)).sum = (l.filter P).length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter]
    cases P a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private lemma sum_map_ite_const_nat {α : Type} (l : List α) (P : α → Bool) (c : Nat) :
    (l.map (fun x => if P x then c else 0)).sum = c * (l.filter P).length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter]
    cases P a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
    · simp only [↓reduceIte, List.length_cons, ih, Nat.mul_succ]
      omega

private lemma sum_map_zero_nat {α : Type} (l : List α) :
    (l.map (fun _ => (0 : Nat))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih]

private lemma sum_swap_nat {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    (l₁.map (fun a => (l₂.map (fun b => f a b)).sum)).sum =
    (l₂.map (fun b => (l₁.map (fun a => f a b)).sum)).sum := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (sum_map_zero_nat l₂).symm
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add_nat]

/-! ### Part 1: Reachability saturation & greedy component packing -/

private lemma reachK_mono {n : Nat} (G : FinGraph n) (S : Fin n → Bool) :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → ∀ u v, reachK G S k₁ u v = true → reachK G S k₂ u v = true := by
  intro k₁ k₂ hle
  induction hle with
  | refl => intro u v h; exact h
  | @step m _ ih =>
    intro u v h
    have hm := ih u v h
    simp only [reachK, hm, Bool.true_or]

private lemma reachK_sound {n : Nat} (G : FinGraph n) (S : Fin n → Bool) :
    ∀ k u v, reachK G S k u v = true → ReachableIn G S u v := by
  intro k
  induction k with
  | zero =>
    intro u v h
    simp only [reachK, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with ⟨hSu, rfl⟩
    exact ReachableIn.refl u hSu
  | succ k ih =>
    intro u v h
    simp only [reachK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
    rcases h with hprev | ⟨hSv, w, _, hw, hadj⟩
    · exact ih u v hprev
    · exact ReachableIn.step (ih u w hw) hSv hadj

private lemma reachableIn_src_not_S {n : Nat} {G : FinGraph n} {S : Fin n → Bool}
    {u v : Fin n} (h : ReachableIn G S u v) : S u = false := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

private lemma reachableIn_dst_not_S {n : Nat} {G : FinGraph n} {S : Fin n → Bool}
    {u v : Fin n} (h : ReachableIn G S u v) : S v = false := by
  induction h with
  | refl hu => exact hu
  | step _ hw _ _ => exact hw

private lemma reachableIn_trans {n : Nat} {G : FinGraph n} {S : Fin n → Bool}
    {u v w : Fin n} (h1 : ReachableIn G S u v) (h2 : ReachableIn G S v w) :
    ReachableIn G S u w := by
  induction h2 with
  | refl _ => exact h1
  | step _ hw hadj ih => exact ReachableIn.step ih hw hadj

private lemma reachableIn_symm {n : Nat} {G : FinGraph n} {S : Fin n → Bool}
    {u v : Fin n} (h : ReachableIn G S u v) : ReachableIn G S v u := by
  induction h with
  | refl hu => exact ReachableIn.refl u hu
  | @step a b hab hb hadj ih =>
    have hba : ReachableIn G S b a :=
      ReachableIn.step (ReachableIn.refl b hb) (reachableIn_dst_not_S hab) (by rw [G.symm]; exact hadj)
    exact reachableIn_trans hba ih

private lemma exists_eq_succ (f : Nat → Nat) (hf : ∀ k, f k ≤ f (k + 1)) :
    ∀ m : Nat, f m < f 0 + m → ∃ k, k < m ∧ f k = f (k + 1) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    rcases dec_em (f m = f (m + 1)) with heq | heq
    · exact ⟨m, Nat.lt_succ_self m, heq⟩
    · have hle := hf m
      have hlt : f m < f 0 + m := by omega
      rcases ih hlt with ⟨k, hkm, hfk⟩
      exact ⟨k, Nat.lt_succ_of_lt hkm, hfk⟩

private lemma reachK_complete {n : Nat} (G : FinGraph n) (S : Fin n → Bool)
    {u v : Fin n} (h : ReachableIn G S u v) :
    compOf G S u v = true := by
  have hSu : S u = false := reachableIn_src_not_S h
  let f : Nat → Nat := fun k => countVerts (reachK G S k u)
  have hf_mono : ∀ k, f k ≤ f (k + 1) := fun k =>
    countVerts_mono (fun x hx => reachK_mono G S (Nat.le_succ k) u x hx)
  have hf0 : 1 ≤ f 0 := by
    apply countVerts_pos_of_mem (u := u)
    simp [reachK, hSu]
  have hfn : f n ≤ n := countVerts_le_n _
  have hlt : f n < f 0 + n := by omega
  rcases exists_eq_succ f hf_mono n hlt with ⟨k, hkn, hfk⟩
  have hclosed : ∀ a b, reachK G S k u a = true → S b = false → G.adj a b = true →
      reachK G S k u b = true := by
    intro a b ha hSb hadj
    have hstep : reachK G S (k + 1) u b = true := by
      simp only [reachK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
      right
      exact ⟨hSb, a, List.mem_finRange a, ha, hadj⟩
    exact countVerts_eq_imp (fun x hx => reachK_mono G S (Nat.le_succ k) u x hx) hfk b hstep
  have hreach_k : ∀ w, ReachableIn G S u w → reachK G S k u w = true := by
    intro w hw
    induction hw with
    | refl _ =>
      have h0 : reachK G S 0 u u = true := by simp [reachK, hSu]
      exact reachK_mono G S (Nat.zero_le k) u u h0
    | step _ hSb hadj ih => exact hclosed _ _ ih hSb hadj
  exact reachK_mono G S (Nat.le_of_lt hkn) u v (hreach_k v h)

private lemma compOf_iff {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (u v : Fin n) :
    compOf G S u v = true ↔ ReachableIn G S u v :=
  ⟨reachK_sound G S n u v, reachK_complete G S⟩

/-- A subset `A ⊆ V \ S` closed under edges of `G[V \ S]`. -/
private def ClosedIn {n : Nat} (G : FinGraph n) (S A : Fin n → Bool) : Prop :=
  (∀ x, A x = true → S x = false) ∧
  (∀ x y, A x = true → S y = false → G.adj x y = true → A y = true)

private lemma closedIn_compOf {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (u : Fin n) :
    ClosedIn G S (compOf G S u) := by
  constructor
  · intro x hx
    exact reachableIn_dst_not_S ((compOf_iff G S u x).mp hx)
  · intro x y hx hSy hadj
    exact (compOf_iff G S u y).mpr (ReachableIn.step ((compOf_iff G S u x).mp hx) hSy hadj)

private lemma closedIn_or {n : Nat} {G : FinGraph n} {S A B : Fin n → Bool}
    (hA : ClosedIn G S A) (hB : ClosedIn G S B) :
    ClosedIn G S (fun x => A x || B x) := by
  constructor
  · intro x hx
    simp only [Bool.or_eq_true] at hx
    rcases hx with h | h
    · exact hA.1 x h
    · exact hB.1 x h
  · intro x y hx hSy hadj
    simp only [Bool.or_eq_true] at hx ⊢
    rcases hx with h | h
    · left; exact hA.2 x y h hSy hadj
    · right; exact hB.2 x y h hSy hadj

private lemma closedIn_compl {n : Nat} {G : FinGraph n} {S A : Fin n → Bool}
    (hA : ClosedIn G S A) :
    ClosedIn G S (fun x => !S x && !A x) := by
  constructor
  · intro x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
    exact hx.1
  · intro x y hx hSy hadj
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
    refine ⟨hSy, ?_⟩
    cases hAy : A y
    · rfl
    · have hAx : A x = true := hA.2 y x hAy hx.1 (by rw [G.symm]; exact hadj)
      rw [hAx] at hx
      cases hx.2

private lemma closedIn_disjoint_comp {n : Nat} {G : FinGraph n} {S A : Fin n → Bool}
    (hA : ClosedIn G S A) {v : Fin n} (hAv : A v = false) :
    ∀ x, A x = true → compOf G S v x = false := by
  intro x hAx
  cases hc : compOf G S v x
  · rfl
  · have hrxv : ReachableIn G S x v := reachableIn_symm ((compOf_iff G S v x).mp hc)
    have hreach : ∀ w, ReachableIn G S x w → A w = true := by
      intro w hw
      induction hw with
      | refl _ => exact hAx
      | step _ hSb hadj ih => exact hA.2 _ _ ih hSb hadj
    have hAv' := hreach v hrxv
    rw [hAv] at hAv'
    cases hAv'

/-- Greedy component packing over a vertex list `vs`. -/
private def packComps {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (m : Nat) :
    List (Fin n) → (Fin n → Bool) → (Fin n → Bool)
  | [], A => A
  | v :: vs, A =>
    if !S v && !A v && decide (2 * countVerts A + m < n - countVerts S) then
      packComps G S m vs (fun x => A x || compOf G S v x)
    else
      packComps G S m vs A

private lemma packComps_spec {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (m : Nat)
    (hComp : AllComponentsLe G S m) :
    ∀ (vs : List (Fin n)) (A : Fin n → Bool),
      ClosedIn G S A →
      2 * countVerts A ≤ (n - countVerts S) + m →
      let R := packComps G S m vs A
      ClosedIn G S R ∧
      2 * countVerts R ≤ (n - countVerts S) + m ∧
      (∀ x, A x = true → R x = true) ∧
      (n - countVerts S ≤ 2 * countVerts R + m ∨ ∀ v, v ∈ vs → S v = false → R v = true) := by
  intro vs
  induction vs with
  | nil =>
    intro A hA hbound
    exact ⟨hA, hbound, fun _ hx => hx, Or.inr (fun _ hv => by cases hv)⟩
  | cons v vs ih =>
    intro A hA hbound
    simp only [packComps]
    rcases dec_em ((!S v && !A v && decide (2 * countVerts A + m < n - countVerts S)) = true) with hcond | hcond
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hSv, hAv⟩, hlt⟩
      let A' := fun x => A x || compOf G S v x
      have hA' : ClosedIn G S A' := closedIn_or hA (closedIn_compOf G S v)
      have hdisj := closedIn_disjoint_comp hA hAv
      have hcnt : countVerts A' = countVerts A + countVerts (compOf G S v) :=
        countVerts_or_disjoint A (compOf G S v) hdisj
      have hcm : countVerts (compOf G S v) ≤ m := hComp v hSv
      have hbound' : 2 * countVerts A' ≤ (n - countVerts S) + m := by omega
      rcases ih A' hA' hbound' with ⟨hR, hRb, hRmono, hRdisj⟩
      refine ⟨hR, hRb, fun x hx => hRmono x (by simp [A', hx]), ?_⟩
      rcases hRdisj with hge | hall
      · exact Or.inl hge
      · right
        intro w hw hSw
        cases hw with
        | head =>
          apply hRmono v
          have hvv : compOf G S v v = true := (compOf_iff G S v v).mpr (ReachableIn.refl v hSv)
          simp [A', hvv]
        | tail _ hmem => exact hall w hmem hSw
    · rw [if_neg hcond]
      rcases ih A hA hbound with ⟨hR, hRb, hRmono, hRdisj⟩
      refine ⟨hR, hRb, hRmono, ?_⟩
      rcases hRdisj with hge | hall
      · exact Or.inl hge
      · by_cases hlt : 2 * countVerts A + m < n - countVerts S
        · right
          intro w hw hSw
          cases hw with
          | head =>
            cases hAv : A v
            · exfalso
              apply hcond
              simp [hSw, hAv, hlt]
            · exact hRmono v hAv
          | tail _ hmem => exact hall w hmem hSw
        · left
          have hle : countVerts A ≤ countVerts (packComps G S m vs A) := countVerts_mono hRmono
          omega

private lemma exists_balanced_closed_cut {n m : Nat} (G : FinGraph n) (S : Fin n → Bool)
    (hComp : AllComponentsLe G S m) :
    ∃ A : Fin n → Bool,
      ClosedIn G S A ∧
      2 * countVerts A ≤ n ∧
      n - countVerts S ≤ 2 * countVerts A + m := by
  have h0_closed : ClosedIn G S (fun _ => false) :=
    ⟨(fun _ h => by cases h), (fun _ _ h _ _ => by cases h)⟩
  have h0_cnt : countVerts (fun _ : Fin n => false) = 0 := by
    simp [countVerts]
  have h0_bound : 2 * countVerts (fun _ : Fin n => false) ≤ (n - countVerts S) + m := by omega
  let R := packComps G S m (List.finRange n) (fun _ => false)
  have hspec := packComps_spec G S m hComp (List.finRange n) (fun _ => false) h0_closed h0_bound
  rcases hspec with ⟨hR, hRb, _, hRdisj⟩
  have hR_ge : n - countVerts S ≤ 2 * countVerts R + m := by
    rcases hRdisj with hge | hall
    · exact hge
    · have hsub : ∀ u, (!S u) = true → R u = true := by
        intro u hu
        simp only [Bool.not_eq_true'] at hu
        exact hall u (List.mem_finRange u) hu
      have hle : countVerts (fun u => !S u) ≤ countVerts R := countVerts_mono hsub
      have htot := countVerts_add_not S
      omega
  rcases dec_em (2 * countVerts R ≤ n - countVerts S) with hhalf | hhalf
  · exact ⟨R, hR, by omega, hR_ge⟩
  · let R' := fun x => !S x && !R x
    have hR'_closed : ClosedIn G S R' := closedIn_compl hR
    have hdisj : ∀ x, R x = true → R' x = false := by
      intro x hx
      simp [R', hx]
    have hor : ∀ x, (R x || R' x) = !S x := by
      intro x
      cases hSx : S x <;> cases hRx : R x
      · simp [R', hSx, hRx]
      · simp [R', hSx, hRx]
      · simp [R', hSx, hRx]
      · have hcontra := hR.1 x hRx
        rw [hSx] at hcontra
        cases hcontra
    have hsum : countVerts R + countVerts R' = countVerts (fun x => !S x) := by
      rw [← countVerts_or_disjoint R R' hdisj]
      exact countVerts_congr hor
    have htot := countVerts_add_not S
    have hRb' : 2 * countVerts R ≤ (n - countVerts S) + m := hRb
    refine ⟨R', hR'_closed, by omega, by omega⟩

private lemma edgeBoundary_le_of_closedIn {n d : Nat} (G : FinGraph n) (S A : Fin n → Bool)
    (hDeg : MaxDeg G d) (hA : ClosedIn G S A) :
    edgeBoundary G A ≤ d * countVerts S := by
  have hrew : edgeBoundary G A =
      ((List.finRange n).map (fun u =>
        ((List.finRange n).map (fun v => if A u && !A v && G.adj u v then (1 : Nat) else 0)).sum)).sum := by
    unfold edgeBoundary
    congr 1
    apply List.map_congr_left
    intro u _
    cases hAu : A u
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact (sum_map_zero_nat (List.finRange n)).symm
    · simp only [↓reduceIte, Bool.true_and, countVerts]
      exact (sum_map_ite_one_nat (List.finRange n) (fun v => !A v && G.adj u v)).symm
  rw [hrew, sum_swap_nat]
  calc
    ((List.finRange n).map (fun v =>
      ((List.finRange n).map (fun u => if A u && !A v && G.adj u v then (1 : Nat) else 0)).sum)).sum
      ≤ ((List.finRange n).map (fun v => if S v then d else 0)).sum := by
        apply sum_map_le_nat
        intro v
        cases hSv : S v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz : ((List.finRange n).map (fun u =>
              if A u && !A v && G.adj u v then (1 : Nat) else 0)).sum = 0 := by
            have h0 : ∀ u, (if A u && !A v && G.adj u v then (1 : Nat) else 0) = 0 := by
              intro u
              cases hAu : A u
              · rfl
              · cases hAv : A v
                · cases hadj : G.adj u v
                  · rfl
                  · have hAv' := hA.2 u v hAu hSv hadj
                    rw [hAv] at hAv'
                    cases hAv'
                · rfl
            calc ((List.finRange n).map (fun u =>
                    if A u && !A v && G.adj u v then (1 : Nat) else 0)).sum
                = ((List.finRange n).map (fun _ => (0 : Nat))).sum := by
                  congr 1; apply List.map_congr_left; intro u _; exact h0 u
              _ = 0 := sum_map_zero_nat _
          omega
        · simp only [↓reduceIte]
          calc ((List.finRange n).map (fun u =>
                  if A u && !A v && G.adj u v then (1 : Nat) else 0)).sum
              ≤ ((List.finRange n).map (fun u => if G.adj v u then (1 : Nat) else 0)).sum := by
                apply sum_map_le_nat
                intro u
                rw [G.symm u v]
                cases A u <;> cases A v <;> cases G.adj v u <;> decide
            _ = deg G v := sum_map_ite_one_nat (List.finRange n) (fun u => G.adj v u)
            _ ≤ d := hDeg v
    _ = d * countVerts S := sum_map_ite_const_nat (List.finRange n) S d

private lemma part1 {n d p q m : Nat} (G : FinGraph n) (S : Fin n → Bool)
    (hDeg : MaxDeg G d) (hExp : HasEdgeExpansion G p q) (hComp : AllComponentsLe G S m) :
    p * n ≤ (2 * q * d + p) * countVerts S + p * m := by
  rcases exists_balanced_closed_cut G S hComp with ⟨A, hA_closed, hA_half, hA_lb⟩
  have hbd : edgeBoundary G A ≤ d * countVerts S :=
    edgeBoundary_le_of_closedIn G S A hDeg hA_closed
  have hexpA : p * countVerts A ≤ q * edgeBoundary G A := hExp A hA_half
  have h2 : p * (2 * countVerts A) ≤ 2 * q * d * countVerts S := by
    calc p * (2 * countVerts A) = 2 * (p * countVerts A) := by
          rw [Nat.mul_left_comm]
      _ ≤ 2 * (q * edgeBoundary G A) := Nat.mul_le_mul_left 2 hexpA
      _ ≤ 2 * (q * (d * countVerts S)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left q hbd)
      _ = 2 * q * d * countVerts S := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hS_le : countVerts S ≤ n := countVerts_le_n S
  have hn_le : n ≤ 2 * countVerts A + m + countVerts S := by omega
  calc p * n ≤ p * (2 * countVerts A + m + countVerts S) := Nat.mul_le_mul_left p hn_le
    _ = p * (2 * countVerts A) + p * m + p * countVerts S := by
        rw [Nat.mul_add, Nat.mul_add]
    _ ≤ 2 * q * d * countVerts S + p * m + p * countVerts S := by omega
    _ = (2 * q * d + p) * countVerts S + p * m := by
        rw [Nat.add_mul]; omega

/-! ### Part 2: Discrete Cheeger inequality & spectral attack bound -/

private lemma sum_map_add_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private lemma sum_map_sub_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private lemma sum_map_mul_left_int {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private lemma sum_map_zero_int {α : Type} (l : List α) :
    (l.map (fun _ => (0 : Int))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih]

private lemma sum_swap_int {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    (l₁.map (fun a => (l₂.map (fun b => f a b)).sum)).sum =
    (l₂.map (fun b => (l₁.map (fun a => f a b)).sum)).sum := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (sum_map_zero_int l₂).symm
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add_int]

private lemma sum_map_ite_const_int {α : Type} (l : List α) (P : α → Bool) (c : Int) :
    (l.map (fun x => if P x then c else 0)).sum = ((l.filter P).length : Int) * c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter]
    cases P a
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]
    · simp only [↓reduceIte, List.length_cons, ih, Int.natCast_add, Int.natCast_one, Int.add_mul,
        Int.one_mul]
      omega

private lemma sum_map_two_val_int {α : Type} (l : List α) (P : α → Bool) (c₁ c₂ : Int) :
    (l.map (fun x => if P x then c₁ else c₂)).sum =
    ((l.filter P).length : Int) * c₁ + ((l.filter (fun x => !P x)).length : Int) * c₂ := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter]
    cases P a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons, ih,
        Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
    · simp only [↓reduceIte, Bool.not_true, List.length_cons, ih,
        Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega

private lemma sum_map_natCast {α : Type} (l : List α) (f : α → Nat) :
    ((l.map f).sum : Int) = (l.map (fun x => (f x : Int))).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

private lemma sumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ u, f u = g u) :
    sumInt f = sumInt g := by
  unfold sumInt
  congr 1
  apply List.map_congr_left
  intro u _
  exact h u

private lemma laplacian_quad_identity {n d : Nat} (G : FinGraph n) (hReg : IsRegular G d)
    (x : Fin n → Int) :
    sumInt (fun u => sumInt (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)) =
    2 * ((d : Int) * quadNorm x - adjQuad G x) := by
  have hexp : ∀ u v : Fin n,
      (if G.adj u v then (x u - x v) * (x u - x v) else 0) =
      (if G.adj u v then x u * x u else 0) +
      (if G.adj u v then x v * x v else 0) -
      2 * (if G.adj u v then x u * x v else 0) := by
    intro u v
    cases G.adj u v
    · simp
    · simp only [↓reduceIte]
      have h1 : (x u - x v) * (x u - x v) = x u * x u - x u * x v - (x v * x u - x v * x v) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      rw [h1, Int.mul_comm (x v) (x u)]
      omega
  have hsplit : sumInt (fun u => sumInt (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)) =
      sumInt (fun u => sumInt (fun v => if G.adj u v then x u * x u else 0)) +
      sumInt (fun u => sumInt (fun v => if G.adj u v then x v * x v else 0)) -
      2 * adjQuad G x := by
    unfold sumInt adjQuad
    have hinner : ∀ u,
        ((List.finRange n).map (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)).sum =
        ((List.finRange n).map (fun v => if G.adj u v then x u * x u else 0)).sum +
        ((List.finRange n).map (fun v => if G.adj u v then x v * x v else 0)).sum -
        2 * ((List.finRange n).map (fun v => if G.adj u v then x u * x v else 0)).sum := by
      intro u
      have hcongr :
          ((List.finRange n).map (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)).sum =
          ((List.finRange n).map (fun v =>
            ((if G.adj u v then x u * x u else 0) + (if G.adj u v then x v * x v else 0)) -
            2 * (if G.adj u v then x u * x v else 0))).sum := by
        congr 1; apply List.map_congr_left; intro v _; exact hexp u v
      rw [hcongr, sum_map_sub_int, sum_map_add_int, sum_map_mul_left_int]
    have houter :
        ((List.finRange n).map (fun u =>
          ((List.finRange n).map (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)).sum)).sum =
        ((List.finRange n).map (fun u =>
          (((List.finRange n).map (fun v => if G.adj u v then x u * x u else 0)).sum +
           ((List.finRange n).map (fun v => if G.adj u v then x v * x v else 0)).sum) -
          2 * ((List.finRange n).map (fun v => if G.adj u v then x u * x v else 0)).sum)).sum := by
      congr 1; apply List.map_congr_left; intro u _; exact hinner u
    rw [houter, sum_map_sub_int, sum_map_add_int, sum_map_mul_left_int]; rfl
  have hterm1 : sumInt (fun u => sumInt (fun v => if G.adj u v then x u * x u else 0)) =
      (d : Int) * quadNorm x := by
    unfold sumInt quadNorm
    have h1 : ∀ u,
        ((List.finRange n).map (fun v => if G.adj u v then x u * x u else 0)).sum =
        (d : Int) * (x u * x u) := by
      intro u
      rw [sum_map_ite_const_int]
      have hd : ((List.finRange n).filter (fun v => G.adj u v)).length = d := hReg u
      rw [hd]
    have h2 :
        ((List.finRange n).map (fun u =>
          ((List.finRange n).map (fun v => if G.adj u v then x u * x u else 0)).sum)).sum =
        ((List.finRange n).map (fun u => (d : Int) * (x u * x u))).sum := by
      congr 1; apply List.map_congr_left; intro u _; exact h1 u
    rw [h2, sum_map_mul_left_int]; rfl
  have hterm2 : sumInt (fun u => sumInt (fun v => if G.adj u v then x v * x v else 0)) =
      (d : Int) * quadNorm x := by
    unfold sumInt
    rw [sum_swap_int]
    have hsym :
        ((List.finRange n).map (fun v =>
          ((List.finRange n).map (fun u => if G.adj u v then x v * x v else 0)).sum)).sum =
        ((List.finRange n).map (fun v =>
          ((List.finRange n).map (fun u => if G.adj v u then x v * x v else 0)).sum)).sum := by
      congr 1; apply List.map_congr_left; intro v _
      congr 1; apply List.map_congr_left; intro u _
      rw [G.symm u v]
    rw [hsym]
    exact hterm1
  rw [hsplit, hterm1, hterm2]
  omega

private lemma discrete_cheeger_int {n d : Nat} {lamN lamD : Int}
    (G : FinGraph n) (hReg : IsRegular G d) (hSpec : HasSpectralBound G lamN lamD)
    (hLam : lamN ≤ lamD * (d : Int)) (A : Fin n → Bool) (hHalf : 2 * countVerts A ≤ n) :
    (lamD * (d : Int) - lamN) * (countVerts A : Int) ≤ (2 * lamD) * (edgeBoundary G A : Int) := by
  rcases dec_em (n = 0) with hn | hn
  · subst hn
    have hA0 : countVerts A = 0 := by have := countVerts_le_n A; omega
    rw [hA0]
    have hD : 0 < lamD := hSpec.1
    have hbd : (0 : Int) ≤ (edgeBoundary G A : Int) := Int.natCast_nonneg _
    have hmul : 0 ≤ 2 * lamD * (edgeBoundary G A : Int) :=
      Int.mul_nonneg (by omega) hbd
    simpa using hmul
  · let a : Int := (countVerts A : Int)
    let b : Int := (n : Int) - a
    let x : Fin n → Int := fun u => if A u then b else -a
    have hAn : countVerts A + countVerts (fun u => !A u) = n := countVerts_add_not A
    have hnotA : (countVerts (fun u => !A u) : Int) = b := by omega
    have hsum0 : sumInt x = 0 := by
      unfold sumInt
      rw [sum_map_two_val_int (List.finRange n) A b (-a)]
      change a * b + (countVerts (fun u => !A u) : Int) * (-a) = 0
      rw [hnotA, Int.mul_neg, Int.mul_comm b a]
      omega
    have hnorm : quadNorm x = a * b * (n : Int) := by
      unfold quadNorm sumInt
      have hsq : ∀ u, x u * x u = if A u then b * b else a * a := by
        intro u
        simp only [x]
        cases A u <;> simp [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have hcongr : ((List.finRange n).map (fun u => x u * x u)).sum =
          ((List.finRange n).map (fun u => if A u then b * b else a * a)).sum := by
        congr 1; apply List.map_congr_left; intro u _; exact hsq u
      rw [hcongr, sum_map_two_val_int]
      change a * (b * b) + (countVerts (fun u => !A u) : Int) * (a * a) = a * b * (n : Int)
      rw [hnotA]
      have hab : a + b = (n : Int) := by omega
      calc a * (b * b) + b * (a * a) = a * b * b + a * b * a := by
            rw [← Int.mul_assoc a b b, ← Int.mul_assoc b a a, Int.mul_comm b a]
        _ = a * b * (b + a) := (Int.mul_add (a * b) b a).symm
        _ = a * b * (n : Int) := by rw [Int.add_comm b a, hab]
    have hcut : sumInt (fun u => sumInt (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)) =
        2 * (edgeBoundary G A : Int) * ((n : Int) * (n : Int)) := by
      have hdiff : ∀ u v : Fin n,
          (if G.adj u v then (x u - x v) * (x u - x v) else 0) =
          (if A u && !A v && G.adj u v then (n : Int) * (n : Int) else 0) +
          (if !A u && A v && G.adj u v then (n : Int) * (n : Int) else 0) := by
        intro u v
        have hab : b - (-a) = (n : Int) := by omega
        have hba : (-a) - b = -(n : Int) := by omega
        simp only [x]
        cases A u <;> cases A v <;> cases G.adj u v <;> simp [hab, hba, Int.neg_mul, Int.mul_neg]
      have h1 : sumInt (fun u => sumInt (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)) =
          sumInt (fun u => sumInt (fun v => if A u && !A v && G.adj u v then (n : Int) * (n : Int) else 0)) +
          sumInt (fun u => sumInt (fun v => if !A u && A v && G.adj u v then (n : Int) * (n : Int) else 0)) := by
        unfold sumInt
        have hi : ∀ u,
            ((List.finRange n).map (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)).sum =
            ((List.finRange n).map (fun v => if A u && !A v && G.adj u v then (n : Int) * (n : Int) else 0)).sum +
            ((List.finRange n).map (fun v => if !A u && A v && G.adj u v then (n : Int) * (n : Int) else 0)).sum := by
          intro u
          have hc :
              ((List.finRange n).map (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)).sum =
              ((List.finRange n).map (fun v =>
                (if A u && !A v && G.adj u v then (n : Int) * (n : Int) else 0) +
                (if !A u && A v && G.adj u v then (n : Int) * (n : Int) else 0))).sum := by
            congr 1; apply List.map_congr_left; intro v _; exact hdiff u v
          rw [hc, sum_map_add_int]
        have ho :
            ((List.finRange n).map (fun u =>
              ((List.finRange n).map (fun v => if G.adj u v then (x u - x v) * (x u - x v) else 0)).sum)).sum =
            ((List.finRange n).map (fun u =>
              ((List.finRange n).map (fun v => if A u && !A v && G.adj u v then (n : Int) * (n : Int) else 0)).sum +
              ((List.finRange n).map (fun v => if !A u && A v && G.adj u v then (n : Int) * (n : Int) else 0)).sum)).sum := by
          congr 1; apply List.map_congr_left; intro u _; exact hi u
        rw [ho, sum_map_add_int]
      have hpartA : sumInt (fun u => sumInt (fun v => if A u && !A v && G.adj u v then (n : Int) * (n : Int) else 0)) =
          (edgeBoundary G A : Int) * ((n : Int) * (n : Int)) := by
        unfold sumInt edgeBoundary
        rw [sum_map_natCast, Int.mul_comm _ ((n : Int) * (n : Int)), ← sum_map_mul_left_int]
        congr 1
        apply List.map_congr_left
        intro u _
        cases hAu : A u
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Int.natCast_zero, Int.mul_zero]
          exact sum_map_zero_int _
        · simp only [↓reduceIte, Bool.true_and, countVerts]
          rw [sum_map_ite_const_int, Int.mul_comm]
      have hpartB : sumInt (fun u => sumInt (fun v => if !A u && A v && G.adj u v then (n : Int) * (n : Int) else 0)) =
          (edgeBoundary G A : Int) * ((n : Int) * (n : Int)) := by
        unfold sumInt
        rw [sum_swap_int]
        have hsym :
            ((List.finRange n).map (fun v =>
              ((List.finRange n).map (fun u => if !A u && A v && G.adj u v then (n : Int) * (n : Int) else 0)).sum)).sum =
            ((List.finRange n).map (fun v =>
              ((List.finRange n).map (fun u => if A v && !A u && G.adj v u then (n : Int) * (n : Int) else 0)).sum)).sum := by
          congr 1; apply List.map_congr_left; intro v _
          congr 1; apply List.map_congr_left; intro u _
          rw [G.symm u v, Bool.and_comm (!A u) (A v)]
        rw [hsym]
        exact hpartA
      rw [h1, hpartA, hpartB, Int.mul_assoc 2]
      omega
    have hlap := laplacian_quad_identity G hReg x
    rw [hcut] at hlap
    have heq_cut : (d : Int) * quadNorm x - adjQuad G x = (edgeBoundary G A : Int) * ((n : Int) * (n : Int)) := by
      rw [Int.mul_assoc 2] at hlap; omega
    have hspec_x : lamD * adjQuad G x ≤ lamN * quadNorm x := hSpec.2 x hsum0
    have hD_pos : 0 < lamD := hSpec.1
    have h1 : (lamD * (d : Int) - lamN) * quadNorm x ≤ lamD * ((edgeBoundary G A : Int) * ((n : Int) * (n : Int))) := by
      have hmul : lamD * ((d : Int) * quadNorm x - adjQuad G x) =
          lamD * ((edgeBoundary G A : Int) * ((n : Int) * (n : Int))) :=
        congrArg (lamD * ·) heq_cut
      rw [Int.mul_sub, ← Int.mul_assoc] at hmul
      rw [Int.sub_mul]
      omega
    rw [hnorm] at h1
    have h2b : (n : Int) ≤ 2 * b := by omega
    have hgap : 0 ≤ lamD * (d : Int) - lamN := by omega
    have ha_nn : 0 ≤ a := Int.natCast_nonneg _
    have hn_pos : (0 : Int) < (n : Int) := by omega
    have hnn_pos : (0 : Int) < (n : Int) * (n : Int) := Int.mul_pos hn_pos hn_pos
    have h2 : (lamD * (d : Int) - lamN) * a * ((n : Int) * (n : Int)) ≤
        (2 * lamD) * (edgeBoundary G A : Int) * ((n : Int) * (n : Int)) := by
      calc (lamD * (d : Int) - lamN) * a * ((n : Int) * (n : Int))
          = (lamD * (d : Int) - lamN) * a * (n : Int) * (n : Int) := by rw [← Int.mul_assoc]
        _ ≤ (lamD * (d : Int) - lamN) * a * (2 * b) * (n : Int) := by
            apply Int.mul_le_mul_of_nonneg_right _ (by omega)
            apply Int.mul_le_mul_of_nonneg_left h2b (Int.mul_nonneg hgap ha_nn)
        _ = 2 * ((lamD * (d : Int) - lamN) * (a * b * (n : Int))) := by
            have : a * (2 * b) = 2 * (a * b) := by
              rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
            rw [Int.mul_assoc (lamD * (d : Int) - lamN) a (2 * b), this,
                ← Int.mul_assoc, Int.mul_comm (lamD * (d : Int) - lamN) 2,
                Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
        _ ≤ 2 * (lamD * ((edgeBoundary G A : Int) * ((n : Int) * (n : Int)))) :=
            Int.mul_le_mul_of_nonneg_left h1 (by omega)
        _ = (2 * lamD) * (edgeBoundary G A : Int) * ((n : Int) * (n : Int)) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc]
    exact Int.le_of_mul_le_mul_right h2 hnn_pos

private lemma part2 {n d m : Nat} {lamN lamD : Int} (G : FinGraph n) (S : Fin n → Bool)
    (hReg : IsRegular G d) (hSpec : HasSpectralBound G lamN lamD)
    (hLam : lamN ≤ lamD * (d : Int)) (hComp : AllComponentsLe G S m) :
    HasEdgeExpansion G (lamD * (d : Int) - lamN).toNat (2 * lamD.toNat) ∧
    (lamD * (d : Int) - lamN) * ((n : Int) - (countVerts S : Int) - (m : Int)) ≤
      4 * lamD * (d : Int) * (countVerts S : Int) := by
  have hD_pos : 0 < lamD := hSpec.1
  have hgap_nn : 0 ≤ lamD * (d : Int) - lamN := by omega
  have hD_cast : (lamD.toNat : Int) = lamD := Int.toNat_of_nonneg (by omega)
  have hgap_cast : ((lamD * (d : Int) - lamN).toNat : Int) = lamD * (d : Int) - lamN :=
    Int.toNat_of_nonneg hgap_nn
  have hExp : HasEdgeExpansion G (lamD * (d : Int) - lamN).toNat (2 * lamD.toNat) := by
    intro A hHalf
    have hint := discrete_cheeger_int G hReg hSpec hLam A hHalf
    have hint' : (((lamD * (d : Int) - lamN).toNat * countVerts A : Nat) : Int) ≤
        (((2 * lamD.toNat) * edgeBoundary G A : Nat) : Int) := by
      simp only [Int.natCast_mul, hgap_cast, hD_cast]; change (lamD * (d : Int) - lamN) * (countVerts A : Int) ≤ 2 * lamD * (edgeBoundary G A : Int)
      exact hint
    exact Int.ofNat_le.mp hint'
  refine ⟨hExp, ?_⟩
  have hMax : MaxDeg G d := fun u => Nat.le_of_eq (hReg u)
  have hnat := part1 G S hMax hExp hComp
  have hint : (((lamD * (d : Int) - lamN).toNat * n : Nat) : Int) ≤
      (((2 * (2 * lamD.toNat) * d + (lamD * (d : Int) - lamN).toNat) * countVerts S +
        (lamD * (d : Int) - lamN).toNat * m : Nat) : Int) :=
    Int.ofNat_le.mpr hnat
  simp only [Int.natCast_add, Int.natCast_mul, hgap_cast, hD_cast] at hint
  change (lamD * (d : Int) - lamN) * (n : Int) ≤ (2 * (2 * lamD) * (d : Int) + (lamD * (d : Int) - lamN)) * (countVerts S : Int) + (lamD * (d : Int) - lamN) * (m : Int) at hint
  have hmul4 : (2 * (2 * lamD) * (d : Int) + (lamD * (d : Int) - lamN)) * (countVerts S : Int) =
      4 * lamD * (d : Int) * (countVerts S : Int) + (lamD * (d : Int) - lamN) * (countVerts S : Int) := by
    rw [Int.add_mul]
    have h4 : 2 * (2 * lamD) = 4 * lamD := by omega
    rw [h4]
  rw [hmul4] at hint
  rw [Int.mul_sub, Int.mul_sub]
  omega

/-! ### Part 3: Positive 3-regular Ramanujan witness (`K₄`) -/

private def K4 : FinGraph 4 where
  adj u v := u != v
  symm u v := by
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    match u, hu, v, hv with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  loopless u := by
    rcases u with ⟨u, hu⟩
    match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private lemma part3 :
    ∃ G : FinGraph 4,
      IsConnected G ∧ IsRegular G 3 ∧ HasSpectralBound G (-1) 1 ∧ HasEdgeExpansion G 2 1 := by
  refine ⟨K4, ?_, ?_, ?_, ?_⟩
  · intro u v
    rcases dec_em (u = v) with h | h
    · subst h; exact ReachableIn.refl u rfl
    · have hadj : K4.adj u v = true := by
        simp [K4, h]
      exact ReachableIn.step (ReachableIn.refl u rfl) rfl hadj
  · intro u
    rcases u with ⟨u, hu⟩
    match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · refine ⟨by decide, ?_⟩
    intro x hsum
    have h0 : sumInt x = x ⟨0, by decide⟩ + x ⟨1, by decide⟩ + x ⟨2, by decide⟩ + x ⟨3, by decide⟩ := by
      change x ⟨0, by decide⟩ + (x ⟨1, by decide⟩ + (x ⟨2, by decide⟩ + (x ⟨3, by decide⟩ + 0))) = _
      omega
    rw [h0] at hsum
    let a := x ⟨0, by decide⟩
    let b := x ⟨1, by decide⟩
    let c := x ⟨2, by decide⟩
    let d := x ⟨3, by decide⟩
    have hqn : quadNorm x = a * a + b * b + c * c + d * d := by
      change a * a + (b * b + (c * c + (d * d + 0))) = _
      omega
    have haq : adjQuad K4 x =
        (a * b + a * c + a * d) + (b * a + b * c + b * d) +
        (c * a + c * b + c * d) + (d * a + d * b + d * c) := by
      change (0 + (a * b + (a * c + (a * d + 0)))) +
        ((b * a + (0 + (b * c + (b * d + 0)))) +
        ((c * a + (c * b + (0 + (c * d + 0)))) +
        ((d * a + (d * b + (d * c + (0 + 0)))) + 0))) = _
      omega
    have hsq0 : (a + b + c + d) * (a + b + c + d) = 0 := by rw [hsum]; rfl
    have hexp : (a + b + c + d) * (a + b + c + d) =
        (a * a + b * b + c * c + d * d) +
        ((a * b + a * c + a * d) + (b * a + b * c + b * d) +
         (c * a + c * b + c * d) + (d * a + d * b + d * c)) := by
      simp only [Int.add_mul, Int.mul_add]
      omega
    rw [hqn, haq]
    omega
  · intro A hHalf
    have hReg : IsRegular K4 3 := fun ⟨u, hu⟩ => match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hSpec : HasSpectralBound K4 (-1) 1 := by
      refine ⟨by decide, ?_⟩
      intro x hsum
      have h0 : sumInt x = x ⟨0, by decide⟩ + x ⟨1, by decide⟩ + x ⟨2, by decide⟩ + x ⟨3, by decide⟩ := by
        change x ⟨0, by decide⟩ + (x ⟨1, by decide⟩ + (x ⟨2, by decide⟩ + (x ⟨3, by decide⟩ + 0))) = _
        omega
      rw [h0] at hsum
      let a := x ⟨0, by decide⟩
      let b := x ⟨1, by decide⟩
      let c := x ⟨2, by decide⟩
      let d := x ⟨3, by decide⟩
      have hqn : quadNorm x = a * a + b * b + c * c + d * d := by
        change a * a + (b * b + (c * c + (d * d + 0))) = _
        omega
      have haq : adjQuad K4 x =
          (a * b + a * c + a * d) + (b * a + b * c + b * d) +
          (c * a + c * b + c * d) + (d * a + d * b + d * c) := by
        change (0 + (a * b + (a * c + (a * d + 0)))) +
          ((b * a + (0 + (b * c + (b * d + 0)))) +
          ((c * a + (c * b + (0 + (c * d + 0)))) +
          ((d * a + (d * b + (d * c + (0 + 0)))) + 0))) = _
        omega
      have hsq0 : (a + b + c + d) * (a + b + c + d) = 0 := by rw [hsum]; rfl
      have hexp : (a + b + c + d) * (a + b + c + d) =
          (a * a + b * b + c * c + d * d) +
          ((a * b + a * c + a * d) + (b * a + b * c + b * d) +
           (c * a + c * b + c * d) + (d * a + d * b + d * c)) := by
        simp only [Int.add_mul, Int.mul_add]
        omega
      rw [hqn, haq]
      omega
    have hch := discrete_cheeger_int K4 hReg hSpec (by decide) A hHalf
    have hch' : 4 * (countVerts A : Int) ≤ 2 * (edgeBoundary K4 A : Int) := by
      simpa using hch
    omega

/-! ### Part 4: Connected 3-regular ring-of-diamonds counter-witness family -/

private def ringAdj (r : Nat) (u v : Fin (4 * r * r)) : Bool :=
  let k := r * r
  let bu := u.val / 4
  let su := u.val % 4
  let bv := v.val / 4
  let sv := v.val % 4
  if bu == bv then
    (su != sv) && !((su == 0 && sv == 3) || (su == 3 && sv == 0))
  else
    ((bu + 1) % k == bv && su == 3 && sv == 0) ||
    ((bv + 1) % k == bu && su == 0 && sv == 3)

private def ringGraph (r : Nat) : FinGraph (4 * r * r) where
  adj := ringAdj r
  symm u v := by
    unfold ringAdj
    rcases dec_em (u.val / 4 = v.val / 4) with h | h
    · have h1 : (u.val / 4 == v.val / 4) = true := beq_iff_eq.mpr h
      have h2 : (v.val / 4 == u.val / 4) = true := beq_iff_eq.mpr h.symm
      rw [if_pos h1, if_pos h2]
      have hne : (u.val % 4 != v.val % 4) = (v.val % 4 != u.val % 4) := by
        rcases dec_em (u.val % 4 = v.val % 4) with he | he
        · simp [he]
        · have h1' : (u.val % 4 == v.val % 4) = false := beq_false_of_ne he
          have h2' : (v.val % 4 == u.val % 4) = false := beq_false_of_ne (Ne.symm he)
          simp [bne, h1', h2']
      rw [hne]
      congr 1; congr 1
      rw [Bool.or_comm]
      congr 1 <;> rw [Bool.and_comm]
    · have h1 : (u.val / 4 == v.val / 4) = false := beq_false_of_ne h
      have h2 : (v.val / 4 == u.val / 4) = false := beq_false_of_ne (Ne.symm h)
      rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide)]
      rw [Bool.or_comm]
      congr 1
      · rw [Bool.and_assoc, Bool.and_assoc, Bool.and_comm (u.val % 4 == 0) (v.val % 4 == 3)]
      · rw [Bool.and_assoc, Bool.and_assoc, Bool.and_comm (u.val % 4 == 3) (v.val % 4 == 0)]
  loopless u := by
    unfold ringAdj
    simp

private def ringAttack (r : Nat) (v : Fin (4 * r * r)) : Bool :=
  (v.val % 4 == 0) && ((v.val / 4) % r == 0)

private lemma nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a xs ih =>
    intro l₂ hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_xs⟩
    have ha_mem : a ∈ l₂ := hsub a List.mem_cons_self
    let l₂' := l₂.erase a
    have hsub' : ∀ x ∈ xs, x ∈ l₂' := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_xs := ih l₂' hnd_xs hsub'
    have hlen_er : l₂'.length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha_mem]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
      omega
    simp only [List.length_cons]
    omega

private lemma countVerts_eq_of_bij {n m : Nat} (P : Fin n → Bool) (f : Fin m → Fin n)
    (hinj : ∀ i j, f i = f j → i = j)
    (hiff : ∀ v, P v = true ↔ ∃ i : Fin m, f i = v) :
    countVerts P = m := by
  have hsub1 : ∀ l : List (Fin n), l.Nodup →
      (∀ x ∈ l, P x = true) → l.length ≤ m := by
    intro l hnd hall
    have hmap_sub : ∀ x ∈ l, x ∈ (List.finRange m).map f := by
      intro x hx
      rcases (hiff x).mp (hall x hx) with ⟨i, rfl⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hlen : l.length ≤ ((List.finRange m).map f).length :=
      nodup_length_le_of_subset l ((List.finRange m).map f) hnd hmap_sub
    simpa [List.length_map, List.length_finRange] using hlen
  have hle1 : countVerts P ≤ m := by
    apply hsub1
    · exact (List.nodup_finRange n).filter P
    · intro x hx
      exact (List.mem_filter.mp hx).2
  have hnd_map : ((List.finRange m).map f).Nodup :=
    (List.nodup_finRange m).map f (fun i j hne h => hne (hinj i j h))
  have hsub2 : ∀ x ∈ (List.finRange m).map f, x ∈ (List.finRange n).filter P := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _, (hiff (f i)).mpr ⟨i, rfl⟩⟩
  have hle2 : m ≤ countVerts P := by
    have hlen := nodup_length_le_of_subset ((List.finRange m).map f) ((List.finRange n).filter P) hnd_map hsub2
    simpa [List.length_map, List.length_finRange, countVerts] using hlen
  omega

private lemma countVerts_eq_three {n : Nat} {P : Fin n → Bool}
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hiff : ∀ v, P v = true ↔ v = a ∨ v = b ∨ v = c) :
    countVerts P = 3 := by
  let f : Fin 3 → Fin n
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
  apply countVerts_eq_of_bij P f
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
    | 0, _, 1, _ => exact False.elim (hab hij)
    | 0, _, 2, _ => exact False.elim (hac hij)
    | 1, _, 0, _ => exact False.elim (hab hij.symm)
    | 1, _, 2, _ => exact False.elim (hbc hij)
    | 2, _, 0, _ => exact False.elim (hac hij.symm)
    | 2, _, 1, _ => exact False.elim (hbc hij.symm)
  · intro v
    rw [hiff v]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      match i, hi with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr rfl)

private lemma ringGraph_regular (r : Nat) (hr : 2 ≤ r) :
    IsRegular (ringGraph r) 3 := by
  intro u
  let k := r * r
  have hk : 4 ≤ k := by
    have : 2 * 2 ≤ r * r := Nat.mul_le_mul hr hr
    omega
  have hu_lt : u.val < 4 * k := by
    exact Nat.lt_of_lt_of_eq u.isLt (Nat.mul_assoc 4 r r)
  let b := u.val / 4
  let s := u.val % 4
  have hb_lt : b < k := by omega
  have hs_lt : s < 4 := by omega
  have hu_eq : u.val = 4 * b + s := by omega
  have hmk : ∀ (bb ss : Nat), bb < k → ss < 4 → 4 * bb + ss < 4 * r * r := by
    intro bb ss hbb hss
    rw [Nat.mul_assoc]; omega
  -- Case split on slot s ∈ {0, 1, 2, 3}
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs_cases with hs0 | hs1 | hs2 | hs3
  · -- s = 0: neighbors are (b, 1), (b, 2), and ((b + k - 1) % k, 3)
    let bprev := (b + k - 1) % k
    have hbp_lt : bprev < k := Nat.mod_lt _ (by omega)
    have hbp_ne : bprev ≠ b := by
      dsimp [bprev]
      rcases dec_em (b = 0) with hb0 | hb0
      · rw [hb0]
        have : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have : (b + k - 1) % k = b - 1 := by
          have heq : b + k - 1 = (b - 1) + k := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have hbp_next : (bprev + 1) % k = b := by
      dsimp [bprev]
      rcases dec_em (b = 0) with hb0 | hb0
      · rw [hb0]
        have : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [this]
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_self]
      · have : (b + k - 1) % k = b - 1 := by
          have heq : b + k - 1 = (b - 1) + k := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this]
        have : b - 1 + 1 = b := by omega
        rw [this, Nat.mod_eq_of_lt hb_lt]
    let n1 : Fin (4 * r * r) := ⟨4 * b + 1, hmk b 1 hb_lt (by decide)⟩
    let n2 : Fin (4 * r * r) := ⟨4 * b + 2, hmk b 2 hb_lt (by decide)⟩
    let n3 : Fin (4 * r * r) := ⟨4 * bprev + 3, hmk bprev 3 hbp_lt (by decide)⟩
    apply countVerts_eq_three n1 n2 n3
    · intro h; have := congrArg Fin.val h; dsimp [n1, n2] at this; omega
    · intro h; have := congrArg Fin.val h; dsimp [n1, n3] at this; omega
    · intro h; have := congrArg Fin.val h; dsimp [n2, n3] at this; omega
    · intro v
      have hv_lt : v.val < 4 * k := by exact Nat.lt_of_lt_of_eq v.isLt (Nat.mul_assoc 4 r r)
      constructor
      · intro hadj
        simp only [ringGraph, ringAdj] at hadj
        rcases dec_em (b = v.val / 4) with hbv | hbv
        · have hbeq : (u.val / 4 == v.val / 4) = true := beq_iff_eq.mpr hbv
          rw [if_pos hbeq] at hadj
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hadj
          have hvs : v.val % 4 = 1 ∨ v.val % 4 = 2 := by omega
          rcases hvs with h1 | h2
          · left; apply Fin.ext; dsimp [n1]; omega
          · right; left; apply Fin.ext; dsimp [n2]; omega
        · have hbeq : (u.val / 4 == v.val / 4) = false := beq_false_of_ne hbv
          rw [if_neg (by rw [hbeq]; decide)] at hadj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
          rcases hadj with ⟨⟨_, hsu3⟩, _⟩ | ⟨⟨hnext, _⟩, hsv3⟩
          · omega
          · right; right; apply Fin.ext; dsimp [n3]
            have hbv_lt : v.val / 4 < k := by omega
            have hbv_eq : v.val / 4 = bprev := by
              rcases dec_em (b = 0) with hb0 | hb0
              · have hbpv : bprev = k - 1 := by
                  dsimp [bprev]; rw [hb0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                rcases dec_em (v.val / 4 + 1 = k) with hlast | hlast
                · omega
                · have hmod := Nat.mod_eq_of_lt (a := v.val / 4 + 1) (b := k) (by omega)
                  rw [hmod] at hnext; omega
              · have hbpv : bprev = b - 1 := by
                  dsimp [bprev]
                  have heq : b + k - 1 = (b - 1) + k := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rcases dec_em (v.val / 4 + 1 = k) with hlast | hlast
                · rw [hlast, Nat.mod_self] at hnext; omega
                · have hmod := Nat.mod_eq_of_lt (a := v.val / 4 + 1) (b := k) (by omega)
                  rw [hmod] at hnext; omega
            omega
      · rintro (rfl | rfl | rfl)
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b + 1) / 4 = b := by omega
          have hm : (4 * b + 1) % 4 = 1 := by omega
          dsimp [n1]; rw [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 0 from hs0]
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b + 2) / 4 = b := by omega
          have hm : (4 * b + 2) % 4 = 2 := by omega
          dsimp [n2]; rw [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 0 from hs0]
        · simp only [ringGraph, ringAdj]
          have hd : (4 * bprev + 3) / 4 = bprev := by omega
          have hm : (4 * bprev + 3) % 4 = 3 := by omega
          dsimp [n3]; rw [hd, hm]
          have hne : (u.val / 4 == bprev) = false := beq_false_of_ne (Ne.symm hbp_ne)
          rw [if_neg (by rw [hne]; decide)]
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          right
          exact ⟨⟨hbp_next, hs0⟩, trivial⟩
  · -- s = 1: neighbors are (b, 0), (b, 2), (b, 3)
    let n1 : Fin (4 * r * r) := ⟨4 * b + 0, hmk b 0 hb_lt (by decide)⟩
    let n2 : Fin (4 * r * r) := ⟨4 * b + 2, hmk b 2 hb_lt (by decide)⟩
    let n3 : Fin (4 * r * r) := ⟨4 * b + 3, hmk b 3 hb_lt (by decide)⟩
    apply countVerts_eq_three n1 n2 n3
    · intro h; have := congrArg Fin.val h; dsimp [n1, n2] at this; omega
    · intro h; have := congrArg Fin.val h; dsimp [n1, n3] at this; omega
    · intro h; have := congrArg Fin.val h; dsimp [n2, n3] at this; omega
    · intro v
      constructor
      · intro hadj
        simp only [ringGraph, ringAdj] at hadj
        rcases dec_em (b = v.val / 4) with hbv | hbv
        · have hbeq : (u.val / 4 == v.val / 4) = true := beq_iff_eq.mpr hbv
          rw [if_pos hbeq] at hadj
          simp only [Bool.and_eq_true, bne_iff_ne] at hadj
          have hvs : v.val % 4 = 0 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
          rcases hvs with h0 | h2 | h3
          · left; apply Fin.ext; dsimp [n1]; omega
          · right; left; apply Fin.ext; dsimp [n2]; omega
          · right; right; apply Fin.ext; dsimp [n3]; omega
        · have hbeq : (u.val / 4 == v.val / 4) = false := beq_false_of_ne hbv
          rw [if_neg (by rw [hbeq]; decide)] at hadj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
          omega
      · rintro (rfl | rfl | rfl)
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b) / 4 = b := by omega
          have hm : (4 * b) % 4 = 0 := by omega
          dsimp [n1]; simp only [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 1 from hs1]
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b + 2) / 4 = b := by omega
          have hm : (4 * b + 2) % 4 = 2 := by omega
          dsimp [n2]; simp only [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 1 from hs1]
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b + 3) / 4 = b := by omega
          have hm : (4 * b + 3) % 4 = 3 := by omega
          dsimp [n3]; simp only [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 1 from hs1]
  · -- s = 2: neighbors are (b, 0), (b, 1), (b, 3)
    let n1 : Fin (4 * r * r) := ⟨4 * b + 0, hmk b 0 hb_lt (by decide)⟩
    let n2 : Fin (4 * r * r) := ⟨4 * b + 1, hmk b 1 hb_lt (by decide)⟩
    let n3 : Fin (4 * r * r) := ⟨4 * b + 3, hmk b 3 hb_lt (by decide)⟩
    apply countVerts_eq_three n1 n2 n3
    · intro h; have := congrArg Fin.val h; dsimp [n1, n2] at this; omega
    · intro h; have := congrArg Fin.val h; dsimp [n1, n3] at this; omega
    · intro h; have := congrArg Fin.val h; dsimp [n2, n3] at this; omega
    · intro v
      constructor
      · intro hadj
        simp only [ringGraph, ringAdj] at hadj
        rcases dec_em (b = v.val / 4) with hbv | hbv
        · have hbeq : (u.val / 4 == v.val / 4) = true := beq_iff_eq.mpr hbv
          rw [if_pos hbeq] at hadj
          simp only [Bool.and_eq_true, bne_iff_ne] at hadj
          have hvs : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 3 := by omega
          rcases hvs with h0 | h1 | h3
          · left; apply Fin.ext; dsimp [n1]; omega
          · right; left; apply Fin.ext; dsimp [n2]; omega
          · right; right; apply Fin.ext; dsimp [n3]; omega
        · have hbeq : (u.val / 4 == v.val / 4) = false := beq_false_of_ne hbv
          rw [if_neg (by rw [hbeq]; decide)] at hadj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
          omega
      · rintro (rfl | rfl | rfl)
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b) / 4 = b := by omega
          have hm : (4 * b) % 4 = 0 := by omega
          dsimp [n1]; simp only [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 2 from hs2]
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b + 1) / 4 = b := by omega
          have hm : (4 * b + 1) % 4 = 1 := by omega
          dsimp [n2]; simp only [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 2 from hs2]
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b + 3) / 4 = b := by omega
          have hm : (4 * b + 3) % 4 = 3 := by omega
          dsimp [n3]; simp only [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 2 from hs2]
  · -- s = 3: neighbors are (b, 1), (b, 2), and ((b + 1) % k, 0)
    let bnext := (b + 1) % k
    have hbn_lt : bnext < k := Nat.mod_lt _ (by omega)
    have hbn_ne : bnext ≠ b := by
      dsimp [bnext]
      rcases dec_em (b + 1 = k) with hlast | hlast
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    let n1 : Fin (4 * r * r) := ⟨4 * b + 1, hmk b 1 hb_lt (by decide)⟩
    let n2 : Fin (4 * r * r) := ⟨4 * b + 2, hmk b 2 hb_lt (by decide)⟩
    let n3 : Fin (4 * r * r) := ⟨4 * bnext + 0, hmk bnext 0 hbn_lt (by decide)⟩
    apply countVerts_eq_three n1 n2 n3
    · intro h; have := congrArg Fin.val h; dsimp [n1, n2] at this; omega
    · intro h; have := congrArg Fin.val h; dsimp [n1, n3] at this; omega
    · intro h; have := congrArg Fin.val h; dsimp [n2, n3] at this; omega
    · intro v
      constructor
      · intro hadj
        simp only [ringGraph, ringAdj] at hadj
        rcases dec_em (b = v.val / 4) with hbv | hbv
        · have hbeq : (u.val / 4 == v.val / 4) = true := beq_iff_eq.mpr hbv
          rw [if_pos hbeq] at hadj
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hadj
          have hvs : v.val % 4 = 1 ∨ v.val % 4 = 2 := by omega
          rcases hvs with h1 | h2
          · left; apply Fin.ext; dsimp [n1]; omega
          · right; left; apply Fin.ext; dsimp [n2]; omega
        · have hbeq : (u.val / 4 == v.val / 4) = false := beq_false_of_ne hbv
          rw [if_neg (by rw [hbeq]; decide)] at hadj
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
          rcases hadj with ⟨⟨hnext, _⟩, hsv0⟩ | ⟨⟨_, hsu0⟩, _⟩
          · right; right; apply Fin.ext; dsimp [n3, bnext, b, k]; omega
          · omega
      · rintro (rfl | rfl | rfl)
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b + 1) / 4 = b := by omega
          have hm : (4 * b + 1) % 4 = 1 := by omega
          dsimp [n1]; rw [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 3 from hs3]
        · simp only [ringGraph, ringAdj]
          have hd : (4 * b + 2) / 4 = b := by omega
          have hm : (4 * b + 2) % 4 = 2 := by omega
          dsimp [n2]; rw [hd, hm]
          have : (u.val / 4 == b) = true := beq_iff_eq.mpr rfl
          rw [if_pos this]; simp [show u.val % 4 = 3 from hs3]
        · simp only [ringGraph, ringAdj]
          have hd : (4 * bnext) / 4 = bnext := by omega
          have hm : (4 * bnext) % 4 = 0 := by omega
          dsimp [n3]; simp only [hd, hm]
          have hne : (u.val / 4 == bnext) = false := beq_false_of_ne (Ne.symm hbn_ne)
          rw [if_neg (by rw [hne]; decide)]
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          left
          exact ⟨⟨rfl, hs3⟩, trivial⟩

private lemma ringGraph_connected (r : Nat) (hr : 2 ≤ r) :
    IsConnected (ringGraph r) := by
  let k := r * r
  have hk : 4 ≤ k := by have := Nat.mul_le_mul hr hr; omega
  have hmk : ∀ (bb ss : Nat), bb < k → ss < 4 → 4 * bb + ss < 4 * r * r := by
    intro bb ss hbb hss; rw [Nat.mul_assoc]; omega
  let z : Fin (4 * r * r) := ⟨0, hmk 0 0 (by omega) (by decide)⟩
  have hblock0 : ∀ b (hb : b < k),
      ReachableIn (ringGraph r) (fun _ => false) z ⟨4 * b, hmk b 0 hb (by decide)⟩ := by
    intro b
    induction b with
    | zero => intro _; exact ReachableIn.refl z rfl
    | succ b ih =>
      intro hb
      have hb' : b < k := by omega
      have h0 := ih hb'
      let v0 : Fin (4 * r * r) := ⟨4 * b, hmk b 0 hb' (by decide)⟩
      let v1 : Fin (4 * r * r) := ⟨4 * b + 1, hmk b 1 hb' (by decide)⟩
      let v3 : Fin (4 * r * r) := ⟨4 * b + 3, hmk b 3 hb' (by decide)⟩
      let w0 : Fin (4 * r * r) := ⟨4 * (b + 1), hmk (b + 1) 0 hb (by decide)⟩
      have ha01 : (ringGraph r).adj v0 v1 = true := by
        simp only [ringGraph, ringAdj, v0, v1]
        have d0 : (4 * b) / 4 = b := by omega
        have m0 : (4 * b) % 4 = 0 := by omega
        have d1 : (4 * b + 1) / 4 = b := by omega
        have m1 : (4 * b + 1) % 4 = 1 := by omega
        rw [d0, m0, d1, m1]; simp
      have ha13 : (ringGraph r).adj v1 v3 = true := by
        simp only [ringGraph, ringAdj, v1, v3]
        have d1 : (4 * b + 1) / 4 = b := by omega
        have m1 : (4 * b + 1) % 4 = 1 := by omega
        have d3 : (4 * b + 3) / 4 = b := by omega
        have m3 : (4 * b + 3) % 4 = 3 := by omega
        rw [d1, m1, d3, m3]; simp
      have ha3w : (ringGraph r).adj v3 w0 = true := by
        simp only [ringGraph, ringAdj, v3, w0]
        have d3 : (4 * b + 3) / 4 = b := by omega
        have m3 : (4 * b + 3) % 4 = 3 := by omega
        have dw : (4 * (b + 1)) / 4 = b + 1 := by omega
        have mw : (4 * (b + 1)) % 4 = 0 := by omega
        rw [d3, m3, dw, mw]
        have hne : (b == b + 1) = false := beq_false_of_ne (by omega)
        rw [if_neg (by rw [hne]; decide)]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        left
        exact ⟨⟨Nat.mod_eq_of_lt hb, trivial⟩, trivial⟩
      exact ReachableIn.step (ReachableIn.step (ReachableIn.step h0 rfl ha01) rfl ha13) rfl ha3w
  have hfrom0 : ∀ v : Fin (4 * r * r), ReachableIn (ringGraph r) (fun _ => false) z v := by
    intro v
    have hv_lt : v.val < 4 * k := by exact Nat.lt_of_lt_of_eq v.isLt (Nat.mul_assoc 4 r r)
    let b := v.val / 4
    let s := v.val % 4
    have hb : b < k := by omega
    have h0 := hblock0 b hb
    let v0 : Fin (4 * r * r) := ⟨4 * b, hmk b 0 hb (by decide)⟩
    let v1 : Fin (4 * r * r) := ⟨4 * b + 1, hmk b 1 hb (by decide)⟩
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hs_cases with hs0 | hs1 | hs2 | hs3
    · have hv_eq : v = v0 := Fin.ext (by dsimp [v0]; omega)
      rw [hv_eq]; exact h0
    · have ha : (ringGraph r).adj v0 v = true := by
        simp only [ringGraph, ringAdj, v0]
        have d0 : (4 * b) / 4 = b := by omega
        have m0 : (4 * b) % 4 = 0 := by omega
        rw [d0, m0]
        have : (b == v.val / 4) = true := beq_iff_eq.mpr rfl
        rw [if_pos this]; simp [show v.val % 4 = 1 from hs1]
      exact ReachableIn.step h0 rfl ha
    · have ha : (ringGraph r).adj v0 v = true := by
        simp only [ringGraph, ringAdj, v0]
        have d0 : (4 * b) / 4 = b := by omega
        have m0 : (4 * b) % 4 = 0 := by omega
        rw [d0, m0]
        have : (b == v.val / 4) = true := beq_iff_eq.mpr rfl
        rw [if_pos this]; simp [show v.val % 4 = 2 from hs2]
      exact ReachableIn.step h0 rfl ha
    · have ha01 : (ringGraph r).adj v0 v1 = true := by
        simp only [ringGraph, ringAdj, v0, v1]
        have d0 : (4 * b) / 4 = b := by omega
        have m0 : (4 * b) % 4 = 0 := by omega
        have d1 : (4 * b + 1) / 4 = b := by omega
        have m1 : (4 * b + 1) % 4 = 1 := by omega
        rw [d0, m0, d1, m1]; simp
      have ha1v : (ringGraph r).adj v1 v = true := by
        simp only [ringGraph, ringAdj, v1]
        have d1 : (4 * b + 1) / 4 = b := by omega
        have m1 : (4 * b + 1) % 4 = 1 := by omega
        rw [d1, m1]
        have : (b == v.val / 4) = true := beq_iff_eq.mpr rfl
        rw [if_pos this]; simp [show v.val % 4 = 3 from hs3]
      exact ReachableIn.step (ReachableIn.step h0 rfl ha01) rfl ha1v
  intro u v
  exact reachableIn_trans (reachableIn_symm (hfrom0 u)) (hfrom0 v)

private lemma ringAttack_count (r : Nat) (hr : 2 ≤ r) :
    countVerts (ringAttack r) = r := by
  have hbound : ∀ i : Fin r, 4 * r * i.val < 4 * r * r := by
    intro i
    exact Nat.mul_lt_mul_of_pos_left i.isLt (by omega)
  let f : Fin r → Fin (4 * r * r) := fun i => ⟨4 * r * i.val, hbound i⟩
  apply countVerts_eq_of_bij (ringAttack r) f
  · intro i j hij
    have hv := congrArg Fin.val hij
    dsimp [f] at hv
    have hr4 : 0 < 4 * r := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr4 hv)
  · intro v
    simp only [ringAttack, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hm4, hmr⟩
      have hdiv_r : v.val / (4 * r) < r := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [Nat.mul_comm r (4 * r)]
        exact v.isLt
      refine ⟨⟨v.val / (4 * r), hdiv_r⟩, ?_⟩
      apply Fin.ext
      dsimp [f]
      have h1 : v.val = 4 * (v.val / 4) := by omega
      have h2 : v.val / 4 = r * ((v.val / 4) / r) := by
        have hdm := Nat.div_add_mod (v.val / 4) r
        omega
      have h3 : (v.val / 4) / r = v.val / (4 * r) := by
        rw [Nat.div_div_eq_div_mul]
      calc 4 * r * (v.val / (4 * r)) = 4 * (r * ((v.val / 4) / r)) := by rw [← h3, Nat.mul_assoc]
        _ = 4 * (v.val / 4) := by rw [← h2]
        _ = v.val := h1.symm
    · rintro ⟨i, rfl⟩
      dsimp [f]
      have h1 : 4 * r * i.val = 4 * (r * i.val) := by rw [Nat.mul_assoc]
      rw [h1]
      refine ⟨by omega, ?_⟩
      have h2 : 4 * (r * i.val) / 4 = r * i.val := by omega
      rw [h2]
      exact Nat.mul_mod_right r i.val

private lemma ringAttack_components (r : Nat) (hr : 2 ≤ r) :
    AllComponentsLe (ringGraph r) (ringAttack r) (4 * r) := by
  have hseg_edge : ∀ u v : Fin (4 * r * r),
      ringAttack r u = false → ringAttack r v = false →
      (ringGraph r).adj u v = true →
      u.val / (4 * r) = v.val / (4 * r) := by
    intro u v hSu hSv hadj
    simp only [ringGraph, ringAdj] at hadj
    rcases dec_em (u.val / 4 = v.val / 4) with hbuv | hbuv
    · rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hbuv]
    · have hbeq : (u.val / 4 == v.val / 4) = false := beq_false_of_ne hbuv
      rw [if_neg (by rw [hbeq]; decide)] at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
      have hmod_div : ∀ a b : Nat, a < r * r → b = (a + 1) % (r * r) → b % r ≠ 0 → a / r = b / r := by
        intro a b ha hb hbr
        rcases dec_em (a + 1 = r * r) with hlast | hlast
        · rw [hlast, Nat.mod_self] at hb
          subst hb
          simp at hbr
        · have hlt : a + 1 < r * r := by omega
          rw [Nat.mod_eq_of_lt hlt] at hb
          subst hb
          have hq : a + 1 = r * (a / r) + (a % r + 1) := by have hdm := Nat.div_add_mod a r; omega
          have hrem : a % r + 1 < r := by
            have hle : a % r + 1 ≤ r := Nat.succ_le_of_lt (Nat.mod_lt a (by omega))
            rcases dec_em (a % r + 1 = r) with heq | heq
            · exfalso; apply hbr
              rw [hq, heq, Nat.add_mod, Nat.mul_mod_right, Nat.mod_self]; simp
            · omega
          have hdiv : (a + 1) / r = a / r := by
            rw [hq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, Nat.add_zero]
          exact hdiv.symm
      rcases hadj with ⟨⟨hnext, _⟩, hsv0⟩ | ⟨⟨hnext, hsu0⟩, _⟩
      · have hv_nr : (v.val / 4) % r ≠ 0 := by
          intro h0
          simp only [ringAttack, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hSv
          rcases hSv with h1 | h2
          · exact h1 hsv0
          · exact h2 h0
        have hu_lt : u.val / 4 < r * r := by
          have := Nat.lt_of_lt_of_eq u.isLt (Nat.mul_assoc 4 r r); omega
        rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        exact hmod_div (u.val / 4) (v.val / 4) hu_lt hnext.symm hv_nr
      · have hu_nr : (u.val / 4) % r ≠ 0 := by
          intro h0
          simp only [ringAttack, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hSu
          rcases hSu with h1 | h2
          · exact h1 hsu0
          · exact h2 h0
        have hv_lt : v.val / 4 < r * r := by
          have := Nat.lt_of_lt_of_eq v.isLt (Nat.mul_assoc 4 r r); omega
        rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        exact (hmod_div (v.val / 4) (u.val / 4) hv_lt hnext.symm hu_nr).symm
  have hseg_reach : ∀ u v, ReachableIn (ringGraph r) (ringAttack r) u v →
      v.val / (4 * r) = u.val / (4 * r) := by
    intro u v h
    induction h with
    | refl _ => rfl
    | @step a b hab hb hadj ih =>
      have ha : ringAttack r a = false := reachableIn_dst_not_S hab
      rw [← hseg_edge a b ha hb hadj, ih]
  intro u _
  let q := u.val / (4 * r)
  have hq_lt : q < r := by
    dsimp [q]
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm r (4 * r)]
    exact u.isLt
  let seg : Fin (4 * r * r) → Bool := fun v => v.val / (4 * r) == q
  have hsub : ∀ v, compOf (ringGraph r) (ringAttack r) u v = true → seg v = true := by
    intro v hv
    have hr_uv := (compOf_iff (ringGraph r) (ringAttack r) u v).mp hv
    simp only [seg, beq_iff_eq]
    exact hseg_reach u v hr_uv
  have hle : countVerts (compOf (ringGraph r) (ringAttack r) u) ≤ countVerts seg :=
    countVerts_mono hsub
  have hseg_cnt : countVerts seg = 4 * r := by
    have hbound : ∀ j : Fin (4 * r), 4 * r * q + j.val < 4 * r * r := by
      intro j
      have hq1 : q + 1 ≤ r := hq_lt
      have hm : 4 * r * (q + 1) ≤ 4 * r * r := Nat.mul_le_mul_left (4 * r) hq1
      rw [Nat.mul_succ] at hm
      have := j.isLt
      omega
    let g : Fin (4 * r) → Fin (4 * r * r) := fun j => ⟨4 * r * q + j.val, hbound j⟩
    apply countVerts_eq_of_bij seg g
    · intro i j hij
      have hv := congrArg Fin.val hij
      dsimp [g] at hv
      exact Fin.ext (by omega)
    · intro v
      simp only [seg, beq_iff_eq]
      constructor
      · intro hdv
        refine ⟨⟨v.val % (4 * r), Nat.mod_lt v.val (by omega)⟩, ?_⟩
        apply Fin.ext
        dsimp [g]
        have hdm := Nat.div_add_mod v.val (4 * r)
        rw [hdv] at hdm
        exact hdm
      · rintro ⟨j, rfl⟩
        dsimp [g]
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  omega

private lemma part4 :
    ∀ r : Nat, 2 ≤ r →
      ∃ (n : Nat) (G : FinGraph n) (S : Fin n → Bool),
        n = 4 * r * r ∧
        IsConnected G ∧
        IsRegular G 3 ∧
        4 * r * countVerts S = n ∧
        AllComponentsLe G S (4 * r) := by
  intro r hr
  refine ⟨4 * r * r, ringGraph r, ringAttack r, rfl,
    ringGraph_connected r hr, ringGraph_regular r hr, ?_, ringAttack_components r hr⟩
  rw [ringAttack_count r hr]

end OMA.P_mo_357594

theorem OMA.solution : type_of% @OMA.S_mo_357594.main :=
  ⟨OMA.P_mo_357594.part1,
   OMA.P_mo_357594.part2,
   OMA.P_mo_357594.part3,
   OMA.P_mo_357594.part4⟩
