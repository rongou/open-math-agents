import OMAReductions.R_arxiv_2403_19573_R2

open scoped BigOperators

private abbrev PrincipalFiber {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :=
  {c : G.Coloring (Fin (d + 1)) // (∑ v, (c v).val) + 1 = d}

private theorem principalCoeff_upper {r : ℕ}
    (G : SimpleGraph (Fin (r + 1))) (d : ℕ) :
    OMA.S_arxiv_2403_19573.principalCoeff G d ≤ (d + 1) ^ r := by
  classical
  let f : PrincipalFiber G d → (Fin r → Fin (d + 1)) :=
    fun c i => c.val i.castSucc
  have hf : Function.Injective f := by
    intro a b hab
    have hcast (i : Fin r) : a.val i.castSucc = b.val i.castSucc :=
      congrFun hab i
    have hsum :
        (∑ i : Fin r, (a.val i.castSucc).val) =
          ∑ i : Fin r, (b.val i.castSucc).val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hcast i]
    have ha : (∑ v : Fin (r + 1), (a.val v).val) + 1 = d := a.property
    have hb : (∑ v : Fin (r + 1), (b.val v).val) + 1 = d := b.property
    rw [Fin.sum_univ_castSucc] at ha hb
    have hlast : a.val (Fin.last r) = b.val (Fin.last r) := by
      apply Fin.ext
      omega
    apply Subtype.ext
    apply DFunLike.ext
    intro v
    by_cases hv : v.val < r
    · have he : (⟨v.val, hv⟩ : Fin r).castSucc = v := Fin.ext rfl
      simpa only [he] using hcast ⟨v.val, hv⟩
    · have he : v = Fin.last r := by
        apply Fin.ext
        change v.val = r
        have hv' := v.isLt
        omega
      simpa only [he] using hlast
  unfold OMA.S_arxiv_2403_19573.principalCoeff
  change Nat.card (PrincipalFiber G d) ≤ (d + 1) ^ r
  calc
    Nat.card (PrincipalFiber G d) ≤ Nat.card (Fin r → Fin (d + 1)) :=
      Nat.card_le_card_of_injective f hf
    _ = (d + 1) ^ r := by
      simp [Nat.card_eq_fintype_card, Fintype.card_fun]

private theorem principalCoeff_lower {r : ℕ}
    (H : SimpleGraph (Fin (r + 1))) (k : ℕ) (hk : 0 < k) :
    k ^ r ≤ OMA.S_arxiv_2403_19573.principalCoeff H
      ((r + 1) * (r + 1) * k + 1) := by
  classical
  let B : ℕ := r * k
  let N : ℕ := (r + 1) * (r + 1) * k
  let d : ℕ := N + 1
  let u (t : Fin r → Fin k) (i : Fin r) : ℕ := i.val * k + (t i).val
  let S (t : Fin r → Fin k) : ℕ := ∑ i : Fin r, u t i
  have hu (t : Fin r → Fin k) (i : Fin r) : u t i < B := by
    have hi := (t i).isLt
    have hm := Nat.mul_le_mul_right k (show i.val + 1 ≤ r from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hm
    change i.val * k + (t i).val < r * k
    omega
  have hu_lt (t : Fin r → Fin k) (i j : Fin r) (h : i.val < j.val) :
      u t i < u t j := by
    have hi := (t i).isLt
    have hm := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val from h)
    rw [Nat.add_mul, Nat.one_mul] at hm
    change i.val * k + (t i).val < j.val * k + (t j).val
    omega
  have hs (t : Fin r → Fin k) : S t ≤ r * B := by
    calc
      S t ≤ ∑ _i : Fin r, B :=
        Finset.sum_le_sum (fun i _ => Nat.le_of_lt (hu t i))
      _ = r * B := by simp [Finset.sum_const]
  have hN : r * B + B < N := by
    have hp : 0 < (r + 1) * k := Nat.mul_pos (by omega) hk
    have he : N = r * B + B + (r + 1) * k := by
      dsimp [N, B]
      ring
    omega
  have hlast (t : Fin r → Fin k) : B < N - S t := by
    have ht := hs t
    omega
  let w (t : Fin r → Fin k) (v : Fin (r + 1)) : ℕ :=
    if h : v.val < r then u t ⟨v.val, h⟩ else N - S t
  have wcast (t : Fin r → Fin k) (i : Fin r) :
      w t i.castSucc = u t i := by
    change (if h : i.val < r then u t ⟨i.val, h⟩ else N - S t) = u t i
    rw [dif_pos i.isLt]
  have wlast (t : Fin r → Fin k) : w t (Fin.last r) = N - S t := by
    change (if h : r < r then u t ⟨r, h⟩ else N - S t) = N - S t
    rw [dif_neg (Nat.lt_irrefl r)]
  have hw_bound (t : Fin r → Fin k) (v : Fin (r + 1)) : w t v < d + 1 := by
    change w t v < N + 1 + 1
    by_cases hv : v.val < r
    · simp only [w, dif_pos hv]
      have ht := hu t ⟨v.val, hv⟩
      omega
    · simp only [w, dif_neg hv]
      have ht := Nat.sub_le N (S t)
      omega
  have hw_inj (t : Fin r → Fin k) : Function.Injective (w t) := by
    intro a b hab
    apply Fin.ext
    by_cases ha : a.val < r <;> by_cases hb : b.val < r
    · have he : u t ⟨a.val, ha⟩ = u t ⟨b.val, hb⟩ := by
        simpa only [w, dif_pos ha, dif_pos hb] using hab
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact False.elim ((ne_of_lt (hu_lt t ⟨a.val, ha⟩ ⟨b.val, hb⟩ h)) he)
      · exact h
      · exact False.elim ((ne_of_lt (hu_lt t ⟨b.val, hb⟩ ⟨a.val, ha⟩ h)) he.symm)
    · have he : u t ⟨a.val, ha⟩ = N - S t := by
        simpa only [w, dif_pos ha, dif_neg hb] using hab
      have ht := hu t ⟨a.val, ha⟩
      have hl := hlast t
      omega
    · have he : N - S t = u t ⟨b.val, hb⟩ := by
        simpa only [w, dif_neg ha, dif_pos hb] using hab
      have ht := hu t ⟨b.val, hb⟩
      have hl := hlast t
      omega
    · have ha' := a.isLt
      have hb' := b.isLt
      omega
  let f (t : Fin r → Fin k) (v : Fin (r + 1)) : Fin (d + 1) :=
    ⟨w t v, hw_bound t v⟩
  let c (t : Fin r → Fin k) : H.Coloring (Fin (d + 1)) :=
    ⟨f t, by
      intro a b hab
      change f t a ≠ f t b
      intro he
      exact H.ne_of_adj hab (hw_inj t (congrArg Fin.val he))⟩
  have hc (t : Fin r → Fin k) :
      (∑ v : Fin (r + 1), (c t v).val) + 1 = d := by
    have hsum : (∑ i : Fin r, w t i.castSucc) = S t :=
      Finset.sum_congr rfl (fun i _ => wcast t i)
    change (∑ v : Fin (r + 1), w t v) + 1 = d
    rw [Fin.sum_univ_castSucc, hsum, wlast]
    have ht := hs t
    dsimp only [d]
    omega
  let F : (Fin r → Fin k) → PrincipalFiber H d := fun t => ⟨c t, hc t⟩
  have hF : Function.Injective F := by
    intro t s hts
    funext i
    apply Fin.ext
    have he := congrArg (fun q : PrincipalFiber H d => (q.val i.castSucc).val) hts
    change w t i.castSucc = w s i.castSucc at he
    simp only [wcast] at he
    change i.val * k + (t i).val = i.val * k + (s i).val at he
    omega
  have : Finite (PrincipalFiber H d) :=
    Finite.of_injective
      (fun q : PrincipalFiber H d => (fun v : Fin (r + 1) => q.val v)) (by
        intro a b hab
        apply Subtype.ext
        apply DFunLike.ext
        intro v
        exact congrFun hab v)
  unfold OMA.S_arxiv_2403_19573.principalCoeff
  change k ^ r ≤ Nat.card (PrincipalFiber H d)
  calc
    k ^ r = Nat.card (Fin r → Fin k) := by
      simp [Nat.card_eq_fintype_card, Fintype.card_fun]
    _ ≤ Nat.card (PrincipalFiber H d) := Nat.card_le_card_of_injective F hF

private theorem principalCoeff_not_lt {r s : ℕ}
    (G : SimpleGraph (Fin (r + 1))) (H : SimpleGraph (Fin (s + 1)))
    (heq : ∀ d, OMA.S_arxiv_2403_19573.principalCoeff G d =
      OMA.S_arxiv_2403_19573.principalCoeff H d) : ¬ r < s := by
  intro hrs
  let C : ℕ := (s + 1) * (s + 1) + 2
  let k : ℕ := C ^ r + 1
  let d : ℕ := (s + 1) * (s + 1) * k + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hdk : d + 1 ≤ C * k := by
    have he : C * k = (s + 1) * (s + 1) * k + 2 * k := by
      dsimp only [C]
      ring
    dsimp only [d]
    omega
  have hbound : k ^ s ≤ C ^ r * k ^ r := by
    calc
      k ^ s ≤ OMA.S_arxiv_2403_19573.principalCoeff H d :=
        principalCoeff_lower H k hk
      _ = OMA.S_arxiv_2403_19573.principalCoeff G d := (heq d).symm
      _ ≤ (d + 1) ^ r := principalCoeff_upper G d
      _ ≤ (C * k) ^ r := Nat.pow_le_pow_left hdk r
      _ = C ^ r * k ^ r := mul_pow C k r
  let l : ℕ := s - r - 1
  have hl : s = r + (l + 1) := by dsimp [l]; omega
  have hpl : 0 < k ^ l := pow_pos hk _
  have hkpow : k ≤ k ^ (l + 1) := by
    rw [pow_succ]
    simpa only [one_mul] using
      Nat.mul_le_mul_right k (show 1 ≤ k ^ l by omega)
  have hbig : k * k ^ r ≤ k ^ s := by
    calc
      k * k ^ r ≤ k ^ (l + 1) * k ^ r := Nat.mul_le_mul_right _ hkpow
      _ = k ^ s := by rw [← pow_add, Nat.add_comm, ← hl]
  have hstrict : C ^ r * k ^ r < k * k ^ r :=
    mul_lt_mul_of_pos_right (show C ^ r < k by dsimp [k]; omega) (pow_pos hk _)
  exact (not_lt_of_ge (le_trans hbig hbound)) hstrict

theorem OMA.solution : OMA.R_arxiv_2403_19573_R2.H4 := by
  intro m n G H hG hH heq
  have hm : 0 < m := by
    have hne : Nonempty (Fin m) := hG.1.nonempty
    obtain ⟨v⟩ := hne
    have hv := v.isLt
    omega
  have hn : 0 < n := by
    have hne : Nonempty (Fin n) := hH.1.nonempty
    obtain ⟨v⟩ := hne
    have hv := v.isLt
    omega
  cases m with
  | zero => omega
  | succ r =>
    cases n with
    | zero => omega
    | succ s =>
      have hrs := principalCoeff_not_lt G H heq
      have hsr := principalCoeff_not_lt H G (fun d => (heq d).symm)
      omega
