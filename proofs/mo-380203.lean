import OMAStatements.S_mo_380203

open OMA.S_mo_380203

namespace OMA.P_mo_380203

variable {I K V : Type*} [DecidableEq I] [Field K] [AddCommGroup V] [Module K V]

theorem word_add (g : I → V →ₗ[K] V) (a b : V) :
    ∀ l, word g (a + b) l = word g a l + word g b l := by
  intro l
  induction l with
  | nil => rfl
  | cons j t ih => simp [word, ih]

theorem word_smul (g : I → V →ₗ[K] V) (c : K) (a : V) :
    ∀ l, word g (c • a) l = c • word g a l := by
  intro l
  induction l with
  | nil => rfl
  | cons j t ih => simp [word, ih]

theorem word_zero (g : I → V →ₗ[K] V) : ∀ l, word g (0 : V) l = 0 := by
  intro l
  induction l with
  | nil => rfl
  | cons j t ih => simp [word, ih]

theorem word_append (g : I → V →ₗ[K] V) (x : V) :
    ∀ s t, word g x (s ++ t) = word g (word g x t) s := by
  intro s
  induction s with
  | nil => intro t; rfl
  | cons j s ih => intro t; simp [word, ih]

theorem word_concat (g : I → V →ₗ[K] V) (x : V) (s : List I) (j : I) :
    word g x (s ++ [j]) = word g (g j x) s := by
  rw [word_append]; rfl

theorem hlem (A : I → I → K) (lam : I → K) (f h : I → V →ₗ[K] V) (v : V)
    (hh : ∀ i, h i v = lam i • v)
    (hhf : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x) :
    ∀ i t, h i (word f v t) = wt A lam i t • word f v t := by
  intro i t
  induction t with
  | nil => simp [word, wt, hh]
  | cons j t ih =>
    simp only [word, wt]
    rw [hhf, ih, map_smul, sub_smul]

theorem clem (A : I → I → K) (lam : I → K) (e f h : I → V →ₗ[K] V) (v : V)
    (he : ∀ i, e i v = 0) (hh : ∀ i, h i v = lam i • v)
    (hef : ∀ i j x, e i (f j x) = f j (e i x) + (if i = j then h i x else 0))
    (hhf : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x)
    (i : I) (r : List I)
    (IH : ∀ q : List I, q.length = r.length →
      word e (word f v q) r.reverse = coeff A lam r q • v) :
    ∀ (t s : List I), s.length + t.length = r.length + 1 →
      word e (word f (e i (word f v t)) s) r.reverse
        = contract A lam i (fun u => coeff A lam r (s ++ u)) t • v := by
  intro t
  induction t with
  | nil => intro s _; simp [word, contract, he, word_zero]
  | cons j t ih =>
    intro s hl
    simp only [word, contract]
    have h1 : word f (f j (e i (word f v t))) s = word f (e i (word f v t)) (s ++ [j]) :=
      (word_concat f _ s j).symm
    rw [hef, word_add, word_add, add_smul, h1,
      ih (s ++ [j]) (by simp at hl ⊢; omega)]
    have hfun : (fun u => coeff A lam r (s ++ [j] ++ u))
        = (fun u => (fun u => coeff A lam r (s ++ u)) (j :: u)) := by
      funext u; simp
    rw [hfun]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      rw [hlem A lam f h v hh hhf, word_smul, word_smul, ← word_append,
        IH (s ++ t) (by simp at hl ⊢; omega), smul_smul]
    · simp [hij, word_zero]

theorem mainr (A : I → I → K) (lam : I → K) (e f h : I → V →ₗ[K] V) (v : V)
    (he : ∀ i, e i v = 0) (hh : ∀ i, h i v = lam i • v)
    (hef : ∀ i j x, e i (f j x) = f j (e i x) + (if i = j then h i x else 0))
    (hhf : ∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x) :
    ∀ (r q : List I), q.length = r.length →
      word e (word f v q) r.reverse = coeff A lam r q • v := by
  intro r
  induction r with
  | nil =>
    intro q hq
    have : q = [] := List.length_eq_zero_iff.mp (by simpa using hq)
    subst this
    simp [word, coeff]
  | cons i r ih =>
    intro q hq
    rw [List.reverse_cons, word_concat]
    have := clem A lam e f h v he hh hef hhf i r ih q [] (by simp at hq ⊢; omega)
    simpa [word, coeff] using this

end OMA.P_mo_380203

theorem OMA.solution : type_of% @OMA.S_mo_380203.main := by
  intro I K V _ _ _ _ A lam e f h v he hh hef hhf p q hc
  have hlen : q.length = p.reverse.length := by
    rw [List.length_reverse]
    exact ((List.perm_iff_count.mpr hc).length_eq).symm
  have key := OMA.P_mo_380203.mainr A lam e f h v he hh hef hhf p.reverse q hlen
  rwa [List.reverse_reverse] at key
