import OMAStatements.S_oeis_a304525

/-!
# Sparse obstructions to star edge colouring

A proper base palette may have bichromatic four-edge paths or cycles.
Record a constraint with two pairs of edges for each such obstruction.
The pairs are chosen among the two opposite pairs of the walk. Using the
same pair twice permits one constraint to cover many different walks.
H1 asks for only d times the size of any edge subset in internal constraints.

H2 is a general finite colouring lemma. Removing a vertex meeting at most
4d remaining constraints and restoring it last costs at most one forbidden
subcolour per constraint. Its proof is independent of complete graphs.
The combined palette below uses at most (4d+1) times the base palette.
-/

namespace OMA.R_oeis_a304525_R1
open Finset
open OMA.S_oeis_a304525

def H1 : Prop := ∃ C d : ℕ, ∀ n : ℕ, ∃ (c : Fin n → Fin n → ℕ)
    (F : Finset (((Fin n × Fin n) × (Fin n × Fin n)) ×
      ((Fin n × Fin n) × (Fin n × Fin n)))),
    (∀ u v, c u v = c v u) ∧ (∀ u v, u ≠ v → c u v < C * n) ∧
    (∀ u v w, u ≠ v → u ≠ w → v ≠ w → c u v ≠ c u w) ∧
    (∀ t ∈ F, t.1.1 ≠ t.1.2 ∧ t.2.1 ≠ t.2.2) ∧
    (∀ S : Finset (Fin n × Fin n),
      (F.filter (fun t => t.1.1 ∈ S ∧ t.1.2 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S)).card ≤ d * S.card) ∧
    ∀ w : Fin 5 → Fin n,
      (Function.Injective w ∨
        (Function.Injective (fun i : Fin 4 => w i.castSucc) ∧ w 4 = w 0)) →
      c (w 0) (w 1) = c (w 2) (w 3) → c (w 1) (w 2) = c (w 3) (w 4) →
      let e := fun u v : Fin n => (min u v, max u v)
      let P := (e (w 0) (w 1), e (w 2) (w 3))
      let Q := (e (w 1) (w 2), e (w 3) (w 4))
      ∃ t ∈ F, (t.1 = P ∨ t.1 = Q) ∧ (t.2 = P ∨ t.2 = Q)

def H2 : Prop := ∀ (X : Type) [Fintype X] [DecidableEq X] (F : Finset ((X × X) × (X × X))) (d : ℕ),
    (∀ t ∈ F, t.1.1 ≠ t.1.2 ∧ t.2.1 ≠ t.2.2) →
    (∀ S : Finset X,
      (F.filter (fun t => t.1.1 ∈ S ∧ t.1.2 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S)).card ≤ d * S.card) →
    ∃ f : X → Fin (4 * d + 1), ∀ t ∈ F,
      f t.1.1 ≠ f t.1.2 ∨ f t.2.1 ≠ f t.2.2

theorem alternate (f : Fin 4 → ℕ) (h : (univ.image f).card < 3)
    (h₀ : f 0 ≠ f 1) (h₁ : f 1 ≠ f 2) (h₂ : f 2 ≠ f 3) :
    f 0 = f 2 ∧ f 1 = f 3 := by
  have sub : ({f 0, f 1} : Finset ℕ) ⊆ univ.image f := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_image_of_mem f (mem_univ 0)
    · exact mem_image_of_mem f (mem_univ 1)
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair h₀]; omega)
  have rep (i) : f i = f 0 ∨ f i = f 1 := by
    have := mem_image_of_mem f (mem_univ i)
    rw [← eq,mem_insert,mem_singleton] at this
    exact this
  have a : f 2 = f 0 := (rep 2).resolve_right (Ne.symm h₁)
  exact ⟨a.symm,((rep 3).resolve_left (fun e => h₂ (a.trans e.symm))).symm⟩

theorem distinct (n : ℕ) (c : Fin n → Fin n → ℕ)
    (sym : ∀ u v, c u v = c v u)
    (prop : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → c u v ≠ c u w)
    (w : Fin 5 → Fin n)
    (hw : Function.Injective w ∨
      (Function.Injective (fun i : Fin 4 => w i.castSucc) ∧ w 4 = w 0)) :
    c (w 0) (w 1) ≠ c (w 1) (w 2) ∧
    c (w 1) (w 2) ≠ c (w 2) (w 3) ∧
    c (w 2) (w 3) ≠ c (w 3) (w 4) := by
  have inj : Function.Injective (fun i : Fin 4 => w i.castSucc) := by
    rcases hw with h|h
    · exact fun _ _ e => Fin.castSucc_injective _ (h e)
    · exact h.1
  have ne (i j : Fin 4) (h : i ≠ j) : w i.castSucc ≠ w j.castSucc :=
    fun e => h (inj e)
  have n₄ (i : Fin 4) (hi : i ≠ 0) : w i.castSucc ≠ w 4 := by
    rcases hw with h|⟨_,h⟩
    · intro e
      have hval : i.val = 4 := congrArg Fin.val (h e)
      omega
    · rw [h]
      exact ne i 0 hi
  refine ⟨?_,?_,?_⟩
  · rw [sym (w 0) (w 1)]
    exact prop _ _ _ (ne 1 0 (by decide)) (ne 1 2 (by decide)) (ne 0 2 (by decide))
  · rw [sym (w 1) (w 2)]
    exact prop _ _ _ (ne 2 1 (by decide)) (ne 2 3 (by decide)) (ne 1 3 (by decide))
  · rw [sym (w 2) (w 3)]
    exact prop _ _ _ (ne 3 2 (by decide)) (n₄ 3 (by decide)) (n₄ 2 (by decide))

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304525.main := by
  classical
  rintro ⟨C,d,base⟩ repair
  let k := 4 * d + 1
  refine ⟨↑(k * C),fun n => ?_⟩
  obtain ⟨c,F,sym,bound,proper,sep,sparse,hit⟩ := base n
  obtain ⟨f,hf⟩ := repair _ F d sep sparse
  let e (u v : Fin n) := (min u v,max u v)
  let g (u v : Fin n) := (f (e u v)).val + k * c u v
  have pos : 0 < k := Nat.succ_pos _
  have split (u v x y : Fin n) (eq : g u v = g x y) :
      c u v = c x y ∧ f (e u v) = f (e x y) := by
    have div (i j : Fin n) : g i j / k = c i j := by
      unfold g
      rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (f (e i j)).isLt,zero_add]
    have h : c u v = c x y := by rw [← div u v,eq,div]
    refine ⟨h,Fin.ext ?_⟩
    unfold g at eq
    rw [h] at eq
    exact Nat.add_right_cancel eq
  have gs : ∀ u v, g u v = g v u := by
    intro u v
    unfold g e
    rw [min_comm u v,max_comm u v,sym u v]
  have gp : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → g u v ≠ g u w :=
    fun u v w huv huw hvw eq => proper u v w huv huw hvw (split _ _ _ _ eq).1
  have valid : IsStarColoring n (k * C * n) g := by
    refine ⟨gs,?_,gp,?_⟩
    · intro u v huv
      unfold g
      rw [mul_assoc]
      calc
        _ < k + k * c u v := Nat.add_lt_add_right (f (e u v)).isLt _
        _ = k * (c u v + 1) := by rw [Nat.mul_succ,add_comm]
        _ ≤ k * (C * n) := Nat.mul_le_mul_left _ (bound u v huv)
    · intro w hw
      by_contra! h
      obtain ⟨a,b,l⟩ := distinct n g gs gp w hw
      obtain ⟨ac,bd⟩ := alternate (fun i => g (w i.castSucc) (w i.succ)) h a b l
      obtain ⟨p,hp⟩ := split (w 0) (w 1) (w 2) (w 3) ac
      obtain ⟨q,hq⟩ := split (w 1) (w 2) (w 3) (w 4) bd
      obtain ⟨t,ht,ht₁,ht₂⟩ := hit w hw p q
      rcases hf t ht with h₁|h₂
      · rcases ht₁ with he|he <;> rw [he] at h₁
        · exact h₁ hp
        · exact h₁ hq
      · rcases ht₂ with he|he <;> rw [he] at h₂
        · exact h₂ hp
        · exact h₂ hq
  have ha : a n ≤ k * C * n := Nat.sInf_le ⟨g,valid⟩
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr ha

end OMA.R_oeis_a304525_R1
