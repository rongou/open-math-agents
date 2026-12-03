import OMAStatements.S_opg_three_4_flows_conjecture

/-!
We close cuts of size at most three by contracting the opposite shore on
each side and matching the two boundary flows. The allowed edge values
are the 27 nonzero isotropic vectors of a quadratic form over F₂.
The residual cases distinguish the presence of a nontrivial four-edge cut.
-/

namespace OMA.R_opg_three_4_flows_conjecture_R2

private abbrev K := ZMod 2 × ZMod 2
private abbrev Q := Fin 3 → K

private def label (n : ℕ) : Q :=
  fun i => ((n / (2 ^ (2 * i.val)) : ℕ), (n / (2 ^ (2 * i.val + 1)) : ℕ))

private def index (x : Q) : Fin 64 :=
  Fin.ofNat 64 ((x 0).1.val + 2 * (x 0).2.val + 4 * (x 1).1.val + 8 * (x 1).2.val +
    16 * (x 2).1.val + 32 * (x 2).2.val)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem label_index : ∀ x : Q, label (index x).val = x := by decide +kernel

private def q (x : Q) : ZMod 2 := ∑ i : Fin 3, if x i = 0 then 0 else 1

private def IsAllowed (x : Q) : Prop := x ≠ 0 ∧ q x = 0

private instance : DecidablePred IsAllowed := fun x =>
  inferInstanceAs (Decidable (x ≠ 0 ∧ q x = 0))

private def B (x y : Q) : ZMod 2 :=
  ∑ i : Fin 3, ((x i).1 * (y i).2 + (x i).2 * (y i).1)

private theorem B_add (x y z : Q) : B (x+y) z = B x z + B y z := by
  simp only [B, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def scale (c : ZMod 2) (z : Q) : Q := fun i => (c * (z i).1, c * (z i).2)


private def operate (i : Fin 5) (x : Q) : Q :=
  if i = 0 then ![x 1,x 2,x 0]
  else if i = 1 then ![x 1,x 0,x 2]
  else if i = 2 then ![((x 0).2,(x 0).1),x 1,x 2]
  else if i = 3 then ![((x 0).1,(x 0).1+(x 0).2),x 1,x 2]
  else x + scale (B x (label 25)) (label 25)

private def undo (i : Fin 5) (x : Q) : Q :=
  if i = 0 then operate i (operate i x) else operate i x


set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem operate_inverse : ∀ i x, undo i (operate i x) = x := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem operate_inverse' : ∀ i x, operate i (undo i x) = x := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem operate_allowed : ∀ i x, IsAllowed (operate i x) ↔ IsAllowed x := by decide +kernel

private theorem undo_allowed (i : Fin 5) (x : Q) : IsAllowed (undo i x) ↔ IsAllowed x := by
  rw [← operate_allowed i (undo i x), operate_inverse']

private theorem operate_add : ∀ (i : Fin 5) (a b : Q),
    operate i (a+b) = operate i a + operate i b := by
  intro i a b
  fin_cases i
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j
    · change ((a 0).1 + (b 0).1,
        (a 0).1 + (b 0).1 + ((a 0).2 + (b 0).2)) =
        ((a 0).1 + (b 0).1, (a 0).1 + (a 0).2 + ((b 0).1 + (b 0).2))
      congr 1
      ring
    · rfl
    · rfl
  · funext j
    change ((a + b) + scale (B (a+b) (label 25)) (label 25)) j =
      ((a + scale (B a (label 25)) (label 25)) +
        (b + scale (B b (label 25)) (label 25))) j
    rw [B_add]
    apply Prod.ext <;>
      simp only [scale, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul] <;> ring

private theorem undo_add (i : Fin 5) (a b : Q) : undo i (a+b) = undo i a + undo i b := by
  apply_fun operate i
  · simp [operate_inverse', operate_add]
  · intro a b h
    simpa only [operate_inverse] using congrArg (undo i) h

private def run : List (Fin 5) → Q → Q
  | [], x => x
  | i :: is, x => run is (operate i x)

private def invert : List (Fin 5) → Q → Q
  | [], x => x
  | i :: is, x => undo i (invert is x)

private theorem run_invert (is : List (Fin 5)) (x : Q) : run is (invert is x) = x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => simp only [invert, run, operate_inverse', ih]

private theorem invert_run (is : List (Fin 5)) (x : Q) : invert is (run is x) = x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => simp only [invert, run, ih, operate_inverse]

private theorem run_allowed (is : List (Fin 5)) (x : Q) : IsAllowed (run is x) ↔ IsAllowed x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => simp only [run, ih, operate_allowed]

private theorem invert_allowed (is : List (Fin 5)) (x : Q) : IsAllowed (invert is x) ↔ IsAllowed x := by
  rw [← run_allowed is (invert is x), run_invert]

private theorem run_add (is : List (Fin 5)) (x y : Q) : run is (x+y) = run is x + run is y := by
  induction is generalizing x y with
  | nil => rfl
  | cons i is ih => simp only [run, operate_add, ih]

private theorem invert_add (is : List (Fin 5)) (x y : Q) : invert is (x+y) = invert is x + invert is y := by
  induction is generalizing x y with
  | nil => rfl
  | cons i is ih => simp only [invert, ih, undo_add]

private def unpack (fuel n : ℕ) : List (Fin 5) :=
  match fuel with
  | 0 => []
  | fuel+1 => if n = 0 then [] else Fin.ofNat 5 (n % 6 - 1) :: unpack fuel (n/6)

private def firstWords : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 3, 22, 0, 15, 123, 807, 0, 94, 742, 4846, 0, 1241, 1239, 322, 1186, 0, 0, 0, 3831, 0, 0, 0, 286, 0, 0, 0, 0, 33154, 12303, 2050, 12058, 0, 0, 0, 6322, 0, 0, 0, 2014, 0, 0, 0, 0, 281, 3645, 2266, 917, 0, 0, 0, 1053, 0, 0, 0, 2230, 0, 0, 0]

private def secondWords : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 135, 0, 0, 567, 6329, 0, 178, 0, 0, 610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2470, 0, 0, 7045, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1177, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem first_ok : ∀ x : Fin 64,
    IsAllowed (label x.val) →
      run (unpack 12 (firstWords.getD x.val 0)) (label 5) = label x.val := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem second_ok : ∀ y : Fin 64,
    IsAllowed (label y.val) → IsAllowed (label 5 + label y.val) →
    run (unpack 12 (secondWords.getD y.val 0)) (label 5) = label 5 ∧
      run (unpack 12 (secondWords.getD y.val 0)) (label 10) = label y.val := by
  decide +kernel

private theorem run_append (is js : List (Fin 5)) (x : Q) :
    run (is ++ js) x = run js (run is x) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => simpa only [List.cons_append, run] using ih (operate i x)

private theorem normalize_pair (a b : Q) (ha : IsAllowed a) (hb : IsAllowed b) (hab : IsAllowed (a+b)) :
    ∃ is : List (Fin 5), run is (label 5) = a ∧ run is (label 10) = b := by
  have h₁ := first_ok (index a)
  rw [label_index] at h₁
  let i := unpack 12 (firstWords.getD (index a).val 0)
  have hi : run i (label 5) = a := h₁ ha
  let y := invert i b
  have hy : IsAllowed y := (invert_allowed i b).mpr hb
  have hy' : IsAllowed (label 5 + y) := by
    have h := (invert_allowed i (a+b)).mpr hab
    rw [invert_add, ← hi, invert_run] at h
    exact h
  have h₂ := second_ok (index y)
  simp only [label_index] at h₂
  let j := unpack 12 (secondWords.getD (index y).val 0)
  obtain ⟨hj₀,hj₁⟩ : run j (label 5) = label 5 ∧ run j (label 10) = y := h₂ hy hy'
  refine ⟨j ++ i, ?_, ?_⟩
  · rwa [run_append, hj₀]
  · rw [run_append, hj₁]
    exact run_invert i b

private theorem transitive_pairs (a b c d : Q) (ha : IsAllowed a) (hb : IsAllowed b)
    (hab : IsAllowed (a+b)) (hc : IsAllowed c) (hd : IsAllowed d) (hcd : IsAllowed (c+d)) :
    ∃ T : Q →+ Q, (∀ x, IsAllowed (T x) ↔ IsAllowed x) ∧ T a = c ∧ T b = d := by
  obtain ⟨i,hi₀,hi₁⟩ := normalize_pair a b ha hb hab
  obtain ⟨j,hj₀,hj₁⟩ := normalize_pair c d hc hd hcd
  let T : Q → Q := run j ∘ invert i
  have hadd (x y : Q) : T (x+y) = T x + T y := by simp only [T, Function.comp_apply, run_add, invert_add]
  have hz : T 0 = 0 := by
    have h : T 0 + 0 = T 0 + T 0 := by simpa only [add_zero, zero_add] using hadd 0 0
    exact (add_left_cancel h).symm
  refine ⟨{ toFun := T, map_zero' := hz, map_add' := hadd }, ?_, ?_, ?_⟩
  · intro x
    exact (run_allowed j _).trans (invert_allowed i x)
  · exact calc
      T a = run j (invert i (run i (label 5))) :=
        congrArg _ hi₀.symm
      _ = c := by rw [invert_run]; exact hj₀
  · exact calc
      T b = run j (invert i (run i (label 10))) :=
        congrArg _ hi₁.symm
      _ = d := by rw [invert_run]; exact hj₁


end OMA.R_opg_three_4_flows_conjecture_R2

namespace OMA.R_opg_three_4_flows_conjecture_R2

private theorem allowed_iff_unique_zero : ∀ x : Q, IsAllowed x ↔ ∃ i : Fin 3,
    ∀ j : Fin 3, x j = 0 ↔ i = j := by decide +kernel

private theorem duplicate_zero : ∀ a : Q, a + a = 0 := by decide +kernel

open OMA.S_opg_three_4_flows_conjecture

private theorem quad_eq_partition {V E : Type} [DecidableEq V] [Fintype E] (ends : E → Sym2 V) :
    (∃ f : E → Q, (∀ e, IsAllowed (f e)) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), f e = 0) ↔
    (∃ A : E → Fin 3, ∀ i, HasNZ4Flow ends {e | A e ≠ i}) := by
  classical
  constructor
  · rintro ⟨f, hf, hsum⟩
    choose A hA using fun e => (allowed_iff_unique_zero (f e)).mp (hf e)
    refine ⟨A, fun i => ⟨fun e => f e i, ?_, ?_⟩⟩
    · exact fun e he hz => he ((hA e i).mp hz)
    · intro v
      have h : (∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), f e i) = 0 := by
        simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun (hsum v) i
      convert h using 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : A e = i
      · simp [he, (hA e i).mpr he]
      · simp [he]
  · rintro ⟨A, hA⟩
    choose f hn hf using hA
    let g (e : E) : Q := fun i => if e ∈ {e | A e ≠ i} then f i e else 0
    refine ⟨g, ?_, ?_⟩
    · intro e
      refine (allowed_iff_unique_zero (g e)).mpr ⟨A e, fun i => ?_⟩
      by_cases he : A e = i
      · simp [g, he]
      · simp [g, he, hn i e he]
    · intro v
      funext i
      simp only [Finset.sum_apply, Pi.zero_apply]
      convert hf i v using 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : A e = i <;> simp [g, he]

private theorem align_three_ports (u v : Fin 3 → Q)
    (hu : ∀ i, IsAllowed (u i)) (hv : ∀ i, IsAllowed (v i))
    (hU : ∑ i, u i = 0) (hV : ∑ i, v i = 0) :
    ∃ T : Q →+ Q, (∀ x, IsAllowed (T x) ↔ IsAllowed x) ∧ ∀ i, T (u i) = v i := by
  have hthird (f : Fin 3 → Q) (h : ∑ i, f i = 0) : f 0 + f 1 = f 2 := by
    have hh : (f 0 + f 1) + f 2 = 0 := by
      simpa only [Fin.sum_univ_three, add_assoc] using h
    calc
      f 0 + f 1 = ((f 0 + f 1) + f 2) + f 2 := by
        rw [add_assoc, duplicate_zero, add_zero]
      _ = f 2 := by rw [hh, zero_add]
  obtain ⟨T, hT, h₀, h₁⟩ := transitive_pairs (u 0) (u 1) (v 0) (v 1)
    (hu 0) (hu 1) (hthird u hU ▸ hu 2) (hv 0) (hv 1) (hthird v hV ▸ hv 2)
  refine ⟨T, hT, fun i => ?_⟩
  fin_cases i
  · exact h₀
  · exact h₁
  · change T (u 2) = v 2
    rw [← hthird u hU, ← hthird v hV, map_add, h₀, h₁]

private def contribute {V : Type} [DecidableEq V] (v : V) (ends : V × V) (qf : Q) : Q :=
  (if v = ends.1 then qf else 0) + (if v = ends.2 then qf else 0)

private theorem addHom_contribute {V : Type} [DecidableEq V] (v : V) (ends : V × V) (qf : Q)
    (T : Q →+ Q) : T (contribute v ends qf) = contribute v ends (T qf) := by
  rw [contribute, map_add, contribute]
  congr 1 <;> split <;> simp_all

private theorem cut_balance {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (s : V → Bool) (ends : E → V × V) (f : E → Q)
    (h : ∀ v, s v = true → ∑ e, contribute v (ends e) (f e) = 0) :
    (∑ e, if s (ends e).1 ≠ s (ends e).2 then f e else 0) = 0 := by
  have aux (e : E) :
      (∑ v, if s v then contribute v (ends e) (f e) else 0) =
        if s (ends e).1 ≠ s (ends e).2 then f e else 0 := by
    have vertex (v : V) :
        (if s v then contribute v (ends e) (f e) else 0) =
          (if v = (ends e).1 then (if s (ends e).1 then f e else 0) else 0) +
            (if v = (ends e).2 then (if s (ends e).2 then f e else 0) else 0) := by
      by_cases h₁ : v = (ends e).1 <;> by_cases h₂ : v = (ends e).2
      · have hEq := h₁.symm.trans h₂
        simp [contribute, h₁, ← hEq, duplicate_zero]
      · simp [contribute, h₁, h₁ ▸ h₂]
      · simp [contribute, h₂, h₂ ▸ h₁]
      · simp [contribute, h₁, h₂]
    simp_rw [vertex, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    cases h₁ : s (ends e).1 <;> cases h₂ : s (ends e).2 <;> simp [duplicate_zero]
  calc
    _ = ∑ e, ∑ v, if s v then contribute v (ends e) (f e) else 0 :=
      Finset.sum_congr rfl (fun e _ => (aux e).symm)
    _ = ∑ v, ∑ e, if s v then contribute v (ends e) (f e) else 0 :=
      Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      cases hv : s v
      · simp
      · simpa only [hv, if_true] using h v hv

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem align_one (a b : Q) (ha : IsAllowed a) (hb : IsAllowed b) :
    ∃ T : Q →+ Q, (∀ x, IsAllowed (T x) ↔ IsAllowed x) ∧ T a = b := by
  have aux : ∀ x : Q, IsAllowed x → ∃ y : Q, IsAllowed y ∧ IsAllowed (x+y) := by
    decide +kernel
  obtain ⟨u, hu, hau⟩ := aux a ha
  obtain ⟨v, hv, hbv⟩ := aux b hb
  obtain ⟨T, hT, he, _⟩ := transitive_pairs a u b v ha hu hau hb hv hbv
  exact ⟨T, hT, he⟩

private theorem align_two_ports (u v : Fin 2 → Q)
    (hu : ∀ i, IsAllowed (u i)) (hv : ∀ i, IsAllowed (v i))
    (hU : ∑ i, u i = 0) (hV : ∑ i, v i = 0) :
    ∃ T : Q →+ Q, (∀ x, IsAllowed (T x) ↔ IsAllowed x) ∧ ∀ i, T (u i) = v i := by
  have aux (f : Fin 2 → Q) (h : ∑ i, f i = 0) : f 0 = f 1 := by
    rw [Fin.sum_univ_two] at h
    calc
      f 0 = (f 0 + f 1) + f 1 := by rw [add_assoc, duplicate_zero, add_zero]
      _ = f 1 := by rw [h, zero_add]
  obtain ⟨T, hT, h⟩ := align_one (u 0) (v 0) (hu 0) (hv 0)
  refine ⟨T, hT, fun i => ?_⟩
  fin_cases i
  · exact h
  · change T (u 1) = v 1
    rw [← aux u hU, ← aux v hV, h]

private theorem partition_of_pair_conservation {V E : Type} [DecidableEq V] [Fintype E]
    (ends : E → V × V) (hdiag : ∀ e, (ends e).1 ≠ (ends e).2)
    (f : E → Q) (hf : ∀ e, IsAllowed (f e))
    (hV : ∀ v, ∑ e, contribute v (ends e) (f e) = 0) :
    ∃ A : E → Fin 3, ∀ i, HasNZ4Flow (fun e => s((ends e).1, (ends e).2))
      {e | A e ≠ i} := by
  apply (quad_eq_partition _).mp
  refine ⟨f, hf, fun v => ?_⟩
  rw [Finset.sum_filter]
  convert hV v using 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases hn₁ : v = (ends e).1 <;> by_cases hn₂ : v = (ends e).2
  · exfalso
    exact hdiag e (hn₁.symm.trans hn₂)
  · simp [contribute, Sym2.mem_iff, hn₁, hdiag e]
  · simp [contribute, Sym2.mem_iff, hn₂, Ne.symm (hdiag e)]
  · simp [contribute, Sym2.mem_iff, hn₁, hn₂]


private theorem small_edge_cut_glue {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (s : V → Bool) (ends : E → V × V) (k : ℕ) (hk : k = 0 ∨ k = 2 ∨ k = 3) (port : Fin k ↪ E)
    (hport : ∀ e, s (ends e).1 ≠ s (ends e).2 ↔ e ∈ Set.range port)
    (f g : E → Q) (hf : ∀ e, IsAllowed (f e)) (hg : ∀ e, IsAllowed (g e))
    (hfV : ∀ v, s v = true → ∑ e, contribute v (ends e) (f e) = 0)
    (hgV : ∀ v, s v = false → ∑ e, contribute v (ends e) (g e) = 0) :
    ∃ fg : E → Q, (∀ e, IsAllowed (fg e)) ∧ ∀ v, ∑ e, contribute v (ends e) (fg e) = 0 := by
  classical
  have sumAt : ∀ h : E → Q,
      (∑ e, if s (ends e).1 ≠ s (ends e).2 then h e else 0) = ∑ i, h (port i) := by
    intro h
    have hc : Finset.univ.filter (fun e => s (ends e).1 ≠ s (ends e).2) =
        Finset.univ.map port := by
      ext e
      simp [hport, Set.mem_range]
    rw [← Finset.sum_filter, hc, Finset.sum_map]
  have hf0 := cut_balance s ends f hfV
  have hg0 := cut_balance (fun v => !s v) ends g (fun v hv => hgV v (by simpa using hv))
  change (∑ e, if (!s (ends e).1) ≠ (!s (ends e).2) then g e else 0) = 0 at hg0
  have hg0' : (∑ e, if s (ends e).1 ≠ s (ends e).2 then g e else 0) = 0 := by
    convert hg0 using 1
    apply Finset.sum_congr rfl
    intro e _
    cases h₁ : s (ends e).1 <;> cases h₂ : s (ends e).2 <;> simp
  rw [sumAt] at hf0 hg0' 
  have align : ∃ T : Q →+ Q, (∀ x, IsAllowed (T x) ↔ IsAllowed x) ∧
      ∀ i : Fin k, T (g (port i)) = f (port i) := by
    rcases hk with rfl | rfl | rfl
    · exact ⟨AddMonoidHom.id Q, fun _ => Iff.rfl, fun i => Fin.elim0 i⟩
    · exact align_two_ports (fun i => g (port i)) (fun i => f (port i))
        (fun i => hg _) (fun i => hf _) hg0' hf0
    · exact align_three_ports (fun i => g (port i)) (fun i => f (port i))
        (fun i => hg _) (fun i => hf _) hg0' hf0
  obtain ⟨T, hT, hTG⟩ := align
  have boundary (e : E) (he : s (ends e).1 ≠ s (ends e).2) : T (g e) = f e := by
    obtain ⟨i, rfl⟩ := (hport e).mp he
    exact hTG i
  let fg (e : E) := if s (ends e).1 then f e else T (g e)
  refine ⟨fg, fun e => ?_, fun v => ?_⟩
  · by_cases he : s (ends e).1
    · simpa only [fg, he, if_true] using hf e
    · simpa [fg, he] using (hT _).mpr (hg e)
  · cases hv : s v
    · calc
        _ = ∑ e, contribute v (ends e) (T (g e)) := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : s (ends e).1
          · have hne : v ≠ (ends e).1 := fun h => by rw [h, he] at hv; contradiction
            by_cases h₂ : v = (ends e).2
            · have hs₂ : s (ends e).2 = false := h₂ ▸ hv
              have hb : s (ends e).1 ≠ s (ends e).2 := by simp [he, hs₂]
              exact congrArg (contribute v (ends e))
                (by simpa only [fg, he, if_true] using (boundary e hb).symm)
            · simp [contribute, hne, h₂]
          · simp [fg, he]
        _ = T (∑ e, contribute v (ends e) (g e)) := by
          simp only [map_sum, addHom_contribute]
        _ = 0 := by rw [hgV v hv, map_zero]
    · calc
        _ = ∑ e, contribute v (ends e) (f e) := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : s (ends e).1
          · simp [fg, he]
          · have he₀ : s (ends e).1 = false := Bool.eq_false_iff.mpr he
            have hne : v ≠ (ends e).1 := fun h => by rw [h, he₀] at hv; contradiction
            by_cases h₂ : v = (ends e).2
            · have hs₂ : s (ends e).2 = true := h₂ ▸ hv
              have hb : s (ends e).1 ≠ s (ends e).2 := by simp [he₀, hs₂]
              exact congrArg (contribute v (ends e))
                (by simpa [fg, he] using boundary e hb)
            · simp [contribute, hne, h₂]
        _ = 0 := hfV v hv

end OMA.R_opg_three_4_flows_conjecture_R2

namespace OMA.R_opg_three_4_flows_conjecture_R2

open OMA.S_opg_three_4_flows_conjecture


private abbrev Touch := (fun {V E : Type} (s : V → Bool) (ends : E → V × V) (e : E) =>
  s (ends e).1 = true ∨ s (ends e).2 = true)

private abbrev Cap := (fun {V : Type} (s : V → Bool) => Option {v : V // s v = true})

private abbrev Collapse := (fun {V : Type} (s : V → Bool) (x : V) =>
  if h : s x = true then some (⟨x, h⟩ : {v : V // s v = true}) else none)

private abbrev CapEnds := (fun {V E : Type} (s : V → Bool) (ends : E → V × V)
    (e : {e : E // Touch s ends e}) =>
  (Collapse s (ends e.val).1, Collapse s (ends e.val).2))

private abbrev MkEnds := (fun {V E : Type} (ends : E → V × V) (e : E) =>
  s((ends e).1, (ends e).2))

private abbrev Conclusion := (fun {V E : Type} [DecidableEq V] [Fintype E] (ends : E → V × V) =>
  ∃ A : E → Fin 3, ∀ i, HasNZ4Flow (MkEnds ends) {e | A e ≠ i})

private abbrev Cut := (fun {V E : Type} [Fintype E] (s : V → Bool) (ends : E → V × V) =>
  Finset.univ.filter (fun e : E => s (ends e).1 ≠ s (ends e).2))

private theorem collapse_injective_of_true {V : Type} (s : V → Bool) (a b : V) (ha : s a = true) :
    Collapse s a = Collapse s b ↔ a = b := by
  by_cases hb : s b = true
  · simp [Collapse, ha, hb]
  · have hne : a ≠ b := fun h => hb (h ▸ ha)
    simp [Collapse, ha, hb, hne]

private theorem cap_loopless {V E : Type} (s : V → Bool) (ends : E → V × V)
    (h : ∀ e, (ends e).1 ≠ (ends e).2) :
    ∀ e : {e : E // Touch s ends e}, (CapEnds s ends e).1 ≠ (CapEnds s ends e).2 := by
  intro e he
  rcases e.property with p | p
  · exact h e.val ((collapse_injective_of_true s _ _ p).mp he)
  · exact h e.val ((collapse_injective_of_true s _ _ p).mp he.symm).symm

private theorem cap_bridgeless {V E : Type} (s : V → Bool) (ends : E → V × V)
    (h : Bridgeless (MkEnds ends)) :
    Bridgeless (MkEnds (CapEnds s ends)) := by
  intro e a b he
  have path (u v : V) (hv : MkEnds ends e.val = s(u,v)) :
      Relation.ReflTransGen
        (fun a' b' => ∃ f : {f : E // Touch s ends f},
          f ≠ e ∧ MkEnds (CapEnds s ends) f = s(a',b'))
        (Collapse s u) (Collapse s v) := by
    have hp := h e.val u v hv
    clear hv
    induction hp with
    | refl => exact .refl
    | @tail y z rest edge ih =>
      obtain ⟨f, hfe, hf⟩ := edge
      by_cases ht : Touch s ends f
      · have heq : MkEnds (CapEnds s ends) ⟨f,ht⟩ = s(Collapse s y, Collapse s z) := by
          exact congrArg (Sym2.map (Collapse s)) hf
        exact ih.tail ⟨⟨f,ht⟩, fun hh => hfe (congrArg Subtype.val hh), heq⟩
      · have hz : Collapse s y = Collapse s z := by
          obtain hp | hp := Sym2.eq_iff.mp hf
          · rcases hp with ⟨hy,hz⟩
            have hy' : s y ≠ true := fun h' => ht (Or.inl (hy.symm ▸ h'))
            have hz' : s z ≠ true := fun h' => ht (Or.inr (hz.symm ▸ h'))
            simp [Collapse, hy', hz']
          · rcases hp with ⟨hz,hy⟩
            have hy' : s y ≠ true := fun h' => ht (Or.inr (hy.symm ▸ h'))
            have hz' : s z ≠ true := fun h' => ht (Or.inl (hz.symm ▸ h'))
            simp [Collapse, hy', hz']
        exact hz ▸ ih
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · rw [← ha, ← hb]
    exact path (ends e.val).1 (ends e.val).2 rfl
  · rw [← ha, ← hb]
    exact path (ends e.val).2 (ends e.val).1 Sym2.eq_swap

private theorem cap_card_lt {V : Type} [Fintype V] (s : V → Bool)
    (h : 2 ≤ Fintype.card {x : V // s x = false}) :
    Fintype.card (Cap s) < Fintype.card V := by
  have e : {x : V // s x = false} ≃ {x : V // ¬s x = true} :=
    Equiv.subtypeEquivRight (fun x => Bool.eq_false_iff)
  rw [Fintype.card_congr e, Fintype.card_subtype_compl] at h
  rw [Fintype.card_option]
  omega

private theorem cut_ne_one {V E : Type} [Fintype E] (s : V → Bool) (ends : E → V × V)
    (h : Bridgeless (MkEnds ends)) : (Cut s ends).card ≠ 1 := by
  intro hc
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
  have heCross : s (ends e).1 ≠ s (ends e).2 := by
    have hmem : e ∈ Cut s ends := by simp [he]
    exact (Finset.mem_filter.mp hmem).2
  have heq (u v : V)
      (hp : Relation.ReflTransGen (fun a b => ∃ f, f ≠ e ∧ MkEnds ends f = s(a,b)) u v) :
      s u = s v := by
    induction hp with
    | refl => rfl
    | @tail u v rest hedge ih =>
      apply ih.trans
      by_contra hn
      obtain ⟨f, hfe, hf⟩ := hedge
      have hfCross : s (ends f).1 ≠ s (ends f).2 := by
        rcases Sym2.eq_iff.mp hf with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · simpa only [h₁,h₂] using hn
        · simpa only [h₁,h₂] using Ne.symm hn
      have hmem : f ∈ Cut s ends := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfCross⟩
      exact hfe (by simpa [he] using hmem)
  exact heCross (heq _ _ (h e _ _ rfl))

private theorem cap_local_flow {V E : Type} [DecidableEq V] [Fintype E] (s : V → Bool)
    (ends : E → V × V) (h : Conclusion (CapEnds s ends))
    (hd : ∀ e, (ends e).1 ≠ (ends e).2) :
    ∃ f : E → Q, (∀ e, IsAllowed (f e)) ∧
      ∀ v, s v = true → ∑ e, contribute v (ends e) (f e) = 0 := by
  obtain ⟨z, hZ, hsum⟩ := (quad_eq_partition (MkEnds (CapEnds s ends))).mpr h
  let f (e : E) := if h : Touch s ends e then z ⟨e,h⟩ else label 5
  refine ⟨f, ?_, ?_⟩
  · intro e
    by_cases h' : Touch s ends e
    · simpa [f,h'] using hZ ⟨e,h'⟩
    · have h5 : IsAllowed (label 5) := by decide +kernel
      simpa [f,h'] using h5
  · intro v hv
    let w : Cap s := some ⟨v,hv⟩
    have hcap := hsum w
    rw [Finset.sum_filter] at hcap
    have he (a : E) :
        contribute v (ends a) (f a) =
          if h' : Touch s ends a then contribute v (ends a) (f a) else 0 := by
      by_cases ht : Touch s ends a
      · simp [ht]
      · have h₁ : v ≠ (ends a).1 := fun h' => ht (Or.inl (h' ▸ hv))
        have h₂ : v ≠ (ends a).2 := fun h' => ht (Or.inr (h' ▸ hv))
        simp [ht,contribute,h₁,h₂]
    calc
      _ = ∑ a : E, if Touch s ends a then contribute v (ends a) (f a) else 0 :=
        Finset.sum_congr rfl (fun a _ => he a)
      _ = ∑ a : {e : E // Touch s ends e}, contribute v (ends a.val) (f a.val) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (fun e => by simp) (fun a => contribute v (ends a) (f a))
      _ = 0 := by
        convert hcap using 1
        apply Finset.sum_congr rfl
        intro a _
        have h₁ : w = (CapEnds s ends a).1 ↔ v = (ends a.val).1 := by
          simpa only [show w = Collapse s v by simp [Collapse,w,hv]] using
            collapse_injective_of_true s v (ends a.val).1 hv
        have h₂ : w = (CapEnds s ends a).2 ↔ v = (ends a.val).2 := by
          simpa only [show w = Collapse s v by simp [Collapse,w,hv]] using
            collapse_injective_of_true s v (ends a.val).2 hv
        have hmem : w ∈ MkEnds (CapEnds s ends) a ↔
            v = (ends a.val).1 ∨ v = (ends a.val).2 := by
          simp only [Sym2.mem_iff, h₁, h₂]
        by_cases ha : v = (ends a.val).1 <;> by_cases hb : v = (ends a.val).2
        · exact False.elim (hd a.val (ha.symm.trans hb))
        · simp [contribute,f,a.property,hmem,ha,hd a.val]
        · simp [contribute,f,a.property,hmem,hb,Ne.symm (hd a.val)]
        · simp [contribute,f,hmem,ha,hb]

private theorem glue_caps {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (s : V → Bool) (ends : E → V × V) (hd : ∀ e, (ends e).1 ≠ (ends e).2)
    (hsize : (Cut s ends).card ≤ 3) (hne : (Cut s ends).card ≠ 1)
    (h1 : Conclusion (CapEnds s ends)) (h2 : Conclusion (CapEnds (fun v => !s v) ends)) :
    Conclusion ends := by
  obtain ⟨f, hf, hfV⟩ := cap_local_flow s ends h1 hd
  obtain ⟨g, hg, hgV⟩ := cap_local_flow (fun v => !s v) ends h2 hd
  let cu := Cut s ends
  let port : Fin cu.card ↪ E := cu.equivFin.symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  have hp (e : E) : s (ends e).1 ≠ s (ends e).2 ↔ e ∈ Set.range port := by
    constructor
    · intro h
      have he : e ∈ cu := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact ⟨cu.equivFin ⟨e,he⟩, by simp [port]⟩
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_filter.mp (cu.equivFin.symm i).property).2
  have hsize' : cu.card = 0 ∨ cu.card = 2 ∨ cu.card = 3 := by
    change cu.card ≤ 3 at hsize
    change cu.card ≠ 1 at hne
    omega
  obtain ⟨z,hz,hzV⟩ := small_edge_cut_glue s ends cu.card hsize' port hp f g hf hg hfV
    (fun v hv => hgV v (by simp [hv]))
  exact partition_of_pair_conservation ends hd z hz hzV

private theorem partition_of_full_flow {V E : Type} [DecidableEq V] [Fintype E]
    (ends : E → V × V) (hf : HasNZ4Flow (MkEnds ends) Set.univ) :
    Conclusion ends := by
  refine ⟨fun _ => 0, fun i => ?_⟩
  by_cases h : i = 0
  · subst i
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp
    · simp
  · have hset : {e : E | (0 : Fin 3) ≠ i} = Set.univ := by ext e; simp [Ne.symm h]
    simpa only [hset] using hf

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → V × V),
    (∀ e, (ends e).1 ≠ (ends e).2) → Bridgeless (fun e => s((ends e).1, (ends e).2)) →
    ¬ HasNZ4Flow (fun e => s((ends e).1, (ends e).2)) Set.univ →
    (∀ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} →
      2 ≤ Fintype.card {v // s v = false} → 5 ≤ (Finset.univ.filter (fun e : E => s (ends e).1 ≠ s (ends e).2)).card) →
    ∃ A : E → Fin 3, ∀ i, HasNZ4Flow (fun e => s((ends e).1, (ends e).2)) {e | A e ≠ i}

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → V × V),
    (∀ e, (ends e).1 ≠ (ends e).2) → Bridgeless (fun e => s((ends e).1, (ends e).2)) →
    ¬ HasNZ4Flow (fun e => s((ends e).1, (ends e).2)) Set.univ →
    (∀ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} →
      2 ≤ Fintype.card {v // s v = false} → 4 ≤ (Finset.univ.filter (fun e : E => s (ends e).1 ≠ s (ends e).2)).card) →
    (∃ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} ∧
      2 ≤ Fintype.card {v // s v = false} ∧ (Finset.univ.filter (fun e : E => s (ends e).1 ≠ s (ends e).2)).card = 4) →
    ∃ A : E → Fin 3, ∀ i, HasNZ4Flow (fun e => s((ends e).1, (ends e).2)) {e | A e ≠ i}

theorem reduce_graphs (h1 : H1) (h2 : H2) (n : ℕ) :
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → V × V),
      Fintype.card V = n → (∀ e, (ends e).1 ≠ (ends e).2) →
      Bridgeless (MkEnds ends) → Conclusion ends := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ ends hcard hd hb
    by_cases hF : HasNZ4Flow (MkEnds ends) Set.univ
    · exact partition_of_full_flow ends hF
    · by_cases h4 : ∀ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} →
        2 ≤ Fintype.card {v // s v = false} → 4 ≤ (Cut s ends).card
      · by_cases h5 : ∀ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} →
          2 ≤ Fintype.card {v // s v = false} → 5 ≤ (Cut s ends).card
        · exact h1 V E ends hd hb hF h5
        · push Not at h5
          obtain ⟨s, hs1, hs2, hc⟩ := h5
          exact h2 V E ends hd hb hF h4 ⟨s,hs1,hs2, Nat.le_antisymm (Nat.le_of_lt_succ hc) (h4 s hs1 hs2)⟩
      · push Not at h4
        obtain ⟨s, hs1, hs2, hcut⟩ := h4
        have hcap1 : Fintype.card (Cap s) < n := hcard ▸ cap_card_lt s hs2
        let t (v : V) := !s v
        have ht : 2 ≤ Fintype.card {v // t v = false} := by
          have e : {v : V // t v = false} ≃ {v : V // s v = true} :=
            Equiv.subtypeEquivRight (fun v => by cases h : s v <;> simp [t,h])
          simpa only [Fintype.card_congr e] using hs1
        have hcap2 : Fintype.card (Cap t) < n := hcard ▸ cap_card_lt t ht
        have hA := ih _ hcap1 (Cap s) {e : E // Touch s ends e} (CapEnds s ends) rfl
          (cap_loopless s ends hd) (cap_bridgeless s ends hb)
        have hB := ih _ hcap2 (Cap t) {e : E // Touch t ends e} (CapEnds t ends) rfl
          (cap_loopless t ends hd) (cap_bridgeless t ends hb)
        exact glue_caps s ends hd (Nat.le_of_lt_succ hcut) (cut_ne_one s ends hb) hA hB

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem main : H1 → H2 → type_of% @OMA.S_opg_three_4_flows_conjecture.main := by
  intro h1 h2 V E _ _ _ ends hd hb
  have hex (e : E) : ∃ pq : V × V, s(pq.1,pq.2) = ends e :=
    (ends e).inductionOn (fun a b => ⟨(a,b),rfl⟩)
  choose ep he using hex
  have heq : MkEnds ep = ends := funext he
  rw [← heq] at hd hb ⊢
  exact reduce_graphs h1 h2 (Fintype.card V) V E ep rfl
    (fun e h => hd e (Sym2.mk_isDiag_iff.mpr h)) hb

end OMA.R_opg_three_4_flows_conjecture_R2
