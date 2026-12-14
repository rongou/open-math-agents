import OMAStatements.S_mo_212296
import Mathlib

open OMA.S_mo_212296

namespace OMA.P_mo_212296

theorem greedy_nil {α : Type*} [DecidableEq α] (T : Finset α) (a : ℕ) :
    greedy T a [] = [] := by
  rw [greedy]

theorem greedy_cons {α : Type*} [DecidableEq α] (T : Finset α) (a : ℕ) (x : Finset α)
    (xs : List (Finset α)) :
    greedy T a (x :: xs) = (x :: xs).take (cut T a (x :: xs)) ::
      greedy T a ((x :: xs).drop (cut T a (x :: xs))) := by
  rw [greedy]

theorem legal_of_avoid {α : Type*} [DecidableEq α] (T : Finset α) (a : ℕ) (L : List (Finset α))
    (p : α) (hp : p ∈ T) (hL : ∀ S ∈ L, p ∉ S) (hc : T.card ≤ a + 1) : Legal T a L := by
  unfold Legal
  have hsub : (L.toFinset.biUnion id) ∩ T ⊆ T.erase p := by
    intro q hq
    simp only [Finset.mem_inter, Finset.mem_biUnion, List.mem_toFinset, id] at hq
    obtain ⟨⟨S, hS, hqS⟩, hqT⟩ := hq
    rw [Finset.mem_erase]
    exact ⟨fun h => hL S hS (h ▸ hqS), hqT⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hp] at h1
  omega

theorem not_legal_of_cover {α : Type*} [DecidableEq α] (T : Finset α) (a : ℕ)
    (L : List (Finset α)) (h : T ⊆ L.toFinset.biUnion id) (hc : a < T.card) : ¬ Legal T a L := by
  unfold Legal
  rw [Finset.inter_eq_right.mpr h]
  omega

theorem mem_take' {β : Type*} (L : List β) (K i : ℕ) (hi : i < K) (hl : i < L.length) :
    L[i] ∈ L.take K := by
  rw [List.mem_take_iff_getElem]
  exact ⟨i, by omega, rfl⟩

theorem lowerB {α : Type*} [DecidableEq α] (T : Finset α) (a : ℕ) (hT : a < T.card) :
    ∀ (n : ℕ) (L : List (Finset α)), L.length = n →
      (∀ j (h : j + 2 < L.length), T ⊆ L[j] ∪ L[j+1] ∪ L[j+2]) →
      L.length ≤ 2 * (greedy T a L).length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn hw
    cases L with
    | nil => simp
    | cons x xs =>
      rw [greedy_cons]
      have hc1 : 1 ≤ cut T a (x :: xs) := le_max_left _ _
      have hc2 : cut T a (x :: xs) ≤ 2 := by
        by_contra hgt
        obtain ⟨K, hK⟩ : ∃ K, K = Nat.findGreatest (fun k => Legal T a ((x :: xs).take k))
            (x :: xs).length := ⟨_, rfl⟩
        have hle : K ≤ (x :: xs).length := hK ▸ Nat.findGreatest_le _
        have hcK : cut T a (x :: xs) = max 1 K := by rw [hK]; rfl
        have hK3 : 3 ≤ K := by omega
        have hsp : Legal T a ((x :: xs).take K) :=
          Nat.findGreatest_of_ne_zero (P := fun k => Legal T a ((x :: xs).take k)) hK.symm
            (by omega)
        refine not_legal_of_cover T a _ ?_ hT hsp
        have h0 := hw 0 (by omega)
        intro p hp
        have h1 := h0 hp
        simp only [Finset.mem_union] at h1
        rw [Finset.mem_biUnion]
        rcases h1 with (h1 | h1) | h1
        · exact ⟨_, List.mem_toFinset.mpr (mem_take' _ K 0 (by omega) (by omega)), h1⟩
        · exact ⟨_, List.mem_toFinset.mpr (mem_take' _ K (0+1) (by omega) (by omega)), h1⟩
        · exact ⟨_, List.mem_toFinset.mpr (mem_take' _ K (0+2) (by omega) (by omega)), h1⟩
      obtain ⟨c, hc⟩ : ∃ c, c = cut T a (x :: xs) := ⟨_, rfl⟩
      rw [← hc] at hc1 hc2 ⊢
      have hrec := ih ((x :: xs).drop c).length
        (by rw [← hn]; simp only [List.length_drop, List.length_cons]; omega)
        ((x :: xs).drop c) rfl (by
          intro j h
          have h' : c + j + 2 < (x :: xs).length := by
            simp only [List.length_drop] at h; omega
          have := hw (c + j) h'
          simpa only [List.getElem_drop, Nat.add_assoc] using this)
      simp only [List.length_cons, List.length_drop] at hrec ⊢
      omega

theorem upperG {α ι : Type*} [DecidableEq α] (T : Finset α) (a : ℕ) (F : ι → Finset α)
    (d : ι → ℕ) (W : ℕ → Finset α → Prop)
    (hW : ∀ k (L : List (Finset α)), (∀ S ∈ L, W k S) → Legal T a L) :
    ∀ (n lo : ℕ) (L : List ι), L.Pairwise (fun x y => d x ≤ d y) →
      (∀ x ∈ L, lo ≤ d x ∧ d x < lo + n) → (∀ x ∈ L, W (d x) (F x)) →
      (greedy T a (L.map F)).length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro lo L _ h2 _
    cases L with
    | nil => simp [greedy_nil]
    | cons x xs =>
      have := h2 x (List.mem_cons_self ..)
      omega
  | succ n ih =>
    intro lo L h1 h2 h3
    cases L with
    | nil => simp [greedy_nil]
    | cons x xs =>
      show (greedy T a (F x :: xs.map F)).length ≤ n + 1
      rw [greedy_cons, List.length_cons]
      have e : (F x :: xs.map F) = (x :: xs).map F := rfl
      rw [e, ← List.map_drop]
      obtain ⟨c, hc⟩ : ∃ c, c = cut T a (List.map F (x :: xs)) := ⟨_, rfl⟩
      rw [← hc]
      have hx : ∀ z ∈ (x :: xs), d x ≤ d z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact (List.pairwise_cons.mp h1).1 z hz
      have key : ∀ y ∈ (x :: xs).drop c, d x + 1 ≤ d y := by
        intro y hy
        by_contra hlt
        obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy
        rw [List.getElem_drop] at hjy
        have hjl : c + j < (x :: xs).length := by
          simp only [List.length_drop] at hj; omega
        have hleg : Legal T a ((List.map F (x :: xs)).take (c + j + 1)) := by
          apply hW (d x)
          intro S hS
          rw [← List.map_take, List.mem_map] at hS
          obtain ⟨z, hz, rfl⟩ := hS
          have hzd : d z ≤ d y := by
            obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hz
            rw [← hjy]
            rcases Nat.lt_or_ge i (c + j) with h | h
            · exact (List.pairwise_iff_getElem.mp h1) i (c + j) _ _ h
            · have hij : i = c + j := by omega
              subst hij
              exact le_rfl
          have hzx := hx z (List.mem_of_mem_take hz)
          have hzz : d z = d x := by omega
          rw [← hzz]
          exact h3 z (List.mem_of_mem_take hz)
        have hfg := Nat.le_findGreatest
          (P := fun k => Legal T a ((List.map F (x :: xs)).take k))
          (n := (List.map F (x :: xs)).length) (m := c + j + 1)
          (by simp only [List.length_map]; omega) hleg
        have hcc : Nat.findGreatest (fun k => Legal T a ((List.map F (x :: xs)).take k))
            (List.map F (x :: xs)).length ≤ c := by
          rw [hc]; exact le_max_right _ _
        omega
      have hfin := ih (d x + 1) ((x :: xs).drop c)
        (List.Pairwise.sublist (List.drop_sublist _ _) h1)
        (fun y hy => ⟨key y hy, by
          have := h2 y (List.mem_of_mem_drop hy)
          have := h2 x (List.mem_cons_self ..)
          omega⟩)
        (fun y hy => h3 y (List.mem_of_mem_drop hy))
      omega

def TT (a n : ℕ) : Finset (Point a) :=
  insert none (Finset.univ.image (fun i : Fin a => some (i, n.testBit i)))

theorem mem_TT (a n : ℕ) (i : Fin a) (c : Bool) :
    some (i, c) ∈ TT a n ↔ n.testBit i = c := by
  constructor
  · intro h
    simp only [TT, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨j, hj⟩
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      rfl
  · rintro rfl
    simp [TT]

theorem card_TT (a n : ℕ) : (TT a n).card = a + 1 := by
  rw [TT, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (by
    intro i j h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1)]
  simp

theorem TT_inj (a n n' : ℕ) (hn : n < 2^a) (hn' : n' < 2^a) (h : TT a n = TT a n') : n = n' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < a
  · have h1 : some ((⟨i, hi⟩ : Fin a), n.testBit i) ∈ TT a n' := h ▸ (mem_TT a n ⟨i, hi⟩ _).mpr rfl
    exact ((mem_TT a n' ⟨i, hi⟩ _).mp h1).symm
  · have hp : 2^a ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

def phi (m j : ℕ) : ℕ := if j % 2 = 0 then j / 2 else m - (j / 2 + 1)

theorem phi_lt (h j : ℕ) (hj : j < 2 * h) : phi (2 * h) j < 2 * h := by
  unfold phi; split_ifs <;> omega

theorem phi_inj (h j j' : ℕ) (hj : j < 2 * h) (hj' : j' < 2 * h)
    (he : phi (2 * h) j = phi (2 * h) j') : j = j' := by
  unfold phi at he; split_ifs at he <;> omega

theorem phi_surj (h n : ℕ) (hn : n < 2 * h) : ∃ j, j < 2 * h ∧ phi (2 * h) j = n := by
  by_cases hlt : n < h
  · exact ⟨2 * n, by omega, by unfold phi; rw [if_pos (by omega)]; omega⟩
  · exact ⟨2 * (2 * h - 1 - n) + 1, by omega, by unfold phi; rw [if_neg (by omega)]; omega⟩

def good (a : ℕ) : List (Finset (Point a)) := (List.range (2^a)).map (TT a)

def bad (a : ℕ) : List (Finset (Point a)) :=
  (List.range (2^a)).map (fun j => TT a (phi (2^a) j))

theorem good_length (a : ℕ) : (good a).length = 2^a := by simp [good]

theorem bad_length (a : ℕ) : (bad a).length = 2^a := by simp [bad]

theorem bad_getElem (a j : ℕ) (h : j < (bad a).length) :
    (bad a)[j] = TT a (phi (2^a) j) := by simp [bad]

theorem good_getElem (a j : ℕ) (h : j < (good a).length) :
    (good a)[j] = TT a j := by simp [good]

theorem mem_good (a : ℕ) (S : Finset (Point a)) :
    S ∈ (good a).toFinset ↔ ∃ n, n < 2^a ∧ TT a n = S := by
  simp only [good, List.mem_toFinset, List.mem_map, List.mem_range]

theorem good_nodup (a : ℕ) : (good a).Nodup :=
  List.Nodup.map_on (fun x hx y hy hxy =>
    TT_inj a x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy) List.nodup_range

theorem two_pow_succ' (b : ℕ) : 2^(b+1) = 2 * 2^b := by rw [pow_succ]; ring

theorem bad_nodup (b : ℕ) : (bad (b+1)).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
  have hx' := List.mem_range.mp hx
  have hy' := List.mem_range.mp hy
  rw [two_pow_succ'] at hx' hy' hxy
  have := TT_inj (b+1) _ _ (by rw [two_pow_succ']; exact phi_lt _ _ hx')
    (by rw [two_pow_succ']; exact phi_lt _ _ hy') hxy
  exact phi_inj _ _ _ hx' hy' this

theorem bad_toFinset (b : ℕ) : (bad (b+1)).toFinset = (good (b+1)).toFinset := by
  ext S
  rw [mem_good]
  simp only [bad, List.mem_toFinset, List.mem_map, List.mem_range]
  rw [two_pow_succ']
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, phi_lt _ _ hj, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨j, hj, hjn⟩ := phi_surj _ n hn
    exact ⟨j, hj, by rw [hjn]⟩

theorem compl_cover (a x : ℕ) (hx : x < 2^a) (p : Point a) :
    p ∈ TT a x ∪ TT a (2^a - (x + 1)) := by
  rcases p with _ | ⟨i, c⟩
  · simp [TT]
  · rw [Finset.mem_union, mem_TT, mem_TT, Nat.testBit_two_pow_sub_succ hx]
    have hi := i.isLt
    cases hxi : x.testBit ↑i <;> cases c <;> simp [hi]

theorem cover3 (a j : ℕ) (hj : j + 2 < 2^a) (p : Point a) :
    p ∈ TT a (phi (2^a) j) ∪ TT a (phi (2^a) (j+1)) ∪ TT a (phi (2^a) (j+2)) := by
  by_cases he : j % 2 = 0
  · have e1 : phi (2^a) j = j / 2 := by unfold phi; rw [if_pos he]
    have e2 : phi (2^a) (j+1) = 2^a - (j / 2 + 1) := by
      unfold phi; rw [if_neg (by omega)]
      have : (j + 1) / 2 = j / 2 := by omega
      rw [this]
    rw [e1, e2]
    have := compl_cover a (j / 2) (by omega) p
    simp only [Finset.mem_union] at this ⊢
    tauto
  · have e1 : phi (2^a) (j+1) = (j + 1) / 2 := by unfold phi; rw [if_pos (by omega)]
    have e2 : phi (2^a) (j+2) = 2^a - ((j + 1) / 2 + 1) := by
      unfold phi; rw [if_neg (by omega)]
      have : (j + 2) / 2 = (j + 1) / 2 := by omega
      rw [this]
    rw [e1, e2]
    have := compl_cover a ((j + 1) / 2) (by omega) p
    simp only [Finset.mem_union] at this ⊢
    tauto

theorem bit_ne (x f i : ℕ) (h1 : x / 2^(i+1) = f / 2^(i+1)) (h2 : x / 2^i ≠ f / 2^i) :
    x.testBit i ≠ f.testBit i := by
  have e1 : x / 2^(i+1) = x / 2^i / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : f / 2^(i+1) = f / 2^i / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  intro heq
  have h3 := decide_eq_decide.mp heq
  rw [e1, e2] at h1
  generalize x / 2^i = X at *
  generalize f / 2^i = Y at *
  omega

def dkey (a f g : ℕ) : ℕ := Nat.findGreatest (fun k => g / 2^(a-k) = f / 2^(a-k)) a

theorem good_bound (a f : ℕ) (ha : 0 < a) (hf : f < 2^a) :
    (greedy (TT a f) a ((List.range f).map (TT a))).length ≤ a := by
  refine upperG (TT a f) a (TT a) (dkey a f)
    (fun k S => ∃ i : Fin a, i.val + k + 1 = a ∧ some (i, f.testBit i) ∉ S) ?_ a 0
    (List.range f) ?_ ?_ ?_
  · intro k L hL
    cases L with
    | nil => simp [Legal]
    | cons S0 L' =>
      obtain ⟨i, hi, -⟩ := hL S0 (List.mem_cons_self ..)
      refine legal_of_avoid (TT a f) a _ (some (i, f.testBit i)) ((mem_TT a f i _).mpr rfl) ?_
        (by rw [card_TT])
      intro S hS
      obtain ⟨i', hi', hn⟩ := hL S hS
      obtain rfl : i' = i := Fin.ext (by omega)
      exact hn
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := f))
    intro x y hx hy hxy
    have hy' := List.mem_range.mp hy
    unfold dkey
    apply Nat.findGreatest_mono_left
    intro k hk
    have h1 : x / 2^(a-k) ≤ y / 2^(a-k) := Nat.div_le_div_right (by omega)
    have h2 : y / 2^(a-k) ≤ f / 2^(a-k) := Nat.div_le_div_right (by omega)
    omega
  · intro x hx
    have hx' := List.mem_range.mp hx
    refine ⟨Nat.zero_le _, ?_⟩
    have hle : dkey a f x ≤ a := Nat.findGreatest_le _
    have hne : dkey a f x ≠ a := by
      intro heq
      have := Nat.findGreatest_of_ne_zero (P := fun k => x / 2^(a-k) = f / 2^(a-k)) heq
        (by omega)
      simp at this
      omega
    omega
  · intro x hx
    have hx' := List.mem_range.mp hx
    have hle : dkey a f x ≤ a := Nat.findGreatest_le _
    have hne : dkey a f x ≠ a := by
      intro heq
      have := Nat.findGreatest_of_ne_zero (P := fun k => x / 2^(a-k) = f / 2^(a-k)) heq
        (by omega)
      simp at this
      omega
    have hlt : dkey a f x < a := by omega
    have hP : x / 2^(a - dkey a f x) = f / 2^(a - dkey a f x) :=
      Nat.findGreatest_spec (P := fun k => x / 2^(a-k) = f / 2^(a-k)) (m := 0) (Nat.zero_le _)
        (by simp only [Nat.sub_zero]; rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt hf])
    have hQ : ¬ (x / 2^(a - (dkey a f x + 1)) = f / 2^(a - (dkey a f x + 1))) :=
      Nat.findGreatest_is_greatest (P := fun k => x / 2^(a-k) = f / 2^(a-k))
        (n := a) (k := dkey a f x + 1) (Nat.lt_succ_self _) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, k = dkey a f x := ⟨_, rfl⟩
    rw [← hk] at hP hQ hlt ⊢
    have hi : a - (k + 1) < a := by omega
    refine ⟨⟨a - (k + 1), hi⟩, by simp only []; omega, ?_⟩
    rw [mem_TT]
    have e : a - k = a - (k + 1) + 1 := by omega
    rw [e] at hP
    exact bit_ne x f _ hP hQ

theorem sum_half (k : ℕ) : ∑ t ∈ Finset.range (2 * k), (t + 1) / 2 = k * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 from by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, show (2 * k + 1) / 2 = k from by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 from by omega]
    ring

end OMA.P_mo_212296

open OMA.P_mo_212296

theorem OMA.solution : type_of% @OMA.S_mo_212296.main := by
  intro b
  have hpt : ∀ t : Fin (bad (b+1)).length,
      t.val ≤ 2 * (greedy (bad (b+1))[t.val] (b+1) ((bad (b+1)).take t.val)).length := by
    intro t
    have hlt : t.val < 2^(b+1) := by
      have h0 := t.isLt
      have hbl := bad_length (b+1)
      omega
    have h1 := lowerB (bad (b+1))[t.val] (b+1) (by rw [bad_getElem, card_TT]; omega) _
      ((bad (b+1)).take t.val) rfl (by
        intro j hj p _
        have hj' : j + 2 < 2^(b+1) := by
          simp only [List.length_take, bad_length] at hj; omega
        simp only [List.getElem_take, bad_getElem]
        exact cover3 (b+1) j hj' p)
    simp only [List.length_take, bad_length] at h1
    omega
  refine ⟨(good (b+1)).toFinset, good (b+1), bad (b+1), ?_, ?_, good_nodup _, bad_nodup _, rfl,
    bad_toFinset _, ?_, ?_, ?_, hpt, ?_⟩
  · show Fintype.card (Option (Fin (b+1) × Bool)) = _
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · rw [List.toFinset_card_of_nodup (good_nodup _), good_length]
  · intro T hT
    obtain ⟨n, -, rfl⟩ := (mem_good _ _).mp hT
    rw [card_TT]
  · intro T hT S hS hne
    obtain ⟨n, -, rfl⟩ := (mem_good _ _).mp hT
    obtain ⟨n', -, rfl⟩ := (mem_good _ _).mp hS
    by_contra hcon
    have c1 := card_TT (b+1) n
    have c2 := card_TT (b+1) n'
    have h1 : TT (b+1) n' ∩ TT (b+1) n = TT (b+1) n' :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : TT (b+1) n' ∩ TT (b+1) n = TT (b+1) n :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  · intro T hT
    obtain ⟨f, hf, rfl⟩ := (mem_good _ _).mp hT
    have hlen : f < (good (b+1)).length := by rw [good_length]; exact hf
    have hsplit := List.take_append_drop f (good (b+1))
    rw [List.drop_eq_getElem_cons hlen, good_getElem] at hsplit
    refine ⟨(good (b+1)).take f, (good (b+1)).drop (f+1), hsplit.symm, ?_⟩
    have hP : (good (b+1)).take f = (List.range f).map (TT (b+1)) := by
      unfold good
      rw [← List.map_take, List.take_range, min_eq_left hf.le]
    rw [hP]
    exact good_bound (b+1) f (by omega) hf
  · have hs : ∑ t : Fin (bad (b+1)).length, (t.val + 1) / 2 ≤
        ∑ t : Fin (bad (b+1)).length,
          (greedy (bad (b+1))[t.val] (b+1) ((bad (b+1)).take t.val)).length :=
      Finset.sum_le_sum (fun t _ => by have := hpt t; omega)
    have e := Fin.sum_univ_eq_sum_range (fun t => (t + 1) / 2) (bad (b+1)).length
    have hl : (bad (b+1)).length = 2 * 2^b := by rw [bad_length, two_pow_succ']
    have e2 : ∑ t ∈ Finset.range (bad (b+1)).length, (t + 1) / 2 = 2^b * 2^b := by
      rw [hl, sum_half]
    rw [e, e2] at hs
    calc (bad (b+1)).length ^ 2 = 4 * (2^b * 2^b) := by rw [hl]; ring
      _ ≤ _ := Nat.mul_le_mul_left 4 hs
