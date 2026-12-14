import OMAReductions.R_oeis_a343419_R2

-- Step oeis-a343419.R2.H2, by @mrkombat.
-- A gap has a fixed direction if every pair at this distance is ordered
-- in the same way. The two sets of directed gaps form a profile.
-- Turn.good_of_both and Turn.both_of_good characterize the mixed profiles.
-- Turn.restricted_bound shortens them at fixed minima, except for the
-- layer where one minimum equals the largest gap. That layer is counted
-- by numerical semigroups of prescribed Frobenius number.
-- Certificate.from_certificates compares the size of that layer with
-- savings on complete classes of profiles, with powers of two as units.
-- Strips.lower_all supplies the savings using counts of terminal words.
-- Chains.upper_all bounds the semigroups via paired residue classes and
-- finite transfer matrices. All numerical checks are made in the kernel.
-- The proof uses the localization idea of @brennanmceachran, note 2397225
-- on oeis-a343419, and the standard encoding by Kunz coordinates.

namespace GapOrder
open OMA.R_oeis_a343419_R2 Equiv
open scoped Classical
noncomputable section

abbrev Profile := Set ℕ × Set ℕ

def gaps (n : ℕ) (r : ℕ → ℕ) : Profile :=
  ({d | 0 < d ∧ d < n ∧ ∀ x, x + d < n → r (x+d) < r x},
   {d | 0 < d ∧ d < n ∧ ∀ x, x + d < n → r x ≤ r (x+d)})

def pos (n : ℕ) (σ : Perm (Fin n)) (x : ℕ) : ℕ :=
  if h : x < n then (σ.symm ⟨x,h⟩).val else 0

def profiles (n : ℕ) : Finset Profile :=
  Finset.univ.image fun σ => gaps n (pos n σ)

def both (n : ℕ) : Finset Profile :=
  (profiles n).filter fun D => D.1 ≠ ∅ ∧ D.2 ≠ ∅

variable {n : ℕ}

lemma inj_pos (σ : Perm (Fin n)) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : pos n σ i = pos n σ j) : i = j := by
  simp only [pos, dif_pos hi, dif_pos hj] at h
  exact congrArg Fin.val (σ.symm.injective (Fin.ext h))

lemma as_perm (n : ℕ) (r : ℕ → ℕ) :
    ∃ σ : Perm (Fin n), gaps n (pos n σ) = gaps n r := by
  let w (i : Fin n) := (n+1) * r i + i.val
  have law : ∀ i j : Fin n, i < j → (w i < w j ↔ r i ≤ r j) := by
    intro i j hij
    have hl : i.val < j.val := hij
    constructor
    · intro hw
      by_contra! bad
      have ht := Nat.mul_le_mul_left (n+1) (show r j + 1 ≤ r i from bad)
      rw [Nat.mul_add, Nat.mul_one] at ht
      unfold w at hw
      omega
    · intro hr
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hr) hl
  let S (i : Fin n) := Finset.univ.filter fun j => w j < w i
  have inc : ∀ i j, w i < w j → (S i).card < (S j).card := by
    intro i j hij
    apply Finset.card_lt_card
    have sub : S i ⊆ S j := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hij⟩
    exact (Finset.ssubset_iff_of_subset sub).mpr ⟨i, by simp [S,hij], by simp [S]⟩
  let f : Fin n → Fin n := fun i => ⟨(S i).card, by
    have h := Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (Finset.subset_univ (S i))).mpr ⟨i, Finset.mem_univ _, by simp [S]⟩)
    simpa using h⟩
  have cmp : ∀ i j : Fin n, i < j →
      ((f i).val < (f j).val ∧ r i ≤ r j) ∨ ((f j).val < (f i).val ∧ r j < r i) := by
    intro i j hij
    rcases le_or_gt (r i) (r j) with h | h
    · exact Or.inl ⟨inc _ _ ((law _ _ hij).mpr h), h⟩
    · have ht := Nat.mul_le_mul_left (n+1) (show r j + 1 ≤ r i from h)
      rw [Nat.mul_add, Nat.mul_one] at ht
      exact Or.inr ⟨inc _ _ (by unfold w; omega), h⟩
  have hf : Function.Injective f := by
    intro i j he
    have hv := congrArg Fin.val he
    rcases lt_trichotomy i j with l|l|l
    · rcases cmp i j l with h|h <;> omega
    · exact l
    · rcases cmp j i l with h|h <;> omega
  let σ := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)).symm
  have key (x d : ℕ) (hd : 0 < d) (hx : x+d < n) :
      (pos n σ (x+d) < pos n σ x ↔ r (x+d) < r x) := by
    have hx' : x < n := by omega
    simp only [pos, dif_pos hx, dif_pos hx']
    change (f ⟨x+d,hx⟩).val < (f ⟨x,hx'⟩).val ↔ _
    rcases cmp ⟨x,hx'⟩ ⟨x+d,hx⟩ (by simp [hd]) with h|h <;> simp only at h <;> omega
  refine ⟨σ, Prod.ext ?_ ?_⟩
  · ext d
    simp only [gaps,Set.mem_ofPred_eq]
    exact and_congr_right fun hd => and_congr_right fun _ =>
      forall_congr' fun x => forall_congr' fun hx => key x d hd hx
  · ext d
    simp only [gaps,Set.mem_ofPred_eq]
    exact and_congr_right fun hd => and_congr_right fun _ =>
      forall_congr' fun x => forall_congr' fun hx => by simpa using not_congr (key x d hd hx)

lemma mem_profiles {D : Profile} : D ∈ profiles n ↔ ∃ r, gaps n r = D := by
  constructor
  · intro h
    obtain ⟨σ,_,e⟩ := Finset.mem_image.mp h
    exact ⟨_,e⟩
  · rintro ⟨r,rfl⟩
    obtain ⟨σ,e⟩ := as_perm n r
    exact Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,e⟩

lemma bridge : H2 ↔ ∀ n, 16 ≤ n → (both n).card ≤ 2 * (both (n-1)).card := by
  have eq (k : ℕ) :
      (Finset.univ.image fun σ : Perm (Fin k) =>
        ({d : ℕ | 1 ≤ d ∧ d ≤ k - 1 ∧ (d : ℤ) ∉ {z : ℤ | ∃ i j : Fin k, i ≤ j ∧
           z = ((σ j : ℕ) : ℤ) - ((σ i : ℕ) : ℤ)}},
         {d : ℕ | 1 ≤ d ∧ d ≤ k - 1 ∧ -(d : ℤ) ∉ {z : ℤ | ∃ i j : Fin k, i ≤ j ∧
           z = ((σ j : ℕ) : ℤ) - ((σ i : ℕ) : ℤ)}})) = profiles k := by
    unfold profiles
    apply congrArg (fun g : Perm (Fin k) → Profile => Finset.univ.image g)
    funext σ
    apply Prod.ext
    · ext d
      refine (mem_missPos σ d).trans ?_
      change _ ↔ 0 < d ∧ d < k ∧ ∀ x, x+d < k → pos k σ (x+d) < pos k σ x
      constructor
      · rintro ⟨hd,hl,h⟩
        refine ⟨hd,by omega,fun x hx => ?_⟩
        have hx' : x < k := by omega
        simp only [pos,dif_pos hx,dif_pos hx']
        exact h ⟨x,hx'⟩ ⟨x+d,hx⟩ rfl
      · rintro ⟨hd,hl,h⟩
        refine ⟨hd,by omega,fun v w e => ?_⟩
        have he := h v (by omega)
        rw [← e] at he
        simpa [pos] using he
    · ext d
      refine (mem_missNeg σ d).trans ?_
      change _ ↔ 0 < d ∧ d < k ∧ ∀ x, x+d < k → pos k σ x ≤ pos k σ (x+d)
      constructor
      · rintro ⟨hd,hl,h⟩
        refine ⟨hd,by omega,fun x hx => ?_⟩
        have hx' : x < k := by omega
        simp only [pos,dif_pos hx,dif_pos hx']
        exact le_of_lt (show (σ.symm ⟨x,hx'⟩).val < (σ.symm ⟨x+d,hx⟩).val from
          h ⟨x,hx'⟩ ⟨x+d,hx⟩ rfl)
      · rintro ⟨hd,hl,h⟩
        refine ⟨hd,by omega,fun v w e => ?_⟩
        have he := h v (by omega)
        rw [← e] at he
        have hn : pos k σ v ≠ pos k σ w := fun ht => by
          have := inj_pos σ v.isLt w.isLt ht
          omega
        have hlt := lt_of_le_of_ne he hn
        simpa [pos] using hlt
  unfold both
  simp only [← eq]
  rfl

end
end GapOrder

namespace GapOrder
open scoped Classical
noncomputable section
variable {n b u : ℕ} {D : Profile}

def Slice (n b : ℕ) (D : Profile) : Prop :=
  D ∈ profiles n ∧ b ∈ D.1 ∧ (∀ d ∈ D.1, b ≤ d) ∧ ∃ a ∈ D.2, a < b

-- Only the first and last u positions enter these comparisons.
def Edge (u b : ℕ) (x : ℕ) := x < u ∨ b ≤ x

structure Border (u b : ℕ) (D : Profile) (r : ℕ → ℕ) : Prop where
  inj : ∀ i j, i < u → j < u → r i = r j → i = j
  opp : ∀ i, i < u → r (i+b) < r i
  up : ∀ d ∈ D.2, ∀ x, x < u → b ≤ x+d → x+d < b+u → r x ≤ r (x+d)
  exactUp : ∀ d, b ≤ d → d < b+u → (∀ x, x+d < b+u → r x ≤ r (x+d)) → d ∈ D.2
  exactDown : ∀ d, b ≤ d → d < b+u →
    (d ∈ D.1 ↔ ∀ x, x+d < b+u → r (x+d) < r x)

structure LocalData (u b : ℕ) (D : Profile) : Prop where
  pos : 0 < u
  sep : u < b
  first : b ∈ D.1
  earlier : ∃ a ∈ D.2, a < b
  fall : ∀ d ∈ D.1, b ≤ d ∧ d < b+u
  rise : ∀ d ∈ D.2, u < d ∧ d < b+u
  add : ∀ a ∈ D.2, ∀ d ∈ D.2, a+d < b+u → a+d ∈ D.2
  feasible : ∃ r, Border u b D r

lemma barrier (h : D ∈ profiles n) {a : ℕ} (ha : a ∈ D.2) (hb : b ∈ D.1) :
    n < a+b := by
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp h
  change 0 < a ∧ a < n ∧ ∀ i, i+a < n → pos n σ i ≤ pos n σ (i+a) at ha
  change 0 < b ∧ b < n ∧ ∀ i, i+b < n → pos n σ (i+b) < pos n σ i at hb
  by_contra! hle
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (a+b)) (pos n σ)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hi
  by_cases he : i < b
  · have h1 := hm (i+a) (Finset.mem_range.mpr (by omega))
    have h2 := ha.2.2 i (by omega)
    have h3 := inj_pos σ (by omega : i < n) (by omega : i+a < n) (le_antisymm h2 h1)
    omega
  · have h1 := hm (i-b) (Finset.mem_range.mpr (by omega))
    have h2 := hb.2.2 (i-b) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h2
    omega

lemma necessary (h : Slice (b+u) b D) : LocalData u b D := by
  rcases h with ⟨hm,hb,hmin,he⟩
  have hsep : u < b := by
    obtain ⟨a,ha,ha'⟩ := he
    have := barrier hm ha hb
    omega
  have hr : ∀ d ∈ D.2, u < d := by
    intro d hd
    have := barrier hm hd hb
    omega
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hm
  let r := pos (b+u) σ
  change 0 < b ∧ b < b+u ∧ ∀ i, i+b < b+u → r (i+b) < r i at hb
  refine ⟨by omega,hsep,hb,he,fun d hd => ⟨hmin d hd,hd.2.1⟩,
    fun d hd => ⟨hr d hd,hd.2.1⟩,?_,r,?_⟩
  · intro a ha d hd hl
    have ht := hr a ha
    refine ⟨by omega,hl,fun i hi => ?_⟩
    rw [← Nat.add_assoc] at hi ⊢
    exact le_trans (ha.2.2 i (by omega)) (hd.2.2 _ hi)
  · refine ⟨fun i j hi hj h => inj_pos σ (by omega : i < b+u) (by omega : j < b+u) h,
      fun i hi => hb.2.2 i (by omega),fun d hd x _ _ h => hd.2.2 x h,
      fun d hd hl hh => ⟨by omega,hl,hh⟩,fun d hd hl =>
        ⟨fun hh => hh.2.2,fun hh => ⟨by omega,hl,hh⟩⟩⟩

-- Middle positions inherit the largest label of a low predecessor.
-- This implements the localization construction of @brennanmceachran,
-- LeftToSolve parent note 2397225. Ties are resolved by the index.
def preds (u : ℕ) (D : Profile) (x : ℕ) : Finset ℕ :=
  (Finset.range u).filter fun i => x-i ∈ D.2

def liftRank (u b : ℕ) (D : Profile) (r : ℕ → ℕ) (x : ℕ) : ℕ :=
  if Edge u b x then r x + 1 else (preds u D x).sup fun i => r i + 1

lemma edge_eq {r : ℕ → ℕ} {x : ℕ} (he : Edge u b x) :
    liftRank u b D r x = r x + 1 := if_pos he

lemma mid_eq {r : ℕ → ℕ} {x : ℕ} (hx : u ≤ x) (hx' : x < b) :
    liftRank u b D r x = (preds u D x).sup fun i => r i + 1 :=
  if_neg (by unfold Edge; omega)

lemma lift_up (h : LocalData u b D) {r : ℕ → ℕ} (e : Border u b D r)
    {d : ℕ} (hd : d ∈ D.2) {x : ℕ} (hx : x+d < b+u) :
    liftRank u b D r x ≤ liftRank u b D r (x+d) := by
  have hdu := (h.rise d hd).1
  have sep := h.sep
  by_cases lx : x < u
  · rw [edge_eq (Or.inl lx)]
    by_cases hy : b ≤ x+d
    · rw [edge_eq (Or.inr hy)]
      exact Nat.add_le_add_right (e.up d hd x lx hy hx) 1
    · rw [mid_eq (by omega) (by omega)]
      apply Finset.le_sup (b := x)
      simp [preds,lx,hd]
  · rw [mid_eq (by omega) (by omega)]
    apply Finset.sup_le
    intro i hi
    simp only [preds,Finset.mem_filter,Finset.mem_range] at hi
    have ht := h.add _ hi.2 _ hd (by omega)
    by_cases hy : b ≤ x+d
    · rw [edge_eq (Or.inr hy)]
      have hstep := e.up _ ht i hi.1 (by omega) (by omega)
      rw [show i + (x-i+d) = x+d by omega] at hstep
      omega
    · rw [mid_eq (by omega) (by omega)]
      apply Finset.le_sup (b := i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, by
        rw [show x+d-i = x-i+d by omega]
        exact ht⟩

end
end GapOrder

namespace GapOrder
open scoped Classical
noncomputable section
variable {u b : ℕ} {D : Profile} {r : ℕ → ℕ}

lemma lowest (h : LocalData u b D) : liftRank u b D r u = 0 := by
  rw [mid_eq le_rfl h.sep]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i hi
  have ht := h.rise _ (Finset.mem_filter.mp hi).2
  omega

lemma high_low (h : LocalData u b D) (e : Border u b D r) :
    ∃ j < u, ∀ d, 0 < d → d < b → d ∉ D.2 →
      liftRank u b D r (j+d) < liftRank u b D r j := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.range u) r
    ⟨0,Finset.mem_range.mpr h.pos⟩
  rw [Finset.mem_range] at hj
  have strict (i : ℕ) (hi : i < u) (hij : i ≠ j) : r i < r j := by
    exact lt_of_le_of_ne (hm i (Finset.mem_range.mpr hi)) (fun he => hij (e.inj i j hi hj he))
  refine ⟨j,hj,fun d hd hl hmiss => ?_⟩
  rw [edge_eq (Or.inl hj)]
  by_cases low : j+d < u
  · rw [edge_eq (Or.inl low)]
    exact Nat.add_lt_add_right (strict _ low (by omega)) _
  by_cases high : b ≤ j+d
  · rw [edge_eq (Or.inr high)]
    have p := e.opp (j+d-b) (by omega)
    rw [Nat.sub_add_cancel high] at p
    have q := hm (j+d-b) (Finset.mem_range.mpr (by omega))
    omega
  rw [mid_eq (by omega) (by omega)]
  apply (Finset.sup_lt_iff (by exact Nat.zero_lt_succ _)).mpr
  intro i hi
  simp only [preds,Finset.mem_filter,Finset.mem_range] at hi
  apply Nat.add_lt_add_right
  apply strict i hi.1
  rintro rfl
  exact hmiss (by simpa using hi.2)

lemma lift_gaps (h : LocalData u b D) (e : Border u b D r) :
    gaps (b+u) (liftRank u b D r) = D := by
  have pair {d x : ℕ} (hd : b ≤ d) (hx : x+d < b+u) :
      liftRank u b D r x = r x+1 ∧ liftRank u b D r (x+d) = r (x+d)+1 :=
    ⟨edge_eq (Or.inl (by omega)),edge_eq (Or.inr (by omega))⟩
  apply Prod.ext
  · ext d
    constructor
    · rintro ⟨_,hl,hf⟩
      by_cases hd : b ≤ d
      · apply (e.exactDown d hd hl).mpr
        intro x hx
        have ht := hf x hx
        rw [(pair hd hx).1,(pair hd hx).2] at ht
        omega
      · have ht := hf u (by omega)
        rw [lowest h] at ht
        omega
    · intro hd
      obtain ⟨he,hl⟩ := h.fall d hd
      have := h.sep
      refine ⟨by omega,hl,fun x hx => ?_⟩
      rw [(pair he hx).1,(pair he hx).2]
      exact Nat.add_lt_add_right ((e.exactDown d he hl).mp hd x hx) _
  · ext d
    constructor
    · rintro ⟨hp,hl,hf⟩
      by_cases hd : b ≤ d
      · apply e.exactUp d hd hl
        intro x hx
        have ht := hf x hx
        rw [(pair hd hx).1,(pair hd hx).2] at ht
        omega
      · by_contra hh
        obtain ⟨j,hj,hj'⟩ := high_low h e
        exact not_lt_of_ge (hf j (by omega)) (hj' d hp (by omega) hh)
    · intro hd
      obtain ⟨he,hl⟩ := h.rise d hd
      exact ⟨by omega,hl,fun _ hx => lift_up h e hd hx⟩

theorem localization : Slice (b+u) b D ↔ LocalData u b D := by
  refine ⟨necessary,fun h => ?_⟩
  obtain ⟨r,e⟩ := h.feasible
  exact ⟨mem_profiles.mpr ⟨_,lift_gaps h e⟩,h.first,fun d hd => (h.fall d hd).1,h.earlier⟩

end
end GapOrder

namespace GapOrder
open OMA.R_oeis_a343419_R2
open scoped Classical
noncomputable section

variable {n u : ℕ} {D : Profile}

lemma swap_mem (h : D ∈ both n) : D.swap ∈ both n := by
  obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨?_,h2,h1⟩
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hm
  let τ := (σ.symm.trans Fin.revPerm).symm
  have key (x d : ℕ) (hd : 0 < d) (hx : x+d < n) :
      pos n τ (x+d) < pos n τ x ↔ pos n σ x ≤ pos n σ (x+d) := by
    have hx' : x < n := by omega
    have hn : pos n σ x ≠ pos n σ (x+d) :=
      fun he => by have := inj_pos σ hx' hx he; omega
    simp only [pos,dif_pos hx',dif_pos hx,τ,Equiv.symm_symm,Equiv.trans_apply,
      Fin.revPerm_apply,Fin.val_rev] at hn ⊢
    omega
  refine Finset.mem_image.mpr ⟨τ,Finset.mem_univ _,Prod.ext ?_ ?_⟩
  · ext d
    simp only [gaps,Prod.fst_swap,Set.mem_ofPred_eq]
    exact and_congr_right fun hd => and_congr_right fun _ =>
      forall_congr' fun x => forall_congr' fun hx => key x d hd hx
  · ext d
    simp only [gaps,Prod.snd_swap,Set.mem_ofPred_eq]
    exact and_congr_right fun hd => and_congr_right fun _ =>
      forall_congr' fun x => forall_congr' fun hx => by simpa using not_congr (key x d hd hx)

lemma least_ne (h : D ∈ both n) : sInf D.1 ≠ sInf D.2 := by
  obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp h
  have hA := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr h1)
  have hB := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr h2)
  intro he
  rw [← he] at hB
  obtain ⟨r,rfl⟩ := mem_profiles.mp hm
  have f := hA.2.2 0 (by simpa using hA.2.1)
  have g := hB.2.2 0 (by simpa using hA.2.1)
  exact (not_lt_of_ge g) f

def normed (n : ℕ) := (both n).filter fun D => sInf D.2 < sInf D.1

lemma card_both (n : ℕ) : (both n).card = 2 * (normed n).card := by
  let p := fun D : Profile => sInf D.2 < sInf D.1
  have c : (normed n).card = ((both n).filter fun D => ¬ p D).card := by
    refine Finset.card_bij' (fun D _ => Prod.swap D) (fun D _ => Prod.swap D) ?_ ?_ ?_ ?_
    · intro D h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨swap_mem h1, not_lt_of_ge h2.le⟩
    · intro D h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨swap_mem h1,lt_of_le_of_ne (le_of_not_gt h2) (least_ne h1)⟩
    · intro _ _; rfl
    · intro _ _; rfl
  have h := Finset.card_filter_add_card_filter_not (s := both n) p
  rw [two_mul,← h,← c]
  rfl

def offset (n : ℕ) (D : Profile) := n - sInf D.1
def layer (n u : ℕ) := (normed n).filter fun D => offset n D = u
def F (n u : ℕ) := (layer n u).card

lemma mem_normed : D ∈ normed n ↔ Slice n (sInf D.1) D := by
  constructor
  · intro h
    obtain ⟨h0,hlt⟩ := Finset.mem_filter.mp h
    obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp h0
    exact ⟨hm,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr h1),fun _ hd => Nat.sInf_le hd,
      sInf D.2,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr h2),hlt⟩
  · rintro ⟨hm,hb,_,a,ha,ha'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,Set.nonempty_iff_ne_empty.mp ⟨_,hb⟩,
      Set.nonempty_iff_ne_empty.mp ⟨_,ha⟩⟩,lt_of_le_of_lt (Nat.sInf_le ha) ha'⟩

lemma offset_bounds (h : D ∈ normed n) : 0 < offset n D ∧ offset n D < n := by
  obtain ⟨hm,hb,_⟩ := mem_normed.mp h
  obtain ⟨r,rfl⟩ := mem_profiles.mp hm
  have h1 := hb.1
  have h2 := hb.2.1
  unfold offset
  omega

lemma layer_iff : D ∈ layer n u ↔ u ≤ n ∧ LocalData u (n-u) D := by
  constructor
  · intro h
    obtain ⟨h0,he⟩ := Finset.mem_filter.mp h
    have hu := offset_bounds h0
    have eq : n-u = sInf D.1 := by unfold offset at *; omega
    refine ⟨by omega,localization.mp ?_⟩
    rw [Nat.sub_add_cancel (by omega : u ≤ n),eq]
    exact mem_normed.mp h0
  · rintro ⟨hu,h⟩
    have hs := localization.mpr h
    rw [Nat.sub_add_cancel hu] at hs
    have he : sInf D.1 = n-u :=
      le_antisymm (Nat.sInf_le hs.2.1)
        (hs.2.2.1 _ (Nat.sInf_mem ⟨_,hs.2.1⟩))
    refine Finset.mem_filter.mpr ⟨mem_normed.mpr (by rw [he]; exact hs),?_⟩
    unfold offset
    omega

lemma sum_F (n : ℕ) : ∑ u ∈ Finset.range n, F n u = (normed n).card := by
  unfold F layer
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  rw [Finset.filter_true_of_mem (fun D h => Finset.mem_range.mpr (offset_bounds h).2)]

theorem mixed_formula (n : ℕ) : (both n).card = 2 * ∑ u ∈ Finset.range n, F n u := by
  rw [sum_F,card_both]

theorem mixed_equiv : H2 ↔ ∀ n, 16 ≤ n →
    (∑ u ∈ Finset.range n, F n u) ≤ 2 * ∑ u ∈ Finset.range (n-1), F (n-1) u := by
  rw [bridge]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro _
  rw [mixed_formula,mixed_formula]
  omega

end
end GapOrder

namespace GapOrder
open scoped Classical
noncomputable section
variable {n b c : ℕ} {D : Profile} {r : ℕ → ℕ}

-- The active square consists of low indices i with i+b < n and high
-- indices j with b ≤ j < n. Only the diagonals from b onwards are exact.
structure Frame (n b : ℕ) (D : Profile) (r : ℕ → ℕ) : Prop where
  inj : ∀ i j, i+b < n → j+b < n → r i = r j → i = j
  down : ∀ d ∈ D.1, b ≤ d → ∀ i, i+d < n → r (i+d) < r i
  up : ∀ d ∈ D.2, ∀ i, i+b < n → b ≤ i+d → i+d < n → r i < r (i+d)
  missDown : ∀ d, b ≤ d → d < n → d ∉ D.1 → ∃ i, i+d < n ∧ r i < r (i+d)
  missUp : ∀ d, b ≤ d → d < n → d ∉ D.2 → ∃ i, i+d < n ∧ r (i+d) < r i

def Triple (n : ℕ) (X Y : Set ℕ) :=
  ∀ s ∈ X, ∀ t ∈ X, ∀ a ∈ Y, a < s → a < t → s+(t-a) < n → s+(t-a) ∈ X

structure Cut (n b c : ℕ) (D : Profile) : Prop where
  half : n < b+b
  step : b < c
  limit : c ≤ n
  first : b ∈ D.1
  last : n-1 ∈ D.1 ∨ n-1 ∈ D.2
  next : c < n → c ∈ D.2
  gap : ∀ a ∈ D.2, a < b ∨ c ≤ a
  room : ∀ a ∈ D.2, a < b → n-c+a < b
  triple : Triple n D.1 D.2

-- Ranks already chosen on the smaller square, oriented as in the large one.
structure Core (n b c : ℕ) (D : Profile) (r : ℕ → ℕ) : Prop where
  inj : ∀ i j, i+c < n → j+c < n → r i = r j → i = j
  down : ∀ d ∈ D.1, b ≤ d → ∀ i, c ≤ i+d → i+d < n → r (i+d) < r i
    ∨ n ≤ i+c
  up : ∀ d ∈ D.2, c ≤ d → ∀ i, i+d < n → r i < r (i+d)
  missDown : ∀ d, c ≤ d → d < n → d ∉ D.1 → ∃ i, i+d < n ∧ r i < r (i+d)
  missUp : ∀ d, c ≤ d → d < n → d ∉ D.2 → ∃ i, i+d < n ∧ r (i+d) < r i

def cap (n : ℕ) (r : ℕ → ℕ) := (Finset.range n).sup r + 1

lemma lt_cap {i : ℕ} (hi : i < n) : r i < cap n r :=
  Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_range.mpr hi))

lemma core_of_frame (h : Cut n b c D) (e : Frame n c D.swap r) :
    Core n b c D (fun i => cap n r - r i) := by
  have cl := h.limit
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hi hj he
    apply e.inj i j hi hj
    have h1 := lt_cap (r := r) (by omega : i < n)
    have h2 := lt_cap (r := r) (by omega : j < n)
    omega
  · intro d hd _ i hi hj
    by_cases hx : i+c < n
    · have hc := e.up d hd i hx hi hj
      have hc' := lt_cap (r := r) hj
      exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro d hd hl i hi
    have hc := e.down d hd hl i hi
    have hc' := lt_cap (r := r) (by omega : i < n)
    omega
  · intro d hd hl hm
    obtain ⟨i,hi,hr⟩ := e.missUp d hd hl hm
    have hc' := lt_cap (r := r) (by omega : i < n)
    exact ⟨i,hi,by omega⟩
  · intro d hd hl hm
    obtain ⟨i,hi,hr⟩ := e.missDown d hd hl hm
    have hc' := lt_cap (r := r) hi
    exact ⟨i,hi,by omega⟩

lemma empty_core (h : c = n) : Core n b c D (fun _ => 0) := by
  constructor <;> intros <;> omega

-- Assign an outer high vertex the least label of the inner lows it must
-- precede. Use the common cap for an empty set of upper bounds.
def ceiling (m : ℕ) (p : ℕ → Prop) : ℕ := sInf {x | x = m ∨ p x}

lemma ceil_le {m x : ℕ} {p : ℕ → Prop} (h : p x) : ceiling m p ≤ x :=
  Nat.sInf_le (s := {y | y = m ∨ p y}) (show x ∈ _ from Or.inr h)

lemma ceil_bound (m : ℕ) (p : ℕ → Prop) : ceiling m p ≤ m :=
  Nat.sInf_le (s := {y | y = m ∨ p y}) (show m ∈ _ from Or.inl rfl)

lemma le_ceil {m x : ℕ} {p : ℕ → Prop} (hc : x ≤ m) (h : ∀ y, p y → x ≤ y) :
    x ≤ ceiling m p := by
  have he : ceiling m p ∈ {y | y = m ∨ p y} := Nat.sInf_mem ⟨m,Or.inl rfl⟩
  rcases he with he|he
  · exact he.symm ▸ hc
  · exact h _ he

def pivot (n c : ℕ) := max 1 (n-c)

def hiLab (n b c : ℕ) (D : Profile) (r : ℕ → ℕ) (j : ℕ) :=
  if c ≤ j then r j else
    ceiling (cap n r) fun x => ∃ i < pivot n c, ∃ d ∈ D.1, b ≤ d ∧ i+d = j ∧ r i = x

def loLab (n b c : ℕ) (D : Profile) (r : ℕ → ℕ) (i : ℕ) :=
  if i < pivot n c then r i else
    ceiling (cap n r) fun x => ∃ a ∈ D.2, a < b ∧ b ≤ i+a ∧ hiLab n b c D r (i+a) = x

lemma hi_inner (h : Cut n b c D) (e : Core n b c D r)
    {s i : ℕ} (hs : s ∈ D.1) (hb : b ≤ s) (hi : i < pivot n c) (ht : i+s < n) :
    hiLab n b c D r (i+s) ≤ r i := by
  have hc := h.limit
  unfold hiLab
  split
  next he =>
    rcases e.down _ hs hb _ he ht with hl|hl
    · exact hl.le
    · unfold pivot at hi
      omega
  next => exact ceil_le ⟨i,hi,s,hs,hb,rfl,rfl⟩

lemma hi_bound (n b c : ℕ) (D : Profile) (r : ℕ → ℕ) {j : ℕ} (hj : j < n) :
    hiLab n b c D r j ≤ cap n r := by
  unfold hiLab
  split
  · exact (lt_cap hj).le
  · exact ceil_bound _ _

lemma lab_down (h : Cut n b c D) (e : Core n b c D r)
    {s i : ℕ} (hs : s ∈ D.1) (hb : b ≤ s) (ht : i+s < n) :
    hiLab n b c D r (i+s) ≤ loLab n b c D r i := by
  unfold loLab
  split
  next hi => exact hi_inner h e hs hb hi ht
  next hi =>
    apply le_ceil (hi_bound _ _ _ _ _ ht)
    rintro _ ⟨a,ha,hab,hj,rfl⟩
    have hjc : i+a < c := by unfold pivot at hi; have := h.room a ha hab; omega
    conv_rhs => unfold hiLab
    rw [if_neg (by omega : ¬ c ≤ i+a)]
    apply le_ceil (hi_bound _ _ _ _ _ ht)
    rintro _ ⟨k,hk,t,ht',hbt,hkt,rfl⟩
    have eq : k+(s+(t-a)) = i+s := by omega
    have hx := h.triple _ hs _ ht' _ ha (by omega) (by omega) (by omega)
    rw [← eq]
    exact hi_inner h e hx (by omega) hk (by omega)

lemma lab_up (h : Cut n b c D) {a i : ℕ} (ha : a ∈ D.2) (hab : a < b)
    (hj : b ≤ i+a) : loLab n b c D r i ≤ hiLab n b c D r (i+a) := by
  have hc := h.room a ha hab
  rw [loLab,if_neg (by unfold pivot; omega : ¬ i < pivot n c)]
  exact ceil_le ⟨a,ha,hab,hj,rfl⟩

end
end GapOrder

namespace GapOrder
open scoped Classical
noncomputable section
variable {n b c : ℕ} {D : Profile} {r : ℕ → ℕ}

def pack (n x k : ℕ) := (2*n+2)*x + k

lemma pack_lt {x y k l : ℕ} (hx : x < y) (hk : k < 2*n+2) :
    pack n x k < pack n y l := by
  have hm := Nat.mul_le_mul_left (2*n+2) (show x+1 ≤ y from hx)
  rw [Nat.mul_add,Nat.mul_one] at hm
  unfold pack
  omega

lemma pack_mono {x y k l : ℕ} (hx : x ≤ y) (hk : k < l) :
    pack n x k < pack n y l :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hx) hk

def fill (n b c : ℕ) (D : Profile) (r : ℕ → ℕ) (i : ℕ) :=
  if i < b then pack n (loLab n b c D r i) (2*(n-i)+1)
  else pack n (hiLab n b c D r i) (2*(n-(i-b)))

lemma fill_low (h : Cut n b c D) {i : ℕ} (hi : i+b < n) :
    fill n b c D r i = pack n (loLab n b c D r i) (2*(n-i)+1) :=
  if_pos (by have := h.half; omega)

lemma fill_high {j : ℕ} (hj : b ≤ j) :
    fill n b c D r j = pack n (hiLab n b c D r j) (2*(n-(j-b))) := if_neg (by omega)

lemma fill_inj (h : Cut n b c D) {i j : ℕ} (hi : i+b < n) (hj : j+b < n)
    (he : fill n b c D r i = fill n b c D r j) : i = j := by
  rw [fill_low h hi,fill_low h hj] at he
  rcases lt_trichotomy (loLab n b c D r i) (loLab n b c D r j) with ht|ht|ht
  · exact False.elim ((pack_lt ht (by omega)).ne he)
  · rw [ht] at he
    unfold pack at he
    omega
  · exact False.elim ((pack_lt ht (by omega)).ne he.symm)

lemma fill_down (h : Cut n b c D) (e : Core n b c D r)
    {s i : ℕ} (hs : s ∈ D.1) (hb : b ≤ s) (ht : i+s < n) :
    fill n b c D r (i+s) < fill n b c D r i := by
  rw [fill_high (by omega : b ≤ i+s),fill_low h (by omega : i+b < n)]
  exact pack_mono (lab_down h e hs hb ht) (by omega)

lemma fill_up (h : Cut n b c D) (e : Core n b c D r)
    {a i : ℕ} (ha : a ∈ D.2) (hi : i+b < n) (hj : b ≤ i+a) (ht : i+a < n) :
    fill n b c D r i < fill n b c D r (i+a) := by
  rw [fill_low h hi,fill_high hj]
  rcases h.gap a ha with hl|hl
  · exact pack_mono (lab_up h ha hl hj) (by omega)
  · rw [loLab,if_pos (by unfold pivot; omega : i < pivot n c),
      hiLab,if_pos (by omega : c ≤ i+a)]
    exact pack_lt (e.up a ha hl i ht) (by omega)

lemma fill_missing_up (h : Cut n b c D) (e : Core n b c D r)
    {d : ℕ} (hd : b ≤ d) (hl : d < n) (hm : d ∉ D.2) :
    ∃ i, i+d < n ∧ fill n b c D r (i+d) < fill n b c D r i := by
  have hb := h.step
  have hc := h.limit
  by_cases hdc : c ≤ d
  · obtain ⟨i,hi,hh⟩ := e.missUp d hdc hl hm
    refine ⟨i,hi,?_⟩
    rw [fill_low h (by omega : i+b < n),fill_high (by omega : b ≤ i+d),
      loLab,if_pos (by unfold pivot; omega : i < pivot n c),
      hiLab,if_pos (by omega : c ≤ i+d)]
    exact pack_lt hh (by omega)
  by_cases hcn : c = n
  · have last : n-1 ∈ D.1 := h.last.resolve_right fun ha => by
      rcases h.gap _ ha with h1|h1 <;> omega
    let i := n-1-d
    have hi : i+b < n := by unfold i; omega
    refine ⟨i,by unfold i; omega,?_⟩
    have hj : b ≤ i+d := by omega
    have hh (x : ℕ) (hxx : x+b < n) : hiLab n b c D r (i+d) ≤ loLab n b c D r x := by
      have hp : pivot n c = 1 := by unfold pivot; omega
      have q : hiLab n b c D r (i+d) ≤ r 0 := by
        rw [show i+d = 0+(n-1) by unfold i; omega]
        exact hi_inner h e last (by omega) (by omega) (by omega)
      unfold loLab
      split
      next hx => rwa [show x = 0 by omega]
      next hx =>
        apply le_ceil (hi_bound _ _ _ _ _ (by unfold i; omega))
        rintro _ ⟨a,ha,hab,hxa,rfl⟩
        by_cases hxn : x+a < n
        · conv_rhs => unfold hiLab
          rw [if_neg (by omega : ¬ c ≤ x+a)]
          apply le_ceil (hi_bound _ _ _ _ _ (by unfold i; omega))
          rintro _ ⟨k,hk,_,_,_,_,rfl⟩
          rwa [show k = 0 by omega]
        · exfalso
          exact False.elim (by omega)
    rw [fill_high hj,fill_low h hi]
    exact pack_mono (hh i hi) (by omega)
  · let i := n-c
    have hi : i+b < n := by unfold i; omega
    have hd' : i+d < n := by unfold i; omega
    have he : loLab n b c D r i = cap n r := by
      rw [loLab,if_neg (by unfold pivot i; omega : ¬ i < pivot n c)]
      apply le_antisymm (ceil_bound _ _)
      apply le_ceil le_rfl
      rintro _ ⟨a,ha,hab,hja,_⟩
      have := h.room a ha hab
      unfold i at hja
      omega
    refine ⟨i,hd',?_⟩
    rw [fill_low h hi,fill_high (by omega : b ≤ i+d),he]
    exact pack_mono (hi_bound _ _ _ _ _ hd') (by omega)

lemma fill_missing_down (h : Cut n b c D) (e : Core n b c D r)
    {d : ℕ} (hd : b ≤ d) (hl : d < n) (hm : d ∉ D.1) :
    ∃ i, i+d < n ∧ fill n b c D r i < fill n b c D r (i+d) := by
  have hb := h.step
  have hc := h.limit
  by_cases hdc : c ≤ d
  · obtain ⟨i,hi,hh⟩ := e.missDown d hdc hl hm
    refine ⟨i,hi,?_⟩
    rw [fill_low h (by omega : i+b < n),fill_high (by omega : b ≤ i+d),
      loLab,if_pos (by unfold pivot; omega : i < pivot n c),
      hiLab,if_pos (by omega : c ≤ i+d)]
    exact pack_lt hh (by omega)
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.range (pivot n c)) r
    ⟨0,Finset.mem_range.mpr (by unfold pivot; omega)⟩
  rw [Finset.mem_range] at hi
  have ht : i+d < n := by unfold pivot at hi; omega
  have hi' : i+b < n := by omega
  have inc : r i < hiLab n b c D r (i+d) := by
    unfold hiLab
    split
    next hj =>
      have ha := h.next (by omega)
      have hu := e.up c ha le_rfl (i+d-c) (by omega)
      rw [Nat.sub_add_cancel hj] at hu
      exact lt_of_le_of_lt (hmin _ (Finset.mem_range.mpr (by unfold pivot; omega))) hu
    next hj =>
      apply Nat.succ_le_iff.mp
      apply le_ceil (lt_cap (by omega : i < n))
      rintro _ ⟨k,hk,t,ht',_,hkt,rfl⟩
      have ne : i ≠ k := by
        intro hki
        exact hm (by rwa [show d = t by omega])
      have hne : r i ≠ r k := by
        intro he
        unfold pivot at hi hk
        exact ne (e.inj _ _ (by omega) (by omega) he)
      exact lt_of_le_of_ne (hmin k (Finset.mem_range.mpr hk)) hne
  refine ⟨i,ht,?_⟩
  rw [fill_low h hi',fill_high (by omega : b ≤ i+d),loLab,if_pos hi]
  exact pack_lt inc (by omega)

theorem extend_frame (h : Cut n b c D) (e : Core n b c D r) :
    Frame n b D (fill n b c D r) :=
  ⟨fun _ _ hi hj he => fill_inj h hi hj he,
    fun _ hs hb _ ht => fill_down h e hs hb ht,
    fun _ ha _ hi hj ht => fill_up h e ha hi hj ht,
    fun _ hd hl hm => fill_missing_down h e hd hl hm,
    fun _ hd hl hm => fill_missing_up h e hd hl hm⟩

end
end GapOrder

namespace GapOrder
open scoped Classical
noncomputable section
variable {n a b c u : ℕ} {D : Profile}

structure Rules (n : ℕ) (D : Profile) : Prop where
  last : n-1 ∈ D.1 ∨ n-1 ∈ D.2
  disj : ∀ d ∈ D.1, d ∉ D.2
  fall : Triple n D.1 D.2
  rise : Triple n D.2 D.1

lemma Rules.rev (h : Rules n D) : Rules n D.swap :=
  ⟨h.last.symm,fun _ hd he => h.disj _ he hd,h.rise,h.fall⟩

-- A short alternation forces a shorter one of the opposite orientation.
lemma separation (h : Rules n D) (ha : a ∈ D.2) (hb : b ∈ D.1) (hc : c ∈ D.2)
    (hab : a < b) (hbc : b < c) : n < c+(b-a) := by
  suffices aux : ∀ m : ℕ, ∀ (E : Profile), Rules n E → ∀ i j k : ℕ, j-i = m →
      i ∈ E.2 → j ∈ E.1 → k ∈ E.2 → i < j → j < k → n < k+m from
    aux (b-a) D h a b c rfl ha hb hc hab hbc
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro E hr i j k he hi hj hk hij hjk
    by_contra! hle
    let S := (Finset.range k).filter fun x => x ∈ E.1
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk,hj⟩
    let x := S.max' ⟨j,hjS⟩
    have hx : x ∈ S := Finset.max'_mem _ _
    have hjx : j ≤ x := Finset.le_max' _ _ hjS
    obtain ⟨hxl,hxm⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_range] at hxl
    have hp := hr.fall _ hxm _ hj _ hi (by omega) hij (by omega)
    rw [he] at hp
    have hgt : k < x+m := by
      rcases lt_trichotomy k (x+m) with hlt|heq|hlt
      · exact hlt
      · exact (hr.disj _ hp (heq ▸ hk)).elim
      · have htop : x+m ≤ x :=
          Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hp⟩)
        omega
    have := ih (k-x) (by omega) E.swap hr.rev x k (x+m) rfl hxm hk hp hxl hgt
    omega

lemma build_frame (h : Rules n D) (hb : b ∈ D.1) (hl : b < n) (hh : n < b+b) :
    ∃ r, Frame n b D r := by
  suffices aux : ∀ m : ℕ, ∀ (E : Profile), Rules n E → ∀ d, n-d = m →
      d ∈ E.1 → d < n → n < d+d → ∃ r, Frame n d E r from
    aux _ D h b rfl hb hl hh
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro E hr d he hd hdn hhalf
    let P := fun c => c = n ∨ c ∈ E.2 ∧ d < c ∧ c < n
    have hex : ∃ c, P c := ⟨n,Or.inl rfl⟩
    let c := Nat.find hex
    have hspec : P c := Nat.find_spec hex
    have hstep : d < c := by unfold P at hspec; rcases hspec with h1|h1 <;> omega
    have hlim : c ≤ n := Nat.find_min' hex (Or.inl rfl)
    have hn : c < n → c ∈ E.2 := fun hl => (hspec.resolve_left (by omega)).1
    have cut : Cut n d c E := by
      refine ⟨hhalf,hstep,hlim,hd,hr.last,hn,?_,?_,hr.fall⟩
      · intro a ha
        by_cases hac : c ≤ a
        · exact Or.inr hac
        have had : a ≠ d := fun e => hr.disj _ hd (e ▸ ha)
        have hda : ¬ d < a := fun ht => hac (Nat.find_min' hex (Or.inr ⟨ha,ht,by omega⟩))
        exact Or.inl (by omega)
      · intro a ha had
        by_cases hcn : c < n
        · have := separation hr ha hd (hn hcn) had hstep
          omega
        · omega
    by_cases hcn : c = n
    · exact ⟨_,extend_frame cut (empty_core hcn)⟩
    · obtain ⟨r,er⟩ := ih (n-c) (by omega) E.swap hr.rev c rfl (hn (by omega))
        (by omega) (by omega)
      exact ⟨_,extend_frame cut (core_of_frame cut er)⟩

structure Arithmetic (n b : ℕ) (D : Profile) : Prop where
  rules : Rules n D
  first : b ∈ D.1
  earlier : ∃ a ∈ D.2, a < b
  fall : ∀ d ∈ D.1, b ≤ d ∧ d < n
  rise : ∀ d ∈ D.2, 0 < d ∧ d < n
  add : ∀ a ∈ D.2, ∀ d ∈ D.2, a+d < n → a+d ∈ D.2

lemma arith_barrier (h : Arithmetic n b D) {a : ℕ} (ha : a ∈ D.2) : n < b+a := by
  obtain ⟨e,he,heb⟩ := h.earlier
  let S := (Finset.range b).filter fun x => x ∈ D.2
  have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr heb,he⟩
  let x := S.max' ⟨e,heS⟩
  have hx : x ∈ S := Finset.max'_mem _ _
  obtain ⟨hxl,hxm⟩ := Finset.mem_filter.mp hx
  rw [Finset.mem_range] at hxl
  by_contra! hn
  have hp := h.add _ hxm _ ha (by omega)
  have hgt : b < x+a := by
    rcases lt_trichotomy b (x+a) with hl|heq|hl
    · exact hl
    · exact (h.rules.disj _ h.first (heq.symm ▸ hp)).elim
    · have htop : x+a ≤ x :=
        Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hp⟩)
      have := h.rise _ ha
      omega
  have := separation h.rules hxm h.first hp hxl hgt
  omega

lemma sufficient (h : Arithmetic (b+u) b D) : Slice (b+u) b D := by
  have hu := (h.fall _ h.first).2
  obtain ⟨a,ha,hab⟩ := h.earlier
  have hh := arith_barrier h ha
  obtain ⟨r,f⟩ := build_frame h.rules h.first hu (by omega)
  apply localization.mpr
  refine ⟨by omega,by omega,h.first,h.earlier,h.fall,?_,h.add,r,?_⟩
  · intro d hd
    have := arith_barrier h hd
    exact ⟨by omega,(h.rise _ hd).2⟩
  · refine ⟨fun i j hi hj => f.inj i j (by omega) (by omega),
      fun i hi => f.down b h.first le_rfl i (by omega),
      fun d hd i hi hj ht => (f.up d hd i (by omega) hj ht).le,?_,?_⟩
    · intro d hd hl hp
      by_contra hm
      obtain ⟨i,hi,hlt⟩ := f.missUp d hd hl hm
      exact (not_lt_of_ge (hp i hi)) hlt
    · intro d hd hl
      refine ⟨fun hm i hi => f.down d hm hd i hi,fun hp => ?_⟩
      by_contra hm
      obtain ⟨i,hi,hlt⟩ := f.missDown d hd hl hm
      exact lt_asymm hlt (hp i hi)

end
end GapOrder

namespace GapOrder
open scoped Classical
noncomputable section
variable {n b u : ℕ} {D : Profile}

lemma profile_rules (hn : 2 ≤ n) (h : D ∈ profiles n) : Rules n D := by
  obtain ⟨r,rfl⟩ := mem_profiles.mp h
  refine ⟨?_,?_,?_,?_⟩
  · rcases lt_or_ge (r (n-1)) (r 0) with h|h
    · left
      refine ⟨by omega,by omega,fun i hi => ?_⟩
      simpa [show i = 0 by omega] using h
    · right
      refine ⟨by omega,by omega,fun i hi => ?_⟩
      simpa [show i = 0 by omega] using h
  · intro d hd he
    exact not_lt_of_ge (he.2.2 0 (by simpa using he.2.1)) (hd.2.2 0 (by simpa using hd.2.1))
  · intro s hs t ht a ha has hat hl
    refine ⟨by omega,hl,fun i hi => ?_⟩
    have p := hs.2.2 i (by omega)
    have q := ha.2.2 (i+s-a) (by omega)
    have w := ht.2.2 (i+s-a) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at q
    rw [show i+s-a+t = i+(s+(t-a)) by omega] at w
    exact lt_of_lt_of_le w (le_trans q p.le)
  · intro s hs t ht a ha has hat hl
    refine ⟨by omega,hl,fun i hi => ?_⟩
    have p := hs.2.2 i (by omega)
    have q := ha.2.2 (i+s-a) (by omega)
    have w := ht.2.2 (i+s-a) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at q
    rw [show i+s-a+t = i+(s+(t-a)) by omega] at w
    exact le_trans p (le_trans q.le w)

theorem slice_iff_arithmetic : Slice n b D ↔ Arithmetic n b D := by
  constructor
  · intro hs
    have hbn : b < n := by
      obtain ⟨r,hr⟩ := mem_profiles.mp hs.1
      have hb := hs.2.1
      rw [← hr] at hb
      exact hb.2.1
    have hl : Slice (b+(n-b)) b D := by rwa [Nat.add_sub_of_le hbn.le]
    have h := necessary hl
    have hn := h.sep
    have hf := h.fall
    have ha := h.add
    have hr := h.rise
    rw [Nat.add_sub_of_le hbn.le] at hf ha hr
    refine ⟨profile_rules (by omega) hs.1,h.first,h.earlier,hf,?_,ha⟩
    intro d hd
    have := hr _ hd
    omega
  · intro h
    have hb := (h.fall _ h.first).2
    have ha : Arithmetic (b+(n-b)) b D := by rwa [Nat.add_sub_of_le hb.le]
    simpa only [Nat.add_sub_of_le hb.le] using sufficient ha

theorem layer_arithmetic : D ∈ layer n u ↔ u ≤ n ∧ Arithmetic n (n-u) D := by
  rw [layer_iff,← localization]
  apply and_congr_right
  intro hu
  rw [Nat.sub_add_cancel hu,slice_iff_arithmetic]

def pool (n : ℕ) : Finset (Set ℕ) :=
  (Finset.Ico 1 n).powerset.image fun s : Finset ℕ => (s : Set ℕ)

lemma mem_pool {S : Set ℕ} (h : ∀ d ∈ S, 0 < d ∧ d < n) : S ∈ pool n := by
  let s := (Finset.Ico 1 n).filter fun d => d ∈ S
  unfold pool
  rw [Finset.mem_image]
  refine ⟨s,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  ext d
  simp only [s,Finset.mem_coe,Finset.mem_filter,Finset.mem_Ico]
  exact ⟨fun h => h.2,fun hd => ⟨h d hd,hd⟩⟩

def words (n : ℕ) : Finset Profile :=
  ((pool n) ×ˢ (pool n)).filter fun D => ∃ b, Arithmetic n b D

lemma normed_eq_words (n : ℕ) : normed n = words n := by
  ext D
  rw [mem_normed,slice_iff_arithmetic,words,Finset.mem_filter,Finset.mem_product]
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := h.earlier
    refine ⟨⟨mem_pool ?_,mem_pool h.rise⟩,_,h⟩
    intro d hd
    have := h.fall _ hd
    omega
  · rintro ⟨_,b,h⟩
    have he : sInf D.1 = b :=
      le_antisymm (Nat.sInf_le h.first) (h.fall _ (Nat.sInf_mem ⟨_,h.first⟩)).1
    rwa [he]

theorem count_words (n : ℕ) : (both n).card = 2 * (words n).card := by
  rw [card_both,normed_eq_words]

theorem doubling_iff : OMA.R_oeis_a343419_R2.H2 ↔
    ∀ n, 16 ≤ n → (words n).card ≤ 2 * (words (n-1)).card := by
  rw [bridge]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro _
  rw [count_words,count_words]
  omega

end
end GapOrder

namespace GapOrder

def blank (L : ℕ) (D : Profile) := L ∉ D.1 ∧ L ∉ D.2
def dropLast (b : ℕ) (D : Profile) : Profile :=
  ({x | x ≤ b ∧ x ∈ D.1},{x | x ≤ b ∧ x ∈ D.2})

namespace Turn
open scoped Classical
noncomputable section
variable {L n s p : ℕ} {D E : Profile}

-- For the final run, it is convenient to use both orientations.
-- The largest allowed index is n. Zero acts as the subtrahend for sums.
def Closed (n : ℕ) (X Y : Set ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z, (z = 0 ∨ z ∈ Y) → z < x → z < y →
    x+(y-z) ≤ n → x+(y-z) ∈ X

structure Good (n : ℕ) (D : Profile) : Prop where
  last : n ∈ D.1 ∨ n ∈ D.2
  disj : ∀ d ∈ D.1, d ∉ D.2
  bdX : ∀ d ∈ D.1, 0 < d ∧ d ≤ n
  bdY : ∀ d ∈ D.2, 0 < d ∧ d ≤ n
  x : Closed n D.1 D.2
  y : Closed n D.2 D.1

lemma Good.rev (h : Good n D) : Good n D.swap :=
  ⟨h.last.symm,fun _ hx hy => h.disj _ hy hx,h.bdY,h.bdX,h.y,h.x⟩

lemma Good.rules (h : Good n D) : Rules (n+1) D :=
  ⟨by simpa using h.last,h.disj,fun x hx y hy z hz h1 h2 ht =>
    h.x x hx y hy z (Or.inr hz) h1 h2 (by omega),
    fun x hx y hy z hz h1 h2 ht => h.y x hx y hy z (Or.inr hz) h1 h2 (by omega)⟩

lemma good_of_both (h : D ∈ both (n+1)) : Good n D := by
  obtain ⟨hm,h1,_⟩ := Finset.mem_filter.mp h
  obtain ⟨d,hd⟩ := Set.nonempty_iff_ne_empty.mpr h1
  have hpos : 0 < d ∧ d < n+1 := by
    obtain ⟨r,rfl⟩ := mem_profiles.mp hm
    exact ⟨hd.1,hd.2.1⟩
  have hr := profile_rules (by omega) hm
  obtain ⟨r,rfl⟩ := mem_profiles.mp hm
  refine ⟨by simpa using hr.last,hr.disj,
    fun d hd => ⟨hd.1,Nat.le_of_lt_succ hd.2.1⟩,
    fun d hd => ⟨hd.1,Nat.le_of_lt_succ hd.2.1⟩,?_,?_⟩
  · intro x hx y hy z hz h1 h2 ht
    rcases hz with rfl|hz
    · rw [Nat.sub_zero] at ht ⊢
      refine ⟨by omega,by omega,fun i hi => ?_⟩
      rw [← Nat.add_assoc] at hi ⊢
      exact lt_trans (hy.2.2 _ hi) (hx.2.2 _ (by omega))
    · exact hr.fall _ hx _ hy _ hz h1 h2 (by omega)
  · intro x hx y hy z hz h1 h2 ht
    rcases hz with rfl|hz
    · rw [Nat.sub_zero] at ht ⊢
      refine ⟨by omega,by omega,fun i hi => ?_⟩
      rw [← Nat.add_assoc] at hi ⊢
      exact le_trans (hx.2.2 _ (by omega)) (hy.2.2 _ hi)
    · exact hr.rise _ hx _ hy _ hz h1 h2 (by omega)

lemma both_ordered (h : Good n D) (hx : D.1.Nonempty) (hy : D.2.Nonempty)
    (he : sInf D.2 < sInf D.1) : D ∈ both (n+1) := by
  suffices D ∈ normed (n+1) from (Finset.mem_filter.mp this).1
  rw [mem_normed,slice_iff_arithmetic]
  refine ⟨h.rules,Nat.sInf_mem hx,⟨_,Nat.sInf_mem hy,he⟩,
    fun d hd => ⟨Nat.sInf_le hd,Nat.lt_succ_of_le (h.bdX _ hd).2⟩,
    fun d hd => ⟨(h.bdY d hd).1,Nat.lt_succ_of_le (h.bdY _ hd).2⟩,?_⟩
  intro x h1 y h2 ht
  exact h.y _ h1 _ h2 0 (Or.inl rfl) (h.bdY _ h1).1 (h.bdY _ h2).1 (by omega)

lemma both_of_good (h : Good n D) (hx : D.1.Nonempty) (hy : D.2.Nonempty) :
    D ∈ both (n+1) := by
  rcases lt_trichotomy (sInf D.2) (sInf D.1) with he|he|he
  · exact both_ordered h hx hy he
  · exact (h.disj _ (Nat.sInf_mem hx) (he ▸ Nat.sInf_mem hy)).elim
  · exact swap_mem (both_ordered h.rev hy hx he)

def Present (L : ℕ) (D : Profile) : Prop :=
  (∃ x ∈ D.1, x ≤ L) ∧ ∃ y ∈ D.2, y ≤ L

lemma Present.rev (h : Present L D) : Present L D.swap := ⟨h.2,h.1⟩

-- p is the last Y below L and s is the first X after p.
structure Run (L : ℕ) (D : Profile) (p s : ℕ) : Prop where
  good : Good (L+1) D
  hole : blank L D
  y : p ∈ D.2
  x : s ∈ D.1
  lt : p < s
  lim : s < L
  lastY : ∀ d ∈ D.2, d < L → d ≤ p
  firstX : ∀ d ∈ D.1, p < d → d < L → s ≤ d

lemma find_run (h : Good (L+1) D) (hp : Present L D) (hb : blank L D) :
    (∃ p s, Run L D p s) ∨ (∃ p s, Run L D.swap p s) := by
  let S (X : Set ℕ) := (Finset.range L).filter fun i => i ∈ X
  have ne (X : Set ℕ) (he : ∃ i ∈ X, i ≤ L) (hl : L ∉ X) : (S X).Nonempty := by
    obtain ⟨i,hi,hi'⟩ := he
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_le_of_ne hi' (fun e => hl (e ▸ hi))),hi⟩⟩
  have find (Z : Profile) (hz : Good (L+1) Z) (hbz : blank L Z)
      (hx : (S Z.1).Nonempty) (hy : (S Z.2).Nonempty)
      (hle : (S Z.2).max' hy < (S Z.1).max' hx) : ∃ p s, Run L Z p s := by
    let p := (S Z.2).max' hy
    let T := (S Z.1).filter fun i => p < i
    have ht : T.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨Finset.max'_mem _ hx,hle⟩⟩
    let s := T.min' ht
    have hs : s ∈ T := Finset.min'_mem _ _
    obtain ⟨hxs,hps⟩ := Finset.mem_filter.mp hs
    have hp' : p ∈ S Z.2 := Finset.max'_mem _ _
    refine ⟨p,s,hz,hbz,(Finset.mem_filter.mp hp').2,(Finset.mem_filter.mp hxs).2,
      hps,Finset.mem_range.mp (Finset.mem_filter.mp hxs).1,?_,?_⟩
    · intro d hd hl
      exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hd⟩)
    · intro d hd he hl
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hd⟩,he⟩)
  have hx := ne _ hp.1 hb.1
  have hy := ne _ hp.2 hb.2
  rcases lt_trichotomy ((S D.2).max' hy) ((S D.1).max' hx) with he|he|he
  · exact Or.inl (find D h hb hx hy he)
  · have h1 := (Finset.mem_filter.mp (Finset.max'_mem _ hx)).2
    have h2 := (Finset.mem_filter.mp (Finset.max'_mem _ hy)).2
    exact (h.disj _ h1 (he ▸ h2)).elim
  · exact Or.inr (find _ h.rev ⟨hb.2,hb.1⟩ hy hx he)

lemma Run.jump (h : Run L D p s) : p+1 < s := by
  have hp := h.lt
  have hs := h.lim
  by_contra! he
  let U := (Finset.range L).filter fun i => i ∈ D.1
  have hn : U.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs,h.x⟩⟩
  let i := U.max' hn
  have hi : i ∈ U := Finset.max'_mem _ _
  have hsi : s ≤ i := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs,h.x⟩)
  obtain ⟨hi',hi⟩ := Finset.mem_filter.mp hi
  rw [Finset.mem_range] at hi'
  have hj := h.good.x i hi s h.x p (Or.inr h.y) (by omega) hp (by omega)
  rw [show i+(s-p) = i+1 by omega] at hj
  by_cases eq : i+1 = L
  · exact h.hole.1 (eq ▸ hj)
  · have ht : i+1 ≤ i := Finset.le_max' U _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hj⟩)
    omega

lemma Run.split (h : Run L D p s) : p+L < s+s ∨ s+s < p+L := by
  have hp := h.lt
  by_cases he : p+L = s+s
  · have ht := h.good.x s h.x s h.x p (Or.inr h.y) hp hp (by omega)
    rw [show s+(s-p) = L by omega] at ht
    exact (h.hole.1 ht).elim
  · omega

end
end Turn
end GapOrder

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L s p i j : ℕ} {D E : Profile} {l : Bool}

-- i forces L+1, j forces L. In a long run both marks have sign X.
-- In a short run the two marks have sign Y.
def Shape (L p s i j : ℕ) (l : Bool) : Prop :=
  (l = true ∧ j+1 = i ∧ j+s = L+p ∧ s < j) ∨
  (l = false ∧ i+1 = j ∧ j+L = s+s ∧ p ≤ i)

structure Mark (L : ℕ) (D : Profile) (p s i j : ℕ) (l : Bool) : Prop extends Run L D p s where
  sh : Shape L p s i j l

lemma has_mark (h : Run L D p s) : ∃ i j l, Mark L D p s i j l := by
  have hp := h.lt
  have hs := h.lim
  rcases h.split with he|he
  · exact ⟨s+s-L-1,s+s-L,false,h,Or.inr ⟨rfl,by omega,by omega,by omega⟩⟩
  · exact ⟨L+p-s+1,L+p-s,true,h,Or.inl ⟨rfl,by omega,by omega,by omega⟩⟩

def side (D : Profile) (l : Bool) := if l then D.1 else D.2
def extra (L i j : ℕ) (D : Profile) (d : ℕ) :=
  d = i ∨ (d = j ∧ L+1 ∈ D.2)
def flag (L i : ℕ) (l : Bool) (D : Profile) := i ∈ side D l ∨ L+1 ∈ D.2

def patch (L i j : ℕ) (l : Bool) (D : Profile) : Profile :=
  ({d | (d < L ∧ (d ∈ D.1 ∨ l = true ∧ extra L i j D d)) ∨ (d = L ∧ flag L i l D)},
   {d | (d < L ∧ (d ∈ D.2 ∨ l = false ∧ extra L i j D d)) ∨ (d = L ∧ ¬ flag L i l D)})

lemma px {d : ℕ} (hd : d < L) :
    d ∈ (patch L i j l D).1 ↔ d ∈ D.1 ∨ l = true ∧ extra L i j D d := by
  simp [patch,hd,hd.ne]

lemma py {d : ℕ} (hd : d < L) :
    d ∈ (patch L i j l D).2 ↔ d ∈ D.2 ∨ l = false ∧ extra L i j D d := by
  simp [patch,hd,hd.ne]

lemma pside {d : ℕ} (hd : d < L) :
    d ∈ side (patch L i j l D) l ↔ d ∈ side D l ∨ extra L i j D d := by
  cases l <;> simp [side,px hd,py hd]

namespace Mark
lemma locations (h : Mark L D p s i j l) : 0 < i ∧ i < L ∧ 0 < j ∧ j < L ∧ i ≠ j := by
  have hp := (h.good.bdY _ h.y).1
  have hs := h.lim
  have hj := h.toRun.jump
  rcases h.sh with h1|h1 <;> omega

lemma forceX (h : Mark L D p s i j l) {d e : ℕ} (hd : d ∈ side D l) (he : e ≤ L+1)
    (hstep : (l = true ∧ d+s = e+p ∧ p < d) ∨
              (l = false ∧ d+e = s+s ∧ d < s)) : e ∈ D.1 := by
  have hp := h.lt
  rcases hstep with ⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩
  · rw [show e = d+(s-p) by omega]
    exact h.good.x _ hd _ h.x _ (Or.inr h.y) h2 hp (by omega)
  · rw [show e = s+(s-d) by omega]
    exact h.good.x _ h.x _ h.x _ (Or.inr hd) h2 h2 (by omega)

lemma forceI (h : Mark L D p s i j l) (hi : i ∈ side D l) : L+1 ∈ D.1 := by
  apply h.forceX hi le_rfl
  have hp := h.lt
  have hs := h.lim
  rcases h.sh with ⟨hl,ha,hb,hc⟩|⟨hl,ha,hb,hc⟩
  · exact Or.inl ⟨hl,by omega,by omega⟩
  · exact Or.inr ⟨hl,by omega,by omega⟩

lemma missJ (h : Mark L D p s i j l) : j ∉ side D l := by
  intro hj
  apply h.hole.1
  apply h.forceX hj (by omega)
  have hp := h.lt
  have hs := h.lim
  rcases h.sh with ⟨hl,ha,hb,hc⟩|⟨hl,ha,hb,hc⟩
  · exact Or.inl ⟨hl,hb,by omega⟩
  · exact Or.inr ⟨hl,hb,by omega⟩

lemma xstep (h : Mark L D p s i j l) {x z : ℕ} (hx : x ∈ D.1) (hz : z = 0 ∨ z ∈ D.2)
    (hzx : z < x) (hxl : x < L) : s-p ≤ x-z := by
  have hsl := h.lim
  have hp := h.lt
  rcases lt_trichotomy x p with hxp|hxp|hxp
  · rcases hz with rfl|hz
    · have hm := barrier (Finset.mem_filter.mp
        (both_of_good h.good ⟨_,h.x⟩ ⟨_,h.y⟩)).1 h.y hx
      omega
    · have := separation h.good.rules hz hx h.y hzx hxp
      omega
  · exact (h.good.disj _ hx (hxp.symm ▸ h.y)).elim
  · have hs := h.firstX x hx hxp hxl
    rcases hz with rfl|hz
    · omega
    · have := h.lastY _ hz (by omega)
      omega

lemma ystep (h : Mark L D p s i j l) {y z : ℕ} (hy : y ∈ D.2) (hz : z = 0 ∨ z ∈ D.1)
    (hzy : z < y) (hyl : y < L) : L < p+(y-z) := by
  have hyp := h.lastY y hy hyl
  by_contra! hh
  have he := h.good.y _ h.y _ hy _ hz (by omega) hzy (by omega)
  rcases hh.eq_or_lt with heq|hl
  · exact h.hole.2 (heq ▸ he)
  · have := h.lastY _ he hl
    omega

lemma latest (h : Mark L D p s i j l) {d : ℕ} (hd : d ∈ (patch L i j l D).2) (hl : d < L) :
    d ≤ p ∨ (l = false ∧ d ≤ j) := by
  rcases (py hl).mp hd with h1|⟨h1,h2⟩
  · exact Or.inl (h.lastY _ h1 hl)
  · refine Or.inr ⟨h1,?_⟩
    rcases h.sh with ⟨he,_⟩|⟨_,he,_⟩
    · subst l; contradiction
    · rcases h2 with he|⟨he,_⟩ <;> omega

lemma before (h : Mark L D p s i j l) {d : ℕ} (hd : d ∈ (patch L i j l D).2) (hl : d < L) : d < s := by
  have hp := h.lt
  have hs := h.lim
  rcases h.latest hd hl with h1|⟨hl',h1⟩
  · omega
  · rcases h.sh with ⟨he,_⟩|⟨_,_,he,_⟩
    · subst l; contradiction
    · omega

lemma after (h : Mark L D p s i j l) {d : ℕ} (hd : d ∈ (patch L i j l D).1) (hp : p < d) (hl : d < L) : s ≤ d := by
  rcases (px hl).mp hd with h1|⟨h1,h2⟩
  · exact h.firstX _ h1 hp hl
  · rcases h.sh with ⟨_,he,_,hh⟩|⟨he,_⟩
    · rcases h2 with he|⟨he,_⟩ <;> omega
    · subst l; contradiction

end Mark
end
end GapOrder.Turn

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L s p i j : ℕ} {D E : Profile} {l : Bool}
namespace Mark
lemma long_step (h : Mark L D p s i j l) (hl : l = true) {x z : ℕ} (hx : x ∈ (patch L i j l D).1)
    (hz : z = 0 ∨ z ∈ D.2) (hzx : z < x) (hxl : x < L) : s-p ≤ x-z := by
  rcases (px hxl).mp hx with hx|⟨_,hd⟩
  · exact h.xstep hx hz hzx hxl
  · rcases h.sh with ⟨_,hi,_,hj⟩|⟨he,_⟩
    · have hz' : z ≤ p := by
        rcases hz with rfl|hz
        · omega
        · exact h.lastY z hz (by omega)
      rcases hd with hd|⟨hd,_⟩ <;> omega
    · subst l; contradiction

lemma xnew (h : Mark L D p s i j l) {x y z : ℕ} (hx : x ∈ (patch L i j l D).1) (hy : y ∈ (patch L i j l D).1)
    (hz : z = 0 ∨ z ∈ D.2) (hzx : z < x) (hzy : z < y)
    (ht : x+(y-z) ≤ L) (hn : x ∉ D.1) :
    x+(y-z) ∈ (patch L i j l D).1 := by
  obtain ⟨hl,hd⟩ := ((px (by omega : x < L)).mp hx).resolve_left hn
  have hs := h.long_step hl hy hz hzy (by omega)
  rcases h.sh with ⟨_,hi,hj,_⟩|⟨he,_⟩
  · rcases hd with hd|⟨hd,hg⟩
    · omega
    · exact Or.inr ⟨by omega,Or.inr hg⟩
  · subst l; contradiction

lemma xclose (h : Mark L D p s i j l) : Closed L (patch L i j l D).1 (patch L i j l D).2 := by
  intro x hx y hy z hz hzx hzy ht
  by_cases ho : z = 0 ∨ z ∈ D.2
  · by_cases ha : x ∈ D.1
    · by_cases hb : y ∈ D.1
      · have he := h.good.x _ ha _ hb _ ho hzx hzy (by omega)
        have hn : x+(y-z) ≠ L := fun e => h.hole.1 (e ▸ he)
        exact (px (by omega : x+(y-z) < L)).mpr (Or.inl he)
      · rw [show x+(y-z) = y+(x-z) by omega]
        exact h.xnew hy hx ho hzy hzx (by omega) hb
    · exact h.xnew hx hy ho hzx hzy ht ha
  · have hn := hz.resolve_left (fun he => ho (Or.inl he))
    obtain ⟨hl,hd⟩ := ((py (by omega : z < L)).mp hn).resolve_left (fun he => ho (Or.inr he))
    rcases h.sh with ⟨he,_⟩|⟨_,hi,hj,hp⟩
    · subst l; contradiction
    · have hz' : p ≤ z := by rcases hd with hd|⟨hd,_⟩ <;> omega
      have h1 := h.after hx (by omega) (by omega)
      have h2 := h.after hy (by omega) (by omega)
      rcases hd with hd|⟨hd,hg⟩
      · omega
      · exact Or.inr ⟨by omega,Or.inr hg⟩

lemma short_step (h : Mark L D p s i j l) (hl : l = false) {y z : ℕ} (hy : y ∈ (patch L i j l D).2)
    (hz : z = 0 ∨ z ∈ D.1) (hzy : z < y) (hyl : y < L) : L < p+(y-z) := by
  have hp := h.lt
  have hs := h.lim
  have hy' := h.before hy hyl
  rcases (py hyl).mp hy with hy|⟨_,hd⟩
  · exact h.ystep hy hz hzy hyl
  · have hzp : z < p := by
      rcases hz with rfl|hz
      · exact (h.good.bdY p h.y).1
      rcases lt_trichotomy z p with he|he|he
      · exact he
      · exact (h.good.disj _ hz (he.symm ▸ h.y)).elim
      · have := h.firstX _ hz he (by omega)
        omega
    have h1 := h.ystep h.y hz hzp (by omega)
    rcases h.sh with ⟨he,_⟩|⟨_,hi,_,hh⟩
    · subst l; contradiction
    · rcases hd with hd|⟨hd,_⟩ <;> omega

lemma yclose (h : Mark L D p s i j l) : Closed L (patch L i j l D).2 (patch L i j l D).1 := by
  intro x hx y hy z hz hzx hzy ht
  have hxl : x < L := by omega
  have hyl : y < L := by omega
  have ho : z = 0 ∨ z ∈ D.1 := by
    rcases hz with he|hz
    · exact Or.inl he
    rcases (px (by omega : z < L)).mp hz with hz|⟨hl,hd⟩
    · exact Or.inr hz
    have hs := h.before hy hyl
    rcases h.sh with ⟨_,hi,_,hj⟩|⟨he,_⟩
    · rcases hd with hd|⟨hd,_⟩ <;> omega
    · subst l; contradiction
  have orig (u v : ℕ) (hu : u ∈ (patch L i j l D).2) (hv : v ∈ (patch L i j l D).2)
      (hzu : z < u) (hzv : z < v) (he : u+(v-z) ≤ L) : u ∈ D.2 := by
    rcases (py (by omega : u < L)).mp hu with hold|⟨hl,hd⟩
    · exact hold
    have hs := h.short_step hl hv ho hzv (by omega)
    rcases h.sh with ⟨ht,_⟩|⟨_,hi,_,hh⟩
    · subst l; contradiction
    · rcases hd with hd|⟨hd,_⟩ <;> omega
  have he := h.good.y x (orig _ _ hx hy hzx hzy ht) y (orig _ _ hy hx hzy hzx (by omega))
    z ho hzx hzy (by omega)
  have hn : x+(y-z) ≠ L := fun e => h.hole.2 (e ▸ he)
  exact (py (by omega : x+(y-z) < L)).mpr (Or.inl he)

lemma patch_ok (h : Mark L D p s i j l) : Good L (patch L i j l D) := by
  have hi := h.locations
  have hs := h.lim
  have hp := h.lt
  refine ⟨?_,?_,?_,?_,h.xclose,h.yclose⟩
  · by_cases hf : flag L i l D
    · exact Or.inl (Or.inr ⟨rfl,hf⟩)
    · exact Or.inr (Or.inr ⟨rfl,hf⟩)
  · intro d hd he
    by_cases hl : d < L
    · have lower := h.before he hl
      rcases (px hl).mp hd with ha|⟨h1,h2⟩
      · rcases (py hl).mp he with he|⟨ht,hd'⟩
        · exact h.good.disj d ha he
        rcases h.sh with ⟨hf,_⟩|⟨_,h1,_,h2⟩
        · subst l; contradiction
        have hle : p ≤ d := by rcases hd' with hh|⟨hh,_⟩ <;> omega
        have hne : p ≠ d := fun e => h.good.disj _ ha (e ▸ h.y)
        have := h.firstX d ha (by omega) hl
        omega
      · rcases h.sh with ⟨_,hi,_,hj⟩|⟨hf,_⟩
        · rcases h2 with h2|⟨h2,_⟩ <;> omega
        · subst l; contradiction
    · rcases hd with ⟨hd,_⟩|⟨_,hd⟩ <;> rcases he with ⟨he,_⟩|⟨_,he⟩ <;> contradiction
  · rintro d (⟨hh,ha|⟨_,hd⟩⟩|⟨he,_⟩)
    · exact ⟨(h.good.bdX _ ha).1,hh.le⟩
    · rcases hd with hd|⟨hd,_⟩ <;> omega
    · omega
  · rintro d (⟨hh,ha|⟨_,hd⟩⟩|⟨he,_⟩)
    · exact ⟨(h.good.bdY _ ha).1,hh.le⟩
    · rcases hd with hd|⟨hd,_⟩ <;> omega
    · omega

end Mark
end
end GapOrder.Turn

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L p s i j q u a b : ℕ} {D E T : Profile} {l k : Bool}

structure Change (L s : ℕ) (T : Profile) : Prop where
  x : s ∈ T.1
  lim : s < L
  prev : ∃ p ∈ T.2, p < s ∧ ∀ z ∈ T.1, p < z → z < L → s ≤ z
  before : ∀ z ∈ T.2, z < L → z < s

lemma Change.le (h : Change L s T) (h' : Change L u T) : s ≤ u := by
  obtain ⟨p,hp,hs,hfirst⟩ := h.prev
  exact hfirst _ h'.x (h'.before p hp (lt_trans hs h.lim)) h'.lim

lemma Mark.change (h : Mark L D p s i j l) : Change L s (patch L i j l D) :=
  ⟨(px h.lim).mpr (Or.inl h.x),h.lim,
    ⟨p,(py (lt_trans h.lt h.lim)).mpr (Or.inl h.y),h.lt,fun _ => h.after⟩,
    fun _ => h.before⟩

lemma Mark.fields (h : Mark L D p s i j l) (f : Mark L E q u a b k)
    (he : patch L i j l D = patch L a b k E) : i = a ∧ j = b ∧ l = k := by
  have hc := h.change
  rw [he] at hc
  have hes := le_antisymm (hc.le f.change) (f.change.le hc)
  subst u
  have hp : p ≤ q ∨ k = false ∧ p ≤ b := by
    have ht := lt_trans h.lt h.lim
    apply f.latest _ ht
    rw [← he]
    exact (py ht).mpr (Or.inl h.y)
  have hq : q ≤ p ∨ l = false ∧ q ≤ j := by
    have ht := lt_trans f.lt f.lim
    apply h.latest _ ht
    rw [he]
    exact (py ht).mpr (Or.inl f.y)
  rcases h.sh with ⟨rfl,h1,h2,h3⟩|⟨rfl,h1,h2,h3⟩ <;>
    rcases f.sh with ⟨rfl,h4,h5,h6⟩|⟨rfl,h4,h5,h6⟩ <;>
    simp at hp hq ⊢ <;> omega

lemma Mark.readLast (h : Mark L D p s i j l) :
    L+1 ∈ D.2 ↔ j ∈ side (patch L i j l D) l := by
  rw [pside h.locations.2.2.2.1]
  have hj := h.locations.2.2.2.2
  simp [h.missJ,extra,Ne.symm hj]

lemma Mark.readFirst (h : Mark L D p s i j l) :
    i ∈ side D l ↔ L ∈ (patch L i j l D).1 ∧ L+1 ∉ D.2 := by
  have he : L ∈ (patch L i j l D).1 ↔ flag L i l D := by simp [patch]
  rw [he]
  exact ⟨fun hi => ⟨Or.inl hi,h.good.disj _ (h.forceI hi)⟩,
    fun hh => Or.resolve_right hh.1 hh.2⟩

lemma same_patch (h : Mark L D p s i j l) (f : Mark L E q u a b k)
    (he : patch L i j l D = patch L a b k E) : D = E := by
  obtain ⟨rfl,rfl,rfl⟩ := h.fields f he
  have hg : L+1 ∈ D.2 ↔ L+1 ∈ E.2 := by rw [h.readLast,f.readLast,he]
  have ho : i ∈ side D l ↔ i ∈ side E l := by rw [h.readFirst,f.readFirst,he,hg]
  have hn := h.missJ
  have hm := f.missJ
  have top (Z : Profile) (hz : Good (L+1) Z) :
      L+1 ∈ Z.1 ↔ L+1 ∉ Z.2 :=
    ⟨hz.disj _,fun hno => hz.last.resolve_right hno⟩
  apply Prod.ext
  · ext d
    rcases lt_trichotomy d L with hd|hd|hd
    · have eq : d ∈ (patch L i j l D).1 ↔ d ∈ (patch L i j l E).1 := by rw [he]
      rw [px hd,px hd] at eq
      cases l
      · simpa using eq
      · by_cases hi : d = i
        · subst d; exact ho
        by_cases hj : d = j
        · subst d; exact iff_of_false hn hm
        simpa [extra,hi,hj] using eq
    · subst d; exact iff_of_false h.hole.1 f.hole.1
    · by_cases he' : d = L+1
      · subst d; rw [top _ h.good,top _ f.good,hg]
      exact iff_of_false (fun hh => by have := h.good.bdX _ hh; omega)
        (fun hh => by have := f.good.bdX _ hh; omega)
  · ext d
    rcases lt_trichotomy d L with hd|hd|hd
    · have eq : d ∈ (patch L i j l D).2 ↔ d ∈ (patch L i j l E).2 := by rw [he]
      rw [py hd,py hd] at eq
      cases l
      · by_cases hi : d = i
        · subst d; exact ho
        by_cases hj : d = j
        · subst d; exact iff_of_false hn hm
        simpa [extra,hi,hj] using eq
      · simpa using eq
    · subst d; exact iff_of_false h.hole.2 f.hole.2
    · by_cases he' : d = L+1
      · subst d; exact hg
      exact iff_of_false (fun hh => by have := h.good.bdY _ hh; omega)
        (fun hh => by have := f.good.bdY _ hh; omega)

lemma Mark.no_drop (h : Mark L D p s i j l) (g : Good (L+1) E) (hg : L+1 ∈ E.2)
    (he : patch L i j l D = dropLast L E) : False := by
  have hp := h.lt
  have hs := h.lim
  have hx := h.change.x
  have hy : p ∈ (patch L i j l D).2 := (py (by omega : p < L)).mpr (Or.inl h.y)
  have hi : i ∈ side (patch L i j l D) l :=
    (pside h.locations.2.1).mpr (Or.inr (Or.inl rfl))
  rw [he] at hx hy hi
  have hxs : s ∈ E.1 := hx.2
  have hyp : p ∈ E.2 := hy.2
  apply g.disj (L+1) _ hg
  rcases h.sh with ⟨rfl,h1,h2,h3⟩|⟨rfl,h1,h2,h3⟩
  · have ht : i ∈ E.1 := hi.2
    rw [show L+1 = i+(s-p) by omega]
    exact g.x _ ht _ hxs _ (Or.inr hyp) (by omega) hp (by omega)
  · have ht : i ∈ E.2 := hi.2
    rw [show L+1 = s+(s-i) by omega]
    exact g.x _ hxs _ hxs _ (Or.inr ht) (by omega) (by omega) (by omega)

end
end GapOrder.Turn

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L : ℕ} {D E T : Profile}

def Route (L : ℕ) (D T : Profile) : Prop :=
  (Good (L+1) D ∧ L+1 ∈ D.2 ∧ dropLast L D = T) ∨
  ∃ p s i j l, Mark L D p s i j l ∧ patch L i j l D = T

lemma route_unique (h : Route L D T) (f : Route L E T) : D = E := by
  rcases h with ⟨h,hd,rfl⟩|⟨p,s,i,j,l,h,rfl⟩ <;>
    rcases f with ⟨f,he,hq⟩|⟨q,u,a,b,k,f,hq⟩
  · apply Prod.ext
    · ext d
      by_cases hg : d ≤ L
      · simpa [dropLast,hg] using Set.ext_iff.mp (congrArg Prod.fst hq.symm) d
      · have ne : d ∉ D.1 := fun hx => by
          have := h.bdX _ hx
          exact h.disj _ hx (by rwa [show d = L+1 by omega])
        have ne' : d ∉ E.1 := fun hx => by
          have := f.bdX _ hx
          exact f.disj _ hx (by rwa [show d = L+1 by omega])
        exact iff_of_false ne ne'
    · ext d
      by_cases hg : d ≤ L
      · simpa [dropLast,hg] using Set.ext_iff.mp (congrArg Prod.snd hq.symm) d
      · by_cases hd' : d = L+1
        · subst d; exact iff_of_true hd he
        exact iff_of_false (fun hx => by have := h.bdY _ hx; omega)
          (fun hx => by have := f.bdY _ hx; omega)
  · exact (f.no_drop h hd hq).elim
  · exact (h.no_drop f he hq.symm).elim
  · exact same_patch h f hq.symm

lemma dropped (h : Good (L+1) D) (hp : Present L D) (hb : ¬blank L D) :
    dropLast L D ∈ both (L+1) := by
  obtain ⟨⟨x,hx,hxl⟩,y,hy,hyl⟩ := hp
  refine both_of_good ⟨?_,fun _ hd he => h.disj _ hd.2 he.2,fun _ hd => ⟨(h.bdX _ hd.2).1,hd.1⟩,
    fun _ hd => ⟨(h.bdY _ hd.2).1,hd.1⟩,?_,?_⟩ ⟨x,hxl,hx⟩ ⟨y,hyl,hy⟩
  · simp only [dropLast,Set.mem_ofPred_eq,le_refl,true_and]
    exact or_iff_not_imp_left.mpr fun hn => by_contradiction fun hm => hb ⟨hn,hm⟩
  · intro s hs t ht z hz hzs hzt hw
    exact ⟨hw,h.x _ hs.2 _ ht.2 z (hz.imp_right fun h => h.2) hzs hzt (by omega)⟩
  · intro s hs t ht z hz hzs hzt hw
    exact ⟨hw,h.y _ hs.2 _ ht.2 z (hz.imp_right fun h => h.2) hzs hzt (by omega)⟩

lemma patched {p s : ℕ} (h : Run L D p s) : ∃ T ∈ both (L+1), Route L D T := by
  obtain ⟨i,j,l,e⟩ := has_mark h
  refine ⟨_,both_of_good e.patch_ok ⟨s,e.change.x⟩ ?_,Or.inr ⟨p,s,i,j,l,e,rfl⟩⟩
  exact ⟨p,(py (lt_trans h.lt h.lim)).mpr (Or.inl h.y)⟩

def inside (L : ℕ) := (both (L+2)).filter (Present L)
def fresh (L : ℕ) := both (L+2) \ inside L

def Sends (L : ℕ) (D : Profile) (t : Profile × Bool) :=
  if t.2 then Route L D.swap t.1.swap else Route L D t.1

lemma sends_exists (h : D ∈ inside L) :
    ∃ t ∈ (both (L+1) ×ˢ (Finset.univ : Finset Bool)), Sends L D t := by
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp h
  have hg := good_of_both hm
  by_cases hb : blank L D
  · rcases find_run hg hp hb with ⟨p,s,h⟩|⟨p,s,h⟩
    · obtain ⟨t,ht,he⟩ := patched h
      exact ⟨(t,false),Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩,he⟩
    · obtain ⟨t,ht,he⟩ := patched h
      exact ⟨(t.swap,true),Finset.mem_product.mpr ⟨swap_mem ht,Finset.mem_univ _⟩,he⟩
  · have ht := dropped hg hp hb
    rcases hg.last with h1|h1
    · refine ⟨(dropLast L D,true),Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩,?_⟩
      exact Or.inl ⟨hg.rev,h1,rfl⟩
    · refine ⟨(dropLast L D,false),Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩,?_⟩
      exact Or.inl ⟨hg,h1,rfl⟩

lemma sends_unique {t : Profile × Bool} (h : Sends L D t) (f : Sends L E t) : D = E := by
  unfold Sends at h f
  split at h <;> rename_i he
  · rw [if_pos he] at f
    exact congrArg Prod.swap (route_unique h f)
  · rw [if_neg he] at f
    exact route_unique h f

theorem interior_bound (L : ℕ) : (inside L).card ≤ 2 * (both (L+1)).card := by
  have he : ((both (L+1)) ×ˢ (Finset.univ : Finset Bool)).card =
      2 * (both (L+1)).card := by simp [Nat.mul_comm]
  rw [← he]
  let g : Profile → Profile × Bool :=
    fun D => if h : D ∈ inside L then (sends_exists h).choose else (D,false)
  have hg (D : Profile) (h : D ∈ inside L) :
      g D ∈ (both (L+1) ×ˢ (Finset.univ : Finset Bool)) ∧ Sends L D (g D) := by
    rw [show g D = (sends_exists h).choose by simp [g,h]]
    exact (sends_exists h).choose_spec
  apply Finset.card_le_card_of_injOn g
  · exact fun D hd => (hg D hd).1
  · intro D hd E he hde
    apply sends_unique (hg D hd).2
    rw [hde]
    exact (hg E he).2

def room (L : ℕ) := 2 * (both (L+1)).card - (inside L).card

theorem fresh_iff : OMA.R_oeis_a343419_R2.H2 ↔ ∀ L, 14 ≤ L → (fresh L).card ≤ room L := by
  rw [bridge]
  have key (L : ℕ) : (both (L+2)).card ≤ 2 * (both (L+1)).card ↔
      (fresh L).card ≤ room L := by
    have hd : (fresh L).card + (inside L).card = (both (L+2)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have := interior_bound L
    unfold room
    omega
  constructor
  · intro h L hl
    exact (key L).mp (h _ (by omega : 16 ≤ L+2))
  · intro h n hn
    have hf := (key (n-2)).mpr (h _ (by omega))
    rwa [show n-2+2 = n by omega,show n-2+1 = n-1 by omega] at hf

end
end GapOrder.Turn

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L b s p i j : ℕ} {D E T : Profile} {l : Bool}

lemma minimum_preserved {X Y : Set ℕ} (_hne : X.Nonempty)
    (h : sInf X ∈ Y) (k : ∀ d ∈ Y, ∃ e ∈ X, e ≤ d) : sInf Y = sInf X := by
  have hy : Y.Nonempty := ⟨_,h⟩
  obtain ⟨e,he,hl⟩ := k _ (Nat.sInf_mem hy)
  exact le_antisymm (Nat.sInf_le h) (le_trans (Nat.sInf_le he) hl)

lemma Mark.minima (h : Mark L D p s i j l) :
    sInf (patch L i j l D).1 = sInf D.1 ∧ sInf (patch L i j l D).2 = sInf D.2 := by
  have hp := h.lt
  have hs := h.lim
  have hl := Nat.sInf_le h.x
  have hr := Nat.sInf_le h.y
  constructor
  · apply minimum_preserved ⟨_,h.x⟩
    · exact (px (by omega : sInf D.1 < L)).mpr (Or.inl (Nat.sInf_mem ⟨_,h.x⟩))
    · rintro d (⟨_,hd|⟨he,ha⟩⟩|⟨hd,_⟩)
      · exact ⟨d,hd,le_rfl⟩
      · refine ⟨s,h.x,?_⟩
        rcases h.sh with ⟨_,h1,_,h2⟩|⟨h1,_⟩
        · rcases ha with ha|⟨ha,_⟩ <;> omega
        · subst l; contradiction
      · exact ⟨s,h.x,by omega⟩
  · apply minimum_preserved ⟨_,h.y⟩
    · exact (py (by omega : sInf D.2 < L)).mpr (Or.inl (Nat.sInf_mem ⟨_,h.y⟩))
    · rintro d (⟨_,hd|⟨he,ha⟩⟩|⟨hd,_⟩)
      · exact ⟨d,hd,le_rfl⟩
      · refine ⟨p,h.y,?_⟩
        rcases h.sh with ⟨h1,_⟩|⟨_,h1,_,h2⟩
        · subst l; contradiction
        · rcases ha with ha|⟨ha,_⟩ <;> omega
      · exact ⟨p,h.y,by omega⟩

lemma Route.minima (h : Route L D T) (hp : Present L D) :
    sInf T.1 = sInf D.1 ∧ sInf T.2 = sInf D.2 := by
  rcases h with ⟨_,_,rfl⟩|⟨p,s,i,j,l,h,rfl⟩
  · obtain ⟨⟨x,hx,hxl⟩,y,hy,hyl⟩ := hp
    constructor
    · exact minimum_preserved ⟨x,hx⟩ ⟨le_trans (Nat.sInf_le hx) hxl,Nat.sInf_mem ⟨x,hx⟩⟩
        (fun d hd => ⟨d,hd.2,le_rfl⟩)
    · exact minimum_preserved ⟨y,hy⟩ ⟨le_trans (Nat.sInf_le hy) hyl,Nat.sInf_mem ⟨y,hy⟩⟩
        (fun d hd => ⟨d,hd.2,le_rfl⟩)
  · exact h.minima

lemma Sends.minima {t : Profile × Bool} (h : Sends L D t) (hp : Present L D) :
    sInf t.1.1 = sInf D.1 ∧ sInf t.1.2 = sInf D.2 := by
  unfold Sends at h
  split at h
  · exact (h.minima hp.rev).symm
  · exact h.minima hp

theorem restricted_bound (L : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    ((inside L).filter fun D => P (sInf D.1) (sInf D.2)).card ≤
      2 * ((both (L+1)).filter fun D => P (sInf D.1) (sInf D.2)).card := by
  let Q := fun D : Profile => P (sInf D.1) (sInf D.2)
  let target := ((both (L+1)).filter Q) ×ˢ (Finset.univ : Finset Bool)
  have ht : target.card = 2 * ((both (L+1)).filter Q).card := by simp [target,Nat.mul_comm]
  change ((inside L).filter Q).card ≤ 2 * ((both (L+1)).filter Q).card
  rw [← ht]
  let g : Profile → Profile × Bool :=
    fun D => if h : D ∈ inside L then (sends_exists h).choose else (D,false)
  have hg (D : Profile) (h : D ∈ inside L) :
      g D ∈ (both (L+1) ×ˢ (Finset.univ : Finset Bool)) ∧ Sends L D (g D) := by
    rw [show g D = (sends_exists h).choose by simp [g,h]]
    exact (sends_exists h).choose_spec
  apply Finset.card_le_card_of_injOn g
  · intro D hd
    obtain ⟨hm,hq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hx,he⟩ := hg D hm
    have hs := he.minima (Finset.mem_filter.mp hm).2
    refine Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hx).1,?_⟩,Finset.mem_univ _⟩
    unfold Q
    rwa [hs.1,hs.2]
  · intro D hd E he hde
    apply sends_unique (hg D (Finset.mem_filter.mp hd).1).2
    rw [hde]
    exact (hg E (Finset.mem_filter.mp he).1).2

lemma layer_as_filter {n u : ℕ} (hu : u ≤ n) : layer n u =
    (both n).filter fun D => sInf D.2 < sInf D.1 ∧ sInf D.1 = n-u := by
  ext D
  unfold layer normed
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
  unfold offset
  constructor
  · rintro ⟨⟨hm,hlt⟩,he⟩
    have hs := offset_bounds (D := D) (n := n) (Finset.mem_filter.mpr ⟨hm,hlt⟩)
    unfold offset at hs
    exact ⟨hm,hlt,by omega⟩
  · rintro ⟨hm,hlt,he⟩
    exact ⟨⟨hm,hlt⟩,by omega⟩

theorem layer_bound (n u : ℕ) (hu : 2 ≤ u) (hn : u ≤ n) :
    F n u ≤ 2 * F (n-1) (u-1) := by
  let P := fun x y : ℕ => y < x ∧ x = n-u
  have h := restricted_bound (n-2) P
  have h1 : ((inside (n-2)).filter fun D => P (sInf D.1) (sInf D.2)) = layer n u := by
    rw [layer_as_filter hn,inside,show n-2+2 = n by omega]
    ext D
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    unfold P
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hm,hlt,he⟩
      obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hm
      exact ⟨⟨hm,⟨_,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr ha),by omega⟩,
        ⟨_,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr hb),by omega⟩⟩,hlt,he⟩
  rw [h1,show n-2+1 = n-1 by omega] at h
  unfold F
  rw [layer_as_filter (by omega : u-1 ≤ n-1),show n-1-(u-1) = n-u by omega]
  exact h

end
end GapOrder.Turn

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L n u : ℕ} {D : Profile}

-- Nonempty positive parts of numerical semigroups below a prescribed
-- Frobenius number g. In particular g cannot be a sum of two entries.
def ends (g : ℕ) : Finset (Set ℕ) :=
  (pool g).filter fun S => S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x+y ≤ g → x+y ∈ S

lemma pool_bound {g : ℕ} {S : Set ℕ} (h : S ∈ pool g) {a : ℕ} (ha : a ∈ S) :
    0 < a ∧ a < g := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_Ico.mp (Finset.mem_powerset.mp hs ha)

lemma first_character {g : ℕ} : D ∈ layer (g+1) 1 ↔ D.1 = {g} ∧ D.2 ∈ ends g := by
  rw [layer_arithmetic,Nat.add_sub_cancel]
  constructor
  · rintro ⟨_,h⟩
    have hl : ∀ a ∈ D.2, 0 < a ∧ a < g := by
      intro a ha
      have := h.rise a ha
      have hne : a ≠ g := fun e => h.rules.disj _ h.first (e ▸ ha)
      omega
    obtain ⟨a,ha,_⟩ := h.earlier
    refine ⟨?_,Finset.mem_filter.mpr ⟨mem_pool hl,⟨a,ha⟩,fun x hx y hy he =>
      h.add _ hx _ hy (by omega)⟩⟩
    ext d
    rw [Set.mem_singleton_iff]
    exact ⟨fun hd => by have := h.fall d hd; omega,fun he => he.symm ▸ h.first⟩
  · rintro ⟨hf,hh⟩
    obtain ⟨hp,⟨a,ha⟩,hadd⟩ := Finset.mem_filter.mp hh
    have fg : g ∈ D.1 := by rw [hf]; exact Set.mem_singleton _
    have eq : ∀ d ∈ D.1, d = g := fun d hd => by simpa [hf] using hd
    refine ⟨by omega,⟨by simp [hf],?_,?_,?_⟩,fg,⟨a,ha,(pool_bound hp ha).2⟩,?_,?_,?_⟩
    · intro d hd he
      have := eq d hd
      have := pool_bound hp he
      omega
    · intro x hx y hy z hz h1 h2 ht
      have := eq x hx
      have := eq y hy
      omega
    · intro x hx y hy z hz h1 h2 ht
      have := eq z hz
      have := pool_bound hp hx
      omega
    · intro d hd
      have := eq d hd
      omega
    · intro d hd
      have := pool_bound hp hd
      omega
    · intro x hx y hy he
      exact hadd _ hx _ hy (by omega)

theorem first_count (g : ℕ) : F (g+1) 1 = (ends g).card := by
  unfold F
  refine Finset.card_bij' (fun D _ => D.2) (fun S _ => ({g},S)) ?_ ?_ ?_ ?_
  · exact fun D hd => (first_character.mp hd).2
  · exact fun S hs => first_character.mpr ⟨rfl,hs⟩
  · intro D hd
    exact Prod.ext (first_character.mp hd).1.symm rfl
  · intro S hs; rfl

lemma layer_zero (n : ℕ) : F n 0 = 0 := by
  unfold F
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro D hd
  obtain ⟨h,he⟩ := Finset.mem_filter.mp hd
  have := offset_bounds h
  omega

def saving (n u : ℕ) := 2 * F (n-1) (u-1) - F n u

lemma saving_add (hu : 2 ≤ u) (hn : u ≤ n) :
    F n u + saving n u = 2 * F (n-1) (u-1) := by
  have := layer_bound n u hu hn
  unfold saving
  omega

lemma account (L : ℕ) : (normed (L+2)).card +
    (∑ i ∈ Finset.range L, saving (L+2) (i+2)) =
    (ends (L+1)).card + 2 * (normed (L+1)).card := by
  rw [← sum_F,← sum_F]
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (n := L) (f := fun i => F (L+2) (i+1)),
    Finset.sum_range_succ' (n := L) (f := F (L+1))]
  rw [layer_zero,layer_zero,add_zero,add_zero,first_count (L+1)]
  rw [add_comm (∑ i ∈ Finset.range L, F (L+2) (i+1+1)),add_assoc,← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  exact saving_add (by omega : 2 ≤ i+2) (by omega : i+2 ≤ L+2)

theorem savings_iff : OMA.R_oeis_a343419_R2.H2 ↔
    ∀ L, 14 ≤ L → (ends (L+1)).card ≤ ∑ i ∈ Finset.range L, saving (L+2) (i+2) := by
  rw [bridge]
  constructor
  · intro h L hl
    have ht := h (L+2) (by omega)
    rw [show L+2-1 = L+1 by omega,card_both,card_both] at ht
    have := account L
    omega
  · intro h n hn
    have ht := h (n-2) (by omega)
    have he := account (n-2)
    rw [show n-2+2 = n by omega,show n-2+1 = n-1 by omega] at ht he
    rw [card_both,card_both]
    omega

theorem sufficient_head (K : ℕ)
    (h : ∀ L, 14 ≤ L → (ends (L+1)).card ≤
      ∑ i ∈ Finset.range (min K L), saving (L+2) (i+2)) :
    OMA.R_oeis_a343419_R2.H2 := by
  apply savings_iff.mpr
  intro L hl
  exact le_trans (h L hl) (Finset.sum_le_sum_of_subset
    (Finset.range_mono (min_le_right _ _)))

end
end GapOrder.Turn

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L g : ℕ} {S : Set ℕ} {D : Profile}

def absent (g : ℕ) := (ends g).filter fun S => g-1 ∉ S
def adjacent (g : ℕ) := (ends g).filter fun S => g-1 ∈ S

lemma partition (g : ℕ) : (adjacent g).card + (absent g).card = (ends g).card :=
  Finset.card_filter_add_card_filter_not (fun S => g-1 ∈ S)

lemma mem_absent : S ∈ absent (L+1) ↔ S ∈ ends (L+1) ∧ L ∉ S := by
  simp [absent]

lemma ends_bounds (h : S ∈ ends g) {x : ℕ} (hx : x ∈ S) : 0 < x ∧ x < g :=
  pool_bound (Finset.mem_filter.mp h).1 hx

lemma absent_bounds (h : S ∈ absent (L+1)) {x : ℕ} (hx : x ∈ S) : 0 < x ∧ x < L := by
  obtain ⟨he,hn⟩ := mem_absent.mp h
  have := ends_bounds he hx
  have : x ≠ L := fun he => hn (he ▸ hx)
  omega

lemma absent_sub (L : ℕ) : absent (L+1) ⊆ ends L := by
  intro S h
  obtain ⟨_,hne,ha⟩ := Finset.mem_filter.mp (mem_absent.mp h).1
  exact Finset.mem_filter.mpr ⟨mem_pool fun _ => absent_bounds h,hne,
    fun x hx y hy ht => ha _ hx _ hy (by omega)⟩

def leftWord (L : ℕ) (S : Set ℕ) : Profile := ({L,L+1}, S)
def rightWord (L : ℕ) (S : Set ℕ) : Profile := ({L}, insert (L+1) S)

lemma left_valid (h : S ∈ absent (L+1)) : leftWord L S ∈ layer (L+2) 2 := by
  rw [layer_arithmetic,Nat.add_sub_cancel]
  obtain ⟨_,⟨a,ha⟩,hadd⟩ := Finset.mem_filter.mp (mem_absent.mp h).1
  have he (x : ℕ) (hx : x ∈ (leftWord L S).1) : x = L ∨ x = L+1 := hx
  refine ⟨by omega,⟨Or.inl (Or.inr rfl),?_,?_,?_⟩,Or.inl rfl,⟨a,ha,(absent_bounds h ha).2⟩,
    ?_,?_,?_⟩
  · intro x hx hy
    have := he x hx
    have := absent_bounds h hy
    omega
  · intro x hx y hy z hz hz1 hz2 ht
    have := he x hx
    have := he y hy
    exact Or.inr (show x+(y-z) = L+1 by omega)
  · intro x hx y hy z hz hz1 hz2 ht
    have := he z hz
    have := absent_bounds h hx
    omega
  · intro x hx
    have := he x hx
    omega
  · intro x hx
    have := absent_bounds h hx
    omega
  · exact fun x hx y hy ht => hadd _ hx _ hy (by omega)

lemma right_valid (h : S ∈ absent L) : rightWord L S ∈ layer (L+2) 2 := by
  rw [layer_arithmetic,Nat.add_sub_cancel]
  obtain ⟨h0,hn⟩ := Finset.mem_filter.mp h
  obtain ⟨_,⟨a,ha⟩,hadd⟩ := Finset.mem_filter.mp h0
  have he (x : ℕ) (hx : x ∈ (rightWord L S).1) : x = L := hx
  have hr (x : ℕ) (hx : x ∈ (rightWord L S).2) : x = L+1 ∨ (0 < x ∧ x < L-1) := by
    rcases hx with e|hx
    · exact Or.inl e
    have := ends_bounds h0 hx
    have hne : x ≠ L-1 := fun he => hn (he ▸ hx)
    right
    omega
  refine ⟨by omega,⟨Or.inr (Or.inl rfl),?_,?_,?_⟩,rfl,⟨a,Or.inr ha,(ends_bounds h0 ha).2⟩,
    ?_,?_,?_⟩
  · intro x hx hy
    have := he x hx
    have := hr x hy
    omega
  · intro x hx y hy z hz hz1 hz2 ht
    have := he x hx
    have := he y hy
    have := hr z hz
    omega
  · intro x hx y hy z hz hz1 hz2 ht
    have := he z hz
    have := hr x hx
    have := hr y hy
    omega
  · intro x hx
    have := he x hx
    omega
  · intro x hx
    have := hr x hx
    omega
  · intro x hx y hy ht
    have := hr x hx
    have := hr y hy
    by_cases heq : x+y = L+1
    · exact Or.inl heq
    have hx' : x ∈ S := Or.resolve_left hx (by omega)
    have hy' : y ∈ S := Or.resolve_left hy (by omega)
    exact Or.inr (hadd _ hx' _ hy' (by omega))

end
end GapOrder.Turn

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L : ℕ} {S : Set ℕ} {D : Profile}

lemma second_cases (hd : D ∈ layer (L+2) 2) :
    (∃ S ∈ absent (L+1), leftWord L S = D) ∨ (∃ S ∈ absent L, rightWord L S = D) := by
  rw [layer_arithmetic,Nat.add_sub_cancel] at hd
  obtain ⟨_,h⟩ := hd
  have hd' : L ∉ D.2 := h.rules.disj _ h.first
  have he (x : ℕ) (hx : x ∈ D.1) : x = L ∨ x = L+1 := by have := h.fall x hx; omega
  have hh (x : ℕ) (hx : x ∈ D.2) : 0 < x ∧ (x < L ∨ x = L+1) := by
    have := h.rise x hx
    have : x ≠ L := fun e => hd' (e ▸ hx)
    omega
  obtain ⟨a,ha,ha'⟩ := h.earlier
  rcases h.rules.last with hf|hr
  · change L+1 ∈ D.1 at hf
    have hl (x : ℕ) (hx : x ∈ D.2) : 0 < x ∧ x < L+1 := by
      have := hh x hx
      have : x ≠ L+1 := fun e => h.rules.disj _ hf (e ▸ hx)
      omega
    refine Or.inl ⟨D.2,mem_absent.mpr ⟨Finset.mem_filter.mpr ⟨mem_pool hl,⟨a,ha⟩,
      fun x hx y hy ht => h.add x hx y hy (by omega)⟩,hd'⟩,Prod.ext ?_ rfl⟩
    ext x
    exact ⟨by rintro (rfl|rfl); exact h.first; exact hf,he x⟩
  · change L+1 ∈ D.2 at hr
    let S := {x | x ∈ D.2 ∧ x < L}
    have hl (x : ℕ) (hx : x ∈ S) : 0 < x ∧ x < L := ⟨(hh _ hx.1).1,hx.2⟩
    refine Or.inr ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_pool hl,⟨a,ha,ha'⟩,?_⟩,?_⟩,Prod.ext ?_ ?_⟩
    · intro x hx y hy ht
      have hm := h.add _ hx.1 _ hy.1 (by omega : x+y < L+2)
      have : x+y ≠ L := fun e => hd' (e ▸ hm)
      exact ⟨hm,by omega⟩
    · intro hs
      have he' := hl _ hs
      have hu := h.rules.fall _ h.first _ h.first _ hs.1 hs.2 hs.2 (by omega)
      exact h.rules.disj _ hu (by rwa [show L+(L-(L-1)) = L+1 by omega])
    · ext x
      rw [show (rightWord L S).1 = {L} by rfl,Set.mem_singleton_iff]
      exact ⟨fun e => e.symm ▸ h.first,fun hx =>
        (he x hx).resolve_right fun e => h.rules.disj _ hx (e.symm ▸ hr)⟩
    · ext x
      change x = L+1 ∨ (x ∈ D.2 ∧ x < L) ↔ x ∈ D.2
      exact ⟨by rintro (rfl|hx); exact hr; exact hx.1,fun hx =>
        (hh x hx).2.symm.imp_right fun ha => ⟨hx,ha⟩⟩

theorem second_count (L : ℕ) :
    F (L+2) 2 = (absent (L+1)).card + (absent L).card := by
  have he : layer (L+2) 2 =
      (absent (L+1)).image (leftWord L) ∪ (absent L).image (rightWord L) := by
    ext D
    rw [Finset.mem_union,Finset.mem_image,Finset.mem_image]
    refine ⟨second_cases,?_⟩
    rintro (⟨S,hs,rfl⟩|⟨S,hs,rfl⟩)
    · exact left_valid hs
    · exact right_valid hs
  have hd : Disjoint ((absent (L+1)).image (leftWord L)) ((absent L).image (rightWord L)) := by
    apply Finset.disjoint_left.mpr
    intro D h1 h2
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨T,_,he⟩ := Finset.mem_image.mp h2
    have hm : L+1 ∈ (rightWord L T).1 := he.symm ▸ (show L+1 ∈ (leftWord L S).1 from Or.inr rfl)
    exact Nat.succ_ne_self _ hm
  have hl : Set.InjOn (leftWord L) (absent (L+1) : Set (Set ℕ)) :=
    fun _ _ _ _ h => congrArg Prod.snd h
  have hr : Set.InjOn (rightWord L) (absent L : Set (Set ℕ)) := by
    intro S hs T ht h
    have eq := congrArg Prod.snd h
    have lt1 : L+1 ∉ S := fun hm => by
      have := ends_bounds (Finset.mem_filter.mp hs).1 hm
      omega
    have lt2 : L+1 ∉ T := fun hm => by
      have := ends_bounds (Finset.mem_filter.mp ht).1 hm
      omega
    ext x
    by_cases heq : x = L+1
    · subst x; exact iff_of_false lt1 lt2
    simpa [rightWord,heq] using Set.ext_iff.mp eq x
  unfold F
  rw [he,Finset.card_union_of_disjoint hd,Finset.card_image_of_injOn hl,
    Finset.card_image_of_injOn hr]

def forced (L : ℕ) := ends L \ absent (L+1)

theorem second_saving (L : ℕ) :
    saving (L+2) 2 = (forced L).card + (adjacent L).card := by
  have hs := saving_add (n := L+2) (u := 2) le_rfl (by omega)
  rw [second_count,show L+2-1 = L+1 by omega,show 2-1 = 1 by rfl,first_count] at hs
  have hp := partition L
  have ht : (forced L).card + (absent (L+1)).card = (ends L).card :=
    Finset.card_sdiff_add_card_eq_card (absent_sub L)
  omega

end
end GapOrder.Turn

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L g d : ℕ} {S T : Set ℕ}

lemma avoids (h : S ∈ ends g) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) : x+y ≠ g := by
  intro e
  have ht := (Finset.mem_filter.mp h).2.2 x hx y hy e.le
  have := ends_bounds h ht
  omega

def paired (L : ℕ) := (absent (L+1)).filter fun S => sInf S + sInf S < L+1
def high (L : ℕ) := absent (L+1) \ paired L
def partner (L : ℕ) (S : Set ℕ) := insert (L+1-sInf S) S

lemma paired_info (h : S ∈ paired L) : S ∈ absent (L+1) ∧ sInf S ∈ S ∧
    sInf S + sInf S < L+1 ∧ L+1-sInf S ∉ S ∧ 1 < sInf S := by
  obtain ⟨hs,hl⟩ := Finset.mem_filter.mp h
  have he := absent_sub L hs
  have hm := Nat.sInf_mem (Finset.mem_filter.mp he).2.1
  have hb := ends_bounds he hm
  refine ⟨hs,hm,hl,fun hd => avoids (mem_absent.mp hs).1 hm hd (by omega),?_⟩
  by_contra! hh
  have hall (x : ℕ) (hx : 0 < x) (hx' : x ≤ L) : x ∈ S := by
    induction x with
    | zero => omega
    | succ x ih =>
      by_cases hx0 : x = 0
      · rwa [show x+1 = sInf S by omega]
      rw [show x+1 = x+sInf S by omega]
      exact (Finset.mem_filter.mp he).2.2 _ (ih (by omega) (by omega)) _ hm (by omega)
  exact (mem_absent.mp hs).2 (hall _ (by omega) le_rfl)

lemma partner_min (h : S ∈ paired L) : sInf (partner L S) = sInf S := by
  obtain ⟨_,hm,hlt,_⟩ := paired_info h
  refine minimum_preserved ⟨_,hm⟩ (Or.inr hm) ?_
  rintro d (hd|hd)
  · exact ⟨_,hm,by omega⟩
  · exact ⟨d,hd,le_rfl⟩

lemma partner_forced (h : S ∈ paired L) : partner L S ∈ forced L := by
  obtain ⟨hs,hm,hlt,_,h1⟩ := paired_info h
  have he := absent_sub L hs
  have hbd : ∀ x ∈ partner L S, 0 < x ∧ x < L := by
    rintro x (hx|hx)
    · omega
    · exact ends_bounds he hx
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
    ⟨mem_pool hbd,⟨_,Or.inr hm⟩,?_⟩,?_⟩
  · rintro x (hx|hx) y (hy|hy) ht
    · omega
    · have := Nat.sInf_le hy
      omega
    · have := Nat.sInf_le hx
      omega
    · exact Or.inr ((Finset.mem_filter.mp he).2.2 _ hx _ hy ht)
  · intro ht
    exact avoids (mem_absent.mp ht).1 (Or.inr hm)
      (show L+1-sInf S ∈ partner L S from Or.inl rfl) (by omega)

lemma partner_inj {S T : Set ℕ} (h : S ∈ paired L) (k : T ∈ paired L)
    (e : partner L S = partner L T) : S = T := by
  have he := partner_min h
  rw [e,partner_min k] at he
  have hn := (paired_info h).2.2.2.1
  have hn' := (paired_info k).2.2.2.1
  ext x
  by_cases hx : x = L+1-sInf S
  · subst x; rw [he] at hn'; exact iff_of_false hn hn'
  simpa [partner,he,hx] using Set.ext_iff.mp e x

theorem paired_le (L : ℕ) : (paired L).card ≤ (forced L).card :=
  Finset.card_le_card_of_injOn (partner L) (fun _ => partner_forced)
    fun _ hx _ hy => partner_inj hx hy

end
end GapOrder.Turn

namespace GapOrder.Turn
open scoped Classical
noncomputable section
variable {L k : ℕ} {S T : Set ℕ}

lemma mem_high : S ∈ high L ↔ S.Nonempty ∧ ∀ x ∈ S, (L+1)/2 < x ∧ x < L := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp h
    have he := (mem_absent.mp ha).1
    have hn := (Finset.mem_filter.mp he).2.1
    have hm := Nat.sInf_mem hn
    have hlt : ¬ sInf S+sInf S < L+1 := fun e => hb (Finset.mem_filter.mpr ⟨ha,e⟩)
    have hne := avoids he hm hm
    refine ⟨hn,fun x hx => ⟨?_,(absent_bounds ha hx).2⟩⟩
    have := Nat.sInf_le hx
    omega
  · rintro ⟨hn,ht⟩
    refine Finset.mem_sdiff.mpr ⟨mem_absent.mpr ⟨Finset.mem_filter.mpr ⟨mem_pool ?_,hn,?_⟩,
      fun he => (lt_irrefl _ (ht _ he).2)⟩,?_⟩
    · intro x hx
      have := ht x hx
      omega
    · intro x hx y hy h
      have := ht x hx
      have := ht y hy
      omega
    · intro h
      have := (Finset.mem_filter.mp h).2
      have := ht _ (Nat.sInf_mem hn)
      omega

theorem high_count (L : ℕ) : (high L).card + 1 = 2 ^ (L-((L+1)/2+1)) := by
  let I := Finset.Ico ((L+1)/2+1) L
  let U := I.powerset.erase ∅
  have eq : U.image (fun s : Finset ℕ => (s : Set ℕ)) = high L := by
    ext S
    rw [Finset.mem_image,mem_high]
    constructor
    · rintro ⟨T,hT,rfl⟩
      obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hT
      refine ⟨Finset.nonempty_iff_ne_empty.mpr hne,fun x hx => ?_⟩
      have := Finset.mem_Ico.mp (Finset.mem_powerset.mp ht hx)
      omega
    · rintro ⟨⟨a,ha⟩,ht⟩
      let T := I.filter fun x => x ∈ S
      have hm (x : ℕ) (hx : x ∈ S) : x ∈ T := by
        have := ht x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),hx⟩
      refine ⟨T,Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨a,hm a ha⟩,
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩,?_⟩
      ext x
      exact ⟨fun hx => (Finset.mem_filter.mp hx).2,hm x⟩
  rw [← eq,Finset.card_image_of_injective _ Finset.coe_injective]
  have hne : (∅ : Finset ℕ) ∈ I.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [show U.card + 1 = I.powerset.card from Finset.card_erase_add_one hne,
    Finset.card_powerset,Nat.card_Ico]

def middle (k : ℕ) (S : Set ℕ) := insert k S

lemma middle_info (h : S ∈ high L) (he : k+k = L+1) (hk : 2 ≤ k) :
    middle k S ∈ forced L ∧ sInf (middle k S) = k ∧ k ∉ S := by
  have hh := (mem_high.mp h).2
  have bd (x : ℕ) (hx : x ∈ middle k S) : k ≤ x ∧ x < L := by
    rcases hx with e|hx
    · omega
    · have := hh _ hx
      omega
  have hm : k ∈ middle k S := Or.inl rfl
  have hn : (middle k S).Nonempty := ⟨k,hm⟩
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_pool ?_,hn,?_⟩,?_⟩,
    le_antisymm (Nat.sInf_le hm) (bd _ (Nat.sInf_mem hn)).1,?_⟩
  · intro x hx
    have := bd x hx
    omega
  · intro x hx y hy ht
    have := bd _ hx
    have := bd _ hy
    omega
  · intro ha
    exact avoids (mem_absent.mp ha).1 hm hm he
  · intro hx
    have := hh k hx
    omega

theorem even_absent_le (he : k+k = L+1) (hk : 2 ≤ k) :
    (absent (L+1)).card ≤ (forced L).card := by
  let f := fun S : Set ℕ => if S ∈ paired L then partner L S else middle k S
  have info (S : Set ℕ) (hs : S ∈ absent (L+1)) :
      f S ∈ forced L ∧ ((S ∈ paired L ∧ f S = partner L S ∧ sInf (f S) < k) ∨
        (f S = middle k S ∧ sInf (f S) = k ∧ k ∉ S)) := by
    unfold f
    split
    · rename_i h
      have hh := (paired_info h).2.2.1
      rw [partner_min h]
      exact ⟨partner_forced h,Or.inl ⟨h,rfl,by omega⟩⟩
    · rename_i h
      obtain ⟨ha,hb,hc⟩ := middle_info (Finset.mem_sdiff.mpr ⟨hs,h⟩) he hk
      exact ⟨ha,Or.inr ⟨rfl,hb,hc⟩⟩
  apply Finset.card_le_card_of_injOn f
  · exact fun S hs => (info S hs).1
  · intro S hs T ht eq
    have hmin := congrArg sInf eq
    rcases (info S hs).2 with ⟨a,b,c⟩|⟨a,b,c⟩ <;>
      rcases (info T ht).2 with ⟨d,e,i⟩|⟨d,e,i⟩
    · rw [b,e] at eq
      exact partner_inj a d eq
    · omega
    · omega
    · rw [a,d] at eq
      ext x
      by_cases h : x = k
      · subst x; exact iff_of_false c i
      simpa [middle,h] using Set.ext_iff.mp eq x

end
end GapOrder.Turn

namespace GapOrder.Eval

-- k is the number of distances not yet assigned. p and q are the
-- reversed prefix masks with zero included. x and y store steps,
-- f and g store forced positions relative to the next distance.
def walk : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, last, _, _, x, y, _, _ => if last && x != 0 && y != 0 then 1 else 0
  | k+1, _, p, q, x, y, f, g =>
    (if f.testBit 0 || g.testBit 0 then 0 else
      walk k false (p <<< 1) (q <<< 1) x y (f >>> 1) (g >>> 1)) +
    (if g.testBit 0 then 0 else
      walk k true ((p <<< 1) ||| 2) (q <<< 1) (x ||| q) y ((f ||| (x ||| q)) >>> 1) (g >>> 1)) +
    (if f.testBit 0 then 0 else
      walk k true (p <<< 1) ((q <<< 1) ||| 2) x (y ||| p) (f >>> 1) ((g ||| (y ||| p)) >>> 1))

def total (n : ℕ) := walk (n-1) false 2 2 0 0 0 0

end GapOrder.Eval
namespace GapOrder.Eval
open Turn
open scoped Classical
variable {A B : Set ℕ} {t i p q r f : ℕ} {a b : Bool}

def Bound (t : ℕ) (A : Set ℕ) := ∀ u ∈ A, 0 < u ∧ u ≤ t
def Index (t : ℕ) (A : Set ℕ) (p : ℕ) :=
  ∀ i, p.testBit i = true ↔ ∃ z, (z = 0 ∨ z ∈ A) ∧ i+z = t+1
def Step (A B : Set ℕ) (i : ℕ) :=
  ∃ u ∈ A, ∃ z, (z = 0 ∨ z ∈ B) ∧ z < u ∧ i+z = u
def Force (A B : Set ℕ) (i : ℕ) :=
  ∃ u ∈ A, ∃ v ∈ A, ∃ z, (z = 0 ∨ z ∈ B) ∧ z < u ∧ z < v ∧ u+(v-z) = i
def Steps (A B : Set ℕ) (r : ℕ) := ∀ i, r.testBit i = true ↔ Step A B i
def Pending (t : ℕ) (A B : Set ℕ) (f : ℕ) :=
  ∀ i, f.testBit i = true ↔ Force A B (t+1+i)

def put (t : ℕ) (A : Set ℕ) (a : Bool) := {u | u ∈ A ∨ (a = true ∧ u = t+1)}
def push (p : ℕ) (a : Bool) := if a then (p <<< 1) ||| 2 else p <<< 1
def update (x q : ℕ) (a : Bool) := if a then x ||| q else x
def advance (f x q : ℕ) (a : Bool) := (update f (x ||| q) a) >>> 1

lemma two_bit (i : ℕ) : (2 : ℕ).testBit i = true ↔ i = 1 := by
  rw [show 2 = (2 : ℕ)^1 by rfl,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]

lemma push_bit (p i : ℕ) (a : Bool) :
    (push p a).testBit i = true ↔
      (1 ≤ i ∧ p.testBit (i-1) = true) ∨ (a = true ∧ i = 1) := by
  cases a <;> simp only [push,Bool.false_eq_true,if_false,if_true,Nat.testBit_or,
    Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,two_bit] <;> simp

lemma update_bit (x q i : ℕ) (a : Bool) : (update x q a).testBit i = true ↔
    x.testBit i = true ∨ (a = true ∧ q.testBit i = true) := by
  cases a <;> simp [update]

lemma put_bound (h : Bound t A) : Bound (t+1) (put t A a) := by
  rintro u (hu|⟨_,hu⟩)
  · have := h _ hu
    omega
  · omega

lemma put_index (h : Bound t A) (hp : Index t A p) : Index (t+1) (put t A a) (push p a) := by
  intro i
  rw [push_bit,hp]
  constructor
  · rintro (⟨hi,z,hz,he⟩|⟨ha,he⟩)
    · exact ⟨z,hz.imp_right Or.inl,by omega⟩
    · exact ⟨t+1,Or.inr (Or.inr ⟨ha,rfl⟩),by omega⟩
  · rintro ⟨z,hz|hz|⟨ha,hz⟩,he⟩
    · exact Or.inl ⟨by omega,_,Or.inl hz,by omega⟩
    · have := h z hz
      exact Or.inl ⟨by omega,_,Or.inr hz,by omega⟩
    · exact Or.inr ⟨ha,by omega⟩

lemma put_steps (h : Bound t A) (k : Bound t B) (hq : Index t B q) (hr : Steps A B r) :
    Steps (put t A a) (put t B b) (update r q a) := by
  intro i
  rw [update_bit,hr,hq]
  constructor
  · rintro (⟨u,hu,z,hz,ht,he⟩|⟨ha,z,hz,he⟩)
    · exact ⟨_,Or.inl hu,z,hz.imp_right Or.inl,ht,he⟩
    · refine ⟨_,Or.inr ⟨ha,rfl⟩,z,hz.imp_right Or.inl,?_,he⟩
      rcases hz with rfl|hz
      · omega
      · have := k _ hz
        omega
  · rintro ⟨u,hu,z,hz,ht,he⟩
    have hu' := put_bound (a := a) h u hu
    have hz' : z = 0 ∨ z ∈ B := by
      rcases hz with hz|hz|⟨_,hz⟩
      · exact Or.inl hz
      · exact Or.inr hz
      · omega
    rcases hu with hu|⟨ha,rfl⟩
    · exact Or.inl ⟨_,hu,z,hz',ht,he⟩
    · exact Or.inr ⟨ha,z,hz',he⟩

lemma steps_nonzero (h : Bound t A) (hr : Steps A B r) :
    r ≠ 0 ↔ A.Nonempty := by
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hn
    obtain ⟨u,hu,_⟩ := (hr i).mp hi
    exact ⟨u,hu⟩
  · rintro ⟨u,hu⟩ rfl
    have := (hr u).mpr ⟨u,hu,0,Or.inl rfl,(h u hu).1,rfl⟩
    simp at this

end GapOrder.Eval

namespace GapOrder.Eval
open Turn
open scoped Classical
variable {A B : Set ℕ} {t i p q r f : ℕ} {a b : Bool}

lemma put_force (h : Bound t A) (k : Bound t B) :
    Force (put t A a) (put t B b) (t+1+i) ↔
    Force A B (t+1+i) ∨ (a = true ∧
      (Step A B i ∨ ∃ z, (z = 0 ∨ z ∈ B) ∧ i+z = t+1)) := by
  constructor
  · rintro ⟨u,hu,v,hv,z,hz,h1,h2,he⟩
    have hu' := put_bound (a := a) h u hu
    have hz' : z = 0 ∨ z ∈ B := by
      rcases hz with hz|hz|⟨_,hz⟩
      · exact Or.inl hz
      · exact Or.inr hz
      · omega
    rcases hu with hu|⟨ha,rfl⟩ <;> rcases hv with hv|⟨ha',rfl⟩
    · exact Or.inl ⟨u,hu,v,hv,z,hz',h1,h2,he⟩
    · exact Or.inr ⟨ha',Or.inl ⟨u,hu,z,hz',h1,by omega⟩⟩
    · exact Or.inr ⟨ha,Or.inl ⟨v,hv,z,hz',h2,by omega⟩⟩
    · exact Or.inr ⟨ha,Or.inr ⟨z,hz',by omega⟩⟩
  · rintro (⟨u,hu,v,hv,z,hz,h1,h2,he⟩|⟨ha,⟨u,hu,z,hz,h1,he⟩|⟨z,hz,he⟩⟩)
    · exact ⟨u,Or.inl hu,v,Or.inl hv,z,hz.imp_right Or.inl,h1,h2,he⟩
    · have := h _ hu
      exact ⟨u,Or.inl hu,t+1,Or.inr ⟨ha,rfl⟩,z,hz.imp_right Or.inl,h1,by omega,by omega⟩
    · have ht : z < t+1 := by
        rcases hz with rfl|hz
        · omega
        · have := k _ hz
          omega
      exact ⟨t+1,Or.inr ⟨ha,rfl⟩,t+1,Or.inr ⟨ha,rfl⟩,z,hz.imp_right Or.inl,ht,ht,by omega⟩

lemma put_pending (h : Bound t A) (k : Bound t B)
    (hq : Index t B q) (hr : Steps A B r) (hf : Pending t A B f) :
    Pending (t+1) (put t A a) (put t B b) (advance f r q a) := by
  intro i
  rw [advance,Nat.testBit_shiftRight,update_bit,hf,Nat.testBit_or,Bool.or_eq_true,hr,hq,
    Nat.add_assoc (t+1) 1 i,put_force h k]

lemma put_closed (hold : Closed t A B) (hf : Pending t A B f)
    (ha : f.testBit 0 = true → a = true) : Closed (t+1) (put t A a) (put t B b) := by
  intro u hu v hv z hz h1 h2 ht
  have hu' : u ∈ A := Or.resolve_right hu (by rintro ⟨_,he⟩; omega)
  have hv' : v ∈ A := Or.resolve_right hv (by rintro ⟨_,he⟩; omega)
  have hz' : z = 0 ∨ z ∈ B :=
    hz.imp_right fun hm => Or.resolve_right hm (by rintro ⟨_,he⟩; omega)
  rcases ht.eq_or_lt with he|he
  · exact Or.inr ⟨ha ((hf 0).mpr ⟨u,hu',v,hv',z,hz',h1,h2,he⟩),he⟩
  · exact Or.inl (hold u hu' v hv' z hz' h1 h2 (by omega))

end GapOrder.Eval

namespace GapOrder.Eval
open Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g : ℕ} {a b l : Bool} {D : Profile}

structure State (t : ℕ) (A B : Set ℕ) (l : Bool) (p q x y f g : ℕ) : Prop where
  da : Bound t A
  db : Bound t B
  ds : ∀ d ∈ A, d ∉ B
  cl : Closed t A B
  cr : Closed t B A
  last : l = true ↔ t ∈ A ∨ t ∈ B
  pa : Index t A p
  pb : Index t B q
  sa : Steps A B x
  sb : Steps B A y
  fa : Pending t A B f
  fb : Pending t B A g

lemma State.next (h : State t A B l p q x y f g) (hd : a = true → b ≠ true)
    (ha : f.testBit 0 = true → a = true) (hb : g.testBit 0 = true → b = true) :
    State (t+1) (put t A a) (put t B b) (a || b) (push p a) (push q b)
      (update x q a) (update y p b) (advance f x q a) (advance g y p b) := by
  refine ⟨put_bound h.da,put_bound h.db,?_,put_closed h.cl h.fa ha,put_closed h.cr h.fb hb,?_,
    put_index h.da h.pa,put_index h.db h.pb,put_steps h.da h.db h.pb h.sa,
    put_steps h.db h.da h.pa h.sb,put_pending h.da h.db h.pb h.sa h.fa,
    put_pending h.db h.da h.pa h.sb h.fb⟩
  · rintro d (hu|⟨he,hu⟩) (hv|⟨he',hv⟩)
    · exact h.ds _ hu hv
    · have := h.da _ hu
      omega
    · have := h.db _ hv
      omega
    · exact hd he he'
  · have he : t+1 ∉ A := fun hm => by have := h.da _ hm; omega
    have he' : t+1 ∉ B := fun hm => by have := h.db _ hm; omega
    simp [put,he,he']

lemma start : State 0 ∅ ∅ false 2 2 0 0 0 0 := by
  constructor <;> simp [Bound,Closed,Index,Steps,Step,Pending,Force,two_bit]

def Follow (t : ℕ) (A X : Set ℕ) := ∀ d ≤ t, d ∈ X ↔ d ∈ A
def tail (n t : ℕ) (A B : Set ℕ) :=
  (both (n+1)).filter fun D => Follow t A D.1 ∧ Follow t B D.2

lemma tail_mem : D ∈ tail n t A B ↔
    D ∈ both (n+1) ∧ Follow t A D.1 ∧ Follow t B D.2 := Finset.mem_filter

lemma follow_next {X : Set ℕ} (h : Bound t A) :
    Follow (t+1) (put t A a) X ↔ Follow t A X ∧ (t+1 ∈ X ↔ a = true) := by
  have he : t+1 ∉ A := fun hm => by have := h _ hm; omega
  constructor
  · intro e
    refine ⟨fun d hd => ?_,?_⟩
    · simpa [put,show d ≠ t+1 by omega] using e d (by omega)
    · simpa [put,he] using e (t+1) le_rfl
  · rintro ⟨e,he'⟩ d hd
    rcases hd.eq_or_lt with rfl|hl
    · simpa [put,he] using he'
    · simpa [put,hl.ne] using e d (by omega)

lemma next_mem (h : State t A B l p q x y f g) :
    D ∈ tail n (t+1) (put t A a) (put t B b) ↔
      D ∈ tail n t A B ∧ (t+1 ∈ D.1 ↔ a = true) ∧ (t+1 ∈ D.2 ↔ b = true) := by
  rw [tail_mem,tail_mem,follow_next h.da,follow_next h.db]
  tauto

lemma tail_split (n : ℕ) (h : State t A B l p q x y f g) :
    (tail n t A B).card =
    (tail n (t+1) (put t A false) (put t B false)).card +
    (tail n (t+1) (put t A true) (put t B false)).card +
    (tail n (t+1) (put t A false) (put t B true)).card := by
  let T := tail n t A B
  let P := fun D : Profile => t+1 ∈ D.1
  let Q := fun D : Profile => t+1 ∈ D.2
  have eq (a b : Bool) :
      tail n (t+1) (put t A a) (put t B b) =
      (T.filter (if a then P else fun D => ¬ P D)).filter
        (if b then Q else fun D => ¬ Q D) := by
    ext D
    rw [next_mem h,Finset.mem_filter,Finset.mem_filter,and_assoc]
    cases a <;> cases b <;> simp [P,Q,T]
  have no : (T.filter P).filter Q = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro D hd
    obtain ⟨hh,h2⟩ := Finset.mem_filter.mp hd
    obtain ⟨ht,h1⟩ := Finset.mem_filter.mp hh
    exact (good_of_both (tail_mem.mp ht).1).disj _ h1 h2
  rw [eq,eq,eq]
  simp only [Bool.false_eq_true,if_false,if_true]
  have hp := Finset.card_filter_add_card_filter_not (s := T) P
  have hq := Finset.card_filter_add_card_filter_not (s := T.filter P) Q
  rw [no,Finset.card_empty] at hq
  have hr := Finset.card_filter_add_card_filter_not (s := T.filter fun d => ¬ P d) Q
  change T.card = _
  rw [zero_add] at hq
  rw [← hp,← hq,← hr]
  exact (add_comm _ _).trans (by ac_rfl)

end
end GapOrder.Eval

namespace GapOrder.Eval
open Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g : ℕ} {a b l : Bool} {D : Profile}

lemma follow_eq {X : Set ℕ} (ha : Bound n A) (hx : Bound n X) (he : Follow n A X) :
    X = A := by
  ext d
  by_cases hd : d ≤ n
  · exact he _ hd
  · exact iff_of_false (fun hm => hd (hx _ hm).2) (fun hm => hd (ha _ hm).2)

lemma final_tail (h : State t A B l p q x y f g) :
    (tail t t A B).card = walk 0 l p q x y f g := by
  have eq (D : Profile) : D ∈ tail t t A B ↔ D = (A,B) ∧
      l = true ∧ A.Nonempty ∧ B.Nonempty := by
    rw [tail_mem]
    constructor
    · rintro ⟨hm,ha,hb⟩
      have hg := good_of_both hm
      have he : D = (A,B) := Prod.ext (follow_eq h.da hg.bdX ha) (follow_eq h.db hg.bdY hb)
      change D = (A,B) at he
      subst D
      obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hm
      exact ⟨rfl,h.last.mpr hg.last,Set.nonempty_iff_ne_empty.mpr h1,
        Set.nonempty_iff_ne_empty.mpr h2⟩
    · rintro ⟨rfl,hl,h1,h2⟩
      exact ⟨both_of_good ⟨h.last.mp hl,h.ds,h.da,h.db,h.cl,h.cr⟩ h1 h2,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  rw [walk]
  have he : (l && x != 0 && y != 0) = true ↔ l = true ∧ A.Nonempty ∧ B.Nonempty := by
    simp only [Bool.and_eq_true,bne_iff_ne,steps_nonzero h.da h.sa,steps_nonzero h.db h.sb,
      and_assoc]
  simp only [he]
  split
  · rename_i hy
    rw [show tail t t A B = {(A,B)} by ext D; rw [eq,Finset.mem_singleton]; simp [hy],
      Finset.card_singleton]
  · rename_i hy
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun D hd =>
      hy ((eq D).mp hd).2)

lemma follow_forced {X Y : Set ℕ} (hs : Bound t A) (hr : Bound t B) (h : Closed n X Y)
    (ha : Follow t A X) (hb : Follow t B Y) (ht : t+1 ≤ n)
    (he : Force A B (t+1)) : t+1 ∈ X := by
  obtain ⟨u,hu,v,hv,z,hz,h1,h2,h3⟩ := he
  have hm := h u ((ha u (hs _ hu).2).mpr hu) v ((ha v (hs _ hv).2).mpr hv) z
    (hz.imp_right fun hm => (hb z (hr _ hm).2).mpr hm) h1 h2 (by omega)
  rwa [h3] at hm

lemma tail_allowed (h : State t A B l p q x y f g) (ht : t+1 ≤ n)
    (hd : D ∈ tail n (t+1) (put t A a) (put t B b)) :
    (f.testBit 0 = true → a = true) ∧ (g.testBit 0 = true → b = true) := by
  obtain ⟨hm,hu,hv⟩ := (next_mem h).mp hd
  obtain ⟨he,ha,hb⟩ := tail_mem.mp hm
  have hg := good_of_both he
  exact ⟨fun e => hu.mp (follow_forced h.da h.db hg.x ha hb ht ((h.fa 0).mp e)),
    fun e => hv.mp (follow_forced h.db h.da hg.y hb ha ht ((h.fb 0).mp e))⟩

end
end GapOrder.Eval

namespace GapOrder.Eval
open Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g : ℕ} {a b l : Bool} {D : Profile}

theorem count_tail (k : ℕ) (hn : n = t+k) (h : State t A B l p q x y f g) :
    (tail n t A B).card = walk k l p q x y f g := by
  induction k generalizing t A B l p q x y f g with
  | zero =>
    rw [Nat.add_zero] at hn
    subst n
    exact final_tail h
  | succ k ih =>
    have ht : t+1 ≤ n := by omega
    have step (a b : Bool) (hd : a = true → b ≠ true) :
        (tail n (t+1) (put t A a) (put t B b)).card =
          if (f.testBit 0 && !a) || (g.testBit 0 && !b) then 0 else
          walk k (a || b) (push p a) (push q b) (update x q a) (update y p b)
            (advance f x q a) (advance g y p b) := by
      split
      · rename_i he
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro D hD
        obtain ⟨hf,hg⟩ := tail_allowed h ht hD
        rw [Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at he
        rcases he with ⟨e,ha⟩|⟨e,hb⟩
        · simp [hf e] at ha
        · simp [hg e] at hb
      · rename_i he
        have hf : f.testBit 0 = true → a = true := by
          intro e
          cases a
          · simp [e] at he
          · rfl
        have hg : g.testBit 0 = true → b = true := by
          intro e
          cases b
          · simp [e] at he
          · rfl
        exact ih (by omega : n = t+1+k) (h.next hd hf hg)
    rw [tail_split n h,step false false (by simp),step true false (by simp),
      step false true (by simp),walk]
    simp only [Bool.not_true,Bool.not_false,Bool.and_false,Bool.and_true,Bool.false_or,
      Bool.or_false,push,update,advance,Bool.false_eq_true,if_false,if_true]

theorem total_eq (n : ℕ) : (both (n+1)).card = total (n+1) := by
  have he : tail n 0 ∅ ∅ = both (n+1) := by
    ext D
    rw [tail_mem]
    refine ⟨fun h => h.1,fun h => ⟨h,?_,?_⟩⟩
    · intro d hd
      exact iff_of_false (fun e => by have := (good_of_both h).bdX d e; omega)
        (fun e => e)
    · intro d hd
      exact iff_of_false (fun e => by have := (good_of_both h).bdY d e; omega)
        (fun e => e)
  rw [← he]
  exact count_tail n (by omega) start

theorem h2_count : OMA.R_oeis_a343419_R2.H2 ↔
    ∀ n, 16 ≤ n → total n ≤ 2 * total (n-1) := by
  rw [bridge]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  have h := total_eq (n-1)
  have h' := total_eq (n-2)
  rw [show n-1+1 = n by omega] at h
  rw [show n-2+1 = n-1 by omega] at h'
  rw [h,h']

end
end GapOrder.Eval

namespace GapOrder.Eval
set_option maxHeartbeats 6000000 in
theorem value15 : total 15 = 528 := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem value16 : total 16 = 958 := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem value17 : total 17 = 1118 := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem value18 : total 18 = 2174 := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem value19 : total 19 = 2402 := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem value20 : total 20 = 4604 := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem value21 : total 21 = 5254 := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem value22 : total 22 = 9302 := by decide +kernel

theorem initial (n : ℕ) (hl : 16 ≤ n) (hr : n ≤ 22) : total n ≤ 2 * total (n-1) := by
  interval_cases n <;> norm_num [value15,value16,value17,value18,value19,value20,value21,value22]

end GapOrder.Eval

namespace GapOrder.Turn
open scoped Classical
noncomputable section

theorem initial_mixed (n : ℕ) (hl : 16 ≤ n) (hr : n ≤ 22) :
    (both n).card ≤ 2 * (both (n-1)).card := by
  have h := Eval.total_eq (n-1)
  have h' := Eval.total_eq (n-2)
  rw [show n-1+1 = n by omega] at h
  rw [show n-2+1 = n-1 by omega] at h'
  rw [h,h']
  exact Eval.initial n hl hr

theorem remaining_iff : OMA.R_oeis_a343419_R2.H2 ↔
    ∀ L, 21 ≤ L → (ends (L+1)).card ≤ ∑ i ∈ Finset.range L, saving (L+2) (i+2) := by
  constructor
  · exact fun h L hl => savings_iff.mp h L (by omega)
  · intro h
    apply savings_iff.mpr
    intro L hl
    by_cases hL : 21 ≤ L
    · exact h L hL
    have ht := initial_mixed (L+2) (by omega) (by omega)
    rw [show L+2-1 = L+1 by omega,card_both,card_both] at ht
    have := account L
    omega

-- The complement construction pays for paired sets at every length.
-- When L+1 is even it also pays for the entire upper half.
def paid (L : ℕ) :=
  if Even (L+1) then (absent (L+1)).card else (paired L).card
def unused (L : ℕ) := (forced L).card - paid L
def deficit (L : ℕ) :=
  (adjacent (L+1)).card +
    (if Even (L+1) then 0 else 2 ^ (L-((L+1)/2+1)) - 1)

lemma paid_info (L : ℕ) (hl : 21 ≤ L) : paid L ≤ (forced L).card ∧
    deficit L + paid L = (ends (L+1)).card := by
  have h := partition (L+1)
  unfold paid deficit
  split
  · rename_i he
    obtain ⟨k,hk⟩ := he
    exact ⟨even_absent_le hk.symm (by omega),by omega⟩
  · have hh := high_count L
    have he : (high L).card + (paired L).card = (absent (L+1)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    exact ⟨paired_le L,by omega⟩

lemma cancel_paid (L U : ℕ) (hl : 21 ≤ L) :
    (ends (L+1)).card ≤ U + saving (L+2) 2 ↔
    deficit L ≤ (adjacent L).card + unused L + U := by
  rw [second_saving]
  obtain ⟨h1,h2⟩ := paid_info L hl
  unfold unused
  omega

theorem deficit_iff : OMA.R_oeis_a343419_R2.H2 ↔
    ∀ L, 21 ≤ L → deficit L ≤ (adjacent L).card + unused L +
      ∑ i ∈ Finset.range (L-1), saving (L+2) (i+3) := by
  rw [remaining_iff]
  apply forall_congr'
  intro L
  apply forall_congr'
  intro hl
  have he := Finset.sum_range_succ' (n := L-1) (f := fun i => saving (L+2) (i+2))
  rw [show L-1+1 = L by omega] at he
  rw [he]
  exact cancel_paid L _ hl

-- Only three further nonnegative savings are used in this sufficient condition.
theorem through_five (h : ∀ L, 21 ≤ L → deficit L ≤ (adjacent L).card + unused L +
    saving (L+2) 3 + saving (L+2) 4 + saving (L+2) 5) :
    OMA.R_oeis_a343419_R2.H2 := by
  apply deficit_iff.mpr
  intro L hl
  have he : ∑ i ∈ Finset.range 3, saving (L+2) (i+3) ≤
      ∑ i ∈ Finset.range (L-1), saving (L+2) (i+3) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at he
  rw [show 1+3 = 4 by rfl,show 2+3 = 5 by rfl] at he
  have := h L hl
  omega

end
end GapOrder.Turn

namespace GapOrder.Small
open Eval Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g k v H m : ℕ} {a b l r s : Bool} {D : Profile}

def Ix (k v t : ℕ) (A : Set ℕ) (p : ℕ) :=
  ∀ i, i+2*v < k → (p.testBit i = true ↔ ∃ z, (z = 0 ∨ z ∈ A) ∧ i+z = t+1)
def St (k : ℕ) (A B : Set ℕ) (x : ℕ) :=
  ∀ i, i < k → (x.testBit i = true ↔ Step A B i)
def Fo (k t : ℕ) (A B : Set ℕ) (f : ℕ) :=
  ∀ i, i < k → (f.testBit i = true ↔ Force A B (t+1+i))

lemma ix_next (h : Bound t A) (hp : Ix (k+1) v t A p) :
    Ix k (v-1) (t+1) (put t A a) (push p a) := by
  intro i hi
  rw [push_bit]
  constructor
  · rintro (⟨hi',he⟩|⟨ha,he⟩)
    · obtain ⟨z,hz,hz'⟩ := (hp _ (by omega : i-1+2*v < k+1)).mp he
      exact ⟨z,hz.imp_right Or.inl,by omega⟩
    · exact ⟨t+1,Or.inr (Or.inr ⟨ha,rfl⟩),by omega⟩
  · rintro ⟨z,hz|hz|⟨ha,hz⟩,he⟩
    · exact Or.inl ⟨by omega,(hp _ (by omega)).mpr ⟨_,Or.inl hz,by omega⟩⟩
    · have := h z hz
      exact Or.inl ⟨by omega,(hp _ (by omega)).mpr ⟨_,Or.inr hz,by omega⟩⟩
    · exact Or.inr ⟨ha,by omega⟩

lemma st_next (h : Bound t A) (hb : Bound t B) (hp : Ix (k+1) v t B q)
    (hs : St (k+1) A B x) (ha : a = true → v = 0) :
    St k (put t A a) (put t B b) (update x q a) := by
  intro i hi
  rw [update_bit,hs i (by omega)]
  constructor
  · rintro (⟨u,hu,z,hz,ht,he⟩|⟨ha',hq⟩)
    · exact ⟨_,Or.inl hu,z,hz.imp_right Or.inl,ht,he⟩
    · have := ha ha'
      obtain ⟨z,hz,he⟩ := (hp i (by omega)).mp hq
      refine ⟨_,Or.inr ⟨ha',rfl⟩,z,hz.imp_right Or.inl,?_,he⟩
      rcases hz with rfl|hz
      · omega
      · have := hb _ hz
        omega
  · rintro ⟨u,hu,z,hz,ht,he⟩
    have hu' := put_bound (a := a) h u hu
    have hz' : z = 0 ∨ z ∈ B := by
      rcases hz with hz|hz|⟨_,hz⟩
      · exact Or.inl hz
      · exact Or.inr hz
      · omega
    rcases hu with hu|⟨ha',rfl⟩
    · exact Or.inl ⟨_,hu,z,hz',ht,he⟩
    · have := ha ha'
      exact Or.inr ⟨ha',(hp i (by omega)).mpr ⟨z,hz',he⟩⟩

lemma fo_next (h : Bound t A) (hb : Bound t B) (hp : Ix (k+1) v t B q)
    (hs : St (k+1) A B x) (hf : Fo (k+1) t A B f) (ha : a = true → v = 0) :
    Fo k (t+1) (put t A a) (put t B b) (advance f x q a) := by
  intro i hi
  rw [advance,Nat.testBit_shiftRight,update_bit,hf _ (by omega),Nat.testBit_or,
    Bool.or_eq_true,hs _ (by omega),Nat.add_assoc (t+1) 1 i,put_force h hb]
  by_cases he : a = true
  · have := ha he
    rw [hp _ (by omega)]
  · simp [he]

def Fit (H : ℕ) (A B : Set ℕ) := ∀ d ∈ A, H < d ∧ ∃ u ∈ B, u < d

structure Local (H k t : ℕ) (A B : Set ℕ) (l r s : Bool) (p q x y f g : ℕ) : Prop where
  da : Bound t A
  db : Bound t B
  ds : ∀ d ∈ A, d ∉ B
  cl : Closed t A B
  cr : Closed t B A
  fit : Fit H A B
  last : l = true ↔ t ∈ A ∨ t ∈ B
  ra : r = true ↔ A.Nonempty
  rb : s = true ↔ B.Nonempty
  pa : Ix k 0 t A p
  pb : Ix k (H-t) t B q
  sa : St k A B x
  sb : St k B A y
  fa : Fo k t A B f
  fb : Fo k t B A g

lemma present_put (h : r = true ↔ A.Nonempty) :
    (r || a) = true ↔ (put t A a).Nonempty := by
  rw [Bool.or_eq_true,h]
  exact ⟨by rintro (⟨d,hd⟩|e); exact ⟨d,Or.inl hd⟩; exact ⟨t+1,Or.inr ⟨e,rfl⟩⟩,
    by rintro ⟨d,hd|⟨ha,_⟩⟩; exact Or.inl ⟨d,hd⟩; exact Or.inr ha⟩

lemma cl_next (hold : Closed t A B) (hf : Fo (k+1) t A B f)
    (ha : f.testBit 0 = true → a = true) : Closed (t+1) (put t A a) (put t B b) := by
  intro u hu v hv z hz h1 h2 ht
  have hu' : u ∈ A := Or.resolve_right hu (by rintro ⟨_,he⟩; omega)
  have hv' : v ∈ A := Or.resolve_right hv (by rintro ⟨_,he⟩; omega)
  have hz' : z = 0 ∨ z ∈ B :=
    hz.imp_right fun hm => Or.resolve_right hm (by rintro ⟨_,he⟩; omega)
  rcases ht.eq_or_lt with he|he
  · exact Or.inr ⟨ha ((hf 0 (by omega)).mpr ⟨u,hu',v,hv',z,hz',h1,h2,he⟩),he⟩
  · exact Or.inl (hold u hu' v hv' z hz' h1 h2 (by omega))

lemma Local.next (h : Local H (k+1) t A B l r s p q x y f g) (hd : a = true → b ≠ true)
    (ha : f.testBit 0 = true → a = true) (hb : g.testBit 0 = true → b = true)
    (hz : a = true → H-t = 0 ∧ s = true) :
    Local H k (t+1) (put t A a) (put t B b) (a || b) (r || a) (s || b)
      (push p a) (push q b) (update x q a) (update y p b) (advance f x q a) (advance g y p b) := by
  have he : a = true → H-t = 0 := fun e => (hz e).1
  refine ⟨put_bound h.da,put_bound h.db,?_,cl_next h.cl h.fa ha,cl_next h.cr h.fb hb,?_,?_,
    present_put h.ra,present_put h.rb,ix_next h.da h.pa,?_,st_next h.da h.db h.pb h.sa he,
    st_next h.db h.da h.pa h.sb (fun _ => rfl),fo_next h.da h.db h.pb h.sa h.fa he,
    fo_next h.db h.da h.pa h.sb h.fb (fun _ => rfl)⟩
  · rintro d (hu|⟨he,hu⟩) (hv|⟨he',hv⟩)
    · exact h.ds _ hu hv
    · have := h.da _ hu
      omega
    · have := h.db _ hv
      omega
    · exact hd he he'
  · rintro d (hd|⟨e,rfl⟩)
    · obtain ⟨hl,u,hu,ht⟩ := h.fit d hd
      exact ⟨hl,u,Or.inl hu,ht⟩
    · obtain ⟨h1,h2⟩ := hz e
      obtain ⟨u,hu⟩ := h.rb.mp h2
      have := h.db _ hu
      exact ⟨by omega,u,Or.inl hu,by omega⟩
  · have e : t+1 ∉ A := fun hm => by have := h.da _ hm; omega
    have e' : t+1 ∉ B := fun hm => by have := h.db _ hm; omega
    simp [put,e,e']
  · rw [show H-(t+1) = H-t-1 by omega]
    exact ix_next h.db h.pb

end
end GapOrder.Small

namespace GapOrder.Small
open Eval Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g k v H m : ℕ} {a b l r s : Bool} {D : Profile}
def base (H n t : ℕ) (A B : Set ℕ) :=
  ((both (n+1)).filter fun D => Fit H D.1 D.2).filter fun D => Follow t A D.1 ∧ Follow t B D.2

lemma base_mem : D ∈ base H n t A B ↔
    D ∈ ((both (n+1)).filter fun D => Fit H D.1 D.2) ∧ Follow t A D.1 ∧ Follow t B D.2 := Finset.mem_filter

lemma child_mem (h : Local H k t A B l r s p q x y f g) :
    D ∈ base H n (t+1) (put t A a) (put t B b) ↔
      D ∈ base H n t A B ∧ (t+1 ∈ D.1 ↔ a = true) ∧ (t+1 ∈ D.2 ↔ b = true) := by
  rw [base_mem,base_mem,follow_next h.da,follow_next h.db]
  tauto

lemma base_split (n : ℕ) (h : Local H k t A B l r s p q x y f g) :
    (base H n t A B).card =
    (base H n (t+1) (put t A false) (put t B false)).card +
    (base H n (t+1) (put t A true) (put t B false)).card +
    (base H n (t+1) (put t A false) (put t B true)).card := by
  let T := base H n t A B
  let P := fun D : Profile => t+1 ∈ D.1
  let Q := fun D : Profile => t+1 ∈ D.2
  have eq (a b : Bool) :
      base H n (t+1) (put t A a) (put t B b) =
      (T.filter (if a then P else fun D => ¬ P D)).filter
        (if b then Q else fun D => ¬ Q D) := by
    ext D
    rw [child_mem h,Finset.mem_filter,Finset.mem_filter,and_assoc]
    cases a <;> cases b <;> simp [P,Q,T]
  have no : (T.filter P).filter Q = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro D hd
    obtain ⟨hh,h2⟩ := Finset.mem_filter.mp hd
    obtain ⟨ht,h1⟩ := Finset.mem_filter.mp hh
    exact (good_of_both (Finset.mem_filter.mp (base_mem.mp ht).1).1).disj _ h1 h2
  rw [eq,eq,eq]
  simp only [Bool.false_eq_true,if_false,if_true]
  have hp := Finset.card_filter_add_card_filter_not (s := T) P
  have hq := Finset.card_filter_add_card_filter_not (s := T.filter P) Q
  rw [no,Finset.card_empty] at hq
  have hr := Finset.card_filter_add_card_filter_not (s := T.filter fun d => ¬ P d) Q
  change T.card = _
  rw [zero_add] at hq
  rw [← hp,← hq,← hr]
  exact (add_comm _ _).trans (by ac_rfl)

def scan : ℕ → ℕ → Bool → Bool → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, l, r, s, _, _, _, _, _, _ => if l && r && s then 1 else 0
  | k+1, v, _, r, s, p, q, x, y, f, g =>
    (if f.testBit 0 || g.testBit 0 then 0 else
      scan k (v-1) false r s (p <<< 1) (q <<< 1) x y (f >>> 1) (g >>> 1)) +
    (if g.testBit 0 || !(v == 0 && s) then 0 else
      scan k (v-1) true true s ((p <<< 1) ||| 2) (q <<< 1) (x ||| q) y ((f ||| (x ||| q)) >>> 1) (g >>> 1)) +
    (if f.testBit 0 then 0 else
      scan k (v-1) true r true (p <<< 1) ((q <<< 1) ||| 2) x (y ||| p) (f >>> 1) ((g ||| (y ||| p)) >>> 1))

lemma final_tail (h : Local H 0 t A B l r s p q x y f g) :
    (base H t t A B).card = scan 0 (H-t) l r s p q x y f g := by
  have eq (D : Profile) : D ∈ base H t t A B ↔ D = (A,B) ∧
      l = true ∧ A.Nonempty ∧ B.Nonempty := by
    rw [base_mem]
    constructor
    · rintro ⟨hm,ha,hb⟩
      have hm := (Finset.mem_filter.mp hm).1
      have hg := good_of_both hm
      have he : D = (A,B) := Prod.ext (follow_eq h.da hg.bdX ha) (follow_eq h.db hg.bdY hb)
      change D = (A,B) at he
      subst D
      obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hm
      exact ⟨rfl,h.last.mpr hg.last,Set.nonempty_iff_ne_empty.mpr h1,
        Set.nonempty_iff_ne_empty.mpr h2⟩
    · rintro ⟨rfl,hl,h1,h2⟩
      exact ⟨Finset.mem_filter.mpr ⟨both_of_good ⟨h.last.mp hl,h.ds,h.da,h.db,h.cl,h.cr⟩ h1 h2,h.fit⟩,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  rw [scan]
  have he : (l && r && s) = true ↔ l = true ∧ A.Nonempty ∧ B.Nonempty := by
    simp only [Bool.and_eq_true,h.ra,h.rb,
      and_assoc]
  simp only [he]
  split
  · rename_i hy
    rw [show base H t t A B = {(A,B)} by ext D; rw [eq,Finset.mem_singleton]; simp [hy],
      Finset.card_singleton]
  · rename_i hy
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun D hd =>
      hy ((eq D).mp hd).2)

lemma base_allowed (h : Local H (k+1) t A B l r s p q x y f g) (ht : t+1 ≤ n)
    (hd : D ∈ base H n (t+1) (put t A a) (put t B b)) :
    (f.testBit 0 = true → a = true) ∧ (g.testBit 0 = true → b = true) ∧
      (a = true → H-t = 0 ∧ s = true) := by
  obtain ⟨hm,hu,hv⟩ := (child_mem h).mp hd
  obtain ⟨he,ha,hb⟩ := base_mem.mp hm
  obtain ⟨he,hf⟩ := Finset.mem_filter.mp he
  have hg := good_of_both he
  refine ⟨fun e => hu.mp (follow_forced h.da h.db hg.x ha hb ht ((h.fa 0 (by omega)).mp e)),
    fun e => hv.mp (follow_forced h.db h.da hg.y hb ha ht ((h.fb 0 (by omega)).mp e)),?_⟩
  intro e
  obtain ⟨hl,u,hm,hu'⟩ := hf _ (hu.mpr e)
  exact ⟨by omega,h.rb.mpr ⟨u,(hb u (by omega)).mp hm⟩⟩

end
end GapOrder.Small

namespace GapOrder.Small
open Eval Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g k v H m : ℕ} {a b l r s : Bool} {D : Profile}
theorem count_tail (k : ℕ) (hn : n = t+k) (h : Local H k t A B l r s p q x y f g) :
    (base H n t A B).card = scan k (H-t) l r s p q x y f g := by
  induction k generalizing t A B l r s p q x y f g with
  | zero =>
    rw [Nat.add_zero] at hn
    subst n
    exact final_tail h
  | succ k ih =>
    have ht : t+1 ≤ n := by omega
    have step (a b : Bool) (hd : a = true → b ≠ true) :
        (base H n (t+1) (put t A a) (put t B b)).card =
          if (f.testBit 0 && !a) || (g.testBit 0 && !b) || (a && !(H-t == 0 && s)) then 0 else
          scan k (H-(t+1)) (a || b) (r || a) (s || b) (push p a) (push q b) (update x q a) (update y p b)
            (advance f x q a) (advance g y p b) := by
      split
      · rename_i he
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro D hD
        obtain ⟨hf,hg,hz⟩ := base_allowed h ht hD
        simp only [Bool.or_eq_true,Bool.and_eq_true] at he
        rcases he with (⟨e,ha⟩|⟨e,hb⟩)|⟨e,hc⟩
        · simp [hf e] at ha
        · simp [hg e] at hb
        · simp [(hz e).1,(hz e).2] at hc
      · rename_i he
        have hf : f.testBit 0 = true → a = true := by
          intro e
          cases a
          · simp [e] at he
          · rfl
        have hg : g.testBit 0 = true → b = true := by
          intro e
          cases b
          · simp [e] at he
          · rfl
        have hz : a = true → H-t = 0 ∧ s = true := by
          intro e
          have ht' : (H-t == 0 && s) = true := by
            cases hd : (H-t == 0 && s)
            · simp [e,hd] at he
            · rfl
          simpa using ht'
        exact ih (by omega : n = t+1+k) (h.next hd hf hg hz)
    rw [base_split n h,step false false (by simp),step true false (by simp),
      step false true (by simp),scan]
    rw [show H-(t+1) = H-t-1 by omega]
    simp only [Bool.not_true,Bool.not_false,Bool.and_false,Bool.and_true,Bool.false_or,
      Bool.or_false,Bool.or_true,Bool.true_and,Bool.false_and,push,update,advance,Bool.false_eq_true,if_false,if_true]

end
end GapOrder.Small

namespace GapOrder.Small
open Eval Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g k v H m : ℕ} {a b l r s : Bool} {D : Profile}
variable {c : ℕ}

-- At the center of the interval ordinary sums can reach only its last two positions.
def mask (c m : ℕ) (B : Set ℕ) : ℕ :=
  if m ∈ B then
    if c+11 = m+m then 2^10 else if m+1 ∈ B then 2^9 ||| 2^10 else 2^9
  else 0

lemma fo_center (hm : 11 ≤ m) (hc : c+11 = m+m ∨ c+11 = m+m+1)
    (hd : ∀ u ∈ B, m ≤ u ∧ u ≤ c) :
    Fo 11 c B ∅ (mask c m B) := by
  intro i hi
  have he : Force B ∅ (c+1+i) ↔
      m ∈ B ∧ (m+m = c+1+i ∨ (m+1 ∈ B ∧ m+m+1 = c+1+i)) := by
    constructor
    · rintro ⟨u,hu,v,hv,z,hz,h1,h2,he⟩
      have huz := hd _ hu
      have hvz := hd _ hv
      have hz0 : z = 0 := hz.resolve_right (fun e => e)
      rcases (show (u = m ∧ v = m) ∨ (u = m ∧ v = m+1) ∨ (u = m+1 ∧ v = m) by omega)
        with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hu,Or.inl (by omega)⟩
      · exact ⟨hu,Or.inr ⟨hv,by omega⟩⟩
      · exact ⟨hv,Or.inr ⟨hu,by omega⟩⟩
    · rintro ⟨ha,he|⟨hb,he⟩⟩
      · exact ⟨_,ha,_,ha,0,Or.inl rfl,by omega,by omega,by omega⟩
      · exact ⟨_,ha,_,hb,0,Or.inl rfl,by omega,by omega,by omega⟩
  rw [he]
  unfold mask
  split
  · rename_i ha
    split
    · rename_i h1
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      exact ⟨fun e => ⟨ha,Or.inl (by omega)⟩,by rintro ⟨_,e|⟨_,e⟩⟩ <;> omega⟩
    · split
      · rename_i hb
        rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,Nat.testBit_two_pow,
          decide_eq_true_eq,decide_eq_true_eq]
        simp only [ha,hb,true_and]
        omega
      · rename_i hb
        simp only [Nat.testBit_two_pow,decide_eq_true_eq,ha,hb,true_and,false_and,or_false]
        omega
  · rename_i ha
    simp [ha]

lemma central (hm : 11 ≤ m) (hc : c+11 = m+m ∨ c+11 = m+m+1)
    (hd : ∀ u ∈ B, m ≤ u ∧ u ≤ c) (hk : k ≤ 11) :
    Local (c+5) k c ∅ B (decide (c ∈ B)) false (decide B.Nonempty) 0 0 0 0 0
      (mask c m B) := by
  refine ⟨by simp [Bound],?_,by simp,by simp [Closed],?_,by simp [Fit],by simp,by simp,
    by simp,?_,?_,by simp [St,Step],?_,by simp [Fo,Force],fun i hi =>
      fo_center hm hc hd i (by omega)⟩
  · intro u hu
    have := hd _ hu
    omega
  · intro u hu v hv z hz h1 h2 hl
    have := hd _ hu
    have := hd _ hv
    have hz0 : z = 0 := hz.resolve_right (fun e => e)
    omega
  · intro i hi
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨z,hz,he⟩
    have hz0 : z = 0 := hz.resolve_right (fun e => e)
    omega
  · intro i hi
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨z,hz|hz,he⟩
    · omega
    · have := hd _ hz
      omega
  · intro i hi
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨u,hu,z,hz,_,he⟩
    have := hd _ hu
    have hz0 : z = 0 := hz.resolve_right (fun e => e)
    omega

def amount (k : ℕ) (s : Bool) (g : ℕ) := scan k 5 false false s 0 0 0 0 0 g

lemma fiber_center (hm : 11 ≤ m) (hc : c+11 = m+m ∨ c+11 = m+m+1)
    (hd : ∀ u ∈ B, m ≤ u ∧ u ≤ c) (hk : k = 10 ∨ k = 11) :
    (base (c+5) (c+k) c ∅ B).card = amount k (decide B.Nonempty) (mask c m B) := by
  rw [count_tail k rfl (central hm hc hd (by omega)),show c+5-c = 5 by omega]
  rcases hk with rfl|rfl <;> rfl

end
end GapOrder.Small

namespace GapOrder.Small
open Eval Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g k v H m : ℕ} {a b l r s : Bool} {D : Profile}
variable {c : ℕ}
set_option maxHeartbeats 8000000 in
lemma amt0 : amount 11 false 0 = 3102 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma amt1 : amount 10 false 0 = 1474 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma amt2 : amount 11 true 0 = 3206 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma amt3 : amount 10 true 0 = 1520 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma amt4 : amount 11 true 512 = 729 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma amt5 : amount 10 true 512 = 324 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma amt6 : amount 11 true 1024 = 692 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma amt7 : amount 10 true 1024 = 1520 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma amt8 : amount 11 true 1536 = 157 := by decide +kernel
set_option maxHeartbeats 8000000 in
lemma amt9 : amount 10 true 1536 = 324 := by decide +kernel

lemma main0 (s : Bool) : amount 11 s 0 ≤ 2 * amount 10 s 0 + 166 := by
  cases s <;> simp only [amt0,amt1,amt2,amt3] <;> decide
lemma main1 : amount 11 true (2^9) = 729 ∧ amount 10 true (2^9) = 324 :=
  ⟨amt4,amt5⟩
lemma main2 : amount 11 true (2^10) = 692 ∧ amount 10 true (2^10) = 1520 :=
  ⟨amt6,amt7⟩
lemma main3 : amount 11 true (2^9 ||| 2^10) = 157 ∧ amount 10 true (2^9 ||| 2^10) = 324 :=
  ⟨amt8,amt9⟩

end
end GapOrder.Small

namespace GapOrder.Small
open Eval Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g k v H m : ℕ} {a b l r s : Bool} {D : Profile}
variable {c : ℕ}

def arena (n m c : ℕ) :=
  (normed (n+1)).filter fun D => m ≤ sInf D.2 ∧ c+5 < sInf D.1
def low (c : ℕ) (D : Profile) := (Finset.range (c+1)).filter fun z => z ∈ D.2

lemma low_mem {u : ℕ} : u ∈ low c D ↔ u ≤ c ∧ u ∈ D.2 := by
  simp [low]

lemma arena_mem :
    D ∈ arena n m c ↔ D ∈ both (n+1) ∧ Fit (c+5) D.1 D.2 ∧ ∀ y ∈ D.2, m ≤ y := by
  rw [arena,Finset.mem_filter,normed,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hd,he⟩,hm,hx⟩
    have hy := Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd).2.2
    exact ⟨hd,fun d h => ⟨lt_of_lt_of_le hx (Nat.sInf_le h),_,Nat.sInf_mem hy,
      lt_of_lt_of_le he (Nat.sInf_le h)⟩,fun y h => le_trans hm (Nat.sInf_le h)⟩
  · rintro ⟨hd,hf,hb⟩
    have hx := Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd).2.1
    have hy := Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd).2.2
    obtain ⟨h1,u,hu,h2⟩ := hf _ (Nat.sInf_mem hx)
    exact ⟨⟨hd,lt_of_le_of_lt (Nat.sInf_le hu) h2⟩,hb _ (Nat.sInf_mem hy),h1⟩

lemma fiber_low {S : Finset ℕ} (hs : S ∈ (Finset.Icc m c).powerset) (hn : m ≤ c) :
    ((arena n m c).filter fun D => low c D = S) = base (c+5) n c ∅ S := by
  have hb := Finset.mem_powerset.mp hs
  ext D
  rw [Finset.mem_filter,arena_mem,base_mem,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hd,hf,hm⟩,rfl⟩
    refine ⟨⟨hd,hf⟩,fun d he => ?_,fun d he => ?_⟩
    · exact iff_of_false (fun h => by have := (hf _ h).1; omega) (fun h => h)
    · exact ⟨fun hh => low_mem.mpr ⟨he,hh⟩,fun hh => (low_mem.mp hh).2⟩
  · rintro ⟨⟨hd,hf⟩,_,he⟩
    refine ⟨⟨hd,hf,?_⟩,?_⟩
    · intro y hy
      by_cases ey : y ≤ c
      · exact (Finset.mem_Icc.mp (hb ((he y ey).mp hy))).1
      · omega
    · ext d
      rw [low_mem]
      exact ⟨fun h => (he _ h.1).mp h.2,fun h =>
        ⟨(Finset.mem_Icc.mp (hb h)).2,(he _ (Finset.mem_Icc.mp (hb h)).2).mpr h⟩⟩

def weight (m c k : ℕ) (S : Finset ℕ) :=
  amount k (decide (S : Set ℕ).Nonempty) (mask c m S)

theorem arena_count (hm : 11 ≤ m) (hc : c+11 = m+m ∨ c+11 = m+m+1)
    (hk : k = 10 ∨ k = 11) :
    (arena (c+k) m c).card = ∑ S ∈ (Finset.Icc m c).powerset, weight m c k S := by
  have he := Finset.sum_card_fiberwise_eq_card_filter
    (arena (c+k) m c) (Finset.Icc m c).powerset (low c)
  rw [Finset.filter_true_of_mem (fun D hd => Finset.mem_powerset.mpr (by
    intro d h
    obtain ⟨hle,hb⟩ := low_mem.mp h
    exact Finset.mem_Icc.mpr ⟨(arena_mem.mp hd).2.2 _ hb,hle⟩))] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro S hs
  rw [fiber_low hs (by omega)]
  exact fiber_center hm hc (fun u hu => Finset.mem_Icc.mp (Finset.mem_powerset.mp hs hu)) hk

end
end GapOrder.Small

namespace GapOrder.Small
open Eval Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g k v H m : ℕ} {a b l r s : Bool} {D : Profile}
variable {c : ℕ}

variable {S : Finset ℕ}

lemma weight_out (h : m ∉ S) :
    weight m c 11 S + (if S = ∅ then 12 else 0) = 2 * weight m c 10 S + 166 := by
  by_cases he : S = ∅
  · subst S
    simp [weight,mask,amt0,amt1]
  have hs : (S : Set ℕ).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  have hm : m ∉ (S : Set ℕ) := h
  simp only [weight,mask,hm,hs,he,if_false,decide_true,amt2,amt3]

lemma weight_even (hc : c+11 = m+m) (h : m ∈ S) :
    weight m c 11 S + 2348 = 2 * weight m c 10 S := by
  have hs : (S : Set ℕ).Nonempty := ⟨m,h⟩
  have hm : m ∈ (S : Set ℕ) := h
  simp only [weight,mask,hm,hs,hc,if_true,decide_true,main2.1,main2.2]

lemma weight_odd (hc : c+11 = m+m+1) (h : m ∈ S) (h' : m+1 ∉ S) :
    weight m c 11 S = 2 * weight m c 10 S + 81 := by
  have hs : (S : Set ℕ).Nonempty := ⟨m,h⟩
  have hm : m ∈ (S : Set ℕ) := h
  have ht : m+1 ∉ (S : Set ℕ) := h'
  have hn : c+11 ≠ m+m := by omega
  simp only [weight,mask,hm,hs,ht,hn,if_true,if_false,decide_true,main1.1,main1.2]

lemma weight_both (hc : c+11 = m+m+1) (h : m ∈ S) (h' : m+1 ∈ S) :
    weight m c 11 S + 491 = 2 * weight m c 10 S := by
  have hs : (S : Set ℕ).Nonempty := ⟨m,h⟩
  have hm : m ∈ (S : Set ℕ) := h
  have ht : m+1 ∈ (S : Set ℕ) := h'
  have hn : c+11 ≠ m+m := by omega
  simp only [weight,mask,hm,hs,ht,hn,if_true,if_false,decide_true,main3.1,main3.2]

lemma med_pair (hc : c+11 = m+m) (h : m ∉ S) :
    (weight m c 11 S + weight m c 11 (insert m S)) + 2182 + (if S = ∅ then 12 else 0) =
      2 * (weight m c 10 S + weight m c 10 (insert m S)) := by
  have := weight_out (c := c) h
  have := weight_even hc (Finset.mem_insert_self m S)
  omega

lemma med_four (hc : c+11 = m+m+1) (h : m ∉ S) (h' : m+1 ∉ S) :
    (weight m c 11 S + weight m c 11 (insert (m+1) S) +
      (weight m c 11 (insert m S) + weight m c 11 (insert m (insert (m+1) S)))) +
      78 + (if S = ∅ then 12 else 0) =
      2 * (weight m c 10 S + weight m c 10 (insert (m+1) S) +
      (weight m c 10 (insert m S) + weight m c 10 (insert m (insert (m+1) S)))) := by
  have h1 := weight_out (c := c) h
  have h2 := weight_out (c := c) (show m ∉ insert (m+1) S by simp [h])
  rw [if_neg (Finset.insert_ne_empty _ _)] at h2
  have h3 := weight_odd hc (Finset.mem_insert_self m S) (by simp [h'])
  have h4 := weight_both hc (Finset.mem_insert_self m (insert (m+1) S)) (by simp)
  omega

lemma begin_Icc (h : m ≤ c) :
    Finset.Icc m c = insert m (Finset.Icc (m+1) c) := by
  ext i
  simp only [Finset.mem_insert,Finset.mem_Icc]
  omega

lemma sum_parts (F : Finset ℕ → ℕ) (h : m ≤ c) :
    ∑ S ∈ (Finset.Icc m c).powerset, F S =
    ∑ S ∈ (Finset.Icc (m+1) c).powerset, (F S + F (insert m S)) := by
  rw [begin_Icc h,Finset.sum_powerset_insert (by simp),Finset.sum_add_distrib]

lemma even_reserve (hm : 11 ≤ m) (hc : c+11 = m+m) :
    (arena (c+11) m c).card + 2182 * 2 ^ (c-m) + 12 = 2 * (arena (c+10) m c).card := by
  rw [arena_count hm (Or.inl hc) (Or.inr rfl),arena_count hm (Or.inl hc) (Or.inl rfl),
    sum_parts _ (by omega : m ≤ c),sum_parts (weight m c 10) (by omega : m ≤ c)]
  let T := (Finset.Icc (m+1) c).powerset
  have he := Finset.sum_congr (s₁ := T) (s₂ := T) rfl (fun S h =>
    med_pair hc (S := S) (by
      intro he
      have := Finset.mem_Icc.mp (Finset.mem_powerset.mp h he)
      omega))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at he
  have h0 : (∅ : Finset ℕ) ∈ T := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have ht : T.card = 2^(c-m) := by
    unfold T
    rw [Finset.card_powerset,Nat.card_Icc,show c+1-(m+1) = c-m by omega]
  simpa only [Finset.sum_const,smul_eq_mul,ht,Finset.sum_ite_eq',h0,if_true,
    Nat.mul_comm (2^(c-m)) 2182] using he

lemma odd_reserve (hm : 11 ≤ m) (hc : c+11 = m+m+1) :
    (arena (c+11) m c).card + 78 * 2 ^ (c-(m+1)) + 12 = 2 * (arena (c+10) m c).card := by
  rw [arena_count hm (Or.inr hc) (Or.inr rfl),arena_count hm (Or.inr hc) (Or.inl rfl),
    sum_parts _ (by omega : m ≤ c),sum_parts (weight m c 10) (by omega : m ≤ c),
    sum_parts _ (by omega : m+1 ≤ c),sum_parts (fun S => weight m c 10 S + weight m c 10 (insert m S)) (by omega : m+1 ≤ c)]
  let T := (Finset.Icc (m+1+1) c).powerset
  have he := Finset.sum_congr (s₁ := T) (s₂ := T) rfl (fun S h =>
    med_four hc (S := S) (by
      intro he
      have := Finset.mem_Icc.mp (Finset.mem_powerset.mp h he)
      omega) (by
      intro he
      have := Finset.mem_Icc.mp (Finset.mem_powerset.mp h he)
      omega))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at he
  have h0 : (∅ : Finset ℕ) ∈ T := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have ht : T.card = 2^(c-(m+1)) := by
    unfold T
    rw [Finset.card_powerset,Nat.card_Icc,show c+1-(m+1+1) = c-(m+1) by omega]
  simp only [Finset.sum_const,smul_eq_mul,ht,Finset.sum_ite_eq',h0,if_true,
    Nat.mul_comm (2^(c-(m+1))) 78] at he
  simp only [Finset.sum_add_distrib] at he ⊢
  unfold T at he
  omega

end
end GapOrder.Small

namespace GapOrder.Small
open Eval Turn
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {t n p q x y f g k v H m : ℕ} {a b l r s : Bool} {D : Profile}
variable {c : ℕ}

def large (n m : ℕ) := (normed (n+1)).filter fun D => m ≤ sInf D.2
def small (n m : ℕ) := (normed (n+1)).filter fun D => sInf D.2 < m
def early (n m c : ℕ) := (large n m).filter fun D => sInf D.1 ≤ c+5
def reserve (g : ℕ) := (if Even g then 2182 else 78) * 2^(g/2-11) + 12

lemma split_min (n m : ℕ) : (large n m).card + (small n m).card = (normed (n+1)).card := by
  simpa only [large,small,not_le] using Finset.card_filter_add_card_filter_not
    (s := normed (n+1)) (fun D => m ≤ sInf D.2)

lemma split_large (n m c : ℕ) :
    (early n m c).card + (arena n m c).card = (large n m).card := by
  have he : arena n m c = (large n m).filter fun D => ¬ sInf D.1 ≤ c+5 := by
    ext D
    rw [arena,large,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,and_assoc,not_le]
  rw [he]
  exact Finset.card_filter_add_card_filter_not _

lemma early_le (c m : ℕ) :
    (early (c+11) m c).card ≤ 2 * (early (c+10) m c).card := by
  let P := fun x y : ℕ => y < x ∧ m ≤ y ∧ x ≤ c+5
  have h := restricted_bound (c+10) P
  have left : ((inside (c+10)).filter fun D => P (sInf D.1) (sInf D.2)) =
      early (c+11) m c := by
    ext D
    simp only [early,large,normed,inside,Finset.mem_filter,P]
    constructor
    · exact fun ⟨⟨hd,_⟩,he,ha,hb⟩ => ⟨⟨⟨hd,he⟩,ha⟩,hb⟩
    · rintro ⟨⟨⟨hd,he⟩,ha⟩,hb⟩
      obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hd
      exact ⟨⟨hd,⟨_,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr hx),by omega⟩,
        ⟨_,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr hy),by omega⟩⟩,he,ha,hb⟩
  have right : ((both (c+10+1)).filter fun D => P (sInf D.1) (sInf D.2)) =
      early (c+10) m c := by
    ext D
    simp only [early,large,normed,Finset.mem_filter,P,and_assoc]
  rwa [left,right] at h

theorem arena_reserve (g : ℕ) (hg : 22 ≤ g) :
    (arena g (g/2) (g-11)).card + reserve g = 2 * (arena (g-1) (g/2) (g-11)).card := by
  have hm : 11 ≤ g/2 := by omega
  unfold reserve
  split
  · rename_i he
    obtain ⟨k,hk⟩ := he
    have h := even_reserve (c := g-11) hm (by omega)
    rw [show g-11+11 = g by omega,show g-11+10 = g-1 by omega,
      show g-11-g/2 = g/2-11 by omega,add_assoc] at h
    exact h
  · rename_i he
    have ht : g ≠ g/2 + g/2 := fun e => he ⟨_,e⟩
    have h := odd_reserve (c := g-11) hm (by omega)
    rw [show g-11+11 = g by omega,show g-11+10 = g-1 by omega,
      show g-11-(g/2+1) = g/2-11 by omega,add_assoc] at h
    exact h

theorem large_bound (g : ℕ) (hg : 22 ≤ g) :
    (large g (g/2)).card + reserve g ≤ 2 * (large (g-1) (g/2)).card := by
  have h := early_le (g-11) (g/2)
  rw [show g-11+11 = g by omega,show g-11+10 = g-1 by omega] at h
  have := arena_reserve g hg
  rw [← split_large g (g/2) (g-11),← split_large (g-1) (g/2) (g-11)]
  omega

def credit (g : ℕ) := 2 * (early (g-1) (g/2) (g-11)).card - (early g (g/2) (g-11)).card

theorem lower_iff : OMA.R_oeis_a343419_R2.H2 ↔ ∀ g, 22 ≤ g →
    (small g (g/2)).card ≤ 2 * (small (g-1) (g/2)).card + reserve g + credit g := by
  have key (g : ℕ) (hg : 22 ≤ g) : (both (g+1)).card ≤ 2 * (both g).card ↔
      (small g (g/2)).card ≤ 2 * (small (g-1) (g/2)).card + reserve g + credit g := by
    have h := early_le (g-11) (g/2)
    rw [show g-11+11 = g by omega,show g-11+10 = g-1 by omega] at h
    have hs := split_min (g-1) (g/2)
    rw [show g-1+1 = g by omega] at hs
    have ht := split_min g (g/2)
    have := split_large g (g/2) (g-11)
    have := split_large (g-1) (g/2) (g-11)
    have := arena_reserve g hg
    rw [card_both,card_both]
    unfold credit
    omega
  rw [bridge]
  constructor
  · intro h g hg
    exact (key g hg).mp (h (g+1) (by omega))
  · intro h n hn
    by_cases hl : n ≤ 22
    · exact initial_mixed n hn hl
    have he := (key (n-1) (by omega)).mpr (h _ (by omega))
    rwa [show n-1+1 = n by omega] at he

theorem lower_suffices (h : ∀ g, 22 ≤ g →
    (small g (g/2)).card ≤ 2 * (small (g-1) (g/2)).card + reserve g) :
    OMA.R_oeis_a343419_R2.H2 :=
  lower_iff.mpr (fun g hg => le_trans (h g hg) (Nat.le_add_right _ _))

end
end GapOrder.Small

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z : ℕ} {S T : Set ℕ}

def mult (g m : ℕ) := (ends g).filter fun S => sInf S = m
def keys (g m : ℕ) := ((Finset.range m).erase 0).erase (g%m)
def res (m z : ℕ) (S : Set ℕ) := {x | x ∈ S ∧ x%m = z}
def code (g m : ℕ) (S : Set ℕ) (z : ↥(keys g m)) : Fin (g/m+1) :=
  ⟨min (sInf (res m z.val S) / m) (g/m), Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma mult_info (h : S ∈ mult g m) : S ∈ ends g ∧ m ∈ S ∧ 0 < m ∧
    ∀ x ∈ S, m ≤ x := by
  obtain ⟨he,rfl⟩ := Finset.mem_filter.mp h
  have hm := Nat.sInf_mem (Finset.mem_filter.mp he).2.1
  exact ⟨he,hm,(ends_bounds he hm).1,fun x hx => Nat.sInf_le hx⟩

lemma forward (h : S ∈ mult g m) (hx : x ∈ S) (hxy : x ≤ y) (hy : y ≤ g)
    (he : x%m = y%m) : y ∈ S := by
  obtain ⟨he',hm,_⟩ := mult_info h
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right hxy : x/m ≤ y/m)
  have eq : y = x + m*t := by
    have hd := Nat.mod_add_div y m
    rw [ht,Nat.mul_add,← he,← Nat.add_assoc,Nat.mod_add_div] at hd
    exact hd.symm
  suffices aux : ∀ i, x+m*i ≤ g → x+m*i ∈ S from by rw [eq]; exact aux t (by omega)
  intro i
  induction i with
  | zero => simpa using (fun _ : x ≤ g => hx)
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    intro hi
    exact (Finset.mem_filter.mp he').2.2 _ (ih (by omega)) _ hm hi

lemma no_last (h : S ∈ mult g m) (hx : x ∈ S) : x%m ≠ g%m := by
  have he := (mult_info h).1
  intro e
  have := forward h hx (ends_bounds he hx).2.le le_rfl e
  exact (lt_irrefl g) (ends_bounds he this).2

lemma code_le (h : S ∈ mult g m) (ht : T ∈ mult g m) (he : code g m S = code g m T) :
    S ⊆ T := by
  intro x hx
  obtain ⟨hs,_,hm,hb⟩ := mult_info h
  have hxl := ends_bounds hs hx
  obtain ⟨ht',hm',_,_⟩ := mult_info ht
  by_cases h0 : x%m = 0
  · exact forward ht hm' (hb x hx) hxl.2.le (by rw [Nat.mod_self,h0])
  have hk : x%m ∈ keys g m := Finset.mem_erase.mpr ⟨no_last h hx,Finset.mem_erase.mpr
    ⟨h0,Finset.mem_range.mpr (Nat.mod_lt _ hm)⟩⟩
  have heq := congrArg Fin.val (congrFun he ⟨x%m,hk⟩)
  change min (sInf (res m (x%m) S) / m) (g/m) =
    min (sInf (res m (x%m) T) / m) (g/m) at heq
  have hx' : x ∈ res m (x%m) S := ⟨hx,rfl⟩
  have h1 := Nat.sInf_mem (show (res m (x%m) S).Nonempty from ⟨_,hx'⟩)
  have h2 := Nat.sInf_le hx'
  have hl : sInf (res m (x%m) S) / m ≤ g/m := Nat.div_le_div_right (le_trans h2 hxl.2.le)
  rw [min_eq_left hl] at heq
  have hne : (res m (x%m) T).Nonempty := by
    by_contra hn
    have hem := Set.not_nonempty_iff_eq_empty.mp hn
    have hp : 1 ≤ sInf (res m (x%m) S) / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by simpa using hb _ h1.1)
    rw [hem,Nat.sInf_empty,Nat.zero_div,zero_min] at heq
    omega
  have h3 := Nat.sInf_mem hne
  have hl' : sInf (res m (x%m) T) / m ≤ g/m := Nat.div_le_div_right (ends_bounds ht' h3.1).2.le
  rw [min_eq_left hl'] at heq
  have eq : sInf (res m (x%m) S) = sInf (res m (x%m) T) := by
    have h4 := Nat.mod_add_div (sInf (res m (x%m) S)) m
    have h5 := Nat.mod_add_div (sInf (res m (x%m) T)) m
    rw [h1.2,heq] at h4
    rw [h3.2] at h5
    omega
  rw [eq] at h2
  exact forward ht h3.1 h2 hxl.2.le h3.2

theorem mult_bound (g m : ℕ) : (mult g m).card ≤ (g/m+1)^(m-2) := by
  by_cases hne : (mult g m).Nonempty
  · obtain ⟨S,h⟩ := hne
    obtain ⟨_,hm,hp,_⟩ := mult_info h
    have hz : g%m ≠ 0 := by
      have := no_last h hm
      rw [Nat.mod_self] at this
      exact Ne.symm this
    have he : (keys g m).card = m-2 := by
      have hg : g%m ∈ (Finset.range m).erase 0 :=
        Finset.mem_erase.mpr ⟨hz,Finset.mem_range.mpr (Nat.mod_lt _ hp)⟩
      rw [keys,Finset.card_erase_of_mem hg,Finset.card_erase_of_mem
        (Finset.mem_range.mpr hp),Finset.card_range]
      omega
    have hc : (mult g m).card ≤ (Finset.univ : Finset (↥(keys g m) → Fin (g/m+1))).card :=
      Finset.card_le_card_of_injOn (code g m) (fun _ _ => Finset.mem_univ _)
        (fun _ ha _ hb e => Set.Subset.antisymm (code_le ha hb e) (code_le hb ha e.symm))
    simpa [Fintype.card_fun,he] using hc
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end
end GapOrder.Apery

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z : ℕ} {S T : Set ℕ}

lemma sq_growth (q : ℕ) (h : 7 ≤ q) : (q+1)^2 ≤ 2^(q-1) := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [show q+1-1 = q-1+1 by omega,pow_succ 2 (q-1)]
    nlinarith

lemma power_budget (j q : ℕ) (hq : 7 ≤ q) (hg : (j+2)*q ≤ g) :
    (q+1)^j ≤ 2^(g/2-7-j/2) := by
  have h0 : j*q + 2*q ≤ g := by simpa only [add_mul] using hg
  have h1 : j*q = j*(q-1) + j := by
    calc
      _ = j*((q-1)+1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by ring
  have h2 : (q-1)*j ≤ (g/2-7-j/2)*2 := by
    rw [mul_comm (q-1)]
    by_cases he : j % 2 = 0
    · have e : (j*q) % 2 = 0 := by rw [Nat.mul_mod,he,zero_mul,Nat.zero_mod]
      omega
    · omega
  have h3 : ((q+1)^j)^2 ≤ ((2 : ℕ)^(g/2-7-j/2))^2 := by
    rw [← pow_mul,mul_comm j 2,pow_mul,← pow_mul 2 (g/2-7-j/2) 2]
    exact le_trans (Nat.pow_le_pow_left (sq_growth q hq) j)
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h2)
  exact le_of_not_gt (fun e => not_lt.mpr h3 (Nat.pow_lt_pow_left e (by decide)))

def budget (g j : ℕ) := (if j % 2 = 0 then 4 else 3) * 2^(g/2-7-j/2)

lemma budget_step (j : ℕ) (hg : 7*(j+2) ≤ g) (hb : 22 ≤ g) :
    (mult g (j+2)).card + budget g (j+1) ≤ budget g j := by
  have hq : 7 ≤ g/(j+2) := (Nat.le_div_iff_mul_le (by omega)).mpr hg
  have h := mult_bound g (j+2)
  rw [Nat.add_sub_cancel] at h
  have hh := le_trans h (power_budget j _ hq (Nat.mul_div_le g _))
  unfold budget
  by_cases e : j % 2 = 0
  · rw [if_pos e,if_neg (by omega : (j+1)%2 ≠ 0),show (j+1)/2 = j/2 by omega]
    omega
  · rw [if_neg e,if_pos (by omega : (j+1)%2 = 0)]
    have ht : 2^(g/2-7-j/2) = 2^(g/2-7-(j+1)/2)*2 := by
      rw [← pow_succ,show g/2-7-(j+1)/2+1 = g/2-7-j/2 by omega]
    omega

lemma bound_sum (N g : ℕ) (hg : 22 ≤ g) (hn : 7*(N+1) ≤ g) :
    (∑ i ∈ Finset.range N, (mult g (i+2)).card) + budget g N ≤ budget g 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have := ih (by omega)
    have := budget_step N (g := g) (by omega) hg
    omega

def tiny (g : ℕ) := (ends g).filter fun S => 7*sInf S ≤ g

lemma min_two (h : S ∈ ends g) : 2 ≤ sInf S := by
  have he := Nat.sInf_mem (Finset.mem_filter.mp h).2.1
  have h0 := (ends_bounds h he).1
  by_contra! hh
  have := no_last (m := sInf S) (Finset.mem_filter.mpr ⟨h,rfl⟩) he
  rw [show sInf S = 1 by omega,Nat.mod_one,Nat.mod_one] at this
  contradiction

theorem tiny_bound (g : ℕ) (hg : 22 ≤ g) : (tiny g).card ≤ 64 * 2^(g/2-11) := by
  let N := g/7-1
  have h := bound_sum N g hg (by unfold N; omega)
  have e := Finset.sum_card_fiberwise_eq_card_filter (ends g) (Finset.range N)
    (fun S : Set ℕ => sInf S - 2)
  have hh : ((ends g).filter fun S => sInf S-2 ∈ Finset.range N) = tiny g := by
    ext S
    rw [tiny,Finset.mem_filter,Finset.mem_filter,Finset.mem_range]
    apply and_congr_right
    intro hs
    have := min_two hs
    rw [mul_comm 7,← Nat.le_div_iff_mul_le (by decide : 0 < 7)]
    unfold N
    omega
  rw [hh] at e
  have he : (tiny g).card = ∑ i ∈ Finset.range N, (mult g (i+2)).card := by
    rw [← e]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext S
    rw [mult,Finset.mem_filter,Finset.mem_filter]
    apply and_congr_right
    intro hs
    have := min_two hs
    omega
  have hb : budget g 0 = 64 * 2^(g/2-11) := by
    simp only [budget,Nat.zero_mod,if_true,Nat.zero_div,Nat.sub_zero]
    rw [show g/2-7 = g/2-11+4 by omega,pow_add]
    ring
  omega

end
end GapOrder.Apery

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z : ℕ} {S T : Set ℕ}

open _root_.GapOrder.Small

def bottom (n g : ℕ) := (normed (n+1)).filter fun D => 7*sInf D.2 ≤ g
def middleRange (n g : ℕ) :=
  (small n (g/2)).filter fun D => g < 7*sInf D.2

lemma split_lower (n g : ℕ) (hg : 22 ≤ g) :
    (bottom n g).card + (middleRange n g).card = (small n (g/2)).card := by
  have he : bottom n g = (small n (g/2)).filter fun D => 7*sInf D.2 ≤ g := by
    ext D
    rw [bottom,small,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1,by have := h.2; omega⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he,middleRange]
  simpa only [not_le] using Finset.card_filter_add_card_filter_not
    (s := small n (g/2)) (fun D => 7*sInf D.2 ≤ g)

lemma insertion_count (g : ℕ) :
    ((bottom g g).filter fun D => sInf D.1 = g).card = (tiny g).card := by
  have he : (bottom g g).filter (fun D => sInf D.1 = g) =
      (layer (g+1) 1).filter fun D => 7*sInf D.2 ≤ g := by
    ext D
    rw [layer_as_filter (by omega),bottom,normed,Finset.mem_filter,Finset.mem_filter,
        Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Nat.add_sub_cancel]
    tauto
  rw [he]
  refine Finset.card_bij' (fun D _ => D.2) (fun S _ => ({g},S)) ?_ ?_ ?_ ?_
  · intro D hd
    obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨(first_character.mp hm).2,hb⟩
  · intro S hs
    obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨first_character.mpr ⟨rfl,hm⟩,hb⟩
  · intro D hd
    exact Prod.ext (first_character.mp (Finset.mem_filter.mp hd).1).1.symm rfl
  · intro S hs; rfl

theorem bottom_le (g : ℕ) (hg : 22 ≤ g) : (bottom g g).card ≤
    2 * (bottom (g-1) g).card + 64 * 2^(g/2-11) := by
  let P := fun x y : ℕ => y < x ∧ 7*y ≤ g
  have h := restricted_bound (g-1) P
  have he : ((inside (g-1)).filter fun D => P (sInf D.1) (sInf D.2)) =
      (bottom g g).filter fun D => ¬ sInf D.1 = g := by
    ext D
    rw [inside,bottom,normed,show g-1+2 = g+1 by omega]
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm,⟨x,hx,hl⟩,_⟩,he,hb⟩
      have := Nat.sInf_le hx
      exact ⟨⟨⟨hm,he⟩,hb⟩,by omega⟩
    · rintro ⟨⟨⟨hd,he⟩,ha⟩,hb⟩
      have hs := (good_of_both hd)
      obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hd
      have hx' := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr hx)
      have := hs.bdX _ hx'
      exact ⟨⟨hd,⟨_,hx',by omega⟩,⟨_,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr hy),by omega⟩⟩,
        he,ha⟩
  have ht : ((both (g-1+1)).filter fun D => P (sInf D.1) (sInf D.2)) =
      bottom (g-1) g := by
    ext D
    simp only [bottom,normed,Finset.mem_filter,P,and_assoc]
  rw [he,ht] at h
  have hp := Finset.card_filter_add_card_filter_not (s := bottom g g) (fun D => sInf D.1 = g)
  rw [insertion_count] at hp
  have := tiny_bound g hg
  omega

def allowance (g : ℕ) := (if Even g then 2118 else 14) * 2^(g/2-11) + 12

lemma balance (g : ℕ) : allowance g + 64 * 2^(g/2-11) = reserve g := by
  unfold allowance reserve
  split <;> omega

theorem extremes (g : ℕ) (hg : 22 ≤ g) :
    (large g (g/2)).card + (bottom g g).card + allowance g ≤
      2 * ((large (g-1) (g/2)).card + (bottom (g-1) g).card) := by
  have := large_bound g hg
  have := bottom_le g hg
  have := balance g
  omega

-- The same g is used on both sides of the inequality to fix the cutoffs.
theorem middle_suffices
    (h : ∀ g, 22 ≤ g → (middleRange g g).card ≤
       2 * (middleRange (g-1) g).card + allowance g) :
    OMA.R_oeis_a343419_R2.H2 := by
  apply lower_suffices
  intro g hg
  rw [← split_lower g g hg,← split_lower (g-1) g hg]
  have := h g hg
  have := bottom_le g hg
  have := balance g
  omega

end
end GapOrder.Apery

namespace GapOrder.Certificate
open Turn
open scoped Classical
noncomputable section

-- The predicates below are the two inputs from the computational proof.
-- All constants are integers. No rounding is used.
def width (g : ℕ) := if Even g ∨ g < 119 then 6 else 8
def radius (g : ℕ) := if Even g then 1 else if g < 119 then 8 else 10
def rate (g : ℕ) :=
  if Even g then (if g < 54 then 1500 else 1700)
  else if g < 25 then 2005 else if g < 27 then 2032 else if g < 29 then 2041
  else if g < 35 then 2257 else if g < 41 then 2400 else if g < 47 then 2550
  else if g < 53 then 2650 else if g < 119 then 2800 else 3120
def part (g b m : ℕ) :=
  if g < 54 then
    (g/2 ≤ m ∧ g+1 ≤ b+6) ∨
    (¬ Even g ∧ m < g/2 ∧ g < 3*m ∧ g+1 ≤ b + min 6 ((m+1)/2))
  else g+1 ≤ b + width g ∧ g/2 ≤ m + radius g ∧ m + (2 * width g - 1) ≤ g

def headSize (g n : ℕ) := ((normed n).filter fun D =>
  sInf D.1 < g ∧ part g (sInf D.1) (sInf D.2)).card

def leftOver (g : ℕ) := ((normed (g+1)).filter fun D =>
  sInf D.1 < g ∧ ¬ part g (sInf D.1) (sInf D.2)).card

def restPrev (g : ℕ) := ((normed g).filter fun D =>
  ¬ part g (sInf D.1) (sInf D.2)).card

def fund (g : ℕ) := 2 * headSize g g - headSize g (g+1)

lemma outside (g : ℕ) (hg : 22 ≤ g) : leftOver g ≤ 2 * restPrev g := by
  let P := fun b m => m < b ∧ ¬ part g b m
  have h := restricted_bound (g-1) P
  have he : ((inside (g-1)).filter fun D => P (sInf D.1) (sInf D.2)).card = leftOver g := by
    unfold leftOver
    congr 1
    ext D
    rw [inside,show g-1+2 = g+1 by omega,normed]
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd,⟨d,hm,hlt⟩,_⟩,hne,hp⟩
      have := Nat.sInf_le hm
      exact ⟨⟨hd,hne⟩,by omega,hp⟩
    · rintro ⟨⟨hd,hne⟩,hlt,hp⟩
      obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hd
      exact ⟨⟨hd,⟨_,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr hx),by omega⟩,
        ⟨_,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr hy),by omega⟩⟩,hne,hp⟩
  have ht : ((both (g-1+1)).filter fun D => P (sInf D.1) (sInf D.2)).card = restPrev g := by
    unfold restPrev
    congr 1
    ext D
    rw [show g-1+1 = g by omega]
    simp only [normed,Finset.mem_filter,P,and_assoc]
  rwa [he,ht] at h

lemma original (g : ℕ) : (normed (g+1)).card =
    (ends g).card + (headSize g (g+1) + leftOver g) := by
  let U := (normed (g+1)).filter fun D => sInf D.1 < g
  have he : ((normed (g+1)).filter fun D => ¬ sInf D.1 < g) = layer (g+1) 1 := by
    ext D
    rw [layer_as_filter (by omega),normed,Finset.mem_filter,Finset.mem_filter,
        Finset.mem_filter,Nat.add_sub_cancel]
    constructor
    · rintro ⟨⟨hd,he⟩,hm⟩
      have hx := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd).2.1)
      have := (good_of_both hd).bdX _ hx
      exact ⟨hd,he,by omega⟩
    · exact fun h => ⟨⟨h.1,h.2.1⟩,by have := h.2.2; omega⟩
  have hh := Finset.card_filter_add_card_filter_not (s := normed (g+1)) (fun D => sInf D.1 < g)
  rw [he,← show F (g+1) 1 = (layer (g+1) 1).card from rfl,first_count,add_comm] at hh
  rw [← hh]
  congr 1
  have ht := Finset.card_filter_add_card_filter_not (s := U)
    (fun D => part g (sInf D.1) (sInf D.2))
  simpa only [U,Finset.filter_filter,headSize,leftOver] using ht.symm

lemma previous (g : ℕ) : (normed g).card = headSize g g + restPrev g := by
  have he : ((normed g).filter fun D => part g (sInf D.1) (sInf D.2)).card =
      headSize g g := by
    unfold headSize
    congr 1
    ext D
    rw [Finset.mem_filter,Finset.mem_filter]
    apply and_congr_right
    intro hd
    have hp := (offset_bounds hd).1
    unfold offset at hp
    exact ⟨fun h => ⟨by omega,h⟩,fun h => h.2⟩
  rw [← he]
  exact (Finset.card_filter_add_card_filter_not _).symm

def FrBound : Prop :=
  ∀ g, 22 ≤ g → 1000 * ((ends g).card + 1) ≤ rate g * 2^(g/2)
def HeadBound : Prop :=
  ∀ g, 22 ≤ g → rate g * 2^(g/2) ≤ 1000 * fund g

theorem from_certificates (h1 : FrBound) (h2 : HeadBound) :
    OMA.R_oeis_a343419_R2.H2 := by
  apply bridge.mpr
  intro n hn
  by_cases hb : n ≤ 22
  · exact initial_mixed n hn hb
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hg : 22 ≤ g := by omega
  have h := le_trans (h1 g hg) (h2 g hg)
  unfold fund at h
  have := outside g hg
  change (both (g+1)).card ≤ 2 * (both (g+1-1)).card
  rw [Nat.add_sub_cancel,card_both,card_both,original,previous]
  omega

end
end GapOrder.Certificate

namespace GapOrder.Certificate
open Turn _root_.GapOrder.Small
open scoped Classical
noncomputable section

lemma empty_local (H k : ℕ) : Local H k 0 ∅ ∅ false false false 2 2 0 0 0 0 := by
  constructor <;> simp [Eval.Bound,Closed,Fit,Ix,Eval.two_bit,St,Eval.Step,Fo,Eval.Force]

lemma one_sided (g : ℕ) (hg : 1 ≤ g) : base (g-1) g 0 ∅ ∅ = layer (g+1) 1 := by
  ext D
  rw [base_mem,Finset.mem_filter,layer_as_filter (by omega),Finset.mem_filter,Nat.add_sub_cancel]
  constructor
  · rintro ⟨⟨hd,hf⟩,_⟩
    have hx := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd).2.1)
    have := (good_of_both hd).bdX _ hx
    obtain ⟨ht,y,hy,he⟩ := hf _ hx
    exact ⟨hd,lt_of_le_of_lt (Nat.sInf_le hy) he,by omega⟩
  · rintro ⟨hd,he,hg'⟩
    have hy := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd).2.2)
    refine ⟨⟨hd,?_⟩,?_,?_⟩
    · intro d hx
      have := Nat.sInf_le hx
      exact ⟨by omega,_,hy,by omega⟩
    · intro d hd'
      exact iff_of_false (fun h => by have := (good_of_both hd).bdX _ h; omega) (fun h => h)
    · intro d hd'
      exact iff_of_false (fun h => by have := (good_of_both hd).bdY _ h; omega) (fun h => h)

def frobeniusCount (g : ℕ) := 1 + scan g (g-1) false false false 2 2 0 0 0 0

theorem frobenius_eq (g : ℕ) (hg : 1 ≤ g) : (ends g).card + 1 = frobeniusCount g := by
  rw [← first_count, F, ← one_sided g hg, count_tail g (by omega) (empty_local (g-1) g),
    Nat.sub_zero,add_comm]
  rfl

set_option maxHeartbeats 40000000 in
theorem frobenius23 : (ends 23).card + 1 = 4096 := by
  rw [frobenius_eq _ (by decide)]
  decide +kernel

set_option maxHeartbeats 40000000 in
theorem frobenius25 : (ends 25).card + 1 = 8273 := by
  rw [frobenius_eq _ (by decide)]
  decide +kernel

end
end GapOrder.Certificate

namespace GapOrder.Certificate
open Turn
open scoped Classical
noncomputable section

theorem fr_remainder
    (h : ∀ g, 22 ≤ g → g ≠ 23 → g ≠ 25 →
       1000 * ((ends g).card + 1) ≤ rate g * 2^(g/2)) : FrBound := by
  intro g hg
  by_cases h23 : g = 23
  · subst g
    rw [frobenius23,rate,if_neg (by norm_num [Nat.even_iff])]
    decide
  by_cases h25 : g = 25
  · subst g
    rw [frobenius25,rate,if_neg (by norm_num [Nat.even_iff])]
    decide
  exact h g hg h23 h25

theorem finish (upper : ∀ g, 22 ≤ g → g ≠ 23 → g ≠ 25 →
       1000 * ((ends g).card + 1) ≤ rate g * 2^(g/2))
    (lower : HeadBound) : OMA.R_oeis_a343419_R2.H2 :=
  from_certificates (fr_remainder upper) lower

end
end GapOrder.Certificate

-- Each tile stores the two threshold levels at complementary residues.

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z L a u : ℕ} {S T : Set ℕ}

def tiles (L : ℕ) := ((Finset.Icc 1 (L+1)) ×ˢ (Finset.Icc 1 (L+1))).filter
  fun p => L < p.1 + p.2
def pairNum (L : ℕ) := (L*L+5*L+2)/2
def singleNum (L : ℕ) := L+1-L/2
def blockNum (L u : ℕ) := pairNum L ^ (u/2) * singleNum L ^ (u%2)

lemma tile_mem : (x,y) ∈ tiles L ↔
    (1 ≤ x ∧ x ≤ L+1) ∧ (1 ≤ y ∧ y ≤ L+1) ∧ L < x+y := by
  simp [tiles,and_assoc]

lemma tiles_count (L : ℕ) : (tiles L).card = pairNum L := by
  let f := fun p : ℕ × ℕ => p.1
  have he := Finset.sum_card_fiberwise_eq_card_filter (tiles L) (Finset.Icc 1 (L+1)) f
  have hmem : ∀ p ∈ tiles L, f p ∈ Finset.Icc 1 (L+1) := fun p hp =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [Finset.filter_true_of_mem hmem] at he
  have row : ∀ x ∈ Finset.Icc 1 (L+1), ((tiles L).filter fun p => f p = x).card =
      (L+1)-(L-x) := by
    intro x hx
    have he' : (tiles L).filter (fun p => f p = x) =
        ({x} : Finset ℕ) ×ˢ Finset.Icc (L-x+1) (L+1) := by
      ext ⟨i,j⟩
      have := Finset.mem_Icc.mp hx
      simp only [Finset.mem_filter,tile_mem,f,Finset.mem_product,
        Finset.mem_singleton,Finset.mem_Icc]
      omega
    rw [he',Finset.card_product,Finset.card_singleton,one_mul,Nat.card_Icc]
    omega
  rw [← he,Finset.sum_congr rfl row]
  have hi : Finset.Icc 1 (L+1) = insert (L+1) (Finset.Icc 1 L) := by
    ext d
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [hi,Finset.sum_insert (by simp)]
  have r : ∀ x ∈ Finset.Icc 1 L, L+1-(L-x) = x+1 := by
    intro x hx
    have := Finset.mem_Icc.mp hx
    omega
  rw [Finset.sum_congr rfl r,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Icc,
    smul_eq_mul,mul_one]
  have hi' : Finset.range (L+1) = insert 0 (Finset.Icc 1 L) := by
    ext d
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
    omega
  have h := Finset.sum_range_id (L+1)
  rw [hi',Finset.sum_insert (by simp),zero_add] at h
  rw [h]
  unfold pairNum
  rw [Nat.add_sub_cancel,mul_comm (L+1),mul_add,mul_one]
  omega

def window (a u : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun i => if a ≤ i ∧ i < a+u then f i else 0

def Valid (L a u : ℕ) (f : ℕ → ℕ) :=
  ∀ i, a ≤ i → i < a+u → (1 ≤ f i ∧ f i ≤ L+1) ∧ L < f i + f (a+a+u-1-i)

lemma window_out {f : ℕ → ℕ} (h : ¬ (a ≤ x ∧ x < a+u)) : window a u f x = 0 :=
  if_neg h
lemma window_in {f : ℕ → ℕ} (h : a ≤ x ∧ x < a+u) : window a u f x = f x :=
  if_pos h

end
end GapOrder.Apery

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z L a u : ℕ} {S T : Set ℕ}

variable {f : ℕ → ℕ}

lemma peel (h : Valid L a (u+2) f) : Valid L (a+1) u f := by
  intro i h1 h2
  rw [show a+1+(a+1)+u-1-i = a+a+(u+2)-1-i by omega]
  exact h i (by omega) (by omega)

lemma sides (h : Valid L a (u+2) f) : (f a, f (a+u+1)) ∈ tiles L := by
  have h1 := h a le_rfl (by omega)
  rw [show a+a+(u+2)-1-a = a+u+1 by omega] at h1
  exact tile_mem.mpr ⟨h1.1,(h _ (by omega) (by omega)).1,h1.2⟩

lemma window_smaller (a u : ℕ) (f : ℕ → ℕ) :
    window (a+1) u (window a (u+2) f) = window (a+1) u f := by
  funext i
  by_cases hi : a+1 ≤ i ∧ i < a+1+u
  · rw [window_in hi,window_in (by omega : a ≤ i ∧ i < a+(u+2)),window_in hi]
  · rw [window_out hi,window_out hi]

lemma split_inj (a u : ℕ) (C : Finset (ℕ → ℕ)) :
    Set.InjOn (fun f : ℕ → ℕ => ((f a,f (a+u+1)),window (a+1) u f))
      ↑(C.image (window a (u+2))) := by
  intro f hf g hg he
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hg
  simp only [Prod.mk.injEq] at he
  funext i
  by_cases hi : i = a
  · exact hi ▸ he.1.1
  by_cases hj : i = a+u+1
  · exact hj ▸ he.1.2
  by_cases ht : a+1 ≤ i ∧ i < a+1+u
  · have := congrFun he.2 i
    rwa [window_in ht,window_in ht] at this
  have hz : ¬ (a ≤ i ∧ i < a+(u+2)) := by omega
  rw [window_out hz,window_out hz]

theorem window_count (C : Finset (ℕ → ℕ)) (h : ∀ f ∈ C, Valid L a u f) :
    (C.image (window a u)).card ≤ blockNum L u := by
  induction u using Nat.strong_induction_on generalizing a with
  | h u ih =>
    match u with
    | 0 =>
      have ht : C.image (window a 0) ⊆ {fun _ => 0} := by
        intro g hg
        obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hg
        exact Finset.mem_singleton.mpr (funext fun i => window_out (by omega))
      simpa [blockNum] using Finset.card_le_card ht
    | 1 =>
      have ht : (C.image (window a 1)).card ≤ (Finset.Icc (L/2+1) (L+1)).card := by
        apply Finset.card_le_card_of_injOn (fun f => f a)
        · intro g hg
          obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
          have hh := h f hf a le_rfl (by omega)
          rw [show a+a+1-1-a = a by omega] at hh
          simp only [Finset.mem_coe,window_in (by omega : a ≤ a ∧ a < a+1),Finset.mem_Icc]
          omega
        · intro f hf g hg he
          obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hg
          funext i
          by_cases hi : i = a
          · exact hi ▸ he
          have hz : ¬ (a ≤ i ∧ i < a+1) := by omega
          rw [window_out hz,window_out hz]
      rw [Nat.card_Icc] at ht
      simp only [blockNum,show 1/2 = (0:ℕ) by decide,pow_zero,one_mul,
        show 1%2 = (1:ℕ) by decide,pow_one,singleNum]
      omega
    | u+2 =>
      have ht : (C.image (window a (u+2))).card ≤
          (tiles L ×ˢ C.image (window (a+1) u)).card := by
        refine Finset.card_le_card_of_injOn _ ?_ (split_inj a u C)
        intro g hg
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
        simp only [Finset.mem_coe,Finset.mem_product,window_smaller,
          window_in (by omega : a ≤ a ∧ a < a+(u+2)),
          window_in (by omega : a ≤ a+u+1 ∧ a+u+1 < a+(u+2))]
        exact ⟨sides (h f hf),Finset.mem_image_of_mem _ hf⟩
      rw [Finset.card_product,tiles_count] at ht
      have hh := ih u (by omega) (a := a+1) (fun f hf => peel (h f hf))
      apply le_trans (le_trans ht (Nat.mul_le_mul_left _ hh))
      unfold blockNum
      rw [show (u+2)/2 = u/2+1 by omega,show (u+2)%2 = u%2 by omega,pow_succ]
      exact le_of_eq (by ring)

end
end GapOrder.Apery

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z L a u : ℕ} {S T : Set ℕ}

def level (g m : ℕ) (S : Set ℕ) (z : ℕ) :=
  if (res m z S).Nonempty then sInf (res m z S) / m
  else (g-z)/m + 1

lemma level_first (h : (res m z S).Nonempty) :
    z + m * level g m S z ∈ S := by
  have ht := Nat.sInf_mem h
  have hh := Nat.mod_add_div (sInf (res m z S)) m
  rw [ht.2] at hh
  rw [level,if_pos h,hh]
  exact ht.1

lemma level_pos (h : S ∈ mult g m) (z : ℕ) : 1 ≤ level g m S z := by
  unfold level
  split
  · rename_i hn
    obtain ⟨_,_,hp,hb⟩ := mult_info h
    exact (Nat.le_div_iff_mul_le hp).mpr (by simpa using hb _ (Nat.sInf_mem hn).1)
  · exact Nat.succ_le_succ (Nat.zero_le _)

lemma level_top (h : S ∈ mult g m) (z : ℕ) : level g m S z ≤ (g-z)/m+1 := by
  by_cases hn : (res m z S).Nonempty
  · have hu := (ends_bounds (mult_info h).1 (level_first (g := g) hn)).2
    apply Nat.le_succ_of_le
    apply (Nat.le_div_iff_mul_le (mult_info h).2.2.1).mpr
    rw [mul_comm]
    omega
  · simp [level,hn]

lemma level_pair (h : S ∈ mult g m) (he : x+y+m*L = g) :
    L < level g m S x + level g m S y := by
  obtain ⟨hs,_,hp,_⟩ := mult_info h
  by_contra! hh
  have occurs (i : ℕ) (hi : i+m*L ≤ g) (hl : level g m S i ≤ L) :
      i + m * level g m S i ∈ S := by
    apply level_first
    by_contra hn
    have : L ≤ (g-i)/m := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; omega)
    rw [level,if_neg hn] at hl
    omega
  have hx := occurs x (by omega) (by omega)
  have hy := occurs y (by omega) (by omega)
  have hb := Nat.mul_le_mul_left m hh
  rw [mul_add] at hb
  have hz := (Finset.mem_filter.mp hs).2.2 _ hx _ hy (by omega)
  apply no_last h hz
  have he' : g = (x+y)+m*L := he.symm
  rw [show x + m * level g m S x + (y + m * level g m S y) =
    x + y + m * (level g m S x + level g m S y) by ring,
    Nat.add_mul_mod_self_left,show g%m = (x+y)%m by
      exact congrArg (·%m) he' |>.trans (Nat.add_mul_mod_self_left _ _ _)]

lemma level_recovers (h : S ∈ mult g m) (ht : T ∈ mult g m) (hx : x ∈ S)
    (he : level g m S (x%m) = level g m T (x%m)) : x ∈ T := by
  have hn : (res m (x%m) S).Nonempty := ⟨x,hx,rfl⟩
  have hv : x%m + m * level g m T (x%m) ≤ x := by
    have he' := Nat.mod_add_div (sInf (res m (x%m) S)) m
    rw [(Nat.sInf_mem hn).2] at he'
    rw [← he,level,if_pos hn,he']
    exact Nat.sInf_le (show x ∈ res m (x%m) S from ⟨hx,rfl⟩)
  have hb := (ends_bounds (mult_info h).1 hx).2
  have hp := (mult_info h).2.2.1
  have hn' : (res m (x%m) T).Nonempty := by
    by_contra he'
    rw [level,if_neg he'] at hv
    have : (g-x%m)/m+1 ≤ (g-x%m)/m :=
      (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; omega)
    omega
  apply forward ht (level_first hn') hv hb.le
  rw [Nat.add_mul_mod_self_left,Nat.mod_mod]

end
end GapOrder.Apery

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z L a u : ℕ} {S T : Set ℕ}

lemma level_valid (h : S ∈ mult g m) (ha : 1 ≤ a) (hu : a+u ≤ m)
    (he : a+a+u-1 + m*L = g) : Valid L a u (level g m S) := by
  intro i hi hj
  have hh : i+(a+a+u-1-i)+m*L = g := by omega
  refine ⟨⟨level_pos h i, le_trans (level_top h i) (Nat.succ_le_succ ?_)⟩,level_pair h hh⟩
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (mult_info h).2.2.1, mul_comm, Nat.mul_succ]
  omega

lemma mult_params (h : S ∈ mult g m) : 0 < g%m ∧ g%m < m ∧ 1 ≤ g/m := by
  obtain ⟨hs,hm,hp,_⟩ := mult_info h
  have hn := no_last h hm
  rw [Nat.mod_self] at hn
  exact ⟨by omega, Nat.mod_lt _ hp, (Nat.le_div_iff_mul_le hp).mpr (by
    simpa using (ends_bounds hs hm).2.le)⟩

lemma valid_one (h : S ∈ mult g m) : Valid (g/m) 1 (g%m-1) (level g m S) := by
  obtain ⟨h1,h2,h3⟩ := mult_params h
  exact level_valid h le_rfl (by omega) (by have := Nat.mod_add_div g m; omega)

lemma valid_two (h : S ∈ mult g m) :
    Valid (g/m-1) (g%m+1) (m-g%m-1) (level g m S) := by
  obtain ⟨h1,h2,h3⟩ := mult_params h
  apply level_valid h (by omega) (by omega)
  have ht := Nat.mod_add_div g m
  have hx : m*(g/m-1)+m = m*(g/m) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h3]
  omega

def duo (g m : ℕ) (S : Set ℕ) :=
  (window 1 (g%m-1) (level g m S), window (g%m+1) (m-g%m-1) (level g m S))

lemma duo_sub (h : S ∈ mult g m) (ht : T ∈ mult g m)
    (he : duo g m S = duo g m T) : S ⊆ T := by
  intro x hx
  have hv := no_last h hx
  have hl := Nat.mod_lt x (mult_info h).2.2.1
  have hb := mult_params h
  by_cases hz : x%m = 0
  · exact forward ht (mult_info ht).2.1 ((mult_info h).2.2.2 x hx)
      (ends_bounds (mult_info h).1 hx).2.le (by rw [Nat.mod_self,hz])
  apply level_recovers h ht hx
  simp only [duo,Prod.mk.injEq] at he
  by_cases hi : x%m < g%m
  · have hw : 1 ≤ x%m ∧ x%m < 1+(g%m-1) := by omega
    have := congrFun he.1 (x%m)
    rwa [window_in hw,window_in hw] at this
  · have hw : g%m+1 ≤ x%m ∧ x%m < g%m+1+(m-g%m-1) := by omega
    have := congrFun he.2 (x%m)
    rwa [window_in hw,window_in hw] at this

def pairBound (g m : ℕ) :=
  blockNum (g/m) (g%m-1) * blockNum (g/m-1) (m-g%m-1)

theorem paired_mult (g m : ℕ) : (mult g m).card ≤ pairBound g m := by
  let C := (mult g m).image (level g m)
  have one : ∀ f ∈ C, Valid (g/m) 1 (g%m-1) f := by
    intro f hf
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hf
    exact valid_one hs
  have two : ∀ f ∈ C, Valid (g/m-1) (g%m+1) (m-g%m-1) f := by
    intro f hf
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hf
    exact valid_two hs
  have hh : (mult g m).card ≤
      (C.image (window 1 (g%m-1)) ×ˢ C.image (window (g%m+1) (m-g%m-1))).card := by
    refine Finset.card_le_card_of_injOn (duo g m) ?_ (fun _ hs _ ht he =>
      Set.Subset.antisymm (duo_sub hs ht he) (duo_sub ht hs he.symm))
    intro S hs
    have hl := Finset.mem_image_of_mem (level g m) hs
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hl,Finset.mem_image_of_mem _ hl⟩
  rw [Finset.card_product] at hh
  exact le_trans hh (Nat.mul_le_mul (window_count C one) (window_count C two))

end
end GapOrder.Apery

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z L a u : ℕ} {S T : Set ℕ}

def above (g : ℕ) := (ends g).filter fun S => g/2 < sInf S

lemma above_count (g : ℕ) : (above g).card + 1 = 2^(g-(g/2+1)) := by
  let I := Finset.Ico (g/2+1) g
  let U := I.powerset.erase ∅
  have eq : U.image (fun s : Finset ℕ => (s : Set ℕ)) = above g := by
    ext S
    rw [Finset.mem_image,above,Finset.mem_filter]
    constructor
    · rintro ⟨T,hT,rfl⟩
      obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hT
      have hn : (T : Set ℕ).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have b (x : ℕ) (hx : x ∈ (T : Set ℕ)) : g/2+1 ≤ x ∧ x < g :=
        Finset.mem_Ico.mp (Finset.mem_powerset.mp ht hx)
      refine ⟨Finset.mem_filter.mpr ⟨mem_pool ?_,hn,?_⟩,(b _ (Nat.sInf_mem hn)).1⟩
      · intro x hx
        have := b x hx
        omega
      · intro x hx y hy hl
        have := b x hx
        have := b y hy
        omega
    · rintro ⟨hs,hh⟩
      let T := I.filter fun x => x ∈ S
      have hm (x : ℕ) (hx : x ∈ S) : x ∈ T := by
        have := Nat.sInf_le hx
        have := ends_bounds hs hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),hx⟩
      obtain ⟨d,hd⟩ := (Finset.mem_filter.mp hs).2.1
      refine ⟨T,Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨d,hm d hd⟩,
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩,?_⟩
      ext x
      exact ⟨fun hx => (Finset.mem_filter.mp hx).2,hm x⟩
  rw [← eq,Finset.card_image_of_injective _ Finset.coe_injective]
  have hne : (∅ : Finset ℕ) ∈ I.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [show U.card + 1 = I.powerset.card from Finset.card_erase_add_one hne,
    Finset.card_powerset,Nat.card_Ico]

theorem frobenius_split (g : ℕ) :
    (ends g).card + 1 = 2^(g-(g/2+1)) + ∑ m ∈ Finset.range (g/2+1), (mult g m).card := by
  have eq := Finset.sum_card_fiberwise_eq_card_filter (ends g) (Finset.range (g/2+1)) sInf
  have ht : (ends g).filter (fun S => sInf S ∈ Finset.range (g/2+1)) =
      (ends g).filter (fun S => ¬ g/2 < sInf S) := by
    ext S
    simp
  rw [ht] at eq
  have h := Finset.card_filter_add_card_filter_not (s := ends g) (fun S => g/2 < sInf S)
  rw [← above_count,← h]
  unfold mult above
  rw [eq]
  omega

def numStep (g m : ℕ) := if g%m = 0 ∨ m < 2 then 0 else pairBound g m

def totalUp (g : ℕ) : ℕ → ℕ
  | 0 => 2^(g-(g/2+1))
  | j+1 => totalUp g j + numStep g j

lemma num_le (g m : ℕ) : (mult g m).card ≤ numStep g m := by
  unfold numStep
  split
  · rename_i he
    have h : mult g m = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hs
      have := mult_params hs
      omega
    simp [h]
  · exact paired_mult g m

theorem frobenius_bound (g : ℕ) : (ends g).card + 1 ≤ totalUp g (g/2+1) := by
  rw [frobenius_split]
  suffices h : ∀ n, 2^(g-(g/2+1)) + ∑ m ∈ Finset.range n, (mult g m).card ≤ totalUp g n from
    h _
  intro n
  induction n with
  | zero => simp [totalUp]
  | succ n ih =>
    rw [totalUp,Finset.sum_range_succ,← add_assoc]
    exact Nat.add_le_add ih (num_le g n)

end
end GapOrder.Apery

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z L a u : ℕ} {S T : Set ℕ}

open _root_.GapOrder.Certificate

def UpperAt (g : ℕ) := 1000 * ((ends g).card + 1) ≤ rate g * 2^(g/2)
def LowerAt (g : ℕ) := rate g * 2^(g/2) ≤ 1000 * fund g

def direct (g : ℕ) : Bool := decide (1000 * totalUp g (g/2+1) ≤ rate g * 2^(g/2))

lemma direct_ok (h : direct g = true) : UpperAt g := by
  exact le_trans (Nat.mul_le_mul_left 1000 (frobenius_bound g)) (of_decide_eq_true h)

def directCase (g : ℕ) := Even g ∧ (g ≤ 42 ∨ g = 48 ∨ g = 54)

set_option maxHeartbeats 10000000 in
theorem direct_short (h : 22 ≤ g) (hd : directCase g) : UpperAt g := by
  apply direct_ok
  obtain ⟨⟨k,hk⟩,hd⟩ := hd
  have H : g = 22 ∨ g = 24 ∨ g = 26 ∨ g = 28 ∨ g = 30 ∨ g = 32 ∨ g = 34 ∨
      g = 36 ∨ g = 38 ∨ g = 40 ∨ g = 42 ∨ g = 48 ∨ g = 54 := by omega
  rcases H with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel

theorem upper_input (h : ∀ g, 22 ≤ g → ¬ directCase g → g ≠ 23 → g ≠ 25 →
    UpperAt g) : FrBound := by
  apply fr_remainder
  intro g hg h23 h25
  by_cases hd : directCase g
  · exact direct_short hg hd
  exact h g hg hd h23 h25

end
end GapOrder.Apery

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z L a u : ℕ} {S T : Set ℕ}

open _root_.GapOrder.Certificate _root_.GapOrder.Small

def corner (g n : ℕ) := ((normed n).filter fun D =>
  sInf D.1 < g ∧ g/2 ≤ sInf D.2 ∧ g+1 ≤ sInf D.1 + 6).card
def edge (g : ℕ) := ((ends g).filter fun S => g/2 ≤ sInf S).card

lemma edge_includes (g : ℕ) : 2^(g-(g/2+1)) ≤ edge g + 1 := by
  rw [← above_count]
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro S hs
  obtain ⟨he,hm⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨he,le_of_lt hm⟩

lemma corner_current (hg : 22 ≤ g) :
    (arena g (g/2) (g-11)).card = corner g (g+1) + edge g := by
  let C := arena g (g/2) (g-11)
  have hi : (C.filter fun D => sInf D.1 < g).card = corner g (g+1) := by
    unfold corner
    congr 1
    ext D
    simp only [C,arena,Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hd,hm,hb⟩,hl⟩ => ⟨hd,hl,hm,by omega⟩
    · exact fun ⟨hd,hl,hm,hb⟩ => ⟨⟨hd,hm,by omega⟩,hl⟩
  have ht : C.filter (fun D => ¬ sInf D.1 < g) =
      (layer (g+1) 1).filter (fun D => g/2 ≤ sInf D.2) := by
    ext D
    rw [layer_as_filter (by omega)]
    simp only [C,arena,normed,Finset.mem_filter,Nat.add_sub_cancel]
    constructor
    · rintro ⟨⟨⟨hd,he⟩,hm,_⟩,hl⟩
      have hx := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd).2.1)
      have := (good_of_both hd).bdX _ hx
      exact ⟨⟨hd,he,by omega⟩,hm⟩
    · exact fun ⟨⟨hd,he,hb⟩,hm⟩ => ⟨⟨⟨hd,he⟩,hm,by omega⟩,by omega⟩
  have he : ((layer (g+1) 1).filter fun D => g/2 ≤ sInf D.2).card = edge g := by
    unfold edge
    refine Finset.card_bij' (fun D _ => D.2) (fun S _ => ({g},S)) ?_ ?_ ?_ ?_
    · intro D hd
      obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨(first_character.mp hm).2,hb⟩
    · intro S hs
      obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨first_character.mpr ⟨rfl,hm⟩,hb⟩
    · intro D hd
      exact Prod.ext (first_character.mp (Finset.mem_filter.mp hd).1).1.symm rfl
    · intro S hs; rfl
  have hh := Finset.card_filter_add_card_filter_not (s := C) (fun D => sInf D.1 < g)
  rw [hi,ht,he] at hh
  exact hh.symm

lemma corner_previous (hg : 22 ≤ g) :
    (arena (g-1) (g/2) (g-11)).card = corner g g := by
  unfold corner arena
  rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
  congr 1
  ext D
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd,hm,hb⟩
    have := (offset_bounds hd).1
    unfold offset at this
    exact ⟨hd,by omega,hm,by omega⟩
  · exact fun ⟨hd,_,hm,hb⟩ => ⟨hd,hm,by omega⟩

lemma corner_eq (hg : 22 ≤ g) :
    2 * corner g g = corner g (g+1) + edge g + reserve g := by
  have hc := arena_reserve g hg
  rw [corner_current hg,corner_previous hg] at hc
  exact hc.symm

lemma even_lower_short (hg : 22 ≤ g) (hs : g < 54) (he : Even g) : LowerAt g := by
  have eq (n : ℕ) : headSize g n = corner g n := by
    simp only [headSize,corner,part,if_pos hs,he,not_true_eq_false,false_and,or_false]
  have hh := corner_eq hg
  have hl := edge_includes g
  unfold LowerAt fund
  rw [eq,eq,rate,if_pos he,if_pos hs]
  rw [reserve,if_pos he] at hh
  obtain ⟨k,hk⟩ := he
  have ha : 2^(g/2) = 2^(g/2-11) * (2048:ℕ) := by
    rw [show (2048:ℕ) = 2^11 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  have hb : 2^(g-(g/2+1)) = 2^(g/2-11) * (1024:ℕ) := by
    rw [show (1024:ℕ) = 2^10 by decide,← pow_add,show g/2-11+10 = g-(g/2+1) by omega]
  omega

end
end GapOrder.Apery

namespace GapOrder.Apery
open Turn
open scoped Classical
noncomputable section
variable {g m x y z L a u : ℕ} {S T : Set ℕ}

open _root_.GapOrder.Certificate

theorem short_result (hg : 22 ≤ g) (hs : g < 54) (hd : directCase g) :
    (both (g+1)).card ≤ 2 * (both g).card := by
  have he : 1000 * ((ends g).card + 1) ≤ 1000 * fund g :=
    le_trans (direct_short hg hd) (even_lower_short hg hs hd.1)
  unfold fund at he
  have := outside g hg
  rw [card_both,card_both,original,previous]
  omega

theorem base_advanced (n : ℕ) (hn : 16 ≤ n)
    (h : n ≤ 22 ∨ (n ≤ 43 ∧ Odd n) ∨ n = 49) :
    (both n).card ≤ 2 * (both (n-1)).card := by
  by_cases hs : n ≤ 22
  · exact initial_mixed n hn hs
  have hh : Even (n-1) := by
    rw [Nat.even_iff]
    rcases h with h|⟨_,⟨k,hk⟩⟩|h <;> omega
  have he := short_result (g := n-1) (by omega) (by omega) ⟨hh,by omega⟩
  rw [Nat.sub_add_cancel (by omega)] at he
  exact he

theorem finish_advanced
    (up : ∀ g, 22 ≤ g → ¬ directCase g → g ≠ 23 → g ≠ 25 → UpperAt g)
    (lo : ∀ g, 22 ≤ g → (54 ≤ g ∨ ¬ Even g) → LowerAt g) :
    OMA.R_oeis_a343419_R2.H2 := by
  apply from_certificates (upper_input up)
  intro g hg
  by_cases hs : g < 54
  · by_cases he : Even g
    · exact even_lower_short hg hs he
    · exact lo g hg (Or.inr he)
  · exact lo g hg (Or.inl (by omega))

end
end GapOrder.Apery

-- The low part of a profile forces entries of the final window via sums.

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

def Bits (m : ℕ) (B : Set ℕ) (s : ℕ) := ∀ i, s.testBit i = true ↔ m+i ∈ B
def RangeAt (m t : ℕ) (B : Set ℕ) := m ∈ B ∧ ∀ x ∈ B, m ≤ x ∧ x ≤ t

lemma force_sum : Force B ∅ i ↔ ∃ u ∈ B, ∃ y ∈ B, 0 < u ∧ 0 < y ∧ u+y = i := by
  constructor
  · rintro ⟨u,hu,y,hy,z,hz,h1,h2,he⟩
    have hz0 : z = 0 := hz.resolve_right (fun h => h)
    exact ⟨u,hu,y,hy,by omega,by omega,by omega⟩
  · rintro ⟨u,hu,y,hy,h1,h2,he⟩
    exact ⟨u,hu,y,hy,0,Or.inl rfl,h1,h2,he⟩

lemma bits_add (h : Bits m B s) (d : ℕ) :
    Bits m (insert (m+d) B) (s ||| 2^d) := by
  intro i
  rw [Nat.testBit_or,Bool.or_eq_true,h,Nat.testBit_two_pow,decide_eq_true_eq,
    Set.mem_insert_iff,or_comm]
  apply or_congr_left
  omega

lemma sum_add (hm : 0 < m) (hb : RangeAt m t B) :
    Force (insert (m+d) B) ∅ i ↔
    Force B ∅ i ∨ ∃ y ∈ insert (m+d) B, m+d+y = i := by
  rw [force_sum,force_sum]
  constructor
  · rintro ⟨u,hu,y,hy,h1,h2,he⟩
    rcases hu with rfl|hu
    · exact Or.inr ⟨y,hy,he⟩
    rcases hy with rfl|hy
    · exact Or.inr ⟨u,Or.inr hu,by omega⟩
    exact Or.inl ⟨u,hu,y,hy,h1,h2,he⟩
  · rintro (⟨u,hu,y,hy,h1,h2,he⟩|⟨y,hy,he⟩)
    · exact ⟨u,Or.inr hu,y,Or.inr hy,h1,h2,he⟩
    · have h : 0 < y := by
        rcases hy with rfl|hy
        · omega
        have := hb.2 y hy
        omega
      exact ⟨m+d,Or.inl rfl,y,hy,by omega,h,he⟩

lemma fo_add (hm : 0 < m) (hc : c < m+m) (hb : RangeAt m t B)
    (hs : Bits m B s) (hr : Fo K c B ∅ r) (d : ℕ) :
    Fo K c (insert (m+d) B) ∅ (r ||| ((s ||| 2^d) <<< (m+m-(c+1)+d))) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true,hr i hi,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq,bits_add hs,sum_add hm hb]
  apply or_congr_right
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨_,h2,by omega⟩
  · rintro ⟨y,hy,he⟩
    have h : m ≤ y := by
      rcases hy with rfl|hy
      · omega
      exact (hb.2 _ hy).1
    exact ⟨by omega,by rwa [show m+(i-(m+m-(c+1)+d)) = y by omega]⟩

lemma fo_far (hr : Fo K c B ∅ r) (hb : RangeAt m t B) (hl : c+K ≤ m+t) :
    Fo K c (insert (t+1) B) ∅ r := by
  intro i hi
  rw [hr i hi,force_sum,force_sum]
  constructor
  · rintro ⟨u,hu,y,hy,h1,h2,he⟩
    exact ⟨u,Or.inr hu,y,Or.inr hy,h1,h2,he⟩
  · rintro ⟨u,hu,y,hy,h1,h2,he⟩
    have h := hb.2 m hb.1
    rcases hu with rfl|hu <;> rcases hy with rfl|hy
    · omega
    · have := hb.2 _ hy; omega
    · have := hb.2 _ hu; omega
    exact ⟨u,hu,y,hy,h1,h2,he⟩

lemma RangeAt.skip (hb : RangeAt m t B) : RangeAt m (t+1) B :=
  ⟨hb.1,fun x hx => ⟨(hb.2 x hx).1,Nat.le_succ_of_le (hb.2 x hx).2⟩⟩
lemma RangeAt.take (hb : RangeAt m t B) : RangeAt m (t+1) (insert (t+1) B) := by
  refine ⟨Or.inr hb.1,?_⟩
  rintro x (rfl|hx)
  · have := hb.2 _ hb.1
    omega
  · exact hb.skip.2 _ hx

lemma branch (hm : 0 < m) (hb : RangeAt m t B) (ht : t < H) (n : ℕ) :
    (base H n t ∅ B).card = (base H n (t+1) ∅ B).card +
      (base H n (t+1) ∅ (insert (t+1) B)).card := by
  let T := base H n t ∅ B
  have he (b : Bool) : base H n (t+1) ∅ (put t B b) =
      T.filter (fun D => t+1 ∈ D.2 ↔ b = true) := by
    have hbt : Bound t B := fun x hx => ⟨lt_of_lt_of_le hm (hb.2 x hx).1,(hb.2 x hx).2⟩
    ext D
    rw [Finset.mem_filter,base_mem,follow_next hbt]
    change _ ↔ D ∈ base H n t ∅ B ∧ _
    rw [base_mem]
    constructor
    · rintro ⟨hd,hx,hy,hb'⟩
      exact ⟨⟨hd,fun d h => hx d (by omega),hy⟩,hb'⟩
    · rintro ⟨⟨hd,hx,hy⟩,hb'⟩
      refine ⟨hd,?_,hy,hb'⟩
      intro d h
      exact iff_of_false (fun hx' => by
        have := ((Finset.mem_filter.mp hd).2 d hx').1
        omega) (fun h => h)
  have h0 := he false
  have h1 := he true
  have hz : put t B false = B := by ext; simp [put]
  have ho : put t B true = insert (t+1) B := by ext; simp [put,or_comm]
  rw [hz] at h0
  rw [ho] at h1
  simp only [Bool.false_eq_true,iff_false,iff_true] at h0 h1
  rw [h0,h1,add_comm]
  exact (Finset.card_filter_add_card_filter_not _).symm

lemma local_prefix (hb : RangeAt m c B) (hc : c < m+m) (hk : k ≤ m)
    (_hK : 0 < k) (hh : k ≤ 2*v+1) (hr : Fo k c B ∅ r) :
    Local (c+v) k c ∅ B (decide (c ∈ B)) false true 0 0 0 0 0 r := by
  have := hb.2 _ hb.1
  refine ⟨by simp [Bound],?_,by simp,by simp [Closed],?_,by simp [Fit],by simp,by simp,
    by simp [show B.Nonempty from ⟨_,hb.1⟩],?_,?_,by simp [St,Step],?_,by simp [Fo,Force],hr⟩
  · intro x hx
    have := hb.2 x hx
    omega
  · intro u hu y hy z hz h1 h2 hl
    have := hb.2 _ hu
    have := hb.2 _ hy
    have hz0 : z = 0 := hz.resolve_right (fun e => e)
    omega
  · intro i hi
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨z,hz,he⟩
    have hz0 : z = 0 := hz.resolve_right (fun e => e)
    omega
  · intro i hi
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨z,hz|hz,he⟩
    · omega
    · have := hb.2 _ hz
      omega
  · intro i hi
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨u,hu,z,hz,_,he⟩
    have := hb.2 _ hu
    have hz0 : z = 0 := hz.resolve_right (fun e => e)
    omega

def suffixCount (k v r : ℕ) := scan k v false false true 0 0 0 0 0 r

lemma fixed_prefix (hb : RangeAt m c B) (hc : c < m+m) (hk : k ≤ m)
    (hK : 0 < k) (hh : k ≤ 2*v+1) (hr : Fo k c B ∅ r) :
    (base (c+v) (c+k) c ∅ B).card = suffixCount k v r := by
  rw [count_tail k rfl (local_prefix hb hc hk hK hh hr),Nat.add_sub_cancel_left]
  cases k with
  | zero => omega
  | succ k => rfl

lemma free_range (j : ℕ) (hc : c < m+m) (hk : k ≤ m) (hK : 0 < k) (hh : k ≤ 2*v+1)
    (ht : t+j = c) (hf : c+k ≤ m+t) (hb : RangeAt m t B) (hr : Fo k c B ∅ r) :
    (base (c+v) (c+k) t ∅ B).card = 2^j * suffixCount k v r := by
  induction j generalizing t B with
  | zero =>
    rw [Nat.add_zero] at ht
    subst t
    rw [pow_zero,one_mul]
    exact fixed_prefix hb hc hk hK hh hr
  | succ j ih =>
    rw [branch (by omega) hb (by omega),ih (by omega) (by omega) hb.skip hr,
      ih (by omega) (by omega) hb.take (fo_far hr hb hf),pow_succ]
    ring

def enumerate (k v a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, R => suffixCount k v R
  | j+1, d, S, R =>
    enumerate k v a j (d+1) S R +
    enumerate k v a j (d+1) (S ||| 2^d) (R ||| ((S ||| 2^d) <<< (a+d)))

lemma counted (j : ℕ) (hc : c < m+m) (hk : k ≤ m) (hK : 0 < k) (hh : k ≤ 2*v+1)
    (ht : t+j = m+w) (hf : c+k ≤ m+m+w) (hw : m+w ≤ c) (hb : RangeAt m t B)
    (hs : Bits m B s) (hr : Fo k c B ∅ r) :
    (base (c+v) (c+k) t ∅ B).card =
      2^(c-(m+w)) * enumerate k v (m+m-(c+1)) j (t+1-m) s r := by
  induction j generalizing t B r s with
  | zero =>
    rw [enumerate]
    exact free_range _ hc hk hK hh (by omega) (by omega) hb hr
  | succ j ih =>
    have := hb.2 _ hb.1
    have he : t+1 = m+(t+1-m) := by omega
    have hs' : Bits m (insert (t+1) B) (s ||| 2^(t+1-m)) := by
      have ha := bits_add hs (t+1-m)
      rw [← he] at ha
      exact ha
    have hr' : Fo k c (insert (t+1) B) ∅
        (r ||| ((s ||| 2^(t+1-m)) <<< (m+m-(c+1)+(t+1-m)))) := by
      have ha := fo_add (by omega) hc hb hs hr (t+1-m)
      rw [← he] at ha
      exact ha
    rw [branch (by omega) hb (by omega),ih (by omega) hb.skip hs hr,
      ih (by omega) hb.take hs' hr',enumerate,mul_add,show t+1+1-m = t+1-m+1 by omega]

def coeff (w K H k : ℕ) :=
  enumerate k (K-H) (K-(w+1)) w 1 1 (2^(K-(w+1)))

lemma singleton_bits (m : ℕ) : Bits m {m} 1 := by
  intro i
  rw [show (1:ℕ) = 2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq,Set.mem_singleton_iff]
  omega

lemma singleton_fo (hm : 0 < m) (hc : c < m+m) (k : ℕ) :
    Fo k c {m} ∅ (2^(m+m-(c+1))) := by
  intro i _
  rw [Nat.testBit_two_pow,decide_eq_true_eq,force_sum]
  simp only [Set.mem_singleton_iff,exists_eq_left]
  omega

end
end GapOrder.Strips

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

def strip (g m H n : ℕ) := (normed (n+1)).filter fun D =>
  sInf D.2 = m ∧ g+1 ≤ sInf D.1 + H

lemma base_single (_hm : m ≤ g-H) (hh : H ≤ g) (n : ℕ) :
    strip g m H n = base (g-H) n m ∅ {m} := by
  ext D
  rw [strip,Finset.mem_filter,normed,Finset.mem_filter,base_mem,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hd,he⟩,hm',hb⟩
    have hmin := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd).2.2)
    rw [hm'] at hmin
    refine ⟨⟨hd,fun x hx => ?_⟩,?_,?_⟩
    · have := Nat.sInf_le hx
      exact ⟨by omega,m,hmin,by omega⟩
    · intro x ht
      exact iff_of_false (fun hx => by have := Nat.sInf_le hx; omega) (fun h => h)
    · intro x ht
      rw [Set.mem_singleton_iff]
      exact ⟨fun hx => by have := Nat.sInf_le hx; omega,fun h => h.symm ▸ hmin⟩
  · rintro ⟨⟨hd,hf⟩,_,hy⟩
    have hx := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd).2.1)
    obtain ⟨hx',y,hy',hl⟩ := hf _ hx
    have hmy := Nat.sInf_le hy'
    refine ⟨⟨hd,by omega⟩,?_,by omega⟩
    have h : m ∈ D.2 := (hy m le_rfl).mpr rfl
    exact Set.mem_singleton_iff.mp ((hy _ (Nat.sInf_le h)).mp (Nat.sInf_mem ⟨_,h⟩))

theorem strip_count (hg : g = m+m+w) (hw : w < K) (hm : K ≤ m) (hh : H ≤ K)
    (hk : 0 < k) (hk' : k ≤ K) (ht : 2*H ≤ K+1) :
    (strip g m H (g-K+k)).card = 2^(m-K) * coeff w K H k := by
  rw [base_single (by omega) (by omega),show g-H = g-K+(K-H) by omega]
  have hb : RangeAt m m {m} := ⟨rfl,fun x hx => by
    have : x = m := hx
    omega⟩
  have h := counted w (c := g-K) (k := k) (v := K-H) (w := w) (by omega) (by omega)
    hk (by omega) rfl (by omega) (by omega) hb (singleton_bits m)
    (singleton_fo (by omega) (by omega) k)
  rw [show g-K-(m+w) = m-K by omega,show m+m-(g-K+1) = K-(w+1) by omega,
    show m+1-m = 1 by omega] at h
  exact h

def narrow (g m H n : ℕ) :=
  ((strip g m H n).filter fun D => sInf D.1 < g).card

lemma no_new (hg : 0 < g) : narrow g m H (g-1) = (strip g m H (g-1)).card := by
  unfold narrow
  rw [Finset.filter_true_of_mem]
  intro D hd
  have h := (offset_bounds (Finset.mem_filter.mp hd).1).1
  unfold offset at h
  omega

lemma no_new_top (hh : 1 ≤ H) :
    narrow g m H g + (strip g m 1 g).card = (strip g m H g).card := by
  have he : (strip g m H g).filter (fun D => ¬ sInf D.1 < g) = strip g m 1 g := by
    ext D
    simp only [strip,Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hd,he,_⟩,hl⟩ => ⟨hd,he,by omega⟩
    · exact fun ⟨hd,he,hl⟩ => ⟨⟨hd,he,by omega⟩,by omega⟩
  unfold narrow
  rw [← he]
  exact Finset.card_filter_add_card_filter_not _

def depth (w H : ℕ) := max (w+1) (2*H-1)
def unitGain (w H : ℕ) := let K := depth w H
  2 * coeff w K H (K-1) + coeff w K 1 K - coeff w K H K

theorem narrow_gain (he : g = m+m+w) (hw : w < m) (hh : 2 ≤ H) (hm : 2*H-1 ≤ m) :
    2 * narrow g m H (g-1) - narrow g m H g = 2^(m-depth w H) * unitGain w H := by
  let K := depth w H
  have hk : K = max (w+1) (2*H-1) := rfl
  have ha := strip_count (K := K) (k := K-1) (H := H) he (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hb := strip_count (K := K) (k := K) (H := H) he (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hc := strip_count (K := K) (k := K) (H := 1) he (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [show g-K+(K-1) = g-1 by omega] at ha
  rw [show g-K+K = g by omega] at hb hc
  have hl := no_new_top (g := g) (m := m) (H := H) (by omega)
  rw [hc,hb] at hl
  rw [no_new (by omega),ha]
  change _ = 2^(m-K) * (2 * coeff w K H (K-1) + coeff w K 1 K - coeff w K H K)
  rw [Nat.mul_sub_left_distrib,mul_add,mul_left_comm (2^(m-K)) 2]
  omega

end
end GapOrder.Strips

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

open _root_.GapOrder.Certificate _root_.GapOrder.Apery
variable {P Q R : ℕ → ℕ → Prop}

def mass (g n : ℕ) (P : ℕ → ℕ → Prop) :=
  ((normed (n+1)).filter fun D => sInf D.1 < g ∧ P (sInf D.1) (sInf D.2)).card

def gain (g : ℕ) (P : ℕ → ℕ → Prop) := 2 * mass g (g-1) P - mass g g P

lemma mass_bound (hg : 0 < g) (P : ℕ → ℕ → Prop) :
    mass g g P ≤ 2 * mass g (g-1) P := by
  let A := fun b m => m < b ∧ P b m
  have h := restricted_bound (g-1) A
  have he : ((inside (g-1)).filter fun D => A (sInf D.1) (sInf D.2)).card = mass g g P := by
    unfold mass
    congr 1
    ext D
    rw [inside,show g-1+2 = g+1 by omega,normed]
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd,⟨d,hm,hlt⟩,_⟩,hne,hp⟩
      have := Nat.sInf_le hm
      exact ⟨⟨hd,hne⟩,by omega,hp⟩
    · rintro ⟨⟨hd,he⟩,hlt,hp⟩
      obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hd
      exact ⟨⟨hd,⟨_,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr hx),by omega⟩,
        ⟨_,Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr hy),by omega⟩⟩,he,hp⟩
  have ht : ((both (g-1+1)).filter fun D => A (sInf D.1) (sInf D.2)).card =
      mass g (g-1) P := by
    unfold mass
    congr 1
    ext D
    rw [normed,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨hd,he,hp⟩
      have ht := (offset_bounds (n := g-1+1) (D := D) (Finset.mem_filter.mpr ⟨hd,he⟩)).1
      unfold offset at ht
      exact ⟨⟨hd,he⟩,by omega,hp⟩
    · exact fun ⟨⟨hd,he⟩,_,hp⟩ => ⟨hd,he,hp⟩
  rwa [he,ht] at h

lemma mass_split (g n : ℕ) (he : ∀ b m, R b m ↔ P b m ∨ Q b m)
    (hd : ∀ b m, P b m → Q b m → False) :
    mass g n R = mass g n P + mass g n Q := by
  let U := (normed (n+1)).filter fun D => sInf D.1 < g ∧ R (sInf D.1) (sInf D.2)
  let S := fun D : Profile => P (sInf D.1) (sInf D.2)
  have hp : (U.filter S).card = mass g n P := by
    unfold mass
    congr 1
    ext D
    simp only [U,S,Finset.mem_filter,he]
    tauto
  have hq : (U.filter fun D => ¬ S D).card = mass g n Q := by
    unfold mass
    congr 1
    ext D
    simp only [U,S,Finset.mem_filter,he]
    have := hd (sInf D.1) (sInf D.2)
    tauto
  rw [← hp,← hq]
  exact (Finset.card_filter_add_card_filter_not _).symm

lemma gain_split (hg : 0 < g) (he : ∀ b m, R b m ↔ P b m ∨ Q b m)
    (hd : ∀ b m, P b m → Q b m → False) :
    gain g R = gain g P + gain g Q := by
  unfold gain
  rw [mass_split _ _ he hd,mass_split g g he hd]
  have := mass_bound hg P
  have := mass_bound hg Q
  omega

lemma gain_mono (hg : 0 < g) (hp : ∀ b m, P b m → R b m) : gain g P ≤ gain g R := by
  have h := gain_split (P := P) (Q := fun b m => R b m ∧ ¬ P b m) (R := R)
    hg (by intro b m; have := hp b m; tauto) (by tauto)
  omega

lemma gain_part (hg : 0 < g) : gain g (part g) = fund g := by
  unfold gain mass fund headSize
  rw [Nat.sub_add_cancel hg]

def row (g m H b y : ℕ) := y = m ∧ g+1 ≤ b + H

lemma row_mass (g m H n : ℕ) : mass g n (row g m H) = narrow g m H n := by
  unfold mass narrow
  congr 1
  ext D
  rw [strip,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
  unfold row
  tauto

lemma row_gain (he : g = m+m+w) (hw : w < m) (hh : 2 ≤ H) (hm : 2*H-1 ≤ m) :
    gain g (row g m H) = 2^(m-depth w H) * unitGain w H := by
  rw [gain,row_mass,row_mass,narrow_gain he hw hh hm]

open _root_.GapOrder.Certificate _root_.GapOrder.Apery

lemma high_strip (hk : 0 < k) (hk' : k ≤ K) (hm : K ≤ m) (hg : m+K ≤ g)
    (hu : g < m+m) (hh : H ≤ K) (ht : 2*H ≤ K+1) :
    (strip g m H (g-K+k)).card = 2^(g-K-m) * suffixCount k (K-H) 0 := by
  rw [base_single (by omega) (by omega),show g-H = g-K+(K-H) by omega]
  have hb : RangeAt m m {m} := ⟨rfl,fun x hx => by
    have : x = m := hx
    omega⟩
  have hr : Fo k (g-K) {m} ∅ 0 := by
    intro i hi
    rw [force_sum]
    refine iff_of_false (by simp) ?_
    rintro ⟨x,hx,y,hy,_,_,he⟩
    have : x = m := hx
    have : y = m := hy
    omega
  exact free_range _ (by omega) (by omega) hk (by omega) (by omega) (by omega) hb hr

def topUnit (K H : ℕ) :=
  2 * suffixCount (K-1) (K-H) 0 + suffixCount K (K-1) 0 - suffixCount K (K-H) 0

lemma top_row (hm : K ≤ m) (hg : m+K ≤ g) (hu : g < m+m)
    (hh : 2 ≤ H) (ht : 2*H ≤ K+1) :
    gain g (row g m H) = 2^(g-K-m) * topUnit K H := by
  have ha := high_strip (k := K-1) (H := H) (by omega) (by omega) hm hg hu (by omega) ht
  have hb := high_strip (k := K) (H := H) (by omega) (by omega) hm hg hu (by omega) ht
  have hc := high_strip (k := K) (H := 1) (by omega) (by omega) hm hg hu (by omega) (by omega)
  rw [show g-K+(K-1) = g-1 by omega] at ha
  rw [show g-K+K = g by omega] at hb hc
  have hl := no_new_top (g := g) (m := m) (H := H) (by omega)
  rw [hc,hb] at hl
  rw [gain,row_mass,row_mass,no_new (by omega),ha,topUnit,
    Nat.mul_sub_left_distrib,mul_add,mul_left_comm (2^(g-K-m)) 2]
  omega

def top (g K H a b y : ℕ) := a < y ∧ y+K ≤ g ∧ g+1 ≤ b+H

lemma top_sum (j : ℕ) (ha : K ≤ m) (hg : m+K+j = g) (hu : g < m+m+2)
    (hh : 2 ≤ H) (ht : 2*H ≤ K+1) :
    gain g (top g K H m) + topUnit K H = 2^j * topUnit K H := by
  induction j generalizing m with
  | zero =>
    have hzero (n : ℕ) : mass g n (top g K H m) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro D hd
      obtain ⟨_,_,h1,h2,_⟩ := Finset.mem_filter.mp hd
      omega
    rw [gain,hzero,hzero,mul_zero,Nat.sub_zero,zero_add,pow_zero,one_mul]
  | succ j ih =>
    have h := ih (m := m+1) (by omega) (by omega) (by omega)
    have hs := gain_split (R := top g K H m) (P := row g (m+1) H) (Q := top g K H (m+1))
      (by omega : 0 < g) (by unfold top row; intro b y; omega) (by unfold top row; intros; omega)
    have hr := top_row (K := K) (m := m+1) (g := g) (by omega) (by omega) (by omega) hh ht
    rw [show g-K-(m+1) = j by omega] at hr
    rw [hs,hr,add_assoc,h,pow_succ]
    ring

set_option maxHeartbeats 60000000 in
theorem even_units : topUnit 11 6 = 858 ∧ unitGain 0 6 = 2348 ∧ unitGain 2 6 = 1264 := by
  constructor
  · decide +kernel
  constructor <;> decide +kernel

lemma even_head_eq (hg : 54 ≤ g) (he : Even g) :
    fund g = gain g (row g (g/2-1) 6) + (gain g (row g (g/2) 6) + gain g (top g 11 6 (g/2))) := by
  let T := fun b m => g/2 ≤ m ∧ m+11 ≤ g ∧ g+1 ≤ b+6
  have eq := gain_split (R := part g) (P := row g (g/2-1) 6) (Q := T)
    (by omega : 0 < g) (by
      intro b m
      simp only [part,if_neg (by omega : ¬ g < 54),width,he,true_or,if_true,radius,T,row]
      omega) (by unfold T row; intros; omega)
  have eq' := gain_split (R := T) (P := row g (g/2) 6) (Q := top g 11 6 (g/2))
    (by omega : 0 < g) (by unfold T row top; intro b m; omega) (by unfold top row; intros; omega)
  rw [← gain_part (by omega),eq,eq']

theorem lower_even_large (hg : 54 ≤ g) (he : Even g) : LowerAt g := by
  obtain ⟨t,ht⟩ := he
  have he : Even g := ⟨t,ht⟩
  have hx := row_gain (m := g/2) (w := 0) (H := 6) (g := g)
    (by omega) (by omega) (by omega) (by omega)
  have hy := row_gain (m := g/2-1) (w := 2) (H := 6) (g := g)
    (by omega) (by omega) (by omega) (by omega)
  have hz := top_sum (g/2-11) (m := g/2) (K := 11) (H := 6) (g := g)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hu,h0,h2⟩ := even_units
  rw [h0,show depth 0 6 = 11 by decide] at hx
  rw [h2,show depth 2 6 = 11 by decide,show g/2-1-11 = g/2-12 by omega] at hy
  rw [hu] at hz
  have hp : 2^(g/2) = (2:ℕ)^(g/2-12) * 4096 := by
    rw [show (4096:ℕ) = 2^12 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  have hq : 2^(g/2-11) = (2:ℕ)^(g/2-12) * 2 := by
    rw [← pow_succ,show g/2-12+1 = g/2-11 by omega]
  have hr : (2:ℕ)^2 ≤ 2^(g/2-12) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold LowerAt
  rw [rate,if_pos he,if_neg (by omega),even_head_eq hg he]
  omega

theorem lower_even (hg : 22 ≤ g) (he : Even g) : LowerAt g := by
  rcases lt_or_ge g 54 with hs|hs
  · exact even_lower_short hg hs he
  · exact lower_even_large hs he

end
end GapOrder.Strips

-- A base-2^24 digit holds one count. Entry tracks the absence of carries.

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

def rad : ℕ := 16777216
def span (k : ℕ) := 1 <<< (24 * 2^k : ℕ)
def index : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, r => (if r.testBit 0 then 2^k else 0) + index k (r >>> 1)
def digit (p i : ℕ) := (p >>> (24*i)) % rad

def pack : ℕ → ℕ → Bool → Bool → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, l, r, s, _, _, _, _, _, _ => if l && r && s then 1 else 0
  | k+1, v, _, r, s, p, q, x, y, f, g =>
    (if f.testBit 0 || g.testBit 0 then 0 else
      pack k (v-1) false r s (p <<< 1) (q <<< 1) x y (f >>> 1) (g >>> 1)) +
    (if g.testBit 0 || !(v == 0 && s) then 0 else
      pack k (v-1) true true s ((p <<< 1) ||| 2) (q <<< 1) (x ||| q) y ((f ||| (x ||| q)) >>> 1) (g >>> 1)) +
    (if f.testBit 0 then 0 else
      let A := pack k (v-1) true r true (p <<< 1) ((q <<< 1) ||| 2) x (y ||| p) (f >>> 1) ((g ||| (y ||| p)) >>> 1)
      A + (A <<< (24*2^k : ℕ)))

def table (k v : ℕ) := pack k v false false true 0 0 0 0 0 0

variable {N M P X Y i j x y : ℕ}

def Limited (N M z : ℕ) := z * (rad-1) + M ≤ N*M

structure Entry (N M X j x : ℕ) : Prop where
  size : Limited N M X
  val : x ≤ M
  read : ∃ h l : ℕ, X = (h * rad + x) * rad^j + l ∧ Limited (rad^j) M l

lemma span_pow (k : ℕ) : span k = rad^(2^k) := by
  rw [span,Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl
lemma span_succ (k : ℕ) : span (k+1) = span k * span k := by
  rw [span_pow,span_pow,pow_succ,mul_two,pow_add]
lemma Limited.plus (h : Limited N M X) (h' : Limited N P Y) : Limited N (M+P) (X+Y) := by
  unfold Limited at *
  rw [Nat.add_mul,Nat.mul_add]
  omega

lemma Limited.concat (h : Limited N M X) (h' : Limited P M Y) :
    Limited (N*P) M (X+N*Y) := by
  unfold Limited at *
  have hh := Nat.mul_le_mul_left N h'
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc] at hh
  rw [Nat.add_mul]
  omega

lemma Entry.zero (hn : 0 < N) : Entry N M 0 j 0 := by
  have lim (x : ℕ) (h : 0 < x) : Limited x M 0 := by
    simpa [Limited] using Nat.mul_le_mul_right M h
  exact ⟨lim N hn,Nat.zero_le _,0,0,by simp,lim _ (pow_pos (by decide : 0 < rad) j)⟩

lemma Entry.plus (a : Entry N M X j x) (b : Entry N P Y j y) :
    Entry N (M+P) (X+Y) j (x+y) := by
  obtain ⟨h,l,e,hl⟩ := a.read
  obtain ⟨h',l',e',hl'⟩ := b.read
  exact ⟨a.size.plus b.size,Nat.add_le_add a.val b.val,h+h',l+l',by rw [e,e']; ring,hl.plus hl'⟩

lemma Entry.lower (a : Entry (span k) M X j x) (hj : j < 2^k) (b : Limited (span k) M Y) :
    Entry (span (k+1)) M (X+span k*Y) j x := by
  obtain ⟨h,l,e,hl⟩ := a.read
  rw [span_succ]
  refine ⟨a.size.concat b,a.val,h + rad^(2^k-(j+1))*Y,l,?_,hl⟩
  have he : span k = rad^(2^k-(j+1))*rad*rad^j := by
    rw [span_pow,← pow_succ,← pow_add,show 2^k-(j+1)+1+j = 2^k by omega]
  rw [e,he]
  ring

lemma Entry.upper (a : Limited (span k) M X) (b : Entry (span k) M Y j y) :
    Entry (span (k+1)) M (X+span k*Y) (2^k+j) y := by
  obtain ⟨h,l,e,hl⟩ := b.read
  rw [span_succ]
  refine ⟨a.concat b.size,b.val,h,X+span k*l,?_,?_⟩
  · rw [e,pow_add,← span_pow]
    ring
  · rw [pow_add,← span_pow]
    exact a.concat hl

lemma Entry.extract (a : Entry N M X j x) (hm : M < rad) : digit X j = x := by
  obtain ⟨h,l,e,hl⟩ := a.read
  unfold Limited at hl
  have hp : 0 < rad^j := pow_pos (by decide : 0 < rad) j
  have hs : l < rad^j := by
    by_contra! hge
    have hh := Nat.mul_le_mul_right (rad-1) hge
    have hn := Nat.mul_le_mul_left (rad^j) (show M ≤ rad-1 by omega)
    have hm' : 0 < M := by
      by_contra! hn'
      have hz : M = 0 := by omega
      rw [hz,mul_zero] at hl
      have : 0 < l*(rad-1) := Nat.mul_pos (by omega) (by decide)
      omega
    omega
  have hx := a.val
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul,show (2:ℕ)^24 = rad by decide,e,
    mul_comm (h*rad+x),Nat.mul_add_div hp,Nat.div_eq_of_lt hs,add_zero,mul_comm h rad,Nat.mul_add_mod,
    Nat.mod_eq_of_lt (by omega)]

lemma or_shr (x y : ℕ) : (x ||| y) >>> 1 = (x >>> 1) ||| (y >>> 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or,Nat.testBit_shiftRight]

lemma index_lt (k d : ℕ) : index k d < 2^k := by
  induction k generalizing d with
  | zero => simp [index]
  | succ k ih =>
    rw [index,pow_succ]
    have := ih (d >>> 1)
    split <;> omega

lemma span_pos (k : ℕ) : 0 < span k := by
  rw [span_pow]
  exact pow_pos (by decide : 0 < rad) _

lemma pad {d a b : ℕ} (u : Entry (span k) M X (index k (d >>> 1)) a)
    (v : Entry (span k) M Y (index k (d >>> 1)) b) :
    Entry (span (k+1)) M (X + span k*Y) (index (k+1) d)
      (if d.testBit 0 then b else a) := by
  rw [index]
  split
  · exact Entry.upper u.size v
  · rw [zero_add]
    exact u.lower (index_lt _ _) v.size

lemma restricted {d : ℕ} (h : Entry (span k) M X (index k (d >>> 1)) x) (c : Bool) :
    Entry (span (k+1)) M (if c then 0 else X) (index (k+1) d)
      (if c || d.testBit 0 then 0 else x) := by
  cases c
  · have hl := pad (d := d) h (Entry.zero (span_pos k))
    simpa using hl
  · simp only [if_true,Bool.true_or]
    exact Entry.zero (span_pos _)

lemma repeated {d : ℕ} (h : Entry (span k) M X (index k (d >>> 1)) x) (c : Bool) :
    Entry (span (k+1)) M (if c then 0 else X + (X <<< (24*2^k : ℕ))) (index (k+1) d)
      (if c then 0 else x) := by
  cases c
  · have hl := pad (d := d) h h
    simpa [span,Nat.shiftLeft_eq,mul_comm] using hl
  · simp only [if_true]
    exact Entry.zero (span_pos _)

lemma pack_spec (k v : ℕ) (l a b : Bool) (p q x y f g d : ℕ) :
    Entry (span k) (3^k) (pack k v l a b p q x y f g) (index k d)
      (scan k v l a b p q x y f (g ||| d)) := by
  induction k generalizing v l a b p q x y f g d with
  | zero =>
    rw [scan,pack,index,span_pow,pow_zero,pow_zero,pow_one]
    split
    · refine ⟨by unfold Limited; decide,le_rfl,0,0,by decide,by unfold Limited; decide⟩
    · exact Entry.zero (by decide)
  | succ k ih =>
    have ha := restricted (d := d) (ih (v-1) false a b (p <<< 1) (q <<< 1) x y
      (f >>> 1) (g >>> 1) (d >>> 1)) (f.testBit 0 || g.testBit 0)
    have hb := restricted (d := d) (ih (v-1) true true b ((p <<< 1) ||| 2) (q <<< 1)
      (x ||| q) y ((f ||| (x ||| q)) >>> 1) (g >>> 1) (d >>> 1))
      (g.testBit 0 || !(v == 0 && b))
    have hc := repeated (d := d) (ih (v-1) true a true (p <<< 1) ((q <<< 1) ||| 2)
      x (y ||| p) (f >>> 1) ((g ||| (y ||| p)) >>> 1) (d >>> 1)) (f.testBit 0)
    have h := (ha.plus hb).plus hc
    rw [pack,scan,show 3^(k+1) = (3:ℕ)^k+3^k+3^k by rw [pow_succ]; omega,
      Nat.testBit_or,show (g ||| d ||| (y ||| p)) = (g ||| (y ||| p) ||| d) by
        rw [Nat.or_assoc,Nat.or_comm d,← Nat.or_assoc],
      or_shr g d,or_shr (g ||| (y ||| p)) d]
    simpa only [Bool.or_assoc,Bool.or_left_comm,Bool.or_comm] using h

lemma lookup (hk : k ≤ 15) (v d : ℕ) :
    suffixCount k v d = digit (table k v) (index k d) := by
  have hm : (3:ℕ)^k < rad := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) (by decide)
  simpa only [suffixCount,table,Nat.zero_or] using
    ((pack_spec k v false false true 0 0 0 0 0 0 d).extract hm).symm

def Agree (k v x y : ℕ) := ∀ i, i + 2*v < k → x.testBit i = y.testBit i
variable {x y f p q x' f' q' : ℕ}

lemma Agree.tail (h : Agree (k+1) 0 x y) : Agree k 0 x y :=
  fun i hi => h i (by omega)
lemma Agree.shr (h : Agree (k+1) 0 x y) : Agree k 0 (x >>> 1) (y >>> 1) := by
  intro i hi
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,h _ (by omega)]

lemma Agree.advance (h : Agree (k+1) v x y) : Agree k (v-1) (x <<< 1) (y <<< 1) := by
  intro i hi
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases he : 1 ≤ i
  · rw [h _ (by omega)]
  · simp [he]

lemma Agree.add (h : Agree k v x x') (h' : Agree k v q q') :
    Agree k v (x ||| q) (x' ||| q') := by
  intro i hi
  rw [Nat.testBit_or,Nat.testBit_or,h _ hi,h' _ hi]

lemma equal_scan (k : ℕ) (l a b : Bool) (hq : Agree k v q q') (hx : Agree k 0 x x')
    (hf : Agree k 0 f f') (p y g : ℕ) :
    scan k v l a b p q x y f g = scan k v l a b p q' x' y f' g := by
  induction k generalizing v q q' x x' f f' p y g l a b with
  | zero => rfl
  | succ k ih =>
    rw [scan,scan,hf 0 (by omega)]
    have hp : Agree k (v-1) ((q <<< 1) ||| 2) ((q' <<< 1) ||| 2) :=
      hq.advance.add (fun _ _ => rfl)
    rw [ih false a b hq.advance hx.tail hf.shr,ih true a true hp hx.tail hf.shr]
    by_cases hv : v = 0
    · subst v
      rw [ih true true b hq.advance (hx.add hq).tail (hf.add (hx.add hq)).shr]
    · simp [hv]

lemma suffix_step (hk : 0 < k) (hv : k ≤ 2*v+1) (r : ℕ) :
    suffixCount (k+1) (v+1) r =
    (if r.testBit 0 then 1 else 2) * suffixCount k v (r >>> 1) := by
  have hq : Agree k v 2 0 := by
    intro i hi
    have : i = 0 := by omega
    subst i
    rfl
  have he := equal_scan k true false true hq
    (show Agree k 0 0 0 from fun _ _ => rfl) (show Agree k 0 0 0 from fun _ _ => rfl)
    0 0 (r >>> 1)
  have hl : scan k v true false true 0 0 0 0 0 (r >>> 1) =
      scan k v false false true 0 0 0 0 0 (r >>> 1) := by
    cases k with
    | zero => omega
    | succ _ => rfl
  unfold suffixCount
  rw [scan]
  cases r.testBit 0 <;> simp [he,hl,Nat.two_mul]

def folded (k P : ℕ) : ℕ → ℕ → ℕ
  | 0, r => digit P (index k r)
  | e+1, r => (if r.testBit 0 then 1 else 2) * folded k P e (r >>> 1)

def fastSum (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, R => f R
  | j+1, d, S, R =>
    fastSum f a j (d+1) S R +
    fastSum f a j (d+1) (S ||| 2^d) (R ||| ((S ||| 2^d) <<< (a+d)))

def smallCoeff (w K H k t : ℕ) :=
  fastSum (folded t (table t (K-H-(k-t))) (k-t)) (K-(w+1)) w 1 1 (2^(K-(w+1)))

def fastUnit (w H : ℕ) :=
  let K := depth w H
  2 * smallCoeff w K H (K-1) (2*H-2) + smallCoeff w K 1 K 1 - smallCoeff w K H K (2*H-1)

lemma folded_eq (hk : k ≤ 15) (hp : 0 < k) (hv : k ≤ 2*v+1) (e r : ℕ) :
    suffixCount (k+e) (v+e) r = folded k (table k v) e r := by
  induction e generalizing r with
  | zero => exact lookup hk v r
  | succ e ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,suffix_step (by omega) (by omega),folded,ih]

lemma smallCoeff_eq (ht : t ≤ 15) (hp : 0 < t) (h1 : t ≤ k)
    (h2 : k-t ≤ K-H) (h3 : t ≤ 2*(K-H-(k-t))+1) :
    coeff w K H k = smallCoeff w K H k t := by
  have ha (r : ℕ) : suffixCount k (K-H) r =
      folded t (table t (K-H-(k-t))) (k-t) r := by
    have he := folded_eq ht hp h3 (k-t) r
    rw [Nat.add_sub_of_le h1,Nat.sub_add_cancel h2] at he
    exact he
  have hb (j d s r : ℕ) :
      enumerate k (K-H) (K-(w+1)) j d s r =
      fastSum (folded t (table t (K-H-(k-t))) (k-t)) (K-(w+1)) j d s r := by
    induction j generalizing d s r with
    | zero => exact ha r
    | succ j ih => rw [enumerate,fastSum,ih,ih]
  exact hb w 1 1 _

lemma fast_eq (hh : 2 ≤ H) (hb : H ≤ 8) (w : ℕ) : unitGain w H = fastUnit w H := by
  have hn : 2*H-1 ≤ depth w H := le_max_right _ _
  dsimp only [unitGain,fastUnit]
  rw [smallCoeff_eq (K := depth w H) (k := depth w H-1) (H := H) (t := 2*H-2) (by omega) (by omega) (by omega) (by omega) (by omega),
    smallCoeff_eq (K := depth w H) (k := depth w H) (H := 1) (t := 1) (by omega) (by omega) (by omega) (by omega) (by omega),
    smallCoeff_eq (K := depth w H) (k := depth w H) (H := H) (t := 2*H-1) (by omega) (by omega) (by omega) (by omega) (by omega)]

end
end GapOrder.Strips

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

set_option maxHeartbeats 500000000 in
theorem unit_5_3 : unitGain 3 5 = 248 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_5_5 : unitGain 5 5 = 512 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_4_7 : unitGain 7 4 = 462 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_5_7 : unitGain 7 5 = 990 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_5_9 : unitGain 9 5 = 3462 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_6_1 : unitGain 1 6 = 922 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_6_3 : unitGain 3 6 = 1072 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_6_5 : unitGain 5 6 = 2048 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_6_7 : unitGain 7 6 = 4040 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_6_9 : unitGain 9 6 = 7084 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
theorem unit_6_11 : unitGain 11 6 = 23738 := by
  rw [fast_eq (by decide) (by decide)]
  decide +kernel

end
end GapOrder.Strips

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

open _root_.GapOrder.Certificate _root_.GapOrder.Apery

def sliceAt (g j b y : ℕ) := part g b y ∧ g/2 ≤ y+j
def Lower (g j A : ℕ) := A * 2^(g/2) ≤ 4294967296 * gain g (sliceAt g j)

variable {A j B' E : ℕ}

lemma Lower.done (hg : 0 < g) (h : Lower g j A)
    (he : 4294967296 * rate g ≤ 1000*A) : LowerAt g := by
  have hh := gain_mono (g := g) (P := sliceAt g j) (R := part g) hg (fun _ _ h => h.1)
  rw [gain_part hg] at hh
  unfold LowerAt
  have ht := Nat.mul_le_mul_right (2^(g/2)) he
  rw [mul_assoc,mul_assoc] at ht
  unfold Lower at h
  omega

lemma Lower.step (hg : 22 ≤ g) (he : g = g/2+g/2+1)
    (h : Lower g j A) (hstep : g/2 = m+(j+1)) (hw : 2*j+3 < m)
    (hh : 2 ≤ H) (hm : 2*H-1 ≤ m)
    (hi : ∀ b, g+1 ≤ b+H → part g b m)
    (hd : depth (2*j+3) H = d) (ht : j+1+d ≤ 32)
    (hc : unitGain (2*j+3) H = E)
    (ha : B' = A + 2^(32-(j+1+d)) * E) : Lower g (j+1) B' := by
  let P := sliceAt g j
  let Q := row g m H
  let R := fun b y => P b y ∨ Q b y
  have hs : gain g R = gain g P + gain g Q := by
    apply gain_split (by omega) (fun _ _ => Iff.rfl)
    intro b y ha hb
    have := ha.2
    have := hb.1
    omega
  have hl : gain g R ≤ gain g (sliceAt g (j+1)) := by
    apply gain_mono (by omega)
    rintro b y (⟨hp,hy⟩|⟨rfl,hb⟩)
    · exact ⟨hp,by omega⟩
    · exact ⟨hi b hb,by omega⟩
  rw [hs] at hl
  have hp : 2^(32-(j+1+d)) * E * 2^(g/2) = 4294967296 * gain g Q := by
    have hu : d ≤ m := by rw [← hd,depth];omega
    unfold Q
    rw [row_gain (w := 2*j+3) (by omega) hw hh hm,hc,hd,
      show (4294967296 : ℕ) = 2^32 by decide]
    rw [mul_right_comm,← pow_add,← mul_assoc,← pow_add,show 32-(j+1+d)+g/2 = 32+(m-d) by omega]
  change A * 2^(g/2) ≤ 4294967296 * gain g P at h
  unfold Lower
  rw [ha,add_mul,hp]
  omega

lemma edge_lower (hg : 22 ≤ g) (he : g = g/2+g/2+1) :
    2^(g/2) + 2^(g/2-2) ≤ edge g + 1 := by
  have heq : edge g = (above g).card + (mult g (g/2)).card := by
    let U := (ends g).filter fun S => g/2 ≤ sInf S
    have ha : U.filter (fun S => g/2 < sInf S) = above g := by
      ext S
      simp only [U,above,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
    have hb : U.filter (fun S => ¬ g/2 < sInf S) = mult g (g/2) := by
      ext S
      simp only [U,mult,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,by omega⟩,fun h => ⟨⟨h.1,by omega⟩,by omega⟩⟩
    rw [← ha,← hb]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hc := strip_count (K := 2) (H := 1) (k := 2) (w := 1) he (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega),show coeff 1 2 1 2 = 1 by decide +kernel,mul_one] at hc
  have hb : (strip g (g/2) 1 g).card ≤ (mult g (g/2)).card := by
    have first (D : Profile) (hd : D ∈ strip g (g/2) 1 g) :
        D.1 = {g} ∧ D.2 ∈ mult g (g/2) := by
      obtain ⟨h,hm,hb⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd',he'⟩ := Finset.mem_filter.mp h
      have hx := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hd').2.1)
      have := (good_of_both hd').bdX _ hx
      have ha : D ∈ layer (g+1) 1 := by
        rw [layer_as_filter (by omega),Finset.mem_filter]
        exact ⟨hd',he',by omega⟩
      exact ⟨(first_character.mp ha).1,Finset.mem_filter.mpr ⟨(first_character.mp ha).2,hm⟩⟩
    exact Finset.card_le_card_of_injOn (fun D => D.2) (fun D h => (first D h).2)
      (fun D h E h' e => Prod.ext ((first D h).1.trans (first E h').1.symm) e)
  have hu := above_count g
  rw [show g-(g/2+1) = g/2 by omega] at hu
  omega

lemma lower_center (hg : 22 ≤ g) (he : g = g/2+g/2+1) (hs : g < 54) :
    Lower g 0 5532286976 := by
  have ht (n : ℕ) : mass g n (sliceAt g 0) = corner g (n+1) := by
    unfold mass corner
    congr 1
    ext D
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [sliceAt,part,if_pos hs]
    constructor
    · rintro ⟨hd,hb,(⟨hy,hl⟩|⟨_,hy,_⟩),hm⟩
      · exact ⟨hd,hb,hy,hl⟩
      · omega
    · exact fun ⟨hd,hb,hy,hl⟩ => ⟨hd,hb,Or.inl ⟨hy,hl⟩,by omega⟩
  have ht' := corner_eq hg
  have ho : ¬ Even g := by rintro ⟨t,ht⟩; omega
  rw [reserve,if_neg ho] at ht'
  have hu := edge_lower hg he
  have hp : 2^(g/2) = 2^(g/2-11) * (2048:ℕ) := by
    rw [show (2048:ℕ) = 2^11 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  have hq : 2^(g/2-2) = 2^(g/2-11) * (512:ℕ) := by
    rw [show (512:ℕ) = 2^9 by decide,← pow_add,show g/2-11+9 = g/2-2 by omega]
  unfold Lower gain
  rw [ht,ht,Nat.sub_add_cancel (by omega)]
  omega

end
end GapOrder.Strips

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

open _root_.GapOrder.Certificate _root_.GapOrder.Apery
variable {j A E C : ℕ}
lemma short_add (hg : 22 ≤ g) (he : g = g/2+g/2+1) (hs : g < 54)
    (h : Lower g j A) (hh : 2 ≤ H) (hb : H ≤ 6)
    (hl : 2*j+3 < g/2-(j+1)) (hm : 2*H-1 ≤ g/2-(j+1))
    (hu : unitGain (2*j+3) H = E) (hd : j+1+depth (2*j+3) H ≤ 32)
    (hc : C = A+2^(32-(j+1+depth (2*j+3) H))*E) : Lower g (j+1) C := by
  apply Lower.step hg he h (m := g/2-(j+1)) (by omega) hl hh hm _ rfl hd hu hc
  intro b h1
  rw [part,if_pos hs]
  exact Or.inr ⟨by rintro ⟨k,hk⟩;omega,by omega,by omega,by omega⟩

lemma short_23 (hg : 23 ≤ g) (hb : g ≤ 23) (he : g = g/2+g/2+1) :
    LowerAt g := by
  have hl : 22 ≤ g := by omega
  have hs : g < 54 := by omega
  have h0 := lower_center hl he hs
  have h1 : Lower g 1 6572474368 := short_add hl he hs h0 (by decide) (by decide) (by omega)
    (by omega) unit_5_3 (by decide) (by decide)
  have h2 : Lower g 2 7646216192 := short_add hl he hs h1 (by decide) (by decide) (by omega)
    (by omega) unit_5_5 (by decide) (by decide)
  have h3 : Lower g 3 8615100416 := short_add hl he hs h2 (by decide) (by decide) (by omega)
    (by omega) unit_4_7 (by decide) (by decide)
  apply Lower.done (by omega) h3
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  rw [rate,if_neg ho]
  split_ifs <;> omega

lemma short_25 (hg : 25 ≤ g) (hb : g ≤ 27) (he : g = g/2+g/2+1) :
    LowerAt g := by
  have hl : 22 ≤ g := by omega
  have hs : g < 54 := by omega
  have h0 := lower_center hl he hs
  have h1 : Lower g 1 6656360448 := short_add hl he hs h0 (by decide) (by decide) (by omega)
    (by omega) unit_6_3 (by decide) (by decide)
  have h2 : Lower g 2 7730102272 := short_add hl he hs h1 (by decide) (by decide) (by omega)
    (by omega) unit_5_5 (by decide) (by decide)
  have h3 : Lower g 3 8768192512 := short_add hl he hs h2 (by decide) (by decide) (by omega)
    (by omega) unit_5_7 (by decide) (by decide)
  apply Lower.done (by omega) h3
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  rw [rate,if_neg ho]
  split_ifs <;> omega

lemma short_29 (hg : 29 ≤ g) (hb : g ≤ 29) (he : g = g/2+g/2+1) :
    LowerAt g := by
  have hl : 22 ≤ g := by omega
  have hs : g < 54 := by omega
  have h0 := lower_center hl he hs
  have h1 : Lower g 1 6656360448 := short_add hl he hs h0 (by decide) (by decide) (by omega)
    (by omega) unit_6_3 (by decide) (by decide)
  have h2 : Lower g 2 7730102272 := short_add hl he hs h1 (by decide) (by decide) (by omega)
    (by omega) unit_6_5 (by decide) (by decide)
  have h3 : Lower g 3 8789164032 := short_add hl he hs h2 (by decide) (by decide) (by omega)
    (by omega) unit_6_7 (by decide) (by decide)
  have h4 : Lower g 4 9696706560 := short_add hl he hs h3 (by decide) (by decide) (by omega)
    (by omega) unit_5_9 (by decide) (by decide)
  apply Lower.done (by omega) h4
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  rw [rate,if_neg ho]
  split_ifs <;> omega

lemma short_31 (hg : 31 ≤ g) (hb : g ≤ 33) (he : g = g/2+g/2+1) :
    LowerAt g := by
  have hl : 22 ≤ g := by omega
  have hs : g < 54 := by omega
  have h0 := lower_center hl he hs
  have h1 : Lower g 1 6656360448 := short_add hl he hs h0 (by decide) (by decide) (by omega)
    (by omega) unit_6_3 (by decide) (by decide)
  have h2 : Lower g 2 7730102272 := short_add hl he hs h1 (by decide) (by decide) (by omega)
    (by omega) unit_6_5 (by decide) (by decide)
  have h3 : Lower g 3 8789164032 := short_add hl he hs h2 (by decide) (by decide) (by omega)
    (by omega) unit_6_7 (by decide) (by decide)
  have h4 : Lower g 4 9717678080 := short_add hl he hs h3 (by decide) (by decide) (by omega)
    (by omega) unit_6_9 (by decide) (by decide)
  apply Lower.done (by omega) h4
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  rw [rate,if_neg ho]
  split_ifs <;> omega

lemma short_35 (hg : 35 ≤ g) (hb : g ≤ 39) (he : g = g/2+g/2+1) :
    LowerAt g := by
  have hl : 22 ≤ g := by omega
  have hs : g < 54 := by omega
  have h0 := lower_center hl he hs
  have h1 : Lower g 1 6656360448 := short_add hl he hs h0 (by decide) (by decide) (by omega)
    (by omega) unit_6_3 (by decide) (by decide)
  have h2 : Lower g 2 7730102272 := short_add hl he hs h1 (by decide) (by decide) (by omega)
    (by omega) unit_6_5 (by decide) (by decide)
  have h3 : Lower g 3 8789164032 := short_add hl he hs h2 (by decide) (by decide) (by omega)
    (by omega) unit_6_7 (by decide) (by decide)
  have h4 : Lower g 4 9717678080 := short_add hl he hs h3 (by decide) (by decide) (by omega)
    (by omega) unit_6_9 (by decide) (by decide)
  have h5 : Lower g 5 10495524864 := short_add hl he hs h4 (by decide) (by decide) (by omega)
    (by omega) unit_6_11 (by decide) (by decide)
  apply Lower.done (by omega) h5
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  rw [rate,if_neg ho]
  split_ifs <;> omega

lemma short_41 (u13 : unitGain 13 6 = 152508) (hg : 41 ≤ g) (hb : g ≤ 45) (he : g = g/2+g/2+1) :
    LowerAt g := by
  have hl : 22 ≤ g := by omega
  have hs : g < 54 := by omega
  have h0 := lower_center hl he hs
  have h1 : Lower g 1 6656360448 := short_add hl he hs h0 (by decide) (by decide) (by omega)
    (by omega) unit_6_3 (by decide) (by decide)
  have h2 : Lower g 2 7730102272 := short_add hl he hs h1 (by decide) (by decide) (by omega)
    (by omega) unit_6_5 (by decide) (by decide)
  have h3 : Lower g 3 8789164032 := short_add hl he hs h2 (by decide) (by decide) (by omega)
    (by omega) unit_6_7 (by decide) (by decide)
  have h4 : Lower g 4 9717678080 := short_add hl he hs h3 (by decide) (by decide) (by omega)
    (by omega) unit_6_9 (by decide) (by decide)
  have h5 : Lower g 5 10495524864 := short_add hl he hs h4 (by decide) (by decide) (by omega)
    (by omega) unit_6_11 (by decide) (by decide)
  have h6 : Lower g 6 11120197632 := short_add hl he hs h5 (by decide) (by decide) (by omega)
    (by omega) u13 (by decide) (by decide)
  apply Lower.done (by omega) h6
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  rw [rate,if_neg ho]
  split_ifs <;> omega

lemma short_47 (u13 : unitGain 13 6 = 152508) (u15 : unitGain 15 6 = 1021844) (hg : 47 ≤ g) (hb : g ≤ 51) (he : g = g/2+g/2+1) :
    LowerAt g := by
  have hl : 22 ≤ g := by omega
  have hs : g < 54 := by omega
  have h0 := lower_center hl he hs
  have h1 : Lower g 1 6656360448 := short_add hl he hs h0 (by decide) (by decide) (by omega)
    (by omega) unit_6_3 (by decide) (by decide)
  have h2 : Lower g 2 7730102272 := short_add hl he hs h1 (by decide) (by decide) (by omega)
    (by omega) unit_6_5 (by decide) (by decide)
  have h3 : Lower g 3 8789164032 := short_add hl he hs h2 (by decide) (by decide) (by omega)
    (by omega) unit_6_7 (by decide) (by decide)
  have h4 : Lower g 4 9717678080 := short_add hl he hs h3 (by decide) (by decide) (by omega)
    (by omega) unit_6_9 (by decide) (by decide)
  have h5 : Lower g 5 10495524864 := short_add hl he hs h4 (by decide) (by decide) (by omega)
    (by omega) unit_6_11 (by decide) (by decide)
  have h6 : Lower g 6 11120197632 := short_add hl he hs h5 (by decide) (by decide) (by omega)
    (by omega) u13 (by decide) (by decide)
  have h7 : Lower g 7 11643381760 := short_add hl he hs h6 (by decide) (by decide) (by omega)
    (by omega) u15 (by decide) (by decide)
  apply Lower.done (by omega) h7
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  rw [rate,if_neg ho]
  split_ifs <;> omega

lemma short_53 (u13 : unitGain 13 6 = 152508) (u15 : unitGain 15 6 = 1021844) (u17 : unitGain 17 6 = 6495762) (hg : 53 ≤ g) (hb : g ≤ 53) (he : g = g/2+g/2+1) :
    LowerAt g := by
  have hl : 22 ≤ g := by omega
  have hs : g < 54 := by omega
  have h0 := lower_center hl he hs
  have h1 : Lower g 1 6656360448 := short_add hl he hs h0 (by decide) (by decide) (by omega)
    (by omega) unit_6_3 (by decide) (by decide)
  have h2 : Lower g 2 7730102272 := short_add hl he hs h1 (by decide) (by decide) (by omega)
    (by omega) unit_6_5 (by decide) (by decide)
  have h3 : Lower g 3 8789164032 := short_add hl he hs h2 (by decide) (by decide) (by omega)
    (by omega) unit_6_7 (by decide) (by decide)
  have h4 : Lower g 4 9717678080 := short_add hl he hs h3 (by decide) (by decide) (by omega)
    (by omega) unit_6_9 (by decide) (by decide)
  have h5 : Lower g 5 10495524864 := short_add hl he hs h4 (by decide) (by decide) (by omega)
    (by omega) unit_6_11 (by decide) (by decide)
  have h6 : Lower g 6 11120197632 := short_add hl he hs h5 (by decide) (by decide) (by omega)
    (by omega) u13 (by decide) (by decide)
  have h7 : Lower g 7 11643381760 := short_add hl he hs h6 (by decide) (by decide) (by omega)
    (by omega) u15 (by decide) (by decide)
  have h8 : Lower g 8 12059110528 := short_add hl he hs h7 (by decide) (by decide) (by omega)
    (by omega) u17 (by decide) (by decide)
  apply Lower.done (by omega) h8
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  rw [rate,if_neg ho]
  split_ifs <;> omega

end
end GapOrder.Strips

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

open _root_.GapOrder.Certificate _root_.GapOrder.Apery
variable {j A E C : ℕ}

lemma high_initial (hg : 54 ≤ g) (he : g = g/2+g/2+1)
    (hw : width g = H) (hh : 2 ≤ H) (hK : 2*H-1 = K) (hk : K ≤ g/2)
    (hd : g/2 ≥ d) (ht : d ≤ 32)
    (hc : C + 2^(32-d) * topUnit K H ≤ 2^(32-K) * (2 * topUnit K H + unitGain 1 H))
    (hk' : K ≤ 32) : Lower g 0 C := by
  have hs : gain g (row g (g/2) H) + gain g (top g K H (g/2)) ≤ gain g (sliceAt g 0) := by
    let P := fun b m => row g (g/2) H b m ∨ top g K H (g/2) b m
    rw [← gain_split (R := P) (by omega : 0 < g) (fun _ _ => Iff.rfl)
      (by unfold top row; intros; omega)]
    apply gain_mono (by omega)
    intro b m h
    unfold P row top at h
    rw [sliceAt,part,if_neg (by omega),hw]
    omega
  have h1 := row_gain (H := H) (w := 1) he (by omega) hh (by omega)
  have h2 := top_sum (g/2-K+1) (g := g) hk (by omega) (by omega) hh (by omega)
  rw [show depth 1 H = K by unfold depth;omega] at h1
  rw [pow_succ,mul_assoc] at h2
  have h3 := Nat.mul_le_mul_left (2^(g/2)) hc
  rw [mul_add,← mul_assoc,← mul_assoc,← pow_add,← pow_add] at h3
  have h4 : 2^32 ≤ (2:ℕ)^(g/2+(32-d)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5 := Nat.mul_le_mul_right (topUnit K H) h4
  rw [show g/2+(32-K) = 32+(g/2-K) by omega,pow_add _ 32, mul_assoc,
    mul_add (2^(g/2-K)),mul_comm (2^(g/2)) C] at h3
  have h6 : 2^(g/2-K) * (2 * topUnit K H) + 2^(g/2-K) * unitGain 1 H ≤
      gain g (sliceAt g 0) + topUnit K H := by omega
  have := Nat.mul_le_mul_left ((2:ℕ)^32) h6
  rw [mul_add _ (gain _ _)] at this
  unfold Lower
  omega

lemma long_add (hg : 54 ≤ g) (he : g = g/2+g/2+1)
    (h : Lower g j A) (hh : 2 ≤ H) (hb : H ≤ width g)
    (hr : j+1 ≤ radius g)
    (hl : 2*j+3 < g/2-(j+1)) (hm : 2*width g-1 ≤ g/2-(j+1))
    (hu : unitGain (2*j+3) H = E) (hd : j+1+depth (2*j+3) H ≤ 32)
    (hc : C = A+2^(32-(j+1+depth (2*j+3) H))*E) : Lower g (j+1) C := by
  apply Lower.step (by omega) he h (m := g/2-(j+1)) (by omega) hl hh (by omega) _ rfl hd hu hc
  intro b h1
  rw [part,if_neg (by omega)]
  omega

lemma long_6 (hg : 54 ≤ g) (hb : g < 119) (he : g = g/2+g/2+1)
    (u13 : unitGain 13 6 = 152508) (u15 : unitGain 15 6 = 1021844)
    (u17 : unitGain 17 6 = 6495762) : LowerAt g := by
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  have hw : width g = 6 := by simp [width,ho,hb]
  have hr : radius g = 8 := by simp [radius,ho,hb]
  have ha : 54 ≤ g := by omega
  have h0 : Lower g 0 5532259520 := high_initial (K := 11) (d := 27) ha he hw (by decide)
    (by decide) (by omega) (by omega) (by decide) (by rw [even_units.1,unit_6_1];decide) (by decide)
  have h1 : Lower g 1 6656332992 := long_add ha he h0 (by decide) (by omega)
    (by omega) (by omega) (by omega) unit_6_3 (by decide) (by decide)
  have h2 : Lower g 2 7730074816 := long_add ha he h1 (by decide) (by omega)
    (by omega) (by omega) (by omega) unit_6_5 (by decide) (by decide)
  have h3 : Lower g 3 8789136576 := long_add ha he h2 (by decide) (by omega)
    (by omega) (by omega) (by omega) unit_6_7 (by decide) (by decide)
  have h4 : Lower g 4 9717650624 := long_add ha he h3 (by decide) (by omega)
    (by omega) (by omega) (by omega) unit_6_9 (by decide) (by decide)
  have h5 : Lower g 5 10495497408 := long_add ha he h4 (by decide) (by omega)
    (by omega) (by omega) (by omega) unit_6_11 (by decide) (by decide)
  have h6 : Lower g 6 11120170176 := long_add ha he h5 (by decide) (by omega)
    (by omega) (by omega) (by omega) u13 (by decide) (by decide)
  have h7 : Lower g 7 11643354304 := long_add ha he h6 (by decide) (by omega)
    (by omega) (by omega) (by omega) u15 (by decide) (by decide)
  have h8 : Lower g 8 12059083072 := long_add ha he h7 (by decide) (by omega)
    (by omega) (by omega) (by omega) u17 (by decide) (by decide)
  apply Lower.done (by omega) h8
  rw [rate,if_neg ho]
  split_ifs <;> omega

lemma long_8 (hg : 119 ≤ g) (he : g = g/2+g/2+1)
    (u13 : unitGain 13 6 = 152508) (u15 : unitGain 15 6 = 1021844)
    (u17 : unitGain 17 6 = 6495762)
    (u19 : unitGain 19 6 = 41451020) (u21 : unitGain 21 6 = 267734028)
    (ut : topUnit 15 8 = 15464) (u1 : unitGain 1 8 = 16294) (u3 : unitGain 3 8 = 18676) : LowerAt g := by
  have ho : ¬ Even g := by rintro ⟨k,hk⟩; omega
  have hw : width g = 8 := by simp [width,ho,show ¬ g < 119 by omega]
  have hr : radius g = 10 := by simp [radius,ho,show ¬ g < 119 by omega]
  have ha : 54 ≤ g := by omega
  have h0 : Lower g 0 6189466520 := high_initial (K := 15) (d := 32) ha he hw (by decide)
    (by decide) (by omega) (by omega) (by decide) (by rw [ut,u1];decide) (by decide)
  have h1 : Lower g 1 7413416856 := long_add ha he h0 (by decide) (by omega)
    (by omega) (by omega) (by omega) u3 (by decide) (by decide)
  have h2 : Lower g 2 8487158680 := long_add ha he h1 (by decide) (by omega)
    (by omega) (by omega) (by omega) unit_6_5 (by decide) (by decide)
  have h3 : Lower g 3 9546220440 := long_add ha he h2 (by decide) (by omega)
    (by omega) (by omega) (by omega) unit_6_7 (by decide) (by decide)
  have h4 : Lower g 4 10474734488 := long_add ha he h3 (by decide) (by omega)
    (by omega) (by omega) (by omega) unit_6_9 (by decide) (by decide)
  have h5 : Lower g 5 11252581272 := long_add ha he h4 (by decide) (by omega)
    (by omega) (by omega) (by omega) unit_6_11 (by decide) (by decide)
  have h6 : Lower g 6 11877254040 := long_add ha he h5 (by decide) (by omega)
    (by omega) (by omega) (by omega) u13 (by decide) (by decide)
  have h7 : Lower g 7 12400438168 := long_add ha he h6 (by decide) (by omega)
    (by omega) (by omega) (by omega) u15 (by decide) (by decide)
  have h8 : Lower g 8 12816166936 := long_add ha he h7 (by decide) (by omega)
    (by omega) (by omega) (by omega) u17 (by decide) (by decide)
  have h9 : Lower g 9 13147775096 := long_add ha he h8 (by decide) (by omega)
    (by omega) (by omega) (by omega) u19 (by decide) (by decide)
  have h10 : Lower g 10 13415509124 := long_add ha he h9 (by decide) (by omega)
    (by omega) (by omega) (by omega) u21 (by decide) (by decide)
  apply Lower.done (by omega) h10
  rw [rate,if_neg ho]
  split_ifs <;> omega

end
end GapOrder.Strips

-- Process all choices in the upper half of a mask in parallel, using digits.

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

lemma digit_bit (X i b : ℕ) : (digit X i).testBit b =
    (decide (b < 24) && X.testBit (24*i+b)) := by
  rw [digit,show rad = 2^24 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

lemma digit_keep (A : ℕ) (hi : i < 2^n) : digit (A % span n) i = digit A i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [digit_bit,digit_bit,span,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow]
  by_cases hb : b < 24
  · rw [decide_eq_true (by omega : 24*i+b < 24*2^n)];rfl
  · simp [hb]

variable {j z b a l q A U X Y P S R : ℕ}

def stripe (z : ℕ) : ℕ → ℕ
  | 0 => span z - 1
  | r+1 =>
    let A := stripe z r
    A ||| (A <<< (24 * 2^(z+1+r) : ℕ))

def markLane (n z A : ℕ) :=
  let M := stripe z (n-(z+1))
  (A ^^^ (A &&& M)) ||| ((A >>> (24*2^z : ℕ)) &&& M)

def smear (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, A => A
  | z+1, U, A => smear n z (U >>> 1) (if U.testBit 0 then markLane n z A else A)

lemma stripe_bit (z r j b : ℕ) (hb : b < 24) :
    (stripe z r).testBit (24*j+b) = (decide (j < 2^(z+1+r)) && !j.testBit z) := by
  induction r generalizing j with
  | zero =>
    rw [stripe,span,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,Nat.add_zero]
    by_cases hl : j < 2^z
    · have : j < 2^(z+1) := by rw [Nat.pow_succ];omega
      rw [Nat.testBit_lt_two_pow hl,decide_eq_true this,decide_eq_true (by omega)]
      rfl
    by_cases hh : j < 2^(z+1)
    · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hh,
        decide_eq_false (by omega : ¬ 24*j+b < 24*2^z)]
      simp
    · rw [decide_eq_false hh,decide_eq_false (by omega : ¬ 24*j+b < 24*2^z)]
      rfl
  | succ r ih =>
    let k := z+1+r
    rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
    change (decide (j < 2^k) && !j.testBit z ||
      decide (24*j+b ≥ 24*2^k) && (stripe z r).testBit (24*j+b-24*2^k)) =
      (decide (j < 2^(k+1)) && !j.testBit z)
    rw [Nat.pow_succ]
    by_cases he : j < 2^k
    · rw [decide_eq_false (by omega : ¬ 24*j+b ≥ 24*2^k),decide_eq_true he,
        decide_eq_true (by omega : j < 2^k*2)]
      simp
    · rw [decide_eq_false he,decide_eq_true (by omega : 24*j+b ≥ 24*2^k),
        show 24*j+b-24*2^k = 24*(j-2^k)+b by omega,ih]
      have h := Nat.testBit_two_pow_add_gt (by unfold k;omega : z < k) (j-2^k)
      rw [show 2^k+(j-2^k) = j by omega] at h
      rw [← h]
      by_cases hm : j < 2^k*2
      · simp [hm,show j-2^k < 2^(z+1+r) by change j-2^k < 2^k;omega]
      · simp [hm,show ¬ j-2^k < 2^(z+1+r) by change ¬ j-2^k < 2^k;omega]

lemma add_or_bit (hj : j < 2^n) (hz : z < n) :
    j ||| 2^z = if j.testBit z then j else j+2^z := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ] at hj
    by_cases he : j < 2^n
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with rfl|ht
      · rw [Nat.testBit_lt_two_pow he,Nat.or_two_pow_eq_add_of_lt he]; rfl
      exact ih he ht
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt he)
    have hw : w < 2^n := by omega
    have ht : 2^n+w = 2^n ||| w := by simpa using Nat.two_pow_add_eq_or_of_lt hw 1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with rfl|hl
    · rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hw,ht,Nat.or_comm _ (2^z),
        ← Nat.or_assoc]
      simp
    · rw [Nat.testBit_two_pow_add_gt hl,ht,Nat.or_assoc]
      have hk := Nat.or_lt_two_pow hw (Nat.pow_lt_pow_right (by decide : 1 < 2) hl)
      have hx : 2^n+(w ||| 2^z) = 2^n ||| (w ||| 2^z) := by
        simpa using Nat.two_pow_add_eq_or_of_lt hk 1
      rw [← hx,← ht,ih hw hl]
      split <;> omega

lemma mark_digit (hi : i < 2^n) (hz : z < n) (A : ℕ) :
    digit (markLane n z A) i = digit A (i ||| 2^z) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [digit_bit,digit_bit,add_or_bit hi hz]
  by_cases hb : b < 24
  · unfold markLane
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
      stripe_bit _ _ _ _ hb,show z+1+(n-(z+1)) = n by omega,decide_eq_true hi,
      show 24*2^z+(24*i+b) = 24*(i+2^z)+b by omega]
    cases i.testBit z <;> simp
  · simp [hb]

lemma smear_digit (hi : i < 2^n) (hz : z ≤ n) (A U : ℕ) :
    digit (smear n z U A) i = digit A (i ||| index z U) := by
  induction z generalizing A U with
  | zero => simp [smear,index]
  | succ z ih =>
    rw [smear,ih (by omega),index]
    cases h : U.testBit 0
    · simp
    · have hj := index_lt z (U >>> 1)
      have ht : 2^z+index z (U >>> 1) = 2^z ||| index z (U >>> 1) := by
        simpa using Nat.two_pow_add_eq_or_of_lt hj 1
      have hl : i ||| index z (U >>> 1) < 2^n := Nat.or_lt_two_pow hi
        (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [if_pos rfl,if_pos rfl,mark_digit hl (by omega),ht,Nat.or_assoc,Nat.or_comm (index _ _)]

lemma digit_def (X j : ℕ) : digit X j = (X / rad^j) % rad := by
  rw [digit,Nat.shiftRight_eq_div_pow,Nat.pow_mul];rfl

lemma digit_add (h : ∀ i, i ≤ j → digit X i + digit Y i < rad) :
    digit (X+Y) j = digit X j + digit Y j := by
  have he : (X+Y) / rad^j = X / rad^j + Y / rad^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ha := h j (by omega)
      rw [digit_def,digit_def] at ha
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,ih (fun i hi => h i (by omega)),
        Nat.add_div (by decide : 0 < rad),if_neg (by omega),Nat.add_zero,
        Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  have ht := h j (Nat.le_refl _)
  rw [digit_def,digit_def] at ht
  rw [digit_def,he,Nat.add_mod,Nat.mod_eq_of_lt ht,digit_def,digit_def]

lemma digit_drop (A n i : ℕ) :
    digit (A >>> (24*n)) i = digit A (n+i) := by
  rw [digit,digit,Nat.mul_add,Nat.shiftRight_add]

lemma index_or (n X Y : ℕ) : index n (X ||| Y) = index n X ||| index n Y := by
  induction n generalizing X Y with
  | zero => simp [index]
  | succ n ih =>
    have he (i : ℕ) (hi : i < 2^n) (b : Bool) :
        (if b then 2^n else 0) + i = (if b then 2^n else 0) ||| i := by
      cases b
      · simp
      simpa using Nat.two_pow_add_eq_or_of_lt hi 1
    rw [index,index,index,he _ (index_lt _ _),he _ (index_lt _ _),he _ (index_lt _ _),
      Nat.testBit_or,Nat.shiftRight_or_distrib,ih]
    cases X.testBit 0 <;> cases Y.testBit 0 <;> simp only [Bool.false_or,Bool.true_or,
      Bool.false_eq_true,if_false,if_true,Nat.zero_or]
    · rw [← Nat.or_assoc,Nat.or_comm (2^n) (index n (X >>> 1)),Nat.or_assoc]
    · rw [Nat.or_assoc]
    · rw [← Nat.or_assoc (2^n ||| _) (2^n),Nat.or_comm _ (2^n),← Nat.or_assoc (2^n) (2^n),
        Nat.or_self,Nat.or_assoc]

def choices (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, R => f R
  | z+1, U, R => choices f z (U <<< 1) R + choices f z (U <<< 1) (R ||| U)

lemma choices_add (f h : ℕ → ℕ) (n U R : ℕ) :
    choices f n U R + choices h n U R = choices (fun i => f i + h i) n U R := by
  induction n generalizing U R with
  | zero => rfl
  | succ n ih =>
    rw [choices,choices,choices,← ih,← ih]
    omega

lemma choices_or (f : ℕ → ℕ) (n U R X : ℕ) :
    choices f n U (R ||| X) = choices (fun i => f (i ||| X)) n U R := by
  induction n generalizing U R with
  | zero => rfl
  | succ n ih =>
    rw [choices,choices,ih,show (R ||| X ||| U) = R ||| U ||| X by
      rw [Nat.or_assoc,Nat.or_comm X,Nat.or_assoc],ih]

def pushBit (R X : ℕ) := (R%2) ||| (X <<< 1)

lemma push_self (R : ℕ) : pushBit R (R >>> 1) = R := by
  have h := Nat.mod_lt R (by decide : 0 < 2)
  rw [pushBit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.pow_one,
    Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt (i := 1) (by simpa only [Nat.pow_one] using h),
    Nat.pow_one,Nat.add_comm,Nat.mod_add_div]

lemma choices_bit (f : ℕ → ℕ) (n U R : ℕ) :
    choices f n (U <<< 1) R = choices (fun x => f (pushBit R x)) n U (R >>> 1) := by
  have ha (x U : ℕ) :
      choices f n (U <<< 1) (pushBit R x) = choices (fun y => f (pushBit R y)) n U x := by
    induction n generalizing x U with
    | zero => rfl
    | succ n ih =>
      rw [choices,choices,ih,show pushBit R x ||| (U <<< 1) = pushBit R (x ||| U) by
        rw [pushBit,pushBit,Nat.shiftLeft_or_distrib,Nat.or_assoc],ih]
  rw [← ha,push_self]

lemma choices_congr (f h : ℕ → ℕ) (n U R : ℕ) (he : ∀ x, f x = h x) :
    choices f n U R = choices h n U R := by rw [funext he]

lemma push_index (n r x : ℕ) : index (n+1) (pushBit r x) =
    (if r.testBit 0 then 2^n else 0) + index n x := by
  have ht : (r % 2) >>> 1 = 0 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.pow_one,Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))]
  rw [index,pushBit,Nat.shiftRight_or_distrib,Nat.shiftLeft_shiftRight,ht,Nat.zero_or,
    Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_zero,Nat.mod_mod]
  simp [Nat.testBit_zero]

lemma choices_step (n U R : ℕ) (f : ℕ → ℕ) :
    choices f (n+1) U R =
    choices (fun i => f (pushBit R i) + f (pushBit (R ||| U) (i ||| (U >>> 1))))
      n U (R >>> 1) := by
  rw [choices,choices_bit,choices_bit f n U (R ||| U),Nat.shiftRight_or_distrib,
    choices_or,choices_add]

def tabFn (n A x : ℕ) := digit A (index n x)

lemma index_surj (hi : i < 2^n) : ∃ x, index n x = i := by
  induction n generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    exact ⟨0,by rw [index];omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    by_cases hl : i < 2^n
    · obtain ⟨x,hx⟩ := ih hl
      exact ⟨pushBit 0 x, by rw [push_index,hx];simp⟩
    obtain ⟨x,hx⟩ := ih (show i-2^n < 2^n by omega)
    exact ⟨pushBit 1 x, by rw [push_index,hx,if_pos (by decide)];omega⟩

def halve (z U R A : ℕ) :=
  let B := A >>> (24*2^z : ℕ)
  (if R.testBit 0 then B else A % span z) + smear z z (U >>> 1) B

lemma halve_spec (n U R A M : ℕ) (hu : U.testBit 0 = true)
    (hm : ∀ x, tabFn (n+1) A x ≤ M) (hb : M+M < rad) (x : ℕ) :
    tabFn n (halve n U R A) x =
    tabFn (n+1) A (pushBit R x) + tabFn (n+1) A (pushBit (R ||| U) (x ||| (U >>> 1))) := by
  let B := A >>> (24*2^n : ℕ)
  let D := if R.testBit 0 then B else A % span n
  let S := smear n n (U >>> 1) B
  have hd (y : ℕ) : digit D (index n y) = tabFn (n+1) A (pushBit R y) := by
    unfold tabFn D B
    rw [push_index]
    split
    · rw [digit_drop]
    · rw [Nat.zero_add,digit_keep _ (index_lt _ _)]
  have hs (y : ℕ) : digit S (index n y) =
      tabFn (n+1) A (pushBit (R ||| U) (y ||| (U >>> 1))) := by
    unfold S B tabFn
    rw [smear_digit (index_lt _ _) (Nat.le_refl _),digit_drop,push_index,index_or,
      Nat.testBit_or,hu,Bool.or_true,if_pos rfl]
  change digit (D+S) (index n x) = _
  rw [digit_add,hd,hs]
  intro i hi
  obtain ⟨y,rfl⟩ := index_surj (Nat.lt_of_le_of_lt hi (index_lt _ _))
  rw [hd,hs]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (hm _) (hm _)) hb

def compress : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, A => A % rad
  | z+1, U, R, A => compress z U (R >>> 1) (halve z U R A)

lemma compress_eq (n U R A M : ℕ) (hu : U.testBit 0 = true)
    (hm : ∀ x, tabFn n A x ≤ M) (hb : 2^n*M < rad) :
    compress n U R A = choices (tabFn n A) n U R := by
  induction n generalizing R A M with
  | zero => rw [compress,choices,tabFn,index,digit];rfl
  | succ n ih =>
    have hh : 2^n*(M+M) < rad := by
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.two_mul] at hb
      exact hb
    have ht : M+M < rad := Nat.lt_of_le_of_lt
      (by simpa using Nat.mul_le_mul_right (M+M) (show 1 ≤ 2^n from Nat.two_pow_pos _)) hh
    have hB (x : ℕ) : tabFn n (halve n U R A) x ≤ M+M := by
      rw [halve_spec _ _ _ _ _ hu hm ht]
      exact Nat.add_le_add (hm _) (hm _)
    rw [compress,ih _ _ _ hB hh,choices_step]
    exact choices_congr _ _ _ _ _ (halve_spec _ _ _ _ _ hu hm ht)

variable {u e δ t : ℕ} {f : ℕ → ℕ}

lemma index_split (u l R : ℕ) :
    index (u+l) R = index u R * 2^l + index l (R >>> u) := by
  induction u generalizing R with
  | zero => simp [index]
  | succ u ih =>
    rw [Nat.succ_add,index,ih,index.eq_2 R u,Nat.add_mul,Nat.add_assoc,Nat.pow_add,
      ← Nat.shiftRight_add, Nat.add_comm 1 u]
    split <;> simp

lemma index_ignore (u R X : ℕ) : index u (R ||| X <<< u) = index u R := by
  induction u generalizing R with
  | zero => simp [index]
  | succ u ih =>
    have hs : X <<< (u+1) = (X <<< u) <<< 1 := Nat.shiftLeft_add _ _ _
    rw [index,index,Nat.testBit_or,Nat.testBit_shiftLeft, Nat.shiftRight_or_distrib,hs,
      Nat.shiftLeft_shiftRight,ih]
    simp

lemma select_lane (P i : ℕ) (hj : j < 2^l) :
    digit ((P >>> (24*(i*2^l))) % span l) j = digit P (i*2^l + j) := by
  rw [digit_keep _ hj,digit_drop]

lemma index_block (u l R X : ℕ) :
    index (u+l) (R ||| X <<< u) =
      index u R * 2^l + index l ((R >>> u) ||| X) := by
  rw [index_split,index_ignore,Nat.shiftRight_or_distrib,Nat.shiftLeft_shiftRight]

lemma choices_times (f : ℕ → ℕ) (n U R a : ℕ) :
    choices (fun i => a*f i) n U R = a * choices f n U R := by
  induction n generalizing U R with
  | zero => rfl
  | succ n ih =>
    rw [choices,choices,ih,ih,Nat.mul_add]

lemma choices_push (f : ℕ → ℕ) (n S R d : ℕ) :
    choices f n (S <<< d) (R <<< d) = choices (fun x => f (x <<< d)) n S R := by
  induction n generalizing S R with
  | zero => rfl
  | succ n ih =>
    rw [choices,choices,← Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add,
      Nat.add_comm d 1,Nat.shiftLeft_add,ih,ih]

lemma choices_base (f : ℕ → ℕ) (n S R d : ℕ) :
    choices f n (S <<< d) R = choices (fun x => f (R ||| (x <<< d))) n S 0 := by
  have hh := choices_or f n (S <<< d) (0 <<< d) R
  rw [Nat.zero_shiftLeft,Nat.zero_or] at hh
  have he := choices_push (fun x => f (x ||| R)) n S 0 d
  rw [Nat.zero_shiftLeft] at he
  rw [hh,he]
  exact choices_congr _ _ _ _ _ (fun x => by rw [Nat.or_comm])

def factor : ℕ → ℕ → ℕ
  | 0, _ => 1
  | z+1, R => (if R.testBit 0 then 1 else 2) * factor z (R >>> 1)

def compact (P e l u δ S R : ℕ) :=
  let i := index u (R >>> e)
  let A := (P >>> (24 * (i * 2^l) : ℕ)) % span l
  2^δ * factor e R * compress l S (R >>> (e+u)) A

lemma factor_full (e r P k : ℕ) :
    folded k P e r = factor e r * digit P (index k (r >>> e)) := by
  induction e generalizing r with
  | zero => simp [folded,factor]
  | succ e ih =>
    rw [folded,factor,ih,← Nat.shiftRight_add,Nat.add_comm 1 e,Nat.mul_assoc]

lemma factor_low (e u R X : ℕ) : factor e (R ||| X <<< (e+u)) = factor e R := by
  induction e generalizing R with
  | zero => rfl
  | succ e ih =>
    rw [factor,factor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.shiftRight_or_distrib,
      Nat.succ_add, Nat.succ_eq_add_one, Nat.shiftLeft_add,Nat.shiftLeft_shiftRight,ih]
    simp

lemma compact_eq (e l u δ P S R M : ℕ) (hs : S.testBit 0 = true)
    (hm : ∀ j, j < 2^(u+l) → digit P j ≤ M) (hb : 2^l*M < rad) :
    2^δ * choices (folded (u+l) P e) l (S <<< (e+u)) R = compact P e l u δ S R := by
  let i := index u (R >>> e)
  let A := (P >>> (24 * (i * 2^l) : ℕ)) % span l
  have hA (x : ℕ) : tabFn l A x ≤ M := by
    unfold tabFn A
    rw [select_lane _ _ (index_lt _ _)]
    apply hm
    have hi : i < 2^u := index_lt _ _
    have he := Nat.mul_le_mul_right (2^l) (show i+1 ≤ 2^u from hi)
    rw [Nat.succ_mul] at he
    have := index_lt l x
    rw [Nat.pow_add]
    omega
  change _ = 2^δ * factor e R * compress l S (R >>> (e+u)) A
  rw [compress_eq _ _ _ _ _ hs hA hb,Nat.mul_assoc, choices_base]
  congr 1
  have h := choices_or (tabFn l A) l S 0 (R >>> (e+u))
  rw [Nat.zero_or] at h
  rw [h,← choices_times]
  apply choices_congr
  intro x
  rw [factor_full,factor_low,Nat.shiftRight_or_distrib,
    show x <<< (e+u) >>> e = x <<< u by
      rw [Nat.add_comm e u,Nat.shiftLeft_add,Nat.shiftLeft_shiftRight],
    index_block,← Nat.shiftRight_add]
  unfold tabFn A i
  rw [select_lane _ _ (index_lt _ _),Nat.or_comm x]

def Stable (k : ℕ) (f : ℕ → ℕ) := ∀ x y, Agree k 0 x y → f x = f y

lemma index_stable (h : Agree k 0 X Y) : index k X = index k Y := by
  induction k generalizing X Y with
  | zero => rfl
  | succ k ih => rw [index,index,h 0 (by omega),ih h.shr]

lemma stable_fold (n P e : ℕ) : Stable (n+e) (folded n P e) := by
  intro X Y h
  induction e generalizing X Y with
  | zero => rw [folded,folded,index_stable (k := n) h]
  | succ e ih => rw [folded,folded,h 0 (by omega),ih _ _ h.shr]

lemma Agree.shl (h : Agree k 0 X Y) (d : ℕ) : Agree k 0 (X <<< d) (Y <<< d) := by
  intro i hi
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,h _ (by omega)]

lemma Agree.up (S d e k : ℕ) (hd : k ≤ d+e) :
    Agree k 0 ((S ||| 2^d) <<< e) (S <<< e) := by
  intro i hi
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases h : i ≥ e
  · rw [decide_eq_false (show d ≠ i-e by omega),Bool.or_false]
  · simp [h]

lemma choices_stable {V T : ℕ} (hf : Stable k f) (hu : Agree k 0 U V) (hr : Agree k 0 R T) :
    choices f n U R = choices f n V T := by
  induction n generalizing U V R T with
  | zero => exact hf _ _ hr
  | succ n ih =>
    rw [choices,choices,ih (hu.shl 1) hr,ih (hu.shl 1) (hr.add hu)]

lemma tail_sum (hf : Stable k f) (hd : k ≤ d+d) :
    fastSum f 0 n d S R = choices f n (S <<< d) R := by
  induction n generalizing d S R with
  | zero => rfl
  | succ n ih =>
    rw [fastSum,choices,ih (by omega),ih (by omega),Nat.shiftLeft_add,Nat.zero_add]
    congr 1
    apply choices_stable hf
    · rw [← Nat.shiftLeft_add]
      exact Agree.up _ _ _ _ (by omega)
    · exact Agree.add (fun _ _ => rfl) (Agree.up _ _ _ _ hd)

lemma empty_or (hd : k ≤ d) (R S : ℕ) : Agree k 0 (R ||| S <<< d) R := by
  intro i hi
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬i ≥ d)]
  simp

lemma choices_extra (hf : Stable k f) (hd : k ≤ d+l) :
    choices f (l+δ) (S <<< d) R = 2^δ * choices f l (S <<< d) R := by
  induction l generalizing d R with
  | zero =>
    rw [Nat.zero_add,choices]
    induction δ generalizing d R with
    | zero => simp [choices]
    | succ a ih =>
      rw [choices,← Nat.shiftLeft_add,ih (by omega),ih (by omega),hf _ _ (empty_or (d := d) hd R S),
        Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
  | succ l ih =>
    rw [Nat.succ_add,choices,choices.eq_2 f (S <<< d) R l,← Nat.shiftLeft_add,ih (by omega),
      ih (by omega),Nat.mul_add]

def front (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, S, R => f S R
  | j+1, d, S, R =>
    front f j (d+1) S R +
    front f j (d+1) (S ||| 2^d) (R ||| ((S ||| 2^d) <<< d))

lemma front_eq {h : ℕ → ℕ → ℕ} (hs : S.testBit 0 = true) (hv : d+n = v)
    (he : ∀ X Y : ℕ, X.testBit 0 = true → fastSum f 0 k v X Y = h X Y) :
    fastSum f 0 (k+n) d S R = front h n d S R := by
  induction n generalizing d S R with
  | zero => rw [Nat.add_zero] at hv;subst v;exact he S R hs
  | succ n ih =>
    rw [← Nat.add_assoc,fastSum,front,Nat.zero_add,ih hs (by omega),ih (by
      rw [Nat.testBit_or,hs,Bool.true_or]) (by omega)]

lemma bounded_front {M : ℕ} (hd : u+l+e ≤ e+u+(e+u)) (hn : u+l+e = e+u+l)
    (hm : ∀ j, j < 2^(u+l) → digit P j ≤ M) (hb : 2^l * M < rad)
    (hv : 1+n = e+u) :
    fastSum (folded (u+l) P e) 0 (l+δ+n) 1 1 1 =
      front (compact P e l u δ) n 1 1 1 := by
  apply front_eq (by decide) hv
  intro X Y hs
  rw [tail_sum (stable_fold _ _ _) hd,choices_extra (l := l) (δ := δ) (stable_fold _ _ _) (Nat.le_of_eq hn)]
  exact compact_eq e l u δ P X Y M hs hm hb

lemma scan_mono (k v : ℕ) (l a b : Bool) (p q x y f g d : ℕ) :
    scan k v l a b p q x y f (g ||| d) ≤ scan k v l a b p q x y f g := by
  induction k generalizing v l a b p q x y f g d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [scan,scan,Nat.testBit_or,show (g ||| d ||| (y ||| p)) = (g ||| (y ||| p) ||| d) by
        rw [Nat.or_assoc,Nat.or_comm d,← Nat.or_assoc],
      Nat.shiftRight_or_distrib (a := g) (b := d),Nat.shiftRight_or_distrib (a := g ||| (y ||| p)) (b := d)]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · split
      · exact Nat.zero_le _
      · rename_i e
        rw [if_neg (by simp at e; simp [e])]
        exact ih _ _ _ _ _ _ _ _ _ _ _
    · split
      · exact Nat.zero_le _
      · rename_i e
        rw [if_neg (by simp at e; simp [e])]
        exact ih _ _ _ _ _ _ _ _ _ _ _
    · split
      · exact Nat.zero_le _
      · exact ih _ _ _ _ _ _ _ _ _ _ _

lemma table_bound (ht : t ≤ 15) (hh : suffixCount t v 0 ≤ 3206)
    (j : ℕ) (hj : j < 2^t) : digit (table t v) j ≤ 3206 := by
  obtain ⟨x,rfl⟩ := index_surj hj
  rw [← lookup ht]
  have h := scan_mono t v false false true 0 0 0 0 0 0 x
  rw [Nat.zero_or] at h
  exact Nat.le_trans h hh

def combo (j H δ : ℕ) :=
  front (compact (table (11-δ) (11-H)) (j+j+2-11) (j+1-δ) (10-j) δ) j 1 1 1

def compressed (w H : ℕ) := let j := w/2
  2 * combo j H 1 + combo j 1 0 - combo j H 0

lemma combo_eq (hj : 5 ≤ j) (hk : j ≤ 10) (hd : δ ≤ 1) (hh : 1 ≤ H) (hh' : H ≤ 6)
    (hb : suffixCount (11-δ) (11-H) 0 ≤ 3206) :
    coeff (j+j+1) (j+j+2) H (j+j+2-δ) = combo j H δ := by
  rw [smallCoeff_eq (t := 11-δ) (by omega) (by omega) (by omega) (by omega) (by omega)]
  unfold smallCoeff combo
  have hu : ∀ i, i < 2^(10-j+(j+1-δ)) → digit (table (11-δ) (11-H)) i ≤ 3206 := by
    rw [show 10-j+(j+1-δ) = 11-δ by omega]
    exact table_bound (by omega) hb
  have hn : 2^(j+1-δ)*3206 < rad := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1-δ ≤ 11 by omega)))
    (by decide)
  have hc := bounded_front (u := 10-j) (l := j+1-δ) (e := j+j+2-11)
    (δ := δ) (n := j) (by omega) (by omega) hu hn (by omega)
  rw [show 10-j+(j+1-δ) = 11-δ by omega,show j+1-δ+δ+j = j+j+1 by omega] at hc
  rw [show j+j+2-δ-(11-δ) = j+j+2-11 by omega,show j+j+2-H-(j+j+2-11) = 11-H by omega,
    show j+j+2-(j+j+1+1) = 0 by omega]
  exact hc

set_option maxHeartbeats 10000000 in
lemma single_bound : suffixCount 11 10 0 ≤ 3206 := by decide +kernel

theorem compressed_eq (hj : 5 ≤ j) (hk : j ≤ 10) :
    unitGain (j+j+1) 6 = compressed (j+j+1) 6 := by
  have hs : suffixCount 10 5 0 ≤ 3206 := le_trans amt3.le (by decide)
  have hl : suffixCount 11 5 0 ≤ 3206 := amt2.le
  dsimp only [unitGain,compressed]
  rw [show depth (j+j+1) 6 = j+j+2 by unfold depth;omega,
    show (j+j+1)/2 = j by omega,combo_eq (H := 6) (δ := 1) hj hk (by decide)
      (by decide) (by decide) hs]
  have h1 := combo_eq (H := 1) (δ := 0) hj hk (by decide) (by decide) (by decide) single_bound
  have h2 := combo_eq (H := 6) (δ := 0) hj hk (by decide) (by decide) (by decide) hl
  simp only [Nat.sub_zero] at h1 h2
  rw [h1,h2]

end
end GapOrder.Strips

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}
set_option maxHeartbeats 500000000 in
lemma large_13 : unitGain 13 6 = 152508 := by
  rw [compressed_eq (j := 6) (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
lemma large_15 : unitGain 15 6 = 1021844 := by
  rw [compressed_eq (j := 7) (by decide) (by decide)]
  decide +kernel

end
end GapOrder.Strips

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}
set_option maxHeartbeats 500000000 in
lemma large_17 : unitGain 17 6 = 6495762 := by
  rw [compressed_eq (j := 8) (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
lemma large_19 : unitGain 19 6 = 41451020 := by
  rw [compressed_eq (j := 9) (by decide) (by decide)]
  decide +kernel

set_option maxHeartbeats 500000000 in
lemma large_21 : unitGain 21 6 = 267734028 := by
  rw [compressed_eq (j := 10) (by decide) (by decide)]
  decide +kernel

end
end GapOrder.Strips

-- For width eight only the lowest sixteen digits are needed.

namespace GapOrder.Strips
open Turn Eval _root_.GapOrder.Small
open scoped Classical
noncomputable section
variable {n m t c K H r s i d v w g k : ℕ} {B : Set ℕ} {D : Profile}

def cut (k v q : ℕ) := pack (k+1) v false false true 0 q 0 0 0 0 % span 4

lemma span_divides {j k : ℕ} (h : j ≤ k) : span j ∣ 2 ^ (24 * 2^k : ℕ) := by
  rw [span,Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.pow_dvd_pow _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) h))

lemma cut_step (k v q : ℕ) (hk : 3 ≤ k) :
    cut (k+1) (v+1) q = (cut k v (q <<< 1) + cut k v ((q <<< 1) ||| 2)) % span 4 := by
  have h := span_divides (show 4 ≤ k+1 by omega)
  have hl (m x : ℕ) : (m + (x + (x <<< (24 * 2^(k+1) : ℕ)))) % span 4 = (m + x) % span 4 := by
    rw [← Nat.add_assoc,Nat.shiftLeft_eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd h x),
      Nat.add_zero,Nat.mod_mod]
  unfold cut
  rw [pack]
  simp only [show (0:ℕ).testBit 0 = false by decide,show (v+1 == 0) = false by rfl,
    Bool.false_or,Bool.false_and,Bool.not_false,Bool.false_eq_true,if_false,if_true,
    Nat.add_zero,Nat.add_sub_cancel,hl,Nat.mod_add_mod,Nat.add_mod_mod]
  rfl

lemma joined {k v A B : ℕ} (q : ℕ) (hk : 3 ≤ k)
    (ha : cut k v (q <<< 1) = A) (hb : cut k v ((q <<< 1) ||| 2) = B) :
    cut (k+1) (v+1) q = (A+B) % span 4 := by
  rw [cut_step _ _ _ hk,ha,hb]
set_option maxHeartbeats 50000000 in
lemma sect14_0 : cut 9 3 0 = 0xc00004c00000d0000cd00000f0000900000520002130000250000a800002f0001b90000790001a20001ba0006e4 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_1 : cut 9 3 2 = 0x20000420000020000c200000200008300004200020300000e00008f00001000019400004800016600014a00064e := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_2 : cut 9 3 4 = 0x50000450000050000c500000600008700004700020800001500009600001900019f000057000175000179000683 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_3 : cut 9 3 6 = 0x20000420000020000c200000200008300004200020300000e00008f000010000194000046000164000146000644 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_4 : cut 9 3 8 = 0x50000450000050000c50000060000870000460002070000150000980000190001a300005700018000017000069a := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_5 : cut 9 3 10 = 0x20000420000020000c200000200008300004200020300000e00008f000010000194000046000164000144000648 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_6 : cut 9 3 12 = 0x50000450000050000c500000600008700004600020700001500009600001900019f00005700017500017000067a := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_7 : cut 9 3 14 = 0x20000420000020000c200000200008300004200020300000e00008f000010000194000046000164000144000642 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_8 : cut 9 3 16 = 0xc00004c00000d0000cd00000f0000900000520002130000250000a800002f0001b90000790001a20001ba0006e4 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_9 : cut 9 3 18 = 0x20000420000020000c200000200008300004200020300000e00008f00001000019400004800016600014a00064e := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_10 : cut 9 3 20 = 0x50000450000050000c500000600008700004700020800001500009600001900019f000057000175000179000683 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_11 : cut 9 3 22 = 0x20000420000020000c200000200008300004200020300000e00008f000010000194000046000164000146000644 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_12 : cut 9 3 24 = 0x50000450000050000c50000060000870000460002070000150000980000190001a300005700018000017000069a := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_13 : cut 9 3 26 = 0x20000420000020000c200000200008300004200020300000e00008f000010000194000046000164000144000648 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_14 : cut 9 3 28 = 0x50000450000050000c500000600008700004600020700001500009600001900019f00005700017500017000067a := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect14_15 : cut 9 3 30 = 0x20000420000020000c200000200008300004200020300000e00008f000010000194000046000164000144000642 := by decide +kernel

lemma packed14 : cut 13 7 0 = 0x46000446000048000c4800005200086200045a00206a0001380009500001740019d400053000173c00165600672e := by
  exact (joined 0 (by decide) (joined 0 (by decide) (joined 0 (by decide) (joined 0 (by decide) sect14_0 sect14_1) (joined 2 (by decide) sect14_2 sect14_3)) (joined 2 (by decide) (joined 4 (by decide) sect14_4 sect14_5) (joined 6 (by decide) sect14_6 sect14_7))) (joined 2 (by decide) (joined 4 (by decide) (joined 8 (by decide) sect14_8 sect14_9) (joined 10 (by decide) sect14_10 sect14_11)) (joined 6 (by decide) (joined 12 (by decide) sect14_12 sect14_13) (joined 14 (by decide) sect14_14 sect14_15))))

set_option maxHeartbeats 50000000 in
lemma sect15_0 : cut 10 3 0 = 0x1e00009f0000210001a400002700012d0000b000043b00005500015f00006b00038900010a00036b00039e000e45 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_1 : cut 10 3 2 = 0x700008700000700018700000800010a00008900040b00002400012600002a0003340000a00002de0002ca000cf3 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_2 : cut 10 3 4 = 0x700008700000700018700000800010a00008800040b0000230001270000290003370000a10002e80002c1000d17 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_3 : cut 10 3 6 = 0x700008700000700018700000800010a00008800040a00002300012500002900033300009e0002da0002b7000cd6 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_4 : cut 10 3 8 = 0xe00008e00000f00019000001100011300009500041a00003300013700003f0003520000c1000308000318000d7f := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_5 : cut 10 3 10 = 0x700008700000700018700000800010a00008900040b00002300012500002900033300009d0002d90002c4000ce7 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_6 : cut 10 3 12 = 0x700008700000700018700000800010a00008800040b00002300012700002900033700009d0002e40002b9000d07 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_7 : cut 10 3 14 = 0x700008700000700018700000800010a00008800040a00002300012500002900033300009d0002d90002b5000cd2 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_8 : cut 10 3 16 = 0xe00008f00000f00019200001100011700009400041f00003300013d00003f00035d0000c1000322000304000dab := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_9 : cut 10 3 18 = 0x700008700000700018700000800010a00008900040b00002300012500002900033300009d0002db0002bf000ce8 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_10 : cut 10 3 20 = 0x700008700000700018700000800010a00008800040b00002300012700002900033700009d0002e40002b4000d0a := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_11 : cut 10 3 22 = 0x700008700000700018700000800010a00008800040a00002300012500002900033300009d0002d90002b4000cd3 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_12 : cut 10 3 24 = 0xe00008e00000f00019000001100011300009400041900003300013700003f0003520000c1000308000304000d6b := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_13 : cut 10 3 26 = 0x700008700000700018700000800010a00008900040b00002300012500002900033300009d0002d90002bf000ce2 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_14 : cut 10 3 28 = 0x700008700000700018700000800010a00008800040b00002300012700002900033700009d0002e40002b4000d02 := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma sect15_15 : cut 10 3 30 = 0x700008700000700018700000800010a00008800040a00002300012500002900033300009d0002d90002b4000cd1 := by decide +kernel

lemma packed15 : cut 14 7 0 = 0x9c00089e0000a20018aa0000ba0010e20008d100410d0002930012cf0003150033ff000ab1002f01002d8000d1f4 := by
  exact (joined 0 (by decide) (joined 0 (by decide) (joined 0 (by decide) (joined 0 (by decide) sect15_0 sect15_1) (joined 2 (by decide) sect15_2 sect15_3)) (joined 2 (by decide) (joined 4 (by decide) sect15_4 sect15_5) (joined 6 (by decide) sect15_6 sect15_7))) (joined 2 (by decide) (joined 4 (by decide) (joined 8 (by decide) sect15_8 sect15_9) (joined 10 (by decide) sect15_10 sect15_11)) (joined 6 (by decide) (joined 12 (by decide) sect15_12 sect15_13) (joined 14 (by decide) sect15_14 sect15_15))))

lemma table_cut (k v : ℕ) : table (k+1) v % span 4 = cut k v 0 := rfl
lemma trim14 (r : ℕ) (hr : index 14 r < 16) :
    suffixCount 14 7 r = digit (cut 13 7 0) (index 14 r) := by
  rw [lookup (by decide),← table_cut,digit_keep _ (show index 14 r < 2^4 from hr)]

lemma trim15 (r : ℕ) (hr : index 15 r < 16) :
    suffixCount 15 7 r = digit (cut 14 7 0) (index 15 r) := by
  rw [lookup (by decide),← table_cut,digit_keep _ (show index 15 r < 2^4 from hr)]

lemma trim_one (r : ℕ) : suffixCount 15 14 r = folded 1 (table 1 0) 14 r :=
  folded_eq (k := 1) (v := 0) (by decide) (by decide) (by decide) 14 r

def stripCost (f : ℕ → ℕ) (w : ℕ) :=
  fastSum f (15-(w+1)) w 1 1 (2^(15-(w+1)))

def stripGain (f g h : ℕ → ℕ) (w : ℕ) :=
  2 * stripCost f w + stripCost g w - stripCost h w

lemma coeff_cost (w k H : ℕ) :
    coeff w 15 H k = stripCost (suffixCount k (15-H)) w := by
  have aux (a j d s r : ℕ) : enumerate k (15-H) a j d s r =
      fastSum (suffixCount k (15-H)) a j d s r := by
    induction j generalizing d s r with
    | zero => rfl
    | succ j ih => rw [enumerate,fastSum,ih,ih]
  exact aux _ _ _ _ _

lemma unit_cost (w : ℕ) (hw : depth w 8 = 15) :
    unitGain w 8 = stripGain (suffixCount 14 7) (suffixCount 15 14) (suffixCount 15 7) w := by
  dsimp only [unitGain]
  rw [hw,coeff_cost,coeff_cost,coeff_cost]
  rfl

set_option maxHeartbeats 2000000 in
lemma eight_generic (f g h : ℕ → ℕ) (A B : ℕ)
    (packed14 : A = 0x46000446000048000c4800005200086200045a00206a0001380009500001740019d400053000173c00165600672e)
    (packed15 : B = 0x9c00089e0000a20018aa0000ba0010e20008d100410d0002930012cf0003150033ff000ab1002f01002d8000d1f4)
    (trim14 : ∀ r, index 14 r < 16 → f r = digit A (index 14 r))
    (trim15 : ∀ r, index 15 r < 16 → h r = digit B (index 15 r))
    (trim_one : ∀ r, g r = folded 1 (table 1 0) 14 r) :
    2 * f 0 + g 0 - h 0 = 15464 ∧ stripGain f g h 1 = 16294 ∧ stripGain f g h 3 = 18676 := by
  simp only [stripGain,stripCost,fastSum]
  simp (disch := decide) only [trim14,trim15,trim_one,packed14,packed15]
  decide +kernel

lemma top_cost (k u v : ℕ) (h1 : k-1 = u) (h2 : k-8 = v) :
    topUnit k 8 = 2 * suffixCount u v 0 + suffixCount k u 0 - suffixCount k v 0 := by
  subst u
  subst v
  rfl

theorem eight_nums : topUnit 15 8 = 15464 ∧ unitGain 1 8 = 16294 ∧ unitGain 3 8 = 18676 := by
  have hh := eight_generic _ _ _ _ _ packed14 packed15 trim14 trim15 trim_one
  exact ⟨(top_cost 15 14 7 (by decide) (by decide)).trans hh.1,(unit_cost 1 (by decide)).trans hh.2.1,(unit_cost 3 (by decide)).trans hh.2.2⟩

open _root_.GapOrder.Apery _root_.GapOrder.Certificate

lemma lower_first (hg : 22 ≤ g) (hs : g ≤ 40) : LowerAt g := by
  by_cases he : Even g
  · exact lower_even hg he
  have ho : g = g/2+g/2+1 := by rw [Nat.even_iff] at he;omega
  by_cases h : g ≤ 23
  · exact short_23 (by omega) h ho
  by_cases h' : g ≤ 27
  · exact short_25 (by omega) h' ho
  by_cases h'' : g ≤ 29
  · exact short_29 (by omega) h'' ho
  by_cases hh : g ≤ 33
  · exact short_31 (by omega) hh ho
  exact short_35 (by omega) (by omega) ho

theorem lower_from_five
    (u13 : unitGain 13 6 = 152508) (u15 : unitGain 15 6 = 1021844)
    (u17 : unitGain 17 6 = 6495762) (u19 : unitGain 19 6 = 41451020)
    (u21 : unitGain 21 6 = 267734028) : HeadBound := by
  intro g hg
  by_cases he : Even g
  · exact lower_even hg he
  have ho : g = g/2+g/2+1 := by rw [Nat.even_iff] at he;omega
  by_cases h : g ≤ 40
  · exact lower_first hg h
  by_cases h' : g ≤ 45
  · exact short_41 u13 (by omega) h' ho
  by_cases h'' : g ≤ 51
  · exact short_47 u13 u15 (by omega) h'' ho
  by_cases hh : g ≤ 53
  · exact short_53 u13 u15 u17 (by omega) hh ho
  by_cases ht : g < 119
  · exact long_6 (by omega) ht ho u13 u15 u17
  obtain ⟨h0,h1,h3⟩ := eight_nums
  exact long_8 (by omega) ho u13 u15 u17 u19 u21 h0 h1 h3

theorem lower_all : ∀ g, 22 ≤ g → LowerAt g :=
  lower_from_five large_13 large_15 large_17 large_19 large_21

theorem finish_upper (up : ∀ g, 22 ≤ g → ¬ directCase g → g ≠ 23 → g ≠ 25 → UpperAt g) :
    OMA.R_oeis_a343419_R2.H2 :=
  from_certificates (upper_input up) lower_all

end
end GapOrder.Strips

-- Refining the bound for semigroups with quotient two or three.

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

lemma mult_strip_le (g m : ℕ) : (mult g m).card ≤ (strip g m 1 g).card := by
  apply Finset.card_le_card_of_injOn (fun S : Set ℕ => (({g} : Set ℕ), S))
  · intro S hs
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hs
    have hh : (({g} : Set ℕ), S) ∈ layer (g+1) 1 := first_character.mpr ⟨rfl,hs⟩
    obtain ⟨hn,hg⟩ := Finset.mem_filter.mp hh
    apply Finset.mem_filter.mpr
    refine ⟨hn,he,?_⟩
    change g+1 ≤ sInf ({g} : Set ℕ) + 1
    simp
  · exact fun _ _ _ _ h => congrArg Prod.snd h

lemma exact_two (hg : g = m+m+w) (hw : w < m) :
    (mult g m).card ≤ 2^(m-(w+1)) * coeff w (w+1) 1 (w+1) := by
  have h := strip_count (K := w+1) (k := w+1) (H := 1) hg (by omega) (by omega)
    (by omega) (by omega) le_rfl (by omega)
  rw [Nat.sub_add_cancel (by omega : w+1 ≤ g)] at h
  exact le_trans (mult_strip_le g m) h.le

def shortVal : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 50
  | 3 => 343
  | 4 => 2249
  | 5 => 15349
  | 6 => 100425
  | _ => 636988

lemma top_combo (hk : 5 ≤ j) (hh : j ≤ 10) :
    coeff (j+j+1) (j+j+2) 1 (j+j+2) = combo j 1 0 := by
  have h := combo_eq (δ := 0) (H := 1) hk hh (by decide) (by decide) (by decide) single_bound
  simpa only [Nat.sub_zero] using h

set_option maxHeartbeats 500000000 in
lemma exact_short (ht : t ≤ 7) :
    coeff (t+t+1) (t+t+2) 1 (t+t+2) = shortVal t := by
  by_cases h : 5 ≤ t
  · rw [top_combo h (by omega)]
    have h' : t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases h' with h'|h'|h' <;> subst t <;> decide +kernel
  rw [smallCoeff_eq (t := 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have h' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases h' with h'|h'|h'|h'|h' <;> subst t <;> decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

section
variable {α β γ η : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq η]

lemma image_by (C : Finset α) (p : α → β) (q : α → γ) (B : Finset γ) (cost : γ → ℕ)
    (hm : ∀ a ∈ C, q a ∈ B)
    (hc : ∀ b ∈ B, ((C.filter fun a => q a = b).image p).card ≤ cost b) :
    (C.image p).card ≤ ∑ b ∈ B, cost b := by
  let F := fun b => (C.filter fun a => q a = b).image p
  have h : C.image p ⊆ B.biUnion F := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨q a,hm a ha,Finset.mem_image_of_mem p
      (Finset.mem_filter.mpr ⟨ha,rfl⟩)⟩
  exact le_trans (Finset.card_le_card h) (le_trans (Finset.card_biUnion_le)
    (Finset.sum_le_sum hc))

lemma image_const_le (C : Finset α) (p : α → β)
    (he : ∀ a ∈ C, ∀ b ∈ C, p a = p b) : (C.image p).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact he _ ha _ hb

lemma image_via (C : Finset α) (p : α → β) (q : α → γ)
    (he : ∀ a ∈ C, ∀ b ∈ C, q a = q b → p a = p b) :
    (C.image p).card ≤ (C.image q).card := by
  have hh := image_by C p q (C.image q) (fun _ => 1) (fun a ha => Finset.mem_image_of_mem _ ha)
  rw [Finset.sum_const,smul_eq_mul,mul_one] at hh
  apply hh
  intro b _
  apply image_const_le
  intro x hx y hy
  obtain ⟨hx,h1⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,h2⟩ := Finset.mem_filter.mp hy
  exact he _ hx _ hy (h1.trans h2.symm)

lemma image_split (C : Finset α) (p : α → β) (q : α → γ) (r : α → η)
    (he : ∀ a ∈ C, ∀ b ∈ C, q a = q b → r a = r b → p a = p b) :
    (C.image p).card ≤ (C.image q).card * (C.image r).card := by
  let s := fun a => (q a, r a)
  have h1 : (C.image p).card ≤ (C.image s).card := by
    exact image_via C p s fun a ha b hb h => he _ ha _ hb (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← Finset.card_product]
  refine le_trans h1 (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem q ha,Finset.mem_image_of_mem r ha⟩

end

abbrev Pt := ℕ × ℕ

def gate (k x : ℕ) : Bool :=
  if k = 0 then x != 1 else if k = 1 then x == 1 else true

def mode (a i : ℕ) := if a < i then 0 else if a = i then 1 else 2
def follows (p q : Pt) : Bool :=
  !(p.1 == 1 && q.1 == 3 || q.2 == 1 && p.2 == 3)

def lastWays (s : ℕ) (p : Pt) :=
  if s = 3 then if p.1 == 1 && p.2 == 3 then 0 else 1
  else if s = 4 then if p.1 = 1 then 1 else 2
  else if gate s p.2 then 1 else 0

-- One entry per state, in the order (1,2), (1,3), (2,1), ..., (3,3).
structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ

def tabulate (F : Pt → ℕ) : Row :=
  ⟨F (1,2),F (1,3),F (2,1),F (2,2),F (2,3),F (3,1),F (3,2),F (3,3)⟩

def val (V : Row) : Pt → ℕ
  | (1,2) => V.a
  | (1,3) => V.b
  | (2,1) => V.c
  | (2,2) => V.d
  | (2,3) => V.e
  | (3,1) => V.f
  | (3,2) => V.g
  | _ => V.h

def mass (V : Row) (Q : Pt → Bool) :=
  (if Q (1,2) then V.a else 0) + (if Q (1,3) then V.b else 0) +
  (if Q (2,1) then V.c else 0) + (if Q (2,2) then V.d else 0) +
  (if Q (2,3) then V.e else 0) + (if Q (3,1) then V.f else 0) +
  (if Q (3,2) then V.g else 0) + (if Q (3,3) then V.h else 0)

def nextRow (V : Row) : Row :=
  let m := V.a+V.b+V.c+V.d+V.e
  let n := V.a+V.b+V.d+V.e
  let u := m+V.f+V.g+V.h
  let v := n+V.g+V.h
  ⟨m,n,u,u,v,u,u,v⟩

def row (s : ℕ) : ℕ → Row
  | 0 => tabulate (lastWays s)
  | k+1 => nextRow (row s k)

def ways (k s a : ℕ) := mass (row s k) (fun p => gate a p.1)

lemma tiles_two : tiles 2 = {(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)} := by
  decide +kernel

lemma val_tabulate (F : Pt → ℕ) (p : Pt) (h : p ∈ tiles 2) :
    val (tabulate F) p = F p := by
  rw [tiles_two] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

lemma val_next (V : Row) (p : Pt) (h : p ∈ tiles 2) :
    val (nextRow V) p = mass V (follows p) := by
  rw [tiles_two] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [val,nextRow,mass,follows]

lemma mass_eq (V : Row) (Q : Pt → Bool) :
    mass V Q = ∑ p ∈ tiles 2, if Q p then val V p else 0 := by
  rw [tiles_two]
  simp [mass,val,Finset.sum_insert,add_assoc]

section
variable {α : Type}

def readPath (k : ℕ) (P : α → ℕ → Pt) (z : α → ℕ) (a : α) :
    (Fin (k+1) → Pt) × ℕ :=
  (fun j => P a j.val, z a)

structure GoodPath (k s : ℕ) (P : ℕ → Pt) (z : ℕ) : Prop where
  tiles_ok : ∀ j, j ≤ k → P j ∈ tiles 2
  steps : ∀ j, j < k → follows (P j) (P (j+1)) = true
  last : z < lastWays s (P k)

lemma count_path (k s : ℕ) (C : Finset α) (P : α → ℕ → Pt) (z : α → ℕ)
    (Q : Pt → Bool) (hg : ∀ a ∈ C, GoodPath k s (P a) (z a))
    (hq : ∀ a ∈ C, Q (P a 0) = true) :
    (C.image (readPath k P z)).card ≤ mass (row s k) Q := by
  induction k generalizing C P Q with
  | zero =>
    rw [mass_eq]
    apply image_by C _ (fun a => P a 0) _ _ (fun a ha => (hg a ha).tiles_ok 0 le_rfl)
    intro p hp
    let D := C.filter fun a => P a 0 = p
    by_cases hv : Q p = true
    · rw [if_pos hv,row,val_tabulate _ _ hp]
      have hc := image_via D (readPath 0 P z) z (by
        intro a ha b hb he
        refine Prod.ext (funext ?_) he
        intro j
        have hj : j.val = 0 := by omega
        change P a j.val = P b j.val
        rw [hj]
        exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      refine le_trans hc (le_trans (Finset.card_le_card (t := Finset.range (lastWays s p)) ?_) (Finset.card_range _).le)
      intro y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨ha,hp'⟩ := Finset.mem_filter.mp ha
      rw [Finset.mem_range,← hp']
      exact (hg _ ha).last
    · have hd : D = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
        exact hv (he ▸ hq _ ha)
      change (D.image _).card ≤ _
      simp [hd]
  | succ k ih =>
    rw [mass_eq]
    apply image_by C _ (fun a => P a 0) _ _ (fun a ha => (hg a ha).tiles_ok 0 (by omega))
    intro p hp
    let D := C.filter fun a => P a 0 = p
    by_cases hv : Q p = true
    · rw [if_pos hv,row,val_next _ _ hp]
      let U := fun a j => P a (j+1)
      have hc := image_via D (readPath (k+1) P z) (readPath k U z) (by
        intro a ha b hb he
        refine Prod.ext (funext ?_) (show z a = z b from congrArg Prod.snd he)
        intro j
        change P a j.val = P b j.val
        cases j with
        | mk j hj =>
          cases j with
          | zero => exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
          | succ j => exact congrFun (congrArg Prod.fst he) ⟨j,by omega⟩)
      refine le_trans hc (ih D U (follows p) ?_ ?_)
      · intro a ha
        have h := hg _ (Finset.mem_filter.mp ha).1
        exact ⟨fun j hj => h.tiles_ok (j+1) (by omega),fun j hj => h.steps (j+1) (by omega),h.last⟩
      · intro a ha
        obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
        rw [← he]
        exact (hg _ ha).steps 0 (by omega)
    · have hd : D = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
        exact hv (he ▸ hq _ ha)
      change (D.image _).card ≤ _
      simp [hd]

end

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

-- A first unit at i forces the implication along each step of size d.
structure Lines (n d i : ℕ) (f : ℕ → ℕ) : Prop where
  ok : ∀ j, 1 ≤ j → j ≤ n → (f j,f (n+1-j)) ∈ tiles 2
  edge : ∀ j, 1 ≤ j → j+d ≤ n → f j = 1 → f (j+d) ≠ 3
  start : ∀ j, 1 ≤ j → j ≤ n → gate (mode j i) (f j) = true

def atPair (n d a : ℕ) (f : ℕ → ℕ) (j : ℕ) : Pt :=
  (f (a+j*d),f (n+1-(a+j*d)))

def column (d a L : ℕ) (f : ℕ → ℕ) : Fin L → ℕ := fun j => f (a+j.val*d)

def panel (d L a u : ℕ) (f : ℕ → ℕ) : Fin u → Fin L → ℕ :=
  fun j => column d (a+j.val) L f

lemma Lines.track (hf : Lines n d i f) (ha : 1 ≤ a) (ht : a+k*d ≤ n)
    {z : ℕ} (hz : z < lastWays s (atPair n d a f k)) :
    GoodPath k s (atPair n d a f) z := by
  refine ⟨?_,?_,hz⟩
  · intro j hj
    have := Nat.mul_le_mul_right d hj
    exact hf.ok _ (by omega) (by omega)
  intro j hj
  have hh := Nat.mul_le_mul_right d (show j+1 ≤ k from hj)
  rw [Nat.succ_mul] at hh
  let x := a+j*d
  have e1 := hf.edge x (by omega) (by omega)
  have e2 := hf.edge (n+1-(x+d)) (by omega) (by omega)
  rw [show n+1-(x+d)+d = n+1-x by omega] at e2
  simp only [follows,atPair,Nat.succ_mul,← Nat.add_assoc,Bool.not_eq_true',
    Bool.or_eq_false_iff,Bool.and_eq_false_imp,beq_iff_eq,beq_eq_false_iff_ne]
  exact ⟨e1,e2⟩

lemma Lines.center (hf : Lines n d i f) (hc : a+a = n+1) :
    2 ≤ f a ∧ f a ≤ 3 := by
  have h := tile_mem.mp (hf.ok a (by omega) (by omega))
  rw [show n+1-a = a by omega] at h
  change (1 ≤ f a ∧ f a ≤ 2+1) ∧ (1 ≤ f a ∧ f a ≤ 2+1) ∧ 2 < f a + f a at h
  omega

variable {C : Finset (ℕ → ℕ)}

lemma count_track (C : Finset (ℕ → ℕ)) (hg : ∀ f ∈ C, Lines n d i f)
    (ha : 1 ≤ a) (ht : a+k*d ≤ n) (z : (ℕ → ℕ) → ℕ)
    (hz : ∀ f ∈ C, z f < lastWays s (atPair n d a f k)) :
    (C.image (readPath k (atPair n d a) z)).card ≤ ways k s (mode a i) := by
  apply count_path
  · exact fun f hf => (hg _ hf).track ha ht (hz _ hf)
  · intro f hf
    simpa [atPair] using (hg _ hf).start a ha (by omega)

lemma paired_cols (C : Finset (ℕ → ℕ)) (hg : ∀ f ∈ C, Lines n d i f)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (he : a+b+k*d = n+1) :
    (C.image (fun f => (column d a (k+1) f, column d b (k+1) f))).card ≤
      ways k (mode b i) (mode a i) := by
  have hv : mode b i < 3 := by unfold mode;split_ifs <;> omega
  have hc := count_track (k := k) (a := a) (s := mode b i) C hg ha (by omega)
    (fun _ => 0) (by
      intro f hf
      have h := (hg _ hf).start b hb (by omega)
      simp [lastWays,atPair,show n+1-(a+k*d) = b by omega,h,
        show mode b i ≠ 3 by omega,show mode b i ≠ 4 by omega])
  refine le_trans (image_via C _ _ ?_) hc
  intro f _ g _ eq
  have aux (j : ℕ) (hj : j ≤ k) := congrFun (congrArg Prod.fst eq) ⟨j,by omega⟩
  apply Prod.ext
  · exact funext fun j => congrArg Prod.fst (aux j (by omega))
  · funext j
    have h := congrArg Prod.snd (aux (k-j.val) (by omega))
    change f (n+1-(a+(k-j.val)*d)) = g (n+1-(a+(k-j.val)*d)) at h
    have h1 := Nat.mul_le_mul_right d (show j.val ≤ k by omega)
    rw [Nat.sub_mul,show n+1-(a+(k*d-j.val*d)) = b+j.val*d by omega] at h
    exact h

def solo (L b : ℕ) :=
  if L < 2 then 2 else ways (L/2-1) (3+L%2) b

lemma single_col (C : Finset (ℕ → ℕ)) (hg : ∀ f ∈ C, Lines n d i f)
    (ha : 1 ≤ a) (hL : 1 ≤ L) (he : a+a+(L-1)*d = n+1) :
    (C.image (column d a L)).card ≤ solo L (mode a i) := by
  by_cases hl : L < 2
  · have hL' : L = 1 := by omega
    subst L
    simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero] at he
    have hc := image_via C (column d a 1) (fun f => f a-2) (by
      intro f hf g hg' eq
      funext j
      have := (hg _ hf).center he
      have := (hg _ hg').center he
      simp only [column,show j.val = 0 by omega,Nat.zero_mul,Nat.add_zero]
      omega)
    rw [solo,if_pos hl]
    apply le_trans hc
    refine le_trans (Finset.card_le_card (t := Finset.range 2) ?_) (Finset.card_range _).le
    intro y hy
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hy
    have := (hg _ hf).center he
    rw [Finset.mem_range]
    omega
  let k := L/2-1
  let e := L%2
  have hk : L = k+k+2+e := by unfold k e;omega
  have he' : a+a+(k*d+k*d)+d+e*d = n+1 := by
    rw [show L-1 = k+k+1+e by omega,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul] at he
    omega
  have eo : e = 0 ∨ e = 1 := by unfold e;omega
  let z := fun f : ℕ → ℕ => if e = 0 then 0 else f (a+k*d+d)-2
  have hct (h : e = 1) : a+k*d+d+(a+k*d+d) = n+1 := by
    rw [h,Nat.one_mul] at he'
    omega
  have le : a+k*d ≤ n := by omega
  have hc := count_track (k := k) (a := a) (s := 3+e) C hg ha le z (by
    intro f hf
    rcases eo with h|h
    · rw [h,Nat.zero_mul] at he'
      have hb := (hg _ hf).edge (a+k*d) (by omega) (by omega)
      have hx : ¬(f (a+k*d) = 1 ∧ f (a+k*d+d) = 3) := fun p => hb p.1 p.2
      simp [z,h,lastWays,atPair,show n+1-(a+k*d) = a+k*d+d by omega,hx]
    · have hv := hct h
      have ht := (hg _ hf).center hv
      have hb := (hg _ hf).edge (a+k*d) (by omega) (by omega)
      by_cases hx : f (a+k*d) = 1
      · have := hb hx
        simp [z,h,lastWays,atPair,hx]
        omega
      · simp [z,h,lastWays,atPair,hx]
        omega)
  rw [solo,if_neg hl]
  refine le_trans (image_via C _ _ ?_) hc
  intro f hf g hg' eq
  have aux (j : ℕ) (hj : j ≤ k) := congrFun (congrArg Prod.fst eq) ⟨j,by omega⟩
  funext j
  by_cases h1 : j.val ≤ k
  · exact congrArg Prod.fst (aux j h1)
  by_cases h2 : L-1-j.val ≤ k
  · have h := congrArg Prod.snd (aux _ h2)
    change f (n+1-(a+(L-1-j.val)*d)) = g (n+1-(a+(L-1-j.val)*d)) at h
    have hm := Nat.mul_le_mul_right d (show j.val ≤ L-1 by omega)
    rw [Nat.sub_mul,show n+1-(a+((L-1)*d-j.val*d)) = a+j.val*d by omega] at h
    exact h
  have h : e = 1 := by omega
  have hh := (hg _ hf).center (hct h)
  have hh' := (hg _ hg').center (hct h)
  have hz : z f = z g := congrArg Prod.snd eq
  simp [z,h] at hz
  change f (a+j.val*d) = g (a+j.val*d)
  rw [show j.val = k+1 by omega,Nat.succ_mul,← Nat.add_assoc]
  omega

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

-- A panel consists of equally long progressions. Reflection pairs the outer columns.
def panelWays (i L : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, a => solo L (mode a i)
  | u+2, a => ways (L-1) (mode (a+u+1) i) (mode a i) * panelWays i L u (a+1)

lemma panel_count (C : Finset (ℕ → ℕ)) (hg : ∀ f ∈ C, Lines n d i f)
    (ha : 1 ≤ a) (hl : 1 ≤ L)
    (he : u ≠ 0 → a+a+u-1+(L-1)*d = n+1) :
    (C.image (panel d L a u)).card ≤ panelWays i L u a := by
  induction u using Nat.strong_induction_on generalizing a with
  | h u ih =>
    match u with
    | 0 =>
      rw [panelWays]
      apply image_const_le
      intro f _ g _
      exact funext fun j => Fin.elim0 j
    | 1 =>
      rw [panelWays]
      have hc := single_col (a := a) (L := L) C hg ha hl (by have := he (by omega);omega)
      refine le_trans (image_via C _ _ ?_) hc
      intro f _ g _ eq
      funext j
      simpa only [panel,show j.val = 0 by omega,Nat.add_zero] using eq
    | u+2 =>
      have hh := he (by omega)
      have hp := paired_cols (k := L-1) (a := a) (b := a+u+1) C hg ha (by omega) (by omega)
      rw [Nat.sub_add_cancel hl] at hp
      have ht := ih u (by omega) (a := a+1) (by omega) (by intro;omega)
      rw [panelWays]
      refine le_trans (image_split C _ _ _ ?_) (Nat.mul_le_mul hp ht)
      intro f _ g _ eq es
      funext j
      change column d (a+j.val) L f = column d (a+j.val) L g
      by_cases h0 : j.val = 0
      · rw [h0,Nat.add_zero]
        exact congrArg Prod.fst eq
      by_cases h1 : j.val = u+1
      · rw [h1,← Nat.add_assoc]
        exact congrArg Prod.snd eq
      rw [show a+j.val = a+1+(j.val-1) by omega]
      exact congrFun es ⟨j.val-1,by omega⟩

-- The remainder determines how many columns have one additional position.
def stripeWays (n d i : ℕ) :=
  panelWays i (n/d+1) (n%d) 1 * panelWays i (n/d) (d-n%d) (n%d+1)

lemma stripe_count (C : Finset (ℕ → ℕ)) (hg : ∀ f ∈ C, Lines n d i f)
    (hd : 1 ≤ d) (hn : d ≤ n) :
    (C.image (window 1 n)).card ≤ stripeWays n d i := by
  have hm := Nat.mod_lt n hd
  have hv := Nat.mod_add_div n d
  have hq : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hn)
  rw [Nat.mul_comm] at hv
  have hu := panel_count (u := n%d) (a := 1) (L := n/d+1) C hg le_rfl (by omega)
    (by intro;rw [Nat.add_sub_cancel];omega)
  have hmul : d ≤ n/d*d := by simpa using Nat.mul_le_mul_right d hq
  have hl := panel_count (u := d-n%d) (a := n%d+1) (L := n/d) C hg (by omega) hq
    (by intro;rw [Nat.sub_mul,Nat.one_mul]; omega)
  refine le_trans (image_split C _ _ _ ?_) (Nat.mul_le_mul hu hl)
  intro f _ g _ eq es
  funext j
  by_cases hj : 1 ≤ j ∧ j < 1+n
  · rw [window_in hj,window_in hj]
    let a := (j-1)%d
    let b := (j-1)/d
    have ha : a < d := Nat.mod_lt _ hd
    have hb : a+b*d = j-1 := by rw [Nat.mul_comm];exact Nat.mod_add_div _ _
    have hc : b ≤ n/d := Nat.div_le_div_right (by omega)
    by_cases he : a < n%d
    · rw [show j = 1+a+b*d by omega]
      exact congrFun (congrFun eq ⟨a,he⟩) ⟨b,by omega⟩
    · have hh : b < n/d := by
        by_contra! hz
        rw [show b = n/d by omega] at hb
        omega
      rw [show j = n%d+1+(a-n%d)+b*d by omega]
      exact congrFun (congrFun es ⟨a-n%d,by omega⟩) ⟨b,hh⟩
  · rw [window_out hj,window_out hj]

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

-- Shifted words arise in the second block of a quotient-three semigroup.
def Strong (n s : ℕ) (f : ℕ → ℕ) :=
  (∀ j, 1 ≤ j → j ≤ n → (f j,f (n+1-j)) ∈ tiles 2) ∧
  ∀ i j, 1 ≤ i → 1 ≤ j → i+j+s ≤ n → f i = 1 → f j = 1 → f (i+j+s) ≠ 3

def bare (n : ℕ) := 6^(n/2) * 2^(n%2)

lemma empty_left (C : Finset (ℕ → ℕ))
    (hg : ∀ f ∈ C, Strong n s f)
    (he : ∀ f ∈ C, ∀ j, 1 ≤ j → j ≤ n/2 → f j ≠ 1) :
    (C.image (window 1 n)).card ≤ bare n := by
  let Y := Fin (2^(n%2))
  let first := fun (f : ℕ → ℕ) j => 3*(f (j+1)-2)+(f (n-j)-1)
  have hb (f : ℕ → ℕ) (hf : f ∈ C) (j : ℕ) (hj : j < n/2) :
      2 ≤ f (j+1) ∧ f (j+1) ≤ 3 ∧ 1 ≤ f (n-j) ∧ f (n-j) ≤ 3 := by
    have h := tile_mem.mp ((hg _ hf).1 (j+1) (by omega) (by omega))
    rw [show n+1-(j+1) = n-j by omega] at h
    have := he _ hf (j+1) (by omega) (by omega)
    omega
  have hm (f : ℕ → ℕ) (hf : f ∈ C) (ho : n%2 ≠ 0) :
      2 ≤ f (n/2+1) ∧ f (n/2+1) ≤ 3 := by
    have h := tile_mem.mp ((hg _ hf).1 (n/2+1) (by omega) (by omega))
    rw [show n+1-(n/2+1) = n/2+1 by omega] at h
    omega
  let p := fun f : ℕ → ℕ => if hf : f ∈ C then
    ((fun j : Fin (n/2) => (⟨first f j.val, by
      have := hb _ hf _ j.isLt
      unfold first
      omega⟩ : Fin 6)),
     (⟨if n%2 = 0 then 0 else f (n/2+1)-2, by
       split
       · exact Nat.two_pow_pos _
       · rename_i h
         have := hm _ hf h
         rw [show n%2 = 1 by omega]
         omega⟩ : Y))
    else (fun _ => 0,⟨0,Nat.two_pow_pos _⟩)
  have hn : (C.image p).card ≤ bare n := by
    apply le_trans (Finset.card_le_univ _)
    simp [bare]
  refine le_trans (image_via C _ _ ?_) hn
  intro f hf g hg' hp
  simp only [p,dif_pos hf,dif_pos hg',Prod.mk.injEq] at hp
  have hi (j : ℕ) (hj : j < n/2) : f (j+1) = g (j+1) ∧ f (n-j) = g (n-j) := by
    have h := congrArg Fin.val (congrFun hp.1 ⟨j,hj⟩)
    change first f j = first g j at h
    unfold first at h
    have := hb _ hf _ hj
    have := hb _ hg' _ hj
    omega
  funext j
  by_cases hj : 1 ≤ j ∧ j < 1+n
  · rw [window_in hj,window_in hj]
    by_cases h : j ≤ n/2
    · have hh := (hi (j-1) (by omega)).1
      rwa [Nat.sub_add_cancel hj.1] at hh
    by_cases h' : n-j < n/2
    · have hh := (hi (n-j) h').2
      rwa [show n-(n-j) = j by omega] at hh
    have ho : n%2 ≠ 0 := by omega
    have h := congrArg Fin.val hp.2
    simp only [if_neg ho] at h
    have := hm _ hf ho
    have := hm _ hg' ho
    rw [show j = n/2+1 by omega]
    omega
  · rw [window_out hj,window_out hj]

def hits (n : ℕ) (f : ℕ → ℕ) : Set ℕ := {i | 1 ≤ i ∧ i ≤ n/2 ∧ f i = 1}

def earliest (n : ℕ) (f : ℕ → ℕ) := sInf (hits n f)

lemma earliest_spec (h : (hits n f).Nonempty) :
    1 ≤ earliest n f ∧ earliest n f ≤ n/2 ∧ f (earliest n f) = 1 :=
  Nat.sInf_mem h

lemma first_lines (hg : Strong n s f) (hh : (hits n f).Nonempty) (he : earliest n f = i) :
    Lines n (min n (i+s)) i f := by
  have h := earliest_spec hh
  rw [he] at h
  refine ⟨hg.1,?_,?_⟩
  · intro j hj hj' hj1
    rw [min_eq_right (by omega : i+s ≤ n),show j+(i+s) = i+j+s by omega]
    exact hg.2 _ _ h.1 hj (by omega) h.2.2 hj1
  intro j hj _
  by_cases hl : j < i
  · have hj' : f j ≠ 1 := by
      intro he'
      have hle : earliest n f ≤ j := Nat.sInf_le (show j ∈ hits n f from ⟨hj,by omega,he'⟩)
      omega
    simp [mode,hl,gate,hj']
  by_cases ht : j = i
  · subst j
    simp [mode,gate,h.2.2]
  simp [mode,hl,ht,gate]

def extra (n s i : ℕ) := stripeWays n (min n (i+s)) i
def upto (n s : ℕ) : ℕ → ℕ
  | 0 => bare n
  | k+1 => upto n s k + extra n s (k+1)
def bound (n s : ℕ) := upto n s (n/2)

lemma upto_sum (n s k : ℕ) : upto n s k =
    ∑ i ∈ Finset.range (k+1), if i = 0 then bare n else extra n s i := by
  induction k with
  | zero => simp [upto]
  | succ k ih => rw [upto,Finset.sum_range_succ,ih,if_neg (by omega)]

theorem strong_count (C : Finset (ℕ → ℕ)) (hg : ∀ f ∈ C, Strong n s f) :
    (C.image (window 1 n)).card ≤ bound n s := by
  rw [bound,upto_sum]
  apply image_by C _ (earliest n)
  · intro f _
    rw [Finset.mem_range]
    by_cases h : (hits n f).Nonempty
    · have := earliest_spec h
      omega
    · simp [earliest,Set.not_nonempty_iff_eq_empty.mp h]
  intro i _
  let D := C.filter fun f => earliest n f = i
  by_cases hi : i = 0
  · rw [if_pos hi]
    apply empty_left (s := s) D (fun f hf => hg _ (Finset.mem_filter.mp hf).1)
    intro f hf j hj ht hj1
    have := earliest_spec (n := n) (f := f) ⟨j,hj,ht,hj1⟩
    have he := (Finset.mem_filter.mp hf).2
    omega
  rw [if_neg hi]
  by_cases hd : D.Nonempty
  · have hne (f : ℕ → ℕ) (hf : f ∈ D) : (hits n f).Nonempty := by
      by_contra hn
      have he := (Finset.mem_filter.mp hf).2
      simp [earliest,Set.not_nonempty_iff_eq_empty.mp hn] at he
      omega
    obtain ⟨f,hf⟩ := hd
    have := earliest_spec (hne f hf)
    exact stripe_count D (fun x hx => first_lines (hg _ (Finset.mem_filter.mp hx).1) (hne x hx)
      (Finset.mem_filter.mp hx).2) (by omega) (min_le_left _ _)
  · change (D.image _).card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hd]

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

lemma level_one (hs : S ∈ mult g m) (hx : x+m ≤ g) (hu : level g m S x = 1) :
    x+m ∈ S := by
  have hne : (res m x S).Nonempty := by
    by_contra he
    rw [level,if_neg he] at hu
    have h : 1 ≤ (g-x)/m := (Nat.le_div_iff_mul_le (mult_info hs).2.2.1).mpr (by omega)
    omega
  simpa only [hu,mul_one] using level_first (g := g) hne

lemma level_at_two (hs : S ∈ mult g m) (hx : x < m) (hu : x + m*2 ∈ S) :
    level g m S x ≤ 2 := by
  have hh : x + m*2 ∈ res m x S := ⟨hu,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]⟩
  rw [level,if_pos (show (res m x S).Nonempty from ⟨_,hh⟩)]
  have := Nat.sInf_le hh
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (mult_info hs).2.2.1]
  omega

def shift (s : ℕ) (f : ℕ → ℕ) (i : ℕ) := f (s+i)

lemma level_strong (hs : S ∈ mult g m) (hm : s+n < m)
    (he : s+s+n+1+m*2 = g) : Strong n s (shift s (level g m S)) := by
  have hvalid := level_valid (L := 2) (a := s+1) (u := n) hs (by omega) (by omega) (by omega)
  constructor
  · intro j hj hu
    have h1 := hvalid (s+j) (by omega) (by omega)
    have h2 := hvalid (s+(n+1-j)) (by omega) (by omega)
    rw [show s+1+(s+1)+n-1-(s+j) = s+(n+1-j) by omega] at h1
    exact tile_mem.mpr ⟨h1.1,h2.1,h1.2⟩
  intro i j hi hj hb hi1 hj1
  unfold shift at *
  have hu := level_one hs (by omega) hi1
  have hv := level_one hs (by omega) hj1
  have hr := (Finset.mem_filter.mp (mult_info hs).1).2.2 _ hu _ hv (by omega)
  rw [show s+i+m+(s+j+m) = s+(i+j+s)+m*2 by omega] at hr
  have := level_at_two (g := g) hs (by omega) hr
  omega

lemma window_strong (C : Finset (ℕ → ℕ)) (h : ∀ f ∈ C, Strong n s (shift s f)) :
    (C.image (window (s+1) n)).card ≤ bound n s := by
  let D := C.image (shift s)
  have hc : ∀ f ∈ D, Strong n s f := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact h _ hg
  have hh := strong_count D hc
  unfold D at hh
  rw [Finset.image_image] at hh
  refine le_trans (image_via C _ _ ?_) hh
  intro f _ g _ he
  funext j
  by_cases hj : s+1 ≤ j ∧ j < s+1+n
  · rw [window_in hj,window_in hj]
    have eq := congrFun he (j-s)
    have he' : 1 ≤ j-s ∧ j-s < 1+n := by omega
    simp only [Function.comp_apply,window_in he',shift,Nat.add_sub_of_le (by omega : s ≤ j)] at eq
    exact eq
  · rw [window_out hj,window_out hj]

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

def special (L s n : ℕ) := if L = 2 then min (bound n s) (blockNum L n) else blockNum L n

lemma special_le (L s n : ℕ) : special L s n ≤ blockNum L n := by
  unfold special
  split
  · exact min_le_right _ _
  · exact le_rfl

def refined (g m : ℕ) :=
  special (g/m) 0 (g%m-1) * special (g/m-1) (g%m) (m-g%m-1)

theorem refined_aux (C : Finset (ℕ → ℕ))
    (hc : ∀ f ∈ C, ∃ S ∈ mult g m, f = level g m S)
    (hh : ∀ S ∈ mult g m, Valid L (s+1) n (level g m S))
    (hr : 0 < g%m → g%m < m → L = 2 → s+n < m ∧ s+s+n+1+m*2 = g) :
    (C.image (window (s+1) n)).card ≤ special L s n := by
  have hw : (C.image (window (s+1) n)).card ≤ blockNum L n := by
    apply window_count
    intro f hf
    obtain ⟨S,hS,rfl⟩ := hc f hf
    exact hh S hS
  unfold special
  split
  · rename_i h
    refine le_min (window_strong C ?_) hw
    intro f hf
    obtain ⟨S,hS,rfl⟩ := hc f hf
    obtain ⟨h1,h2,_⟩ := mult_params hS
    exact level_strong hS (hr h1 h2 h).1 (hr h1 h2 h).2
  · exact hw

theorem refined_mult (g m : ℕ) : (mult g m).card ≤ refined g m := by
  let C := (mult g m).image (level g m)
  have hc : ∀ f ∈ C, ∃ S ∈ mult g m, f = level g m S := by
    intro f hf
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨S,hs,rfl⟩
  have hu := refined_aux (L := g/m) (s := 0) (n := g%m-1) C hc
    (fun _ hs => valid_one hs) (by
      intro h1 h2 h
      have e := Nat.mod_add_div g m
      rw [h] at e
      omega)
  have hv := refined_aux (L := g/m-1) (s := g%m) (n := m-g%m-1) C hc
    (fun _ hs => valid_two hs) (by
      intro h1 h2 h
      have e := Nat.mod_add_div g m
      rw [show g/m = 3 by omega] at e
      omega)
  have hh : (mult g m).card ≤
      (C.image (window 1 (g%m-1)) ×ˢ C.image (window (g%m+1) (m-g%m-1))).card := by
    refine Finset.card_le_card_of_injOn (duo g m) ?_ (fun _ hs _ ht he =>
      Set.Subset.antisymm (duo_sub hs ht he) (duo_sub ht hs he.symm))
    intro S hs
    have hl := Finset.mem_image_of_mem (level g m) hs
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hl,Finset.mem_image_of_mem _ hl⟩
  rw [Finset.card_product] at hh
  exact le_trans hh (Nat.mul_le_mul hu hv)

def adjust (g m : ℕ) :=
  let w := g%m
  if w = 0 ∨ m < 2 then 0
  else if g/m = 2 ∧ w%2 = 1 ∧ w/2 ≤ 7 then
    2^(m-(w+1)) * shortVal (w/2)
  else refined g m

lemma adjust_mult (g m : ℕ) : (mult g m).card ≤ adjust g m := by
  dsimp only [adjust]
  split
  · rename_i h
    exact (num_le g m).trans (by rw [numStep,if_pos h])
  split
  · rename_i h
    have e := Nat.mod_add_div g m
    rw [h.1] at e
    have hh := exact_short (t := g%m/2) h.2.2
    rw [show g%m/2+g%m/2+1 = g%m by omega,
        show g%m/2+g%m/2+2 = g%m+1 by omega] at hh
    rw [← hh]
    exact exact_two (by omega) (Nat.mod_lt _ (by omega))
  · exact refined_mult g m

def subtotal (g : ℕ) : ℕ → ℕ
  | 0 => 2^(g-(g/2+1))
  | j+1 => subtotal g j + adjust g j

lemma subtotal_sum (g k : ℕ) : subtotal g k =
    2^(g-(g/2+1)) + ∑ m ∈ Finset.range k, adjust g m := by
  induction k with
  | zero => simp [subtotal]
  | succ k ih => rw [subtotal,ih,Finset.sum_range_succ,add_assoc]

lemma subtotal_ok (h : 1000 * subtotal g (g/2+1) ≤ rate g * 2^(g/2)) : UpperAt g := by
  unfold UpperAt
  rw [frobenius_split]
  rw [subtotal_sum] at h
  exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Finset.sum_le_sum fun m _ => adjust_mult g m) _)) h

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

def check (g : ℕ) : Bool := decide (1000 * subtotal g (g/2+1) ≤ rate g * 2^(g/2))
def batch (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => batch a k && check (a+k)

lemma use_batch (hc : batch a k = true) (h : a ≤ g) (h' : g < a+k) : UpperAt g := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [batch,Bool.and_eq_true] at hc
    by_cases he : g < a+k
    · exact ih hc.1 he
    rw [show g = a+k by omega]
    exact subtotal_ok (of_decide_eq_true hc.2)

set_option maxHeartbeats 300000000 in
lemma range_26 : batch 26 26 = true := by decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_52 : batch 52 7 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_59 : batch 59 7 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_66 : batch 66 4 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_70 : batch 70 4 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_74 : batch 74 4 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_78 : batch 78 4 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_82 : batch 82 3 = true := by decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_85 : batch 85 3 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_88 : batch 88 3 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_91 : batch 91 3 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_94 : batch 94 3 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_97 : batch 97 3 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_100 : batch 100 3 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_103 : batch 103 3 = true := by decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_106 : batch 106 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_108 : batch 108 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_110 : batch 110 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_112 : batch 112 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_114 : batch 114 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_116 : batch 116 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_118 : batch 118 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_120 : batch 120 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_122 : batch 122 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_124 : batch 124 2 = true := by decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_126 : batch 126 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_127 : batch 127 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_128 : batch 128 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_129 : batch 129 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_130 : batch 130 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_131 : batch 131 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_132 : batch 132 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_133 : batch 133 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_134 : batch 134 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_135 : batch 135 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_136 : batch 136 1 = true := by decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

def price (a : ℕ) := if a = 0 then 6 else if a = 1 then 2 else 8

def grows (V W : Row) :=
  3*W.a ≤ 20*V.a ∧ 3*W.b ≤ 20*V.b ∧ 3*W.c ≤ 20*V.c ∧ 3*W.d ≤ 20*V.d ∧
  3*W.e ≤ 20*V.e ∧ 3*W.f ≤ 20*V.f ∧ 3*W.g ≤ 20*V.g ∧ 3*W.h ≤ 20*V.h

lemma grows_next {V W : Row} (h : grows V W) : grows (nextRow V) (nextRow W) := by
  simp only [grows,nextRow] at *
  omega

lemma grows_row (hs : s ≤ 4) (hk : 3 ≤ k) : grows (row s k) (row s (k+1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    unfold grows
    interval_cases s <;> decide +kernel
  | succ k _ ih => exact grows_next ih

lemma ways_step (hs : s ≤ 4) (hk : 3 ≤ k) (ha : a ≤ 2) :
    3 * ways (k+1) s a ≤ 20 * ways k s a := by
  have h := grows_row hs hk
  unfold grows at h
  interval_cases a <;> simp [ways,mass,gate] <;> omega

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 2000000 in
lemma ways_two (hs : s ≤ 2) (ha : a ≤ 2) (hk : 1 ≤ k) :
    3^(k-1) * ways k s a ≤ price a * price s * 20^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => interval_cases s <;> interval_cases a <;> decide +kernel
  | succ k hk ih =>
    by_cases h : k < 3
    · have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl|rfl <;> interval_cases s <;> interval_cases a <;> decide +kernel
    · have he := ways_step (s := s) (by omega) (k := k) (by omega) ha
      rw [show k+1-1 = k-1+1 by omega,pow_succ,pow_succ]
      calc
        _ = 3^(k-1)*(3 * ways (k+1) s a) := by ring
        _ ≤ 3^(k-1)*(20 * ways k s a) := Nat.mul_le_mul_left _ he
        _ = 3^(k-1)*ways k s a * 20 := by ring
        _ ≤ price a * price s * 20^(k-1) * 20 := Nat.mul_le_mul_right _ ih
        _ = _ := by ring

set_option maxHeartbeats 2000000 in
lemma ways_one (hs : s ≤ 1) (ha : a ≤ 2) (k : ℕ) :
    3^k * ways k (3+s) a ≤ price a * 20^k * 2^s := by
  induction k with
  | zero => interval_cases s <;> interval_cases a <;> decide +kernel
  | succ k ih =>
    by_cases h : k < 3
    · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl|rfl|rfl <;> interval_cases s <;> interval_cases a <;> decide +kernel
    · have he := ways_step (s := 3+s) (by omega) (k := k) (by omega) ha
      rw [pow_succ,pow_succ]
      calc
        _ = 3^k*(3 * ways (k+1) (3+s) a) := by ring
        _ ≤ 3^k*(20 * ways k (3+s) a) := Nat.mul_le_mul_left _ he
        _ = 3^k*ways k (3+s) a * 20 := by ring
        _ ≤ price a * 20^k * 2^s * 20 := Nat.mul_le_mul_right _ ih
        _ = _ := by ring

def ratio : ℚ := 20/3
lemma ratio_pos : 0 < ratio := by norm_num [ratio]

lemma two_rate (hs : s ≤ 2) (ha : a ≤ 2) (hk : 1 ≤ k) :
    (ways k s a : ℚ) ≤ price a * price s * ratio^(k-1) := by
  rw [ratio,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast ways_two hs ha hk

lemma one_rate (hs : s ≤ 1) (ha : a ≤ 2) (k : ℕ) :
    (ways k (3+s) a : ℚ) ≤ price a * ratio^k * 2^s := by
  rw [ratio,div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast ways_one hs ha k

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

def scale (n : ℕ) : ℚ := ratio^(n/2) * 2^(n%2)

lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  have := ratio_pos
  positivity

lemma scale_add (x y : ℕ) : scale x * scale y ≤ scale (x+y) := by
  unfold scale
  rw [mul_mul_mul_comm,← pow_add,← pow_add]
  by_cases h : x%2+y%2 < 2
  · rw [show (x+y)/2 = x/2+y/2 by omega,show (x+y)%2 = x%2+y%2 by omega]
  · rw [show (x+y)/2 = x/2+y/2+1 by omega,show (x+y)%2 = 0 by omega,
      show x%2+y%2 = 2 by omega,pow_zero,mul_one,pow_succ ratio]
    have := ratio_pos
    apply mul_le_mul_of_nonneg_left
    · norm_num [ratio]
    · positivity

lemma scale_double (x : ℕ) : scale (x+x) = ratio^x := by
  rw [scale,show (x+x)/2 = x by omega,show (x+x)%2 = 0 by omega,pow_zero,mul_one]

lemma mode_le (a i : ℕ) : mode a i ≤ 2 := by unfold mode; split_ifs <;> omega

lemma mode_high (ha : i < a) : mode a i = 2 := by
  simp [mode,not_lt_of_ge ha.le,ne_of_gt ha]

lemma solo_rate (hl : 1 ≤ L) (ht : L = 1 → i < a) :
    (solo L (mode a i) : ℚ) * ratio ≤ price (mode a i) * scale L := by
  by_cases h : L < 2
  · have h1 : L = 1 := by omega
    rw [mode_high (ht h1),h1]
    norm_num [solo,price,scale,ratio]
  rw [solo,if_neg h]
  have hh := one_rate (show L%2 ≤ 1 by omega) (mode_le a i) (L/2-1)
  refine le_trans (mul_le_mul_of_nonneg_right hh ratio_pos.le) ?_
  have hp : ratio^(L/2) = ratio^(L/2-1) * ratio := by
    rw [← pow_succ,show L/2-1+1 = L/2 by omega]
  rw [scale,hp]
  exact le_of_eq (by ring)

lemma duo_rate (hl : 1 ≤ L) (ht : L = 1 → i < b) :
    (ways (L-1) (mode b i) (mode a i) : ℚ) * ratio^2 ≤
      price (mode a i) * price (mode b i) * ratio^L := by
  by_cases h : L = 1
  · rw [mode_high (ht h),h]
    have ha := mode_le a i
    generalize mode a i = z at *
    interval_cases z <;> norm_num [ratio,ways,row,tabulate,lastWays,gate,mass,price]
  have hh := two_rate (mode_le b i) (mode_le a i) (show 1 ≤ L-1 by omega)
  refine le_trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) ?_
  rw [mul_assoc,← pow_add,show L-1-1+2 = L by omega]

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

def rent (i : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | u+1, a => price (mode a i) * rent i u (a+1)

lemma rent_nonneg (i u a : ℕ) : 0 ≤ rent i u a := by
  induction u generalizing a with
  | zero => rw [rent];exact zero_le_one
  | succ u ih => rw [rent]; exact mul_nonneg (by positivity) (ih _)

lemma rent_cat (i u v a : ℕ) :
    rent i (u+v) a = rent i u a * rent i v (a+u) := by
  induction u generalizing a with
  | zero => simp [rent]
  | succ u ih =>
    rw [Nat.succ_add,rent,ih,rent,mul_assoc,show a+1+u = a+u.succ by omega]

lemma rent_two (i u a : ℕ) :
    rent i (u+2) a = (price (mode a i) : ℚ) * price (mode (a+u+1) i) * rent i u (a+1) := by
  rw [rent,rent_cat i u 1,show rent i 1 (a+1+u) = (price (mode (a+1+u) i) : ℚ)*1 by rfl,show a+1+u = a+u+1 by omega]
  ring

-- Charging each column at its first position gives a product bound independent of order.
lemma panel_rate (hi : i ≤ n/2) (hl : 1 ≤ L)
    (he : u ≠ 0 → a+a+u-1+(L-1)*d = n+1) :
    (panelWays i L u a : ℚ) * ratio^u ≤ rent i u a * scale (u*L) := by
  induction u using Nat.strong_induction_on generalizing a with
  | h u ih =>
    match u with
    | 0 => simp [panelWays,rent,scale]
    | 1 =>
      rw [panelWays,rent,rent,mul_one,pow_one,one_mul]
      apply solo_rate hl
      intro h
      have hh := he (by omega)
      rw [h,Nat.sub_self,Nat.zero_mul] at hh
      omega
    | u+2 =>
      have hh := he (by omega)
      have hp := duo_rate (i := i) (a := a) (b := a+u+1) hl (by
        intro h
        rw [h,Nat.sub_self,Nat.zero_mul] at hh
        omega)
      have ht := ih u (by omega) (a := a+1) (by intro;omega)
      rw [panelWays,Nat.cast_mul,pow_add,mul_comm (ratio^u),mul_mul_mul_comm,rent_two]
      have hr := ratio_pos
      refine le_trans (mul_le_mul hp ht (by positivity) (by positivity)) ?_
      rw [mul_mul_mul_comm (_ * _) (ratio^L) (rent i u (a+1)),← scale_double,
        Nat.add_mul,Nat.two_mul,Nat.add_comm (u*L)]
      apply mul_le_mul_of_nonneg_left (scale_add _ _)
      exact mul_nonneg (by positivity) (rent_nonneg _ _ _)

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

lemma stripe_rate (hi : i ≤ n/2) (hd : 1 ≤ d) (hn : d ≤ n) :
    (stripeWays n d i : ℚ) * ratio^d ≤ rent i d 1 * scale n := by
  have hm := Nat.mod_lt n hd
  have hv := Nat.mod_add_div n d
  have hq : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hn)
  have hmul : d ≤ n/d*d := by simpa using Nat.mul_le_mul_right d hq
  rw [Nat.mul_comm] at hv
  have hu := panel_rate (u := n%d) (a := 1) (d := d) (L := n/d+1) hi (by omega)
    (by intro;rw [Nat.add_sub_cancel];omega)
  have hl := panel_rate (u := d-n%d) (a := n%d+1) (d := d) (L := n/d) hi hq
    (by intro;rw [Nat.sub_mul,Nat.one_mul]; omega)
  have hp : ratio^d = ratio^(n%d) * ratio^(d-n%d) := by rw [← pow_add,Nat.add_sub_of_le hm.le]
  rw [stripeWays,Nat.cast_mul,hp,mul_mul_mul_comm]
  have hr := ratio_pos
  refine le_trans (mul_le_mul hu hl (by positivity)
    (mul_nonneg (rent_nonneg _ _ _) (scale_pos _).le)) ?_
  have ht : n%d * (n/d+1) + (d-n%d) * (n/d) = n := by
    rw [Nat.mul_succ,Nat.add_right_comm,← Nat.add_mul,Nat.add_sub_of_le hm.le,Nat.mul_comm]
    omega
  rw [mul_mul_mul_comm,show n%d+1 = 1+n%d by omega,← rent_cat,Nat.add_sub_of_le hm.le]
  have hh := scale_add (n%d * (n/d+1)) ((d-n%d)*(n/d))
  rw [ht] at hh
  exact mul_le_mul_of_nonneg_left hh (rent_nonneg _ _ _)

lemma rent_low (h : a+u ≤ i) : rent i u a = 6^u := by
  induction u generalizing a with
  | zero => simp [rent]
  | succ u ih =>
    rw [rent,ih (by omega),pow_succ']
    simp [mode,show a < i by omega,price]

lemma rent_high (h : i < a) (u : ℕ) : rent i u a = 8^u := by
  induction u generalizing a with
  | zero => simp [rent]
  | succ u ih =>
    rw [rent,ih (by omega),pow_succ',mode_high h]
    norm_num [price]

lemma rent_eq (h : i+1 ≤ d) : rent (i+1) d 1 = 6^i * (2*8^(d-(i+1))) := by
  have e : d = i+(d-(i+1)+1) := by omega
  conv_lhs => rw [e,rent_cat]
  rw [rent_low (by omega),rent]
  rw [rent_high (by omega),show 1+i = i+1 by omega]
  simp [mode,price]

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

lemma extra_rate (hi : i+1 ≤ n/2) (s : ℕ) :
    (extra n s (i+1) : ℚ) ≤ 3/10 * (9/10)^i * (6/5)^s * scale n := by
  let d := min n (i+1+s)
  have hd : i+1 ≤ d := by unfold d;omega
  have ht := stripe_rate (d := d) hi (by omega) (min_le_left _ _)
  rw [rent_eq hd] at ht
  have hr := ratio_pos
  have hh : 6^i * (2*8^(d-(i+1))) = 3/10*(9/10)^i*(6/5)^(d-(i+1))*ratio^d := by
    have he : ratio^d = ratio^i * ratio * ratio^(d-(i+1)) := by
      rw [← pow_succ,← pow_add,Nat.add_sub_of_le hd]
    rw [he,show (6:ℚ) = 9/10 * ratio by norm_num [ratio],
      show (8:ℚ) = 6/5 * ratio by norm_num [ratio],mul_pow,mul_pow]
    unfold ratio
    ring
  rw [hh] at ht
  apply le_of_mul_le_mul_right _ (pow_pos hr d)
  refine le_trans ht ?_
  rw [mul_right_comm _ (ratio^d)]
  have h1 : (6/5:ℚ)^(d-(i+1)) ≤ (6/5:ℚ)^s :=
    pow_le_pow_right₀ (by norm_num) (by unfold d;omega)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (scale_pos _).le)
      (by positivity)

lemma upto_rate (hk : k ≤ n/2) (s : ℕ) :
    (upto n s k : ℚ) ≤ bare n + (3-3*(9/10)^k)*(6/5)^s*scale n := by
  induction k with
  | zero => simp [upto]
  | succ k ih =>
    rw [upto,Nat.cast_add]
    refine le_trans (add_le_add (ih (by omega)) (extra_rate hk s)) ?_
    exact le_of_eq (by ring)

theorem bound_rate (n s : ℕ) : (bound n s : ℚ) ≤ 3*(6/5)^s*scale n := by
  have hh : (bare n : ℚ) = (9/10)^(n/2) * scale n := by
    rw [bare,scale]
    push_cast
    rw [← mul_assoc,← mul_pow,show (9/10:ℚ)*ratio = 6 by norm_num [ratio]]
  have h1 : 1 ≤ (6/5:ℚ)^s := one_le_pow₀ (by norm_num)
  have h2 : (bare n : ℚ) ≤ 3*(9/10)^(n/2)*(6/5)^s*scale n := by
    rw [hh]
    apply mul_le_mul_of_nonneg_right _ (scale_pos _).le
    have : 1 ≤ (3:ℚ)*(6/5)^s := by linarith
    rw [mul_comm 3,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) this
  refine le_trans (upto_rate (n := n) le_rfl s) ?_
  linarith

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_137 : batch 137 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_138 : batch 138 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_139 : batch 139 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_140 : batch 140 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_141 : batch 141 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_142 : batch 142 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_143 : batch 143 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_144 : batch 144 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_145 : batch 145 1 = true := by decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_146 : batch 146 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_147 : batch 147 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_148 : batch 148 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_149 : batch 149 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_150 : batch 150 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_151 : batch 151 1 = true := by decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_152 : batch 152 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_153 : batch 153 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_154 : batch 154 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_155 : batch 155 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_156 : batch 156 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_157 : batch 157 1 = true := by decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_158 : batch 158 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_159 : batch 159 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_160 : batch 160 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_161 : batch 161 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_162 : batch 162 1 = true := by decide +kernel

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

def initialPrice (e t : ℕ) :=
  if e = 0 ∧ t ≤ 7 then shortVal t else bound (t+t+e) 0

def headNumer (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 8 * (headNumer e k + initialPrice e k)

set_option maxHeartbeats 300000000 in
lemma head_cap (he : a ≤ 1) :
    100 * headNumer a 20 ≤ 677 * 8^20 * 2^a := by
  interval_cases a <;> decide +kernel

def quick (e t : ℕ) : ℚ := initialPrice e t / ((8:ℚ)^t*2^e)

def curve (e t : ℕ) : ℚ :=
  if t < 20 then quick e t else 3*(5/6)^t

lemma curve_nonneg (e t : ℕ) : 0 ≤ curve e t := by
  unfold curve quick
  split <;> positivity

lemma head_eq (e k : ℕ) :
    ∑ t ∈ Finset.range k, quick e t = (headNumer e k : ℚ) / (8^k*2^e) := by
  induction k with
  | zero => simp [headNumer]
  | succ k ih =>
    rw [headNumer,Finset.sum_range_succ,ih,quick,pow_succ]
    push_cast
    field_simp

lemma curve_head (he : a ≤ 1) :
    ∑ t ∈ Finset.range 20, curve a t ≤ 677/100 := by
  have h1 : ∑ t ∈ Finset.range 20, curve a t = ∑ t ∈ Finset.range 20, quick a t :=
    Finset.sum_congr rfl fun _ ht => if_pos (Finset.mem_range.mp ht)
  rw [h1,head_eq,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm,← mul_assoc]
  exact_mod_cast head_cap he

lemma seq_tail (n : ℕ) :
    ∑ t ∈ Finset.range n, 3*(5/6:ℚ)^(20+t) ≤ 48/100 := by
  have h : ∑ t ∈ Finset.range n, 3*(5/6:ℚ)^(20+t) =
      18*(5/6:ℚ)^20 - 18*(5/6:ℚ)^(20+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.add_succ,pow_succ _ (20+n)]
      ring
  rw [h]
  exact le_trans (sub_le_self _ (by positivity)) (by norm_num)

lemma curve_sum (he : a ≤ 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, curve a t ≤ 29/4 := by
  have h : ∑ t ∈ Finset.range n, curve a t ≤ ∑ t ∈ Finset.range (20+n), curve a t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun t _ _ => curve_nonneg _ _)
  rw [Finset.sum_range_add] at h
  have ht : ∑ t ∈ Finset.range n, curve a (20+t) ≤ 48/100 := by
    refine le_trans (Finset.sum_le_sum ?_) (seq_tail n)
    intro t _
    rw [curve,if_neg (by omega)]
  linarith [curve_head he]

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

lemma coeff_tail (t a : ℕ) (h : a ≤ 1) :
  (bound (t+t+a) 0 : ℚ) ≤ (3*(5/6)^t) * (8^t*2^a) := by
  have hu := bound_rate (t+t+a) 0
  rw [scale,show (t+t+a)/2 = t by omega,show (t+t+a)%2 = a by omega,
    show ratio = (5/6:ℚ)*8 by norm_num [ratio],mul_pow] at hu
  exact le_trans hu (le_of_eq (by ring))

lemma coeff_rate (he : a ≤ 1) (t : ℕ) :
    (initialPrice a t : ℚ) ≤ curve a t * (8^t*2^a) := by
  unfold curve
  split
  · rw [quick,div_mul_cancel₀ _ (by positivity)]
  · rename_i h
    rw [initialPrice,if_neg (by omega)]
    exact coeff_tail t a he

lemma block_one (u : ℕ) : blockNum 1 u = 2^u := by
  rw [blockNum,show pairNum 1 = 2^2 by decide,show singleNum 1 = 2 by decide,← pow_mul,
    ← pow_add,show 2*(u/2)+u%2 = u by omega]

lemma two_mult (hq : g/m = 2) (hr : 0 < g%m) (he : g%m = t+t+a+1)
    (_ha : a ≤ 1) :
    (mult g m).card ≤ initialPrice a t * 2^(m-(g%m+1)) := by
  have hm : 0 < m := by by_contra! h;rw [show m = 0 by omega,Nat.div_zero] at hq;omega
  have hd := Nat.mod_lt g hm
  by_cases h : a = 0 ∧ t ≤ 7
  · rw [initialPrice,if_pos h,mul_comm]
    have h' := exact_short h.2
    have hh := Nat.mod_add_div g m
    rw [hq] at hh
    rw [show t+t+1 = g%m by omega,show t+t+2 = g%m+1 by omega] at h'
    rw [← h']
    exact exact_two (by omega) hd
  rw [initialPrice,if_neg h]
  have h' := refined_mult g m
  rw [refined,hq,show 2-1 = (1:ℕ) by rfl,special,if_pos rfl,special,
    if_neg (by decide : ¬(1:ℕ) = 2),block_one,show g%m-1 = t+t+a by omega,
    show m-g%m-1 = m-(g%m+1) by omega] at h'
  exact le_trans h' (Nat.mul_le_mul_right _ (min_le_left _ _))

def units (g m : ℕ) : ℚ := (mult g m).card / (2:ℚ)^(g/2)

lemma units_two (hq : g/m = 2) (hr : 0 < g%m) (he : g%m = t+t+a+1)
    (ha : a ≤ 1) :
    units g m ≤ curve a t / (4*2^a) := by
  have hm : 0 < m := by by_contra! h;rw [show m = 0 by omega,Nat.div_zero] at hq;omega
  have hd := Nat.mod_lt g hm
  have hh := Nat.mod_add_div g m
  rw [hq] at hh
  have hp : (2:ℚ)^(g/2) = (8^t*2^a) * 2^(m-(g%m+1)) * (4*2^a) := by
    rw [show (8:ℚ) = 2^3 by norm_num,show (4:ℚ) = 2^2 by norm_num,← pow_mul,
      ← pow_add,← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  have h0 : ((mult g m).card : ℚ) ≤ initialPrice a t * (2:ℚ)^(m-(g%m+1)) := by
    exact_mod_cast two_mult hq hr he ha
  rw [units,div_le_div_iff₀ (by positivity) (by positivity),hp]
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans h0
    (mul_le_mul_of_nonneg_right (coeff_rate ha t) (by positivity))) (by positivity)) ?_
  exact le_of_eq (by ring)

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

lemma pair_double (L : ℕ) : 2*pairNum L = L*L+5*L+2 := by
  unfold pairNum
  rcases Nat.even_or_odd L with ⟨x,rfl⟩|⟨x,rfl⟩ <;> ring_nf <;> omega

lemma pair_dominates (L : ℕ) : singleNum L ^ 2 ≤ pairNum L := by
  have h := pair_double L
  rcases Nat.even_or_odd L with ⟨x,hx⟩|⟨x,hx⟩
  · rw [show singleNum L = x+1 by unfold singleNum;omega]
    rw [hx] at h ⊢
    nlinarith
  · rw [show singleNum L = x+2 by unfold singleNum;omega]
    rw [hx] at h ⊢
    nlinarith

lemma block_square (L n : ℕ) : blockNum L n ^ 2 ≤ pairNum L ^ n := by
  rw [blockNum,mul_pow,← pow_mul,pow_right_comm (singleNum L)]
  have h := Nat.pow_le_pow_left (pair_dominates L) (n%2)
  refine le_trans (Nat.mul_le_mul_left _ h) ?_
  rw [← pow_add,show n/2*2+n%2 = n by omega]

lemma pair_step (h : 3 ≤ L) : 2*pairNum (L+1) ≤ 3*pairNum L := by
  have h1 := pair_double L
  have h2 := pair_double (L+1)
  nlinarith

lemma pair_four (h : 3 ≤ L) : pairNum L ^ 4 ≤ 13^(L+1) := by
  induction L, h using Nat.le_induction with
  | base => decide
  | succ L h ih =>
    have hx := Nat.pow_le_pow_left (pair_step h) 4
    rw [mul_pow,mul_pow] at hx
    rw [pow_succ 13 (L+1)]
    norm_num at hx
    omega

lemma block_eight (h : 3 ≤ L) (n : ℕ) : blockNum L n ^ 8 ≤ 13^((L+1)*n) := by
  have h1 := Nat.pow_le_pow_left (block_square L n) 4
  have h2 := Nat.pow_le_pow_left (pair_four h) n
  rw [← pow_mul,pow_right_comm (pairNum L)] at h1
  rw [← pow_mul 13] at h2
  exact h1.trans h2

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

def alpha : ℚ := 451/500
def cap3 (r : ℕ) : ℚ := 7/50 * alpha^r

lemma price_three (hm : r < m) (hr : 0 < r) (he : g = m*3+r) :
    (↑(blockNum 3 (r-1) * blockNum 2 (m-r-1) : ℕ) : ℚ) ≤ cap3 r * 2^(g/2) := by
  have ha := Nat.mul_le_mul (block_square 3 (r-1)) (block_square 2 (m-r-1))
  rw [← mul_pow,show pairNum 3 = 13 by decide,show pairNum 2 = 8 by decide] at ha
  have hb : (blockNum 3 (r-1) * blockNum 2 (m-r-1))^2 * (104*16^r) ≤
      13^r * 2 * (2^(g/2))^2 := by
    apply le_trans (Nat.mul_le_mul_right _ ha)
    have e1 : 13^(r-1) * 13 = (13:ℕ)^r := by rw [← pow_succ,Nat.sub_add_cancel hr]
    have e2 : 8^(m-r-1) * 8 = (8:ℕ)^(m-r) := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    calc
      _ = 13^(r-1)*13 * (8^(m-r-1)*8 * 16^r) := by ring
      _ = 13^r * 2^(3*(m-r)+4*r) := by
        rw [e1,e2,show (8:ℕ) = 2^3 by decide,show (16:ℕ) = 2^4 by decide,
          ← pow_mul,← pow_mul,pow_add]
      _ ≤ _ := by
        rw [mul_assoc,← pow_mul,← pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  let P : ℚ := ↑(blockNum 3 (r-1) * blockNum 2 (m-r-1) : ℕ)
  have hc : P^2 * (104*16^r) ≤ 13^r * 2 * ((2:ℚ)^(g/2))^2 := by
    unfold P
    exact_mod_cast hb
  have hl : (13:ℚ)^r * 2 ≤ (cap3 r)^2 * (104*16^r) := by
    have h1 := pow_le_pow_left₀ (show (0:ℚ) ≤ 13 by norm_num)
      (show (13:ℚ) ≤ alpha^2 * 16 by norm_num [alpha]) r
    have h2 := mul_le_mul h1 (show (2:ℚ) ≤ (7/50)^2*104 by norm_num)
      (by norm_num) (by unfold alpha; positivity)
    rw [mul_pow,pow_right_comm alpha] at h2
    refine le_trans h2 ?_
    unfold cap3
    exact le_of_eq (by ring)
  have hh : P^2 ≤ (cap3 r * 2^(g/2))^2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < 104*16^r by positivity)
    refine le_trans hc (le_trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) ?_)
    exact le_of_eq (by ring)
  exact le_of_sq_le_sq hh (by unfold cap3 alpha;positivity)

end
end GapOrder.Chains
namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

lemma third_special (h : r+16 ≤ n/2) :
    (special 2 r n : ℚ) ≤ (blockNum 2 n : ℚ) / 6 := by
  have hu : (special 2 r n : ℚ) ≤ (bound n r : ℚ) := by
    exact_mod_cast (show special 2 r n ≤ bound n r by rw [special,if_pos rfl];exact min_le_left _ _)
  have hx : (blockNum 2 n : ℚ) = 8^(n/2)*2^(n%2) := by
    rw [blockNum,show pairNum 2 = 8 by decide,show singleNum 2 = 2 by decide]
    push_cast
    rfl
  rw [hx]
  refine le_trans (le_trans hu (bound_rate n r)) ?_
  have hz : (5/6:ℚ)^(n/2) ≤ (5/6:ℚ)^(r+16) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have ht : (6/5:ℚ)^r * (5/6)^r = 1 := by
    rw [← mul_pow,show (6/5:ℚ)*(5/6) = 1 by norm_num,one_pow]
  have ha : 3*(6/5:ℚ)^r*(5/6)^(n/2) ≤ 1/6 := by
    refine le_trans (mul_le_mul_of_nonneg_left hz (by positivity)) ?_
    rw [pow_add,mul_assoc,← mul_assoc ((6/5:ℚ)^r),ht]
    norm_num
  rw [scale,show ratio = (5/6:ℚ)*8 by norm_num [ratio],mul_pow]
  convert mul_le_mul_of_nonneg_right ha (show (0:ℚ) ≤ 8^(n/2)*2^(n%2) by positivity) using 1 <;> ring

def third (u : ℕ) : ℚ := if u < 3 then 7/50/6 else cap3 (u*3+1)

lemma cap3_pos (r : ℕ) : 0 ≤ cap3 r := by unfold cap3 alpha; positivity

lemma third_nonneg (u : ℕ) : 0 ≤ third u := by
  unfold third
  split
  · norm_num
  · exact cap3_pos _

lemma units_three (hg : 192 ≤ g) (hq : g/m = 3) (hr : 0 < g%m) :
    units g m ≤ third ((g-1)/3-m) := by
  have hm : 0 < m := by by_contra! h;rw [show m = 0 by omega,Nat.div_zero] at hq;omega
  have hd := Nat.mod_lt g hm
  have hh := Nat.mod_add_div g m
  rw [hq] at hh
  have hp := price_three (g := g) hd hr (by omega)
  push_cast at hp
  have ha : (0:ℚ) ≤ alpha := by norm_num [alpha]
  have hb : alpha ≤ 1 := by norm_num [alpha]
  have hu := refined_mult g m
  rw [refined,hq,show 3-1 = (2:ℕ) by rfl] at hu
  have hw : ((mult g m).card : ℚ) ≤
      (blockNum 3 (g%m-1) : ℚ) * special 2 (g%m) (m-g%m-1) := by
    exact_mod_cast le_trans hu (Nat.mul_le_mul_right _ (special_le _ _ _))
  rw [units,div_le_iff₀ (by positivity),third]
  split
  · rename_i h
    have hc := third_special (r := g%m) (n := m-g%m-1) (by omega)
    have hr' : cap3 (g%m) ≤ 7/50 := by
      unfold cap3
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ ha hb)
    apply le_trans hw
    apply le_trans (mul_le_mul_of_nonneg_left hc (by positivity))
    linarith only [hp,mul_le_mul_of_nonneg_right hr' (show (0:ℚ) ≤ 2^(g/2) by positivity)]
  · have hc : (special 2 (g%m) (m-g%m-1) : ℚ) ≤ blockNum 2 (m-g%m-1) := by
      exact_mod_cast special_le _ _ _
    refine le_trans (le_trans hw (mul_le_mul_of_nonneg_left hc (by positivity))) (le_trans hp ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha hb (by omega)) (by norm_num)

lemma third_sum (n : ℕ) : ∑ t ∈ Finset.range n, third t ≤ 26/100 := by
  have hl : ∑ t ∈ Finset.range n, third t ≤ ∑ t ∈ Finset.range (3+n), third t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun t _ _ => third_nonneg t)
  rw [Finset.sum_range_add] at hl
  have ht : ∑ t ∈ Finset.range 3, third t = 7/100 := by
    norm_num [Finset.sum_range_succ,third]
  have hb : ∑ t ∈ Finset.range n, third (3+t) =
      (7/50*alpha^10-cap3 ((3+n)*3+1))/(1-alpha^3) := by
    clear hl
    induction n with
    | zero => simp [cap3]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,third,if_neg (by omega),cap3,cap3,
        show (3+n.succ)*3+1 = (3+n)*3+1+3 by omega,pow_add]
      have hn : 1-alpha^3 ≠ 0 := by norm_num [alpha]
      field_simp
      ring
  rw [ht,hb] at hl
  refine le_trans hl ?_
  have hd : (0:ℚ) < 1-alpha^3 := by norm_num [alpha]
  have hc := div_le_div_of_nonneg_right (sub_le_self (7/50*alpha^10) (cap3_pos ((3+n)*3+1))) hd.le
  exact le_trans (add_le_add_right hc _) (by norm_num [alpha])

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

lemma weight_sum (C : Finset ℕ) (u : ℕ) (F : ℕ → ℚ) (hf : ∀ t, 0 ≤ F t)
    (h : ∀ m ∈ C, m ≤ u ∧ units g m ≤ F (u-m)) :
    ∑ m ∈ C, units g m ≤ ∑ t ∈ Finset.range (u+1), F t := by
  let A := C.image (fun m => u-m)
  have ha : A ⊆ Finset.range (u+1) := by
    intro t ht
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range]
    omega
  have hi : Set.InjOn (fun m => u-m) (↑C : Set ℕ) := by
    intro x hx y hy he
    have := (h x hx).1
    have := (h y hy).1
    dsimp at he
    omega
  have hl := Finset.sum_le_sum_of_subset_of_nonneg ha (f := F) (fun t _ _ => hf t)
  unfold A at hl
  rw [Finset.sum_image hi] at hl
  exact le_trans (Finset.sum_le_sum (fun m hm => (h m hm).2)) hl

def among (g q : ℕ) :=
  (Finset.range (g/2+1)).filter fun m => 0 < g%m ∧ g/m = q

def deeper (g : ℕ) :=
  (Finset.range (g/2+1)).filter fun m => 0 < g%m ∧ 4 ≤ g/m

lemma sum_two (g : ℕ) :
    ∑ m ∈ among g 2, units g m ≤ (29/4) / (4 * 2^((g-1)%2)) := by
  let a := (g-1)%2
  have he : a ≤ 1 := by unfold a;omega
  let F := fun t => curve a t / (4 * 2^a)
  have hs : ∑ m ∈ among g 2, units g m ≤ ∑ t ∈ Finset.range ((g-1)/2+1), F t := by
    refine weight_sum _ _ _ (fun t => div_nonneg (curve_nonneg _ _) (by positivity)) ?_
    intro m hm
    obtain ⟨_,hr,hq⟩ := Finset.mem_filter.mp hm
    have hh := Nat.mod_add_div g m
    rw [hq] at hh
    exact ⟨by omega,units_two hq hr (by unfold a;omega) he⟩
  unfold F at hs
  rw [← Finset.sum_div] at hs
  exact le_trans hs (div_le_div_of_nonneg_right (curve_sum he _) (by positivity))

lemma sum_three (hg : 192 ≤ g) :
    ∑ m ∈ among g 3, units g m ≤ 26/100 := by
  refine le_trans (weight_sum _ ((g-1)/3) third third_nonneg ?_) (third_sum _)
  intro m hm
  obtain ⟨_,hr,hq⟩ := Finset.mem_filter.mp hm
  have hh := Nat.mod_add_div g m
  rw [hq] at hh
  exact ⟨by omega,units_three hg hq hr⟩

lemma sum_unite (g : ℕ) :
    ∑ m ∈ Finset.range (g/2+1), units g m ≤
      ∑ m ∈ among g 2, units g m + ∑ m ∈ among g 3, units g m + ∑ m ∈ deeper g, units g m := by
  unfold among deeper
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m hm
  rw [Finset.mem_range] at hm
  by_cases hx : g%m = 0 ∨ m < 2
  · have h0 := num_le g m
    rw [numStep,if_pos hx] at h0
    simp [units,Nat.eq_zero_of_le_zero h0]
  have hq : 2 ≤ g/m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by omega)
  have hr : 0 < g%m := by omega
  split_ifs <;> first | (exfalso;omega) | simp

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

-- In the range of quotient at least four, eighth powers avoid rounding roots.
lemma four_step (hg : 192 ≤ g) : (g+1+4)^8 * 13 ≤ (g+4)^8 * 16 := by
  have ha := Nat.pow_le_pow_left (show (g+1+4)*196 ≤ (g+4)*197 by omega) 8
  rw [mul_pow,mul_pow] at ha
  have hb : (197:ℕ)^8 * 13 ≤ 196^8 * 16 := by decide
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 196^8 by decide)
  calc
    _ = (g+1+4)^8 * 196^8 * 13 := by ring
    _ ≤ (g+4)^8 * 197^8 * 13 := Nat.mul_le_mul_right _ ha
    _ = (g+4)^8 * (197^8*13) := by ring
    _ ≤ (g+4)^8 * (196^8*16) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

lemma four_num (hg : 192 ≤ g) :
    100^8 * (g+4)^8 * 16 * 13^(g-9) ≤ 12^8 * 16^g := by
  induction g, hg using Nat.le_induction with
  | base => decide +kernel
  | succ g hg ih =>
    rw [show g.succ-9 = g-9+1 by omega,pow_succ 13,pow_succ 16]
    calc
      _ = (100^8 * 16 * 13^(g-9)) * ((g+1+4)^8*13) := by ring
      _ ≤ (100^8 * 16 * 13^(g-9)) * ((g+4)^8*16) := Nat.mul_le_mul_left _ (four_step hg)
      _ = 100^8 * (g+4)^8 * 16 * 13^(g-9) * 16 := by ring
      _ ≤ _ := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ ih

lemma four_eight (hq : 4 ≤ g/m) (hr : 0 < g%m) :
    (mult g m).card ^ 8 ≤ 13^(g-9) := by
  have hm : 0 < m := by by_contra! h;rw [show m = 0 by omega,Nat.div_zero] at hq;omega
  have hd := Nat.mod_lt g hm
  have hh := Nat.mod_add_div g m
  refine le_trans (Nat.pow_le_pow_left (paired_mult g m) 8) ?_
  rw [pairBound,mul_pow]
  have hl := block_eight (show 3 ≤ g/m by omega) (g%m-1)
  have hu := block_eight (show 3 ≤ g/m-1 by omega) (m-g%m-1)
  refine le_trans (Nat.mul_le_mul hl hu) ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 13)
  have h0 : g/m*(g%m-1) + g/m*(m-g%m-1) + 2*(g/m) = m*(g/m) := by
    rw [← Nat.mul_add,Nat.mul_comm 2,← Nat.mul_add,show g%m-1+(m-g%m-1)+2 = m by omega,Nat.mul_comm]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ g/m),Nat.add_mul,Nat.one_mul]
  omega

lemma four_mult (hg : 192 ≤ g) (hq : 4 ≤ g/m) (hr : 0 < g%m) :
    100 * (g/4+1) * (mult g m).card ≤ 3 * 2^(g/2) := by
  have he := four_eight hq hr
  have hp : (16:ℕ)^g ≤ 16 * (2^(g/2))^8 := by
    rw [show (16:ℕ) = 2^4 by decide,← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : (100*(g+4)*(mult g m).card)^8 ≤ (12*2^(g/2))^8 := by
    apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 16 by decide)
    rw [mul_pow,mul_pow,mul_pow]
    calc
      _ = 100^8 * (g+4)^8 * 16 * (mult g m).card^8 := by ring
      _ ≤ 100^8 * (g+4)^8 * 16 * 13^(g-9) := Nat.mul_le_mul_left _ he
      _ ≤ 12^8 * 16^g := four_num hg
      _ ≤ 12^8 * (16 * (2^(g/2))^8) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  have ht : 100*(g+4)*(mult g m).card ≤ 12*2^(g/2) :=
    le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity) hh
  have hc := Nat.mul_le_mul_right (mult g m).card (show (g/4+1)*4 ≤ g+4 by omega)
  rw [mul_assoc,mul_comm 4,← mul_assoc] at hc
  rw [mul_assoc] at ht ⊢
  omega

lemma units_four (hg : 192 ≤ g) (hq : 4 ≤ g/m) (hr : 0 < g%m) :
    units g m ≤ (3/100)/(↑(g/4+1 : ℕ) : ℚ) := by
  have h : (100:ℚ) * ↑(g/4+1 : ℕ) * (mult g m).card ≤ 3 * 2^(g/2) := by
    exact_mod_cast four_mult hg hq hr
  rw [units,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

lemma sum_four (hg : 192 ≤ g) :
    ∑ m ∈ deeper g, units g m ≤ 3/100 := by
  let F := fun _ : ℕ => (3/100 : ℚ)/(↑(g/4+1 : ℕ) : ℚ)
  have hs : ∑ m ∈ deeper g, units g m ≤ ∑ t ∈ Finset.range (g/4+1), F t := by
    refine weight_sum _ _ _ (fun _ => by unfold F;positivity) ?_
    intro m hm
    obtain ⟨_,hr,hq⟩ := Finset.mem_filter.mp hm
    have hh := Nat.mod_add_div g m
    have := Nat.mul_le_mul_left m hq
    exact ⟨by omega,units_four hg hq hr⟩
  unfold F at hs
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)] at hs
  exact hs

lemma norm_sum (hg : 192 ≤ g) :
    ∑ m ∈ Finset.range (g/2+1), units g m ≤
      (29/4)/(4*2^((g-1)%2)) + 26/100 + 3/100 :=
  le_trans (sum_unite g) (add_le_add (add_le_add (sum_two g) (sum_three hg)) (sum_four hg))

lemma high_ratio (hg : 192 ≤ g) :
    (2:ℚ)^(g-(g/2+1))/2^(g/2) + (29/4)/(4*2^((g-1)%2)) + 26/100 + 3/100 ≤ (rate g : ℚ)/1000 := by
  by_cases he : Even g
  · obtain ⟨k,hk⟩ := he
    have hp : (2:ℚ)^(g/2) = 2^(g-(g/2+1))*2 := by
      rw [← pow_succ,show g-(g/2+1)+1 = g/2 by omega]
    have ht : rate g = 1700 := by rw [rate,if_pos ⟨k,hk⟩,if_neg (by omega)]
    rw [hp,show (g-1)%2 = 1 by omega,ht]
    have hz : (2:ℚ)^(g-(g/2+1)) ≠ 0 := by positivity
    field_simp
    norm_num
  · have ho : g%2 ≠ 0 := by simpa only [Nat.even_iff] using he
    have ht : rate g = 3120 := by rw [rate,if_neg he]; split_ifs <;> omega
    rw [show g-(g/2+1) = g/2 by omega,div_self (by positivity),
      show (g-1)%2 = 0 by omega,ht]
    norm_num

theorem upper_large (hg : 192 ≤ g) : UpperAt g := by
  have hx : (((ends g).card : ℚ)+1)/2^(g/2) ≤ (rate g : ℚ)/1000 := by
    have h : ((ends g).card : ℚ)+1 =
        2^(g-(g/2+1)) + ∑ m ∈ Finset.range (g/2+1), ((mult g m).card : ℚ) := by
      exact_mod_cast frobenius_split g
    rw [h,add_div,Finset.sum_div]
    have h1 := norm_sum hg
    unfold units at h1
    linarith only [h1,high_ratio hg]
  rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm] at hx
  unfold UpperAt
  exact_mod_cast hx

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_163 : batch 163 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_164 : batch 164 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_165 : batch 165 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_166 : batch 166 1 = true := by decide +kernel

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_167 : batch 167 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_168 : batch 168 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_169 : batch 169 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_170 : batch 170 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_171 : batch 171 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_172 : batch 172 1 = true := by decide +kernel

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_173 : batch 173 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_174 : batch 174 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_175 : batch 175 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_176 : batch 176 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_177 : batch 177 1 = true := by decide +kernel

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_178 : batch 178 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_179 : batch 179 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_180 : batch 180 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_181 : batch 181 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_182 : batch 182 1 = true := by decide +kernel

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_183 : batch 183 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_184 : batch 184 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_185 : batch 185 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_186 : batch 186 1 = true := by decide +kernel

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

set_option maxHeartbeats 300000000 in
lemma range_187 : batch 187 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_188 : batch 188 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_189 : batch 189 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_190 : batch 190 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
lemma range_191 : batch 191 1 = true := by decide +kernel

end
end GapOrder.Chains

namespace GapOrder.Chains
open Turn Eval Apery Strips Certificate
open scoped Classical
noncomputable section
variable {g m n d a b i j k l r s t u v w x y L : ℕ} {f h : ℕ → ℕ} {S : Set ℕ}

def Covered (a k : ℕ) : Prop := ∀ g, a ≤ g → g < a+k → UpperAt g

lemma use_block (h : batch a k = true) : Covered a k :=
  fun _ hlo hhi => use_batch h hlo hhi

lemma combine_blocks (h1 : Covered a k) (h2 : Covered (a+k) l) : Covered a (k+l) := by
  intro g hlo hhi
  by_cases h : g < a+k
  · exact h1 g hlo h
  · exact h2 g (by omega) (by omega)

lemma chunk_26 : Covered 26 80 :=
  (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_26)
    (combine_blocks (use_block range_52) (use_block range_59)))
    (combine_blocks
    (combine_blocks (use_block range_66) (use_block range_70))
    (combine_blocks (use_block range_74) (use_block range_78))))
    (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_82) (use_block range_85))
    (combine_blocks (use_block range_88) (use_block range_91)))
    (combine_blocks
    (combine_blocks (use_block range_94) (use_block range_97))
    (combine_blocks (use_block range_100) (use_block range_103)))))

lemma chunk_106 : Covered 106 25 :=
  (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_106)
    (combine_blocks (use_block range_108) (use_block range_110)))
    (combine_blocks
    (combine_blocks (use_block range_112) (use_block range_114))
    (combine_blocks (use_block range_116) (use_block range_118))))
    (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_120) (use_block range_122))
    (combine_blocks (use_block range_124) (use_block range_126)))
    (combine_blocks
    (combine_blocks (use_block range_127) (use_block range_128))
    (combine_blocks (use_block range_129) (use_block range_130)))))

lemma chunk_131 : Covered 131 15 :=
  (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_131)
    (combine_blocks (use_block range_132) (use_block range_133)))
    (combine_blocks
    (combine_blocks (use_block range_134) (use_block range_135))
    (combine_blocks (use_block range_136) (use_block range_137))))
    (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_138) (use_block range_139))
    (combine_blocks (use_block range_140) (use_block range_141)))
    (combine_blocks
    (combine_blocks (use_block range_142) (use_block range_143))
    (combine_blocks (use_block range_144) (use_block range_145)))))

lemma chunk_146 : Covered 146 15 :=
  (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_146)
    (combine_blocks (use_block range_147) (use_block range_148)))
    (combine_blocks
    (combine_blocks (use_block range_149) (use_block range_150))
    (combine_blocks (use_block range_151) (use_block range_152))))
    (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_153) (use_block range_154))
    (combine_blocks (use_block range_155) (use_block range_156)))
    (combine_blocks
    (combine_blocks (use_block range_157) (use_block range_158))
    (combine_blocks (use_block range_159) (use_block range_160)))))

lemma chunk_161 : Covered 161 15 :=
  (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_161)
    (combine_blocks (use_block range_162) (use_block range_163)))
    (combine_blocks
    (combine_blocks (use_block range_164) (use_block range_165))
    (combine_blocks (use_block range_166) (use_block range_167))))
    (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_168) (use_block range_169))
    (combine_blocks (use_block range_170) (use_block range_171)))
    (combine_blocks
    (combine_blocks (use_block range_172) (use_block range_173))
    (combine_blocks (use_block range_174) (use_block range_175)))))

lemma chunk_176 : Covered 176 15 :=
  (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_176)
    (combine_blocks (use_block range_177) (use_block range_178)))
    (combine_blocks
    (combine_blocks (use_block range_179) (use_block range_180))
    (combine_blocks (use_block range_181) (use_block range_182))))
    (combine_blocks
    (combine_blocks
    (combine_blocks (use_block range_183) (use_block range_184))
    (combine_blocks (use_block range_185) (use_block range_186)))
    (combine_blocks
    (combine_blocks (use_block range_187) (use_block range_188))
    (combine_blocks (use_block range_189) (use_block range_190)))))

lemma chunk_191 : Covered 191 1 :=
  (use_block range_191)

lemma middle_checked : Covered 26 166 :=
  (combine_blocks (combine_blocks chunk_26 (combine_blocks chunk_106 chunk_131)) (combine_blocks (combine_blocks chunk_146 chunk_161) (combine_blocks chunk_176 chunk_191)))

theorem upper_all : ∀ g, 22 ≤ g → UpperAt g := by
  apply upper_input
  intro g hg hd h23 h25
  by_cases hs : g < 26
  · exfalso
    apply hd
    unfold directCase
    rw [Nat.even_iff]
    omega
  by_cases hb : g < 192
  · exact middle_checked g (by omega) (by omega)
  exact upper_large (by omega)

theorem solved : OMA.R_oeis_a343419_R2.H2 :=
  from_certificates upper_all lower_all

end
end GapOrder.Chains

theorem OMA.solution : OMA.R_oeis_a343419_R2.H2 := by
  exact GapOrder.Chains.solved
