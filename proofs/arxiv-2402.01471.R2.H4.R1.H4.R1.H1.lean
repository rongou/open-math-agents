import OMAReductions.R_arxiv_2402_01471_R2_H4_R1_H4_R1

namespace H4Basic

open OMA.S_arxiv_2402_01471
open OMA.R_arxiv_2402_01471_R2

def mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter,
    Prod.exists]
  aesop

def mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

def restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

-- Increasing-pair list implementation, with duplicate sums removed by toFinset.
def restricted_translate (A : Finset ℕ) (t : ℕ) :
    restrictedSumset (A.image (fun a => t + a)) =
      (restrictedSumset A).image (fun s => 2 * t + s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr
      ⟨x + y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    exact mem_restricted.mpr ⟨t + a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      t + b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

def translate_card (A : Finset ℕ) (t : ℕ) :
    (restrictedSumset (A.image (fun a => t + a))).card = (restrictedSumset A).card := by
  rw [restricted_translate, Finset.card_image_of_injective _ (add_right_injective _)]

def normalize_inverse (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).image (fun a => t + a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.add_sub_of_le (ht c hc)] using hc
  · intro ha
    exact ⟨a - t, ⟨a, ha, rfl⟩, by have := ht a ha; omega⟩

def normalize_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := ht a ha
  have := ht b hb
  omega

def normalize_sum_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (restrictedSumset (A.image (fun a => a - t))).card = (restrictedSumset A).card := by
  have h := translate_card (A.image (fun a => a - t)) t
  rw [normalize_inverse A t ht] at h
  exact h.symm

def reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

def reflect_twice (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).image (fun a => l - a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.sub_sub_self (hA c hc)] using hc
  · intro ha
    exact ⟨l - a, ⟨a, ha, rfl⟩, Nat.sub_sub_self (hA a ha)⟩

def restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    restrictedSumset (A.image (fun a => l - a)) =
      (restrictedSumset A).image (fun s => 2 * l - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxL := hA x hx
    have hyL := hA y hy
    exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    have haL := hA a ha
    have hbL := hA b hb
    exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩

def reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

def reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l-a)).gcd id = A.gcd id := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
    have haR : l-a ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hdl := Finset.gcd_dvd hlR (f := id)
    have hda := Finset.gcd_dvd haR (f := id)
    have hh := Nat.dvd_sub hdl hda
    simpa only [id_eq, Nat.sub_sub_self (hA a ha)] using hh
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.dvd_sub (Finset.gcd_dvd hl (f := id)) (Finset.gcd_dvd hb (f := id))

-- Lemma 2.
def restricted_insert (A : Finset ℕ) (t : ℕ) (ht : t ∉ A) :
    restrictedSumset (insert t A) = restrictedSumset A ∪ A.image (fun a => t+a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hs
    rcases Finset.mem_insert.mp ha with hat | haA
    · subst a
      have hbA := (Finset.mem_insert.mp hb).resolve_left hn.symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hbA,rfl⟩)
    · rcases Finset.mem_insert.mp hb with hbt | hbA
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,haA,by omega⟩)
      · exact Finset.mem_union_left _ (add_mem_restrictedSumset haA hbA hn)
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact restricted_mono (Finset.subset_insert _ _) hs
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      exact add_mem_restrictedSumset (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha)
        (fun he => ht (he ▸ ha))

def endpoint_union (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    restrictedSumset A = restrictedSumset (A.erase t) ∪
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)) := by
  have he := restricted_insert (A.erase t) t (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ht] at he
  rw [he]
  exact Finset.union_sdiff_self_eq_union.symm

def endpoint_count (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase t)).card +
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)).card := by
  rw [endpoint_union A t ht, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun s hs ht => (Finset.mem_sdiff.mp ht).2 hs)

def left_count (A : Finset ℕ) (h0 : 0 ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase 0)).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  simpa only [Nat.zero_add, Finset.image_id'] using endpoint_count A 0 h0

def normalized_left_count (A : Finset ℕ) (x : ℕ) (h0 : 0 ∈ A)
    (hx : ∀ a ∈ A.erase 0, x ≤ a) :
    (restrictedSumset A).card =
      (restrictedSumset ((A.erase 0).image (fun a => a-x))).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  rw [normalize_sum_card _ _ hx]
  exact left_count A h0

def pair_lower (P : Finset ℕ) (x y : ℕ) (hmin : ∀ a ∈ P, x ≤ a)
    (hnext : ∀ a ∈ P, a ≠ x → y ≤ a) {s : ℕ} (hs : s ∈ restrictedSumset P) :
    x+y ≤ s := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hxa := hmin a ha
  have hxb := hmin b hb
  have hyb := hnext b hb (by omega)
  omega

def two_left_exposed (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    ({x,y} : Finset ℕ) ⊆ A.erase 0 \ restrictedSumset (A.erase 0) := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hx⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hy⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega

def left_generated_iff (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (A.erase 0 \ restrictedSumset (A.erase 0)).card = 2 ↔
      ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0) := by
  have hsub := two_left_exposed A x y hx hy hx0 hxy hmin hnext
  have hp : ({x,y} : Finset ℕ).card = 2 := Finset.card_pair hxy.ne
  constructor
  · intro hc a ha ha0 hax hay
    have he : ({x,y} : Finset ℕ) = A.erase 0 \ restrictedSumset (A.erase 0) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hh
    have hm : a ∈ ({x,y} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨ha0,ha⟩,hh⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    tauto
  · intro hg
    have hrev : A.erase 0 \ restrictedSumset (A.erase 0) ⊆ ({x,y} : Finset ℕ) := by
      intro a ha
      obtain ⟨haP,hn⟩ := Finset.mem_sdiff.mp ha
      by_cases hax : a = x
      · simp [hax]
      by_cases hay : a = y
      · simp [hay]
      exact False.elim (hn (hg a (Finset.mem_of_mem_erase haP)
        (Finset.ne_of_mem_erase haP) hax hay))
    rw [Finset.Subset.antisymm hrev hsub, hp]

def left_gcd_bound (A : Finset ℕ) (x : ℕ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (_hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hg : A.gcd id = 1)
    (hd : 1 < ((A.erase 0).image (fun a => a-x)).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let P := A.erase 0
  let d := (P.image (fun a => a-x)).gcd id
  have hdx (a : ℕ) (ha : a ∈ P) : d ∣ a-x :=
    Finset.gcd_dvd (Finset.mem_image.mpr ⟨a,ha,rfl⟩) (f := id)
  have hnd : ¬ d ∣ x := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · have haP : a ∈ P := Finset.mem_erase.mpr ⟨ha0,ha⟩
        have hh := Nat.dvd_add h (hdx a haP)
        have hm := hmin a haP
        simpa only [id_eq, Nat.add_sub_of_le hm] using hh)
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hmod (a : ℕ) (ha : a ∈ P) : a % d = x % d := by
    have he : a = x+(a-x) := by have := hmin a ha; omega
    conv_lhs => rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdx a ha)]
    simp
  have hdis : Disjoint (restrictedSumset P) P := by
    apply Finset.disjoint_left.mpr
    intro s hs hp
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    have hh : (x+x) % d = x % d := by
      calc
        (x+x)%d = (a+b)%d := by rw [Nat.add_mod x x d, Nat.add_mod a b d, hmod a ha, hmod b hb]
        _ = x%d := by rw [he]; exact hmod s hp
    have hzero : x % d = 0 := by
      have hxlt : x % d < d := Nat.mod_lt x (by change 1 < d at hd; omega)
      rw [Nat.add_mod] at hh
      by_cases hr : d ≤ x%d+x%d
      · rw [Nat.mod_eq_sub_mod hr, Nat.mod_eq_of_lt (by omega)] at hh
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hh
        omega
    exact hnd (Nat.dvd_of_mod_eq_zero hzero)
  have hc : P.card = A.card-1 := Finset.card_erase_of_mem h0
  have hu : restrictedSumset A = restrictedSumset P ∪ P := by
    have he := restricted_insert P 0 (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h0] at he
    simpa only [Nat.zero_add, Finset.image_id'] using he
  have hb := two_mul_card_sub_three_le P (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis]
  omega

def reflection_h3 (hH3 : H3) (A : Finset ℕ) (l x : ℕ)
    (hk : 8 ≤ A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hlarge : 2*A.card ≤ l+2)
    (hmin : ∀ a ∈ A, a ≠ 0 → x ≤ a) (hsmall : l-x+5 ≤ 2*A.card) :
    3*A.card-7 ≤ (restrictedSumset A).card := by
  have hc := reflect_card A l hA
  have h0R : 0 ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨l,hl,by omega⟩
  have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
  have hgR : (A.image (fun a => l-a)).gcd id = 1 := by rw [reflect_gcd A l h0 hl hA,hg]
  have hh := hH3 (A.image (fun a => l-a)) l (by omega) h0R hlR
    (by intro a ha; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha; omega) hgR (by omega)
    (by
      intro a ha hne
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb0 : b ≠ 0 := by intro he; subst b; simp at hne
      have := hmin b hb hb0
      omega)
  rw [reflect_sum_card A l hA,hc] at hh
  exact hh

-- Lemma 6. Positivity makes every generating pair strictly earlier.
def generated_pair_earlier (A : Finset ℕ) {s : ℕ}
    (hs : s ∈ restrictedSumset (A.erase 0)) :
    ∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ a < b ∧ b < s ∧ a+b=s := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hs
  have ha0 := Finset.ne_of_mem_erase ha
  exact ⟨a,Finset.mem_of_mem_erase ha,b,Finset.mem_of_mem_erase hb,by omega,hab,by omega,he⟩

def generated_third (A : Finset ℕ) (x y z : ℕ) (_hx : 0 < x) (hxy : x < y)
    (hz : z ∈ restrictedSumset (A.erase 0))
    (hprefix : ∀ a ∈ A, 0 < a → a < z → a=x ∨ a=y) : z=x+y := by
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A hz
  have ha' := hprefix a ha ha0 (by omega)
  have hb' := hprefix b hb (by omega) hbz
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> omega

def generated_fourth (A : Finset ℕ) (x y z : ℕ) (hx : 0 < x) (hxy : x < y)
    (hz : z ∈ restrictedSumset (A.erase 0)) (hzlarge : x+y < z)
    (hprefix : ∀ a ∈ A, 0 < a → a < z → a=x ∨ a=y ∨ a=x+y) :
    z=2*x+y ∨ z=x+2*y := by
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A hz
  have ha' := hprefix a ha ha0 (by omega)
  have hb' := hprefix b hb (by omega) hbz
  rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;> omega

def generated_coefficients (A : Finset ℕ) (x y : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A, ∃ u v : ℕ, a=u*x+v*y := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases h0 : a=0
    · exact ⟨0,0,by omega⟩
    by_cases hx : a=x
    · exact ⟨1,0,by omega⟩
    by_cases hy : a=y
    · exact ⟨0,1,by omega⟩
    obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a ha h0 hx hy)
    obtain ⟨u,v,huv⟩ := ih b (by omega) hb
    obtain ⟨w,z,hwz⟩ := ih c hca hc
    exact ⟨u+w,v+z,by rw [← he,huv,hwz]; ring⟩

def generated_prefix (A : Finset ℕ) (x y t : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A.filter (fun a => a ≤ t), a ≠ 0 → a ≠ x → a ≠ y →
      a ∈ restrictedSumset ((A.filter (fun a => a ≤ t)).erase 0) := by
  intro a ha ha0 hax hay
  obtain ⟨haA,hat⟩ := Finset.mem_filter.mp ha
  obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a haA ha0 hax hay)
  exact mem_restricted.mpr ⟨b,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hb,by omega⟩⟩,
    c,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hc,by omega⟩⟩,by omega,he⟩

def generated_gcd (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    A.gcd id = Nat.gcd x y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Finset.gcd_dvd hx (f := id)) (Finset.gcd_dvd hy (f := id))
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨u,v,he⟩ := generated_coefficients A x y hgen a ha
    change Nat.gcd x y ∣ a
    rw [he]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) u)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) v)

def generated_prefix_gcd (A : Finset ℕ) (x y t : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hxt : x ≤ t) (hyt : y ≤ t)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    (A.filter (fun a => a ≤ t)).gcd id = A.gcd id := by
  rw [generated_gcd A x y hx hy hgen]
  exact generated_gcd _ x y (Finset.mem_filter.mpr ⟨hx,hxt⟩)
    (Finset.mem_filter.mpr ⟨hy,hyt⟩) (generated_prefix A x y t hgen)

def generated_deletion_gcd (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (hy : y ∈ A) (hthird : x+y ∈ A) (hseed : Nat.gcd x y = 1) :
    ((A.erase 0).image (fun a => a-x)).gcd id = 1 := by
  apply Nat.eq_one_of_dvd_one
  let d := ((A.erase 0).image (fun a => a-x)).gcd id
  have hdy : d ∣ y := by
    have hm : x+y-x ∈ (A.erase 0).image (fun a => a-x) :=
      Finset.mem_image.mpr ⟨x+y,Finset.mem_erase.mpr ⟨by omega,hthird⟩,rfl⟩
    simpa using (Finset.gcd_dvd hm (f := id))
  have hdiff : d ∣ y-x := Finset.gcd_dvd
    (Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨by omega,hy⟩,rfl⟩) (f := id)
  have hdx : d ∣ x := by
    have hh := Nat.dvd_sub hdy hdiff
    simpa [Nat.sub_sub_self (Nat.le_of_lt hxy)] using hh
  have hh := Nat.dvd_gcd hdx hdy
  rwa [hseed] at hh

def sorted_reflection (a : ℕ → ℕ) (k l : ℕ) :
    ((Finset.range k).image a).image (fun x => l-x) =
      (Finset.range k).image (fun i => l-a (k-1-i)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    have hi := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨k-1-i,Finset.mem_range.mpr (by omega),?_⟩
    have he : k-1-(k-1-i)=i := by omega
    rw [he]
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨a (k-1-i),Finset.mem_image.mpr
      ⟨k-1-i,Finset.mem_range.mpr (by omega),rfl⟩,rfl⟩

def sorted_reflection_strict (a : ℕ → ℕ) (k l : ℕ)
    (ha : ∀ i j, i < j → j < k → a i < a j) (hb : ∀ i, i < k → a i ≤ l) :
    ∀ i j, i < j → j < k → l-a (k-1-i) < l-a (k-1-j) := by
  intro i j hij hj
  have hh := ha (k-1-j) (k-1-i) (by omega) (by omega)
  have hh' := hb (k-1-i) (by omega)
  omega

def second_deletion_identity (A : Finset ℕ) (x y : ℕ) (hxy : x ≤ y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (((A.erase 0).image (fun a => a-x)).erase 0).image (fun b => b-(y-x)) =
      ((A.erase 0).erase x).image (fun a => a-y) := by
  ext s
  constructor
  · intro hs
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    have hb0 := Finset.ne_of_mem_erase hb
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb)
    have hax := hmin a ha
    have han : a ≠ x := by omega
    have hay := hnext a ha han
    exact Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨han,ha⟩,by omega⟩
  · intro hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    have han := Finset.ne_of_mem_erase ha
    have haP := Finset.mem_of_mem_erase ha
    have hax := hmin a haP
    have hay := hnext a haP han
    exact Finset.mem_image.mpr ⟨a-x,Finset.mem_erase.mpr
      ⟨by omega,Finset.mem_image.mpr ⟨a,haP,rfl⟩⟩,by omega⟩

end H4Basic

namespace H4Families

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

def progression_injective (x y : ℕ) (hy : 0 < y) :
    Function.Injective (fun i : ℕ => x+i*y) := by
  intro i j he
  dsimp at he
  exact Nat.eq_of_mul_eq_mul_right hy (by omega)

def progression_residue (x y i : ℕ) : (x+i*y)%y=x%y := by
  simp [Nat.add_mod]

def distinct_index_sum (m t : ℕ) (ht : 1 ≤ t) (htm : t+1 ≤ 2*m) :
    ∃ i ≤ m, ∃ j ≤ m, i ≠ j ∧ i+j=t := by
  by_cases h : t ≤ m
  · exact ⟨0,by omega,t,h,by omega,by omega⟩
  · exact ⟨t-m,by omega,m,by omega,by omega,by omega⟩

def restricted_progression (m x y : ℕ) (hy : 0 < y) :
    restrictedSumset ((Finset.range (m+1)).image (fun i => x+i*y)) =
      (Finset.Icc 1 (2*m-1)).image (fun t => 2*x+t*y) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,he⟩ := mem_restricted.mp hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    have hij : i ≠ j := fun hh => hn (congrArg (fun t => x+t*y) hh)
    exact Finset.mem_image.mpr ⟨i+j,Finset.mem_Icc.mpr (by omega),by nlinarith [he]⟩
  · intro hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ht1,htm⟩ := Finset.mem_Icc.mp ht
    obtain ⟨i,hi,j,hj,hij,he⟩ := distinct_index_sum m t ht1 (by omega)
    exact mem_restricted.mpr
      ⟨x+i*y,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,
       x+j*y,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,
       fun hh => hij (progression_injective x y hy hh),by nlinarith [he]⟩

def progression_step_union (m x y : ℕ) :
    (Finset.range (m+1)).image (fun i => x+i*y) ∪
      ((Finset.range (m+1)).image (fun i => x+i*y)).image (fun a => y+a) =
      (Finset.range (m+2)).image (fun i => x+i*y) := by
  ext s
  constructor
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),rfl⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),by ring⟩
  · intro hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    have hi := Finset.mem_range.mp hi
    by_cases h : i ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
    · have he : i=m+1 := by omega
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨x+m*y,Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
      rw [he]
      ring

def restricted_two_insert (P : Finset ℕ) (x y : ℕ)
    (hx : x ∉ P) (hy : y ∉ P) (hxy : x ≠ y) :
    restrictedSumset (insert x (insert y P)) =
      (restrictedSumset P ∪ P.image (fun a => x+a)) ∪
      (P.image (fun a => y+a) ∪ {x+y}) := by
  rw [restricted_insert _ x (by simp [hx,hxy]),restricted_insert _ y hy,Finset.image_insert]
  ext s
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

-- Lemma 7, parameterized by the last progression index m=k-3.
def family_one (m x y : ℕ) (hm : 2 ≤ m) (hx : 0 < x) (hxy : x < y) :
    (insert 0 (insert y ((Finset.range (m+1)).image (fun i => x+i*y)))).card=m+3 ∧
    (restrictedSumset (insert 0 (insert y
      ((Finset.range (m+1)).image (fun i => x+i*y))))).card=3*m+2 := by
  let P := (Finset.range (m+1)).image (fun i => x+i*y)
  let T := (Finset.range (m+2)).image (fun i => x+i*y)
  let U := (Finset.Icc 1 (2*m-1)).image (fun i => 2*x+i*y)
  have hy : 0 < y := by omega
  have h0P : 0 ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    omega
  have hyP : y ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    have he' := congrArg (fun a => a%y) he
    rw [progression_residue, Nat.mod_self, Nat.mod_eq_of_lt hxy] at he'
    omega
  have hPcard : P.card=m+1 := by
    rw [Finset.card_image_of_injective _ (progression_injective x y hy),Finset.card_range]
  constructor
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,not_or]; exact ⟨by omega,h0P⟩),Finset.card_insert_of_notMem hyP,hPcard]
  · have hset : restrictedSumset (insert 0 (insert y P)) = (T ∪ U) ∪ {y} := by
      rw [restricted_two_insert P 0 y h0P hyP (by omega), restricted_progression m x y hy]
      have he := progression_step_union m x y
      change P ∪ P.image (fun a => y+a) = T at he
      simp only [Nat.zero_add,Finset.image_id']
      rw [← he]
      ext s
      simp only [Finset.mem_union,Finset.mem_singleton]
      tauto
    have hdTU : Disjoint T U := by
      apply Finset.disjoint_left.mpr
      intro s hs ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
      have he' := congrArg (fun a => a%y) he
      rw [progression_residue,progression_residue] at he'
      have hxmod := Nat.mod_eq_of_lt hxy
      rw [hxmod] at he'
      by_cases hh : 2*x < y
      · rw [Nat.mod_eq_of_lt hh] at he'; omega
      · have hle : y ≤ 2*x := by omega
        rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt (by omega)] at he'
        omega
    have hyT : y ∉ T := by
      intro hh
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
      have he' := congrArg (fun a => a%y) he
      rw [progression_residue,Nat.mod_self,Nat.mod_eq_of_lt hxy] at he'
      omega
    have hyU : y ∉ U := by
      intro hh
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
      have hi := (Finset.mem_Icc.mp hi).1
      nlinarith
    have hd : Disjoint (T ∪ U) {y} := by
      simp only [Finset.disjoint_singleton_right,Finset.mem_union]
      tauto
    change (restrictedSumset (insert 0 (insert y P))).card=3*m+2
    rw [hset,Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hdTU]
    have hT : T.card=m+2 := by
      rw [Finset.card_image_of_injective _ (progression_injective x y hy),Finset.card_range]
    have hU : U.card=2*m-1 := by
      rw [Finset.card_image_of_injective _ (progression_injective (2*x) y hy),Nat.card_Icc]
      omega
    rw [hT,hU,Finset.card_singleton]
    omega

def double_residue_ne (x y : ℕ) (hx : 0 < x) (hxy : x < y) : (2*x)%y ≠ x := by
  intro he
  by_cases hh : 2*x < y
  · rw [Nat.mod_eq_of_lt hh] at he
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : y ≤ 2*x),Nat.mod_eq_of_lt (by omega)] at he
    omega

def residue_representation (a x y : ℕ) (he : a%y=x) : a=x+(a/y)*y := by
  have hh := Nat.mod_add_div a y
  rw [he] at hh
  nlinarith

def regular_predecessor (A : Finset ℕ) (x y i : ℕ) (hx : 0 < x) (hxy : x < y)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x)
    (hi : x+(i+1)*y ∈ A) : x+i*y ∈ A := by
  have hy : 0 < y := by omega
  have hiy : x+(i+1)*y ≠ y := by nlinarith
  obtain ⟨a,ha,b,hb,ha0,hab,hbt,he⟩ := generated_pair_earlier A
    (hgen _ hi (by nlinarith) (by nlinarith) hiy)
  by_cases hay : a=y
  · have hb' : b=x+i*y := by nlinarith [he]
    exact hb' ▸ hb
  by_cases hby : b=y
  · have ha' : a=x+i*y := by nlinarith [he]
    exact ha' ▸ ha
  have ham := hregular a ha (by omega) hay
  have hbm := hregular b hb (by omega) hby
  have hh := congrArg (fun a => a%y) he
  rw [Nat.add_mod a b y,ham,hbm,progression_residue,Nat.mod_eq_of_lt hxy] at hh
  have hdouble : (2*x)%y=x := by
    have he : 2*x=x+x := by omega
    rwa [he]
  exact False.elim (double_residue_ne x y hx hxy hdouble)

def regular_family (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (h0 : 0 ∈ A) (hyA : y ∈ A) (hfourth : x+2*y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x) :
    ∃ m, 2 ≤ m ∧ A=insert 0 (insert y ((Finset.range (m+1)).image (fun i => x+i*y))) := by
  have hne : A.Nonempty := ⟨0,h0⟩
  let l := A.max' hne
  have hl : l ∈ A := Finset.max'_mem _ hne
  have hbound : ∀ a ∈ A, a ≤ l := fun a ha => Finset.le_max' _ a ha
  have hlarge := hbound (x+2*y) hfourth
  have hlreg := hregular l hl (by omega) (by omega)
  let m := l/y
  have hlrep : l=x+m*y := residue_representation l x y hlreg
  have hm : 2 ≤ m := by nlinarith
  have hdown : ∀ j, j ≤ m → x+(m-j)*y ∈ A := by
    intro j
    induction j with
    | zero => intro _; simpa using (hlrep ▸ hl)
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have he : m-j=(m-(j+1))+1 := by omega
      rw [he] at hh
      exact regular_predecessor A x y (m-(j+1)) hx hxy hgen hregular hh
  refine ⟨m,hm,?_⟩
  ext a
  constructor
  · intro ha
    by_cases ha0 : a=0
    · exact Finset.mem_insert.mpr (Or.inl ha0)
    by_cases hay : a=y
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hay))
    have har := residue_representation a x y (hregular a ha ha0 hay)
    have hal := hbound a ha
    have hi : a/y ≤ m := by nlinarith
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨a/y,Finset.mem_range.mpr (by omega),har.symm⟩))
  · intro ha
    rcases Finset.mem_insert.mp ha with ha0 | ha
    · simpa [ha0] using h0
    rcases Finset.mem_insert.mp ha with hay | ha
    · simpa [hay] using hyA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have hi := Finset.mem_range.mp hi
    have hh := hdown (m-i) (by omega)
    simpa only [Nat.sub_sub_self (by omega : i ≤ m)] using hh

def coprime_not_double (x y : ℕ) (hcop : Nat.gcd x y=1) (hne : x ≠ 1 ∨ y ≠ 2) : y ≠ 2*x := by
  intro he
  have hd : x ∣ Nat.gcd x y := Nat.dvd_gcd dvd_rfl (by rw [he]; exact dvd_mul_left x 2)
  rw [hcop] at hd
  have hx : x=1 := Nat.eq_one_of_dvd_one hd
  rcases hne with h | h <;> omega

-- Lemma 8, stated through the first five values of the normalized set.
def four_exposed_or_family (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (h0 : 0 ∈ A) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hg : A.gcd id=1) (hne : x ≠ 1 ∨ y ≠ 2) :
    (∃ m, 2 ≤ m ∧ A=insert 0 (insert y ((Finset.range (m+1)).image (fun i => x+i*y)))) ∨
    4 ≤ (((A.erase 0).image (fun a => a-x)).erase 0 \
      restrictedSumset (((A.erase 0).image (fun a => a-x)).erase 0)).card := by
  have hy : 0 < y := by omega
  have hcop : Nat.gcd x y=1 := by rw [← generated_gcd A x y hxA hyA hgen,hg]
  have hnd := coprime_not_double x y hcop hne
  by_cases hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x
  · exact Or.inl (regular_family A x y hx hxy h0 hyA hfourth hgen hregular)
  right
  push Not at hregular
  obtain ⟨w,hw,hw0,hwy,hwm⟩ := hregular
  let D := A.filter (fun a => a ≠ 0 ∧ a ≠ y ∧ a%y ≠ x)
  have hD : D.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw,hw0,hwy,hwm⟩⟩
  let z := D.min' hD
  have hzD : z ∈ D := Finset.min'_mem _ hD
  obtain ⟨hzA,hz0,hzy,hzm⟩ := Finset.mem_filter.mp hzD
  have hzx : z ≠ x := by intro he; exact hzm (by rw [he,Nat.mod_eq_of_lt hxy])
  have hreg (a : ℕ) (ha : a ∈ A) (haz : a < z) (ha0 : a ≠ 0) (hay : a ≠ y) : a%y=x := by
    by_contra hh
    have hd : a ∈ D := Finset.mem_filter.mpr ⟨ha,ha0,hay,hh⟩
    have hh := Finset.min'_le _ a hd
    change z ≤ a at hh
    omega
  have hzbig : x+2*y < z := by
    by_contra hn
    have hzle : z ≤ x+2*y := by omega
    by_cases he : z=x+2*y
    · exact hzm (by rw [he,progression_residue,Nat.mod_eq_of_lt hxy])
    · rcases hprefix z hzA (by omega) with hh | hh | hh | hh
      · exact hz0 hh
      · exact hzx hh
      · exact hzy hh
      · exact hzm (by rw [hh]; simpa using (progression_residue x y 1).trans (Nat.mod_eq_of_lt hxy))
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A (hgen z hzA hz0 hzx hzy)
  have hay : a ≠ y := by
    intro hh
    have hby : b ≠ y := by omega
    have hbm := hreg b hb hbz (by omega) hby
    have hzm' : z%y=x := by rw [← he,hh,Nat.add_mod,Nat.mod_self,hbm]; simp [Nat.mod_eq_of_lt hxy]
    exact hzm hzm'
  have hby : b ≠ y := by
    intro hh
    have ham := hreg a ha (by omega) (by omega) (by omega)
    have hzm' : z%y=x := by rw [← he,hh,Nat.add_mod,Nat.mod_self,ham]; simp [Nat.mod_eq_of_lt hxy]
    exact hzm hzm'
  have har := residue_representation a x y (hreg a ha (by omega) (by omega) hay)
  have hbr := residue_representation b x y (hreg b hb hbz (by omega) hby)
  have hzrep : z-x=x+(a/y+b/y)*y := by
    have hh : z=2*x+(a/y+b/y)*y := by nlinarith [he]
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hminA (c : ℕ) (hc : c ∈ A) (hc0 : c ≠ 0) : x ≤ c := by
    by_cases ht : c < x+2*y
    · rcases hprefix c hc ht with hh | hh | hh | hh <;> omega
    · omega
  have hBmem (c : ℕ) (hc : c ∈ A) (hc0 : c ≠ 0) : c-x ∈ B :=
    Finset.mem_image.mpr ⟨c,Finset.mem_erase.mpr ⟨hc0,hc⟩,rfl⟩
  have hpB : y-x ∈ B := hBmem y hyA (by omega)
  have hqB : y ∈ B := by simpa using hBmem (x+y) hthird (by omega)
  have hrB : 2*y ∈ B := by simpa using hBmem (x+2*y) hfourth (by omega)
  have hsB : z-x ∈ B := hBmem z hzA hz0
  have hBsmall (c : ℕ) (hc : c ∈ B.erase 0) (hct : c < 2*y) : c=y-x ∨ c=y := by
    have hc0 := Finset.ne_of_mem_erase hc
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hc)
    have hdA := Finset.mem_of_mem_erase hd
    have hdx := hminA d hdA (Finset.ne_of_mem_erase hd)
    have hdt : d < x+2*y := by omega
    rcases hprefix d hdA hdt with hh | hh | hh | hh <;> omega
  have hBmin (c : ℕ) (hc : c ∈ B.erase 0) : y-x ≤ c := by
    by_cases hh : c < 2*y
    · rcases hBsmall c hc hh with hh | hh <;> omega
    · omega
  have hBnext (c : ℕ) (hc : c ∈ B.erase 0) (hne : c ≠ y-x) : y ≤ c := by
    by_cases hh : c < 2*y
    · rcases hBsmall c hc hh with hh | hh <;> omega
    · omega
  have hpq := two_left_exposed B (y-x) y hpB hqB (by omega) (by omega) hBmin hBnext
  have hr : 2*y ∉ restrictedSumset (B.erase 0) := by
    intro hh
    obtain ⟨c,hc,d,hd,hc0,hcd,hdt,he⟩ := generated_pair_earlier B hh
    have hcP : c ∈ B.erase 0 := Finset.mem_erase.mpr ⟨by omega,hc⟩
    have hdP : d ∈ B.erase 0 := Finset.mem_erase.mpr ⟨by omega,hd⟩
    have hc' := hBsmall c hcP (by omega)
    have hd' := hBsmall d hdP hdt
    rcases hc' with hh | hh <;> rcases hd' with hh' | hh' <;> omega
  have hres (c : ℕ) (hc : c ∈ B.erase 0) (hcz : c < z-x) : c=y-x ∨ c%y=0 := by
    have hc0 := Finset.ne_of_mem_erase hc
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hc)
    have hdA := Finset.mem_of_mem_erase hd
    have hdx := hminA d hdA (Finset.ne_of_mem_erase hd)
    by_cases hdy : d=y
    · left; omega
    right
    have hdreg := hreg d hdA (by omega) (Finset.ne_of_mem_erase hd) hdy
    have hdrep := residue_representation d x y hdreg
    have hcE : c=(d/y)*y := by omega
    rw [hcE,Nat.mul_mod,Nat.mod_self]
    simp
  have hs : z-x ∉ restrictedSumset (B.erase 0) := by
    intro hh
    obtain ⟨c,hc,d,hd,hc0,hcd,hdt,he⟩ := generated_pair_earlier B hh
    have hc' := hres c (Finset.mem_erase.mpr ⟨by omega,hc⟩) (by omega)
    have hd' := hres d (Finset.mem_erase.mpr ⟨by omega,hd⟩) hdt
    have hzmod : (z-x)%y=x := by rw [hzrep,progression_residue,Nat.mod_eq_of_lt hxy]
    have hm := congrArg (fun a => a%y) he
    rw [Nat.add_mod,hzmod] at hm
    rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd'
    · omega
    · rw [hc',hd',Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      simp only [Nat.add_zero,Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      exact hnd (by omega)
    · rw [hc',hd',Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      simp only [Nat.zero_add,Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      exact hnd (by omega)
    · rw [hc',hd'] at hm
      simp at hm
      omega
  have hsub : ({y-x,y,2*y,z-x} : Finset ℕ) ⊆ B.erase 0 \ restrictedSumset (B.erase 0) := by
    intro s hs'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs'
    rcases hs' with hs' | hs' | hs' | hs' <;> subst s
    · exact hpq (by simp)
    · exact hpq (by simp)
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hrB⟩,hr⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hsB⟩,hs⟩
  have hfour : ({y-x,y,2*y,z-x} : Finset ℕ).card=4 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),Finset.card_singleton]
  have hh := Finset.card_le_card hsub
  change 4 ≤ (B.erase 0 \ restrictedSumset (B.erase 0)).card
  omega

end H4Families

namespace H4Induction

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

-- Lemma 10. No statement at cardinality seven is assumed or obtained.
def usable_induction (k : ℕ) (hH1 : H1) (hH2 : H2) (hH3 : H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (hn : 8 ≤ X.card) (hnk : X.card < k)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ a ∈ X, a ≤ d)
    (hg : X.gcd id=1) (hdiam : 2*X.card ≤ d+5) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  by_cases hsmall : d+5 ≤ 2*X.card
  · have hh := hH1 X d (by omega) (by omega) h0 hd hb hg hsmall
    omega
  by_cases hboundary : d+3 ≤ 2*X.card
  · exact hH2 X d (by omega) h0 hd hb hg (by omega) hboundary
  by_cases hsecond : ∃ a ∈ X, a ≠ d ∧ 2*X.card ≤ a+4
  · exact SmallerH4 X.card hn hnk X d rfl h0 hd hb hg (by omega) hsecond
  · apply hH3 X d (by omega) h0 hd hb hg (by omega)
    intro a ha hne
    have hh : ¬ 2*X.card ≤ a+4 := fun hh => hsecond ⟨a,ha,hne,hh⟩
    omega

def gcd_pos_of_pos_mem (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) (hp : 0 < a) :
    0 < A.gcd id := by
  have hh := Finset.gcd_dvd ha (f := id)
  by_contra hn
  have hz : A.gcd id=0 := by omega
  rw [hz] at hh
  have he : a=0 := by simpa using hh
  omega

-- Lemma 11, with the first positive and penultimate elements identified by bounds.
def second_deletion_gcd (A B : Finset ℕ) (x k : ℕ)
    (hk : 6 ≤ k) (hc : A.card=k) (hBc : B.card=k-1)
    (h0 : 0 ∈ B) (hx : x ∈ B.erase 0) (hmin : ∀ a ∈ B.erase 0, x ≤ a)
    (hg : B.gcd id=1) (hd : 1 < ((B.erase 0).image (fun a => a-x)).gcd id)
    (hcount : (restrictedSumset A).card=(restrictedSumset B).card+2) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hh := left_gcd_bound B x (by omega) h0 hx hmin hg hd
  omega

-- Lemma 12, the diameter branch after the four exposed sums are supplied.
def four_new_sums (k : ℕ) (hH1 : H1) (hH2 : H2) (hH3 : H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A C : Finset ℕ) (d : ℕ) (hk : 10 ≤ k) (hc : C.card=k-2)
    (h0 : 0 ∈ C) (hd : d ∈ C) (hb : ∀ a ∈ C, a ≤ d) (hg : C.gcd id=1)
    (hdiam : 2*k ≤ d+9) (hnew : (restrictedSumset C).card+6 ≤ (restrictedSumset A).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hh := usable_induction k hH1 hH2 hH3 SmallerH4 C d
    (by omega) (by omega) h0 hd hb hg (by omega)
  omega

-- Lemma 12, gcd branch with only the weaker k ≥ 6 size condition.
def second_gcd_peeling (A : Finset ℕ) (x y k : ℕ) (hk : 6 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hxA : x ∈ A) (hyA : y ∈ A) (hthird : x+y ∈ A)
    (hx : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hCg : 1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id) :
    3*k-7 ≤ (restrictedSumset A).card := by
  let B := (A.erase 0).image (fun a => a-x)
  have hxP : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨by omega,hxA⟩
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,Finset.card_erase_of_mem h0,hc]
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hxP,by omega⟩
  have hBy : y-x ∈ B.erase 0 := Finset.mem_erase.mpr
    ⟨by omega,Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨by omega,hyA⟩,rfl⟩⟩
  have hBmin : ∀ a ∈ B.erase 0, y-x ≤ a := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ha)
    have hbx := hmin b hb
    have hbn : b ≠ x := by omega
    have hby := hnext b hb hbn
    omega
  have hBg : B.gcd id=1 := generated_deletion_gcd A x y hx hxy hyA hthird
    (by rw [← generated_gcd A x y hxA hyA hgen,hg])
  have hidentity := second_deletion_identity A x y (by omega) hmin hnext
  have hBd : 1 < ((B.erase 0).image (fun a => a-(y-x))).gcd id := by
    change 1 < ((((A.erase 0).image (fun a => a-x)).erase 0).image (fun a => a-(y-x))).gcd id
    rw [hidentity]
    exact hCg
  have hcount : (restrictedSumset A).card=(restrictedSumset B).card+2 := by
    rw [normalized_left_count A x h0 hmin,he]
  exact second_deletion_gcd A B (y-x) k hk hc hBc hB0 hBy hBmin hBg hBd hcount

-- Lemma 12 in full, with C displayed inline and the exceptional family handled exactly.
def four_new_branch (k : ℕ) (hH1 : H1) (hH2 : H2) (hH3 : H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y : ℕ) (hk : 10 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hx : 0 < x) (hxy : x < y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hne : x ≠ 1 ∨ y ≠ 2)
    (hbranch : 1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id ∨ 2*k ≤ l-y+9) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hmin : ∀ a ∈ A.erase 0, x ≤ a := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    by_cases ht : a < x+2*y
    · rcases hprefix a (Finset.mem_of_mem_erase ha) ht with hh | hh | hh | hh <;> omega
    · omega
  have hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a := by
    intro a ha han
    have ha0 := Finset.ne_of_mem_erase ha
    by_cases ht : a < x+2*y
    · rcases hprefix a (Finset.mem_of_mem_erase ha) ht with hh | hh | hh | hh <;> omega
    · omega
  have hgen := (left_generated_iff A x y hxA hyA hx hxy hmin hnext).mp he
  rcases hbranch with hgC | hdiam
  · exact second_gcd_peeling A x y k (by omega) hc h0 hxA hyA hthird hx hxy hmin hnext hgen hg he hgC
  let B := (A.erase 0).image (fun a => a-x)
  let C := ((A.erase 0).erase x).image (fun a => a-y)
  by_cases hgC : 1 < C.gcd id
  · exact second_gcd_peeling A x y k (by omega) hc h0 hxA hyA hthird hx hxy hmin hnext hgen hg he hgC
  rcases H4Families.four_exposed_or_family A x y hx hxy h0 hxA hyA hthird hfourth hprefix hgen hg hne with hfamily | hnew
  · obtain ⟨m,hm,hA⟩ := hfamily
    have hh := H4Families.family_one m x y hm hx hxy
    rw [← hA] at hh
    omega
  have hxP : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨by omega,hxA⟩
  have hyP : y ∈ (A.erase 0).erase x := Finset.mem_erase.mpr
    ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hyA⟩⟩
  have hCmin : ∀ a ∈ (A.erase 0).erase x, y ≤ a :=
    fun a ha => hnext a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
  have hCc : C.card=k-2 := by
    rw [normalize_card _ _ hCmin,Finset.card_erase_of_mem hxP,Finset.card_erase_of_mem h0,hc]
    omega
  have hlbig := hb (x+2*y) hfourth
  have hC0 : 0 ∈ C := Finset.mem_image.mpr ⟨y,hyP,by omega⟩
  have hCL : l-y ∈ C := Finset.mem_image.mpr
    ⟨l,Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hl⟩⟩,rfl⟩
  have hCb : ∀ a ∈ C, a ≤ l-y := by
    intro a ha
    obtain ⟨b,hbC,rfl⟩ := Finset.mem_image.mp ha
    have hbA := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hbC)
    have hh := hb b hbA
    omega
  have hCgpos := gcd_pos_of_pos_mem C (l-y) hCL (by omega)
  have hCg1 : C.gcd id=1 := by omega
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hxP,by omega⟩
  have hBmin : ∀ a ∈ B.erase 0, y-x ≤ a := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    obtain ⟨b,hbP,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ha)
    have hbx := hmin b hbP
    have hbn : b ≠ x := by omega
    have hby := hnext b hbP hbn
    omega
  have hidentity := second_deletion_identity A x y (by omega) hmin hnext
  have hcountA := normalized_left_count A x h0 hmin
  rw [he] at hcountA
  have hcountB := normalized_left_count B (y-x) hB0 hBmin
  change (restrictedSumset B).card =
    (restrictedSumset ((((A.erase 0).image (fun a => a-x)).erase 0).image (fun a => a-(y-x)))).card + _ at hcountB
  rw [hidentity] at hcountB
  have htotal : (restrictedSumset C).card+6 ≤ (restrictedSumset A).card := by
    change (restrictedSumset A).card=(restrictedSumset B).card+2 at hcountA
    change (restrictedSumset B).card=(restrictedSumset C).card+_ at hcountB
    change 4 ≤ (B.erase 0 \ restrictedSumset (B.erase 0)).card at hnew
    omega
  exact four_new_sums k hH1 hH2 hH3 SmallerH4 A C (l-y) hk hCc hC0 hCL hCb hCg1 hdiam htotal

end H4Induction

namespace H4Overlap

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

-- Lemma 26, with prefix and suffix cutoffs in value coordinates.
def restricted_overlap (A : Finset ℕ) (u v : ℕ) :
    restrictedSumset (A.filter (fun a => a ≤ v)) ∩
      restrictedSumset (A.filter (fun a => u ≤ a)) =
      restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v)) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hsP,hsQ⟩ := Finset.mem_inter.mp hs
    obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hsP
    obtain ⟨c,hc,d,hd,hcd,he'⟩ := mem_restricted_lt.mp hsQ
    obtain ⟨haA,hav⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA,hbv⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcA,huc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hdA,hud⟩ := Finset.mem_filter.mp hd
    by_cases hua : u ≤ a
    · exact mem_restricted_lt.mpr ⟨a,Finset.mem_filter.mpr ⟨haA,hua,hav⟩,
        b,Finset.mem_filter.mpr ⟨hbA,by omega,hbv⟩,hab,he⟩
    · have hdv : d ≤ v := by omega
      exact mem_restricted_lt.mpr ⟨c,Finset.mem_filter.mpr ⟨hcA,huc,by omega⟩,
        d,Finset.mem_filter.mpr ⟨hdA,hud,hdv⟩,hcd,he'⟩
  · intro hs
    apply Finset.mem_inter.mpr
    constructor
    · apply restricted_mono (fun a ha => ?_) hs
      obtain ⟨ha,hu,hv⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hv⟩
    · apply restricted_mono (fun a ha => ?_) hs
      obtain ⟨ha,hu,hv⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hu⟩

def overlap_count (A : Finset ℕ) (u v : ℕ) :
    (restrictedSumset (A.filter (fun a => a ≤ v))).card +
      (restrictedSumset (A.filter (fun a => u ≤ a))).card ≤
      (restrictedSumset A).card + (restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v))).card := by
  have hsub : restrictedSumset (A.filter (fun a => a ≤ v)) ∪
      restrictedSumset (A.filter (fun a => u ≤ a)) ⊆ restrictedSumset A :=
    Finset.union_subset (restricted_mono (Finset.filter_subset _ _))
      (restricted_mono (Finset.filter_subset _ _))
  have hh := Finset.card_le_card hsub
  have he := Finset.card_union_add_card_inter
    (restrictedSumset (A.filter (fun a => a ≤ v)))
    (restrictedSumset (A.filter (fun a => u ≤ a)))
  rw [restricted_overlap] at he
  omega

end H4Overlap



namespace H4SmallSuffix

open OMA.S_arxiv_2402_01471
open OMA.R_arxiv_2402_01471_R2

def four_element_bound (X : Finset ℕ) (hc : X.card = 4) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  have h := two_mul_card_sub_three_le X (by omega)
  omega

def coefficient_injective (x y F : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) (hlarge : F < y) :
    Set.InjOn (fun p : ℕ × ℕ => p.1*x+p.2*y)
      {p | p.1 ≤ F ∧ p.2 ≤ F} := by
  intro p hp q hq he
  dsimp at hp hq he ⊢
  have hnot (a b c d : ℕ) (ha : a ≤ F) (hb : b ≤ F)
      (hac : a < c) (hdb : d < b)
      (heq : a*x+b*y=c*x+d*y) (hc : c ≤ F) : False := by
    have hmul : (c-a)*x=(b-d)*y := by
      have hca : c-a+a=c := Nat.sub_add_cancel (by omega)
      have hbd : b-d+d=b := Nat.sub_add_cancel (by omega)
      nlinarith
    have hdvd : y ∣ (c-a)*x := by rw [hmul]; exact dvd_mul_left _ _
    have hd : y ∣ c-a := (hcop.symm.dvd_mul_right).mp hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < c-a) hd
    omega
  have hfst : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with hh | hh | hh
    · have hv : q.2 < p.2 := by nlinarith
      exact False.elim (hnot p.1 p.2 q.1 q.2 hp.1 hp.2 hh hv he hq.1)
    · exact hh
    · have hv : p.2 < q.2 := by nlinarith
      exact False.elim (hnot q.1 q.2 p.1 p.2 hq.1 hq.2 hh hv he.symm hp.1)
  have hsnd : p.2 = q.2 := by rw [hfst] at he; nlinarith
  exact Prod.ext hfst hsnd

def formal_specialization (V : Finset (ℕ × ℕ)) (x y F : ℕ)
    (hbound : ∀ p ∈ V, p.1 ≤ F ∧ p.2 ≤ F)
    (hsbound : ∀ p ∈ ((V.product V).filter (fun p => p.1 ≠ p.2)).image
      (fun p => (p.1.1+p.2.1,p.1.2+p.2.2)), p.1 ≤ F ∧ p.2 ≤ F)
    (hinj : Set.InjOn (fun p : ℕ × ℕ => p.1*x+p.2*y) {p | p.1 ≤ F ∧ p.2 ≤ F}) :
    (((V.product V).filter (fun p => p.1 ≠ p.2)).image
      (fun p => (p.1.1+p.2.1,p.1.2+p.2.2))).card ≤
      (restrictedSumset (V.image (fun p => p.1*x+p.2*y))).card := by
  let S := ((V.product V).filter (fun p => p.1 ≠ p.2)).image
      (fun p => (p.1.1+p.2.1,p.1.2+p.2.2))
  have hc : (S.image (fun p => p.1*x+p.2*y)).card = S.card :=
    Finset.card_image_of_injOn (fun p hp q hq he => hinj (hsbound p hp) (hsbound q hq) he)
  have hsub : S.image (fun p => p.1*x+p.2*y) ⊆
      restrictedSumset (V.image (fun p => p.1*x+p.2*y)) := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
    have hh := add_mem_restrictedSumset (A := V.image (fun p => p.1*x+p.2*y))
      (Finset.mem_image.mpr ⟨p,hp,rfl⟩) (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
      (fun he => hn (hinj (hbound p hp) (hbound q hq) he))
    convert hh using 1 <;> dsimp <;> ring
  have hh := Finset.card_le_card hsub
  rwa [hc] at hh

set_option maxRecDepth 10000 in
def FormalSmallOK5 :
    ∀ V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1)},{(0,0),(1,0),(0,1),(1,1),(1,2)}} : Finset (Finset (ℕ × ℕ))),
      8 ≤ (((V.product V).filter (fun p => p.1 ≠ p.2)).image (fun p => (p.1.1+p.2.1,p.1.2+p.2.2))).card ∧
      (∀ p ∈ V, p.1 ≤ 5 ∧ p.2 ≤ 5) ∧
      (∀ p ∈ ((V.product V).filter (fun p => p.1 ≠ p.2)).image (fun p => (p.1.1+p.2.1,p.1.2+p.2.2)), p.1 ≤ 5 ∧ p.2 ≤ 5) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def CollisionSmallOK5 :
    ∀ x ∈ Finset.Icc 1 5, ∀ y ∈ Finset.Icc (x+1) 5,
      Nat.Coprime x y → ∀ V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1)},{(0,0),(1,0),(0,1),(1,1),(1,2)}} : Finset (Finset (ℕ × ℕ))),
      let X := V.image (fun p => p.1*x+p.2*y)
      8 ≤ X.sup id → 8 ≤ (restrictedSumset X).card := by
  intro x hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hx
  interval_cases x <;> decide

def formal_bound_5 (V : Finset (ℕ × ℕ))
    (hV : V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1)},{(0,0),(1,0),(0,1),(1,1),(1,2)}} : Finset (Finset (ℕ × ℕ))))
    (x y : ℕ) (hx : 0 < x) (hxy : x < y) (hcop : Nat.Coprime x y)
    (hdiam : 8 ≤ (V.image (fun p => p.1*x+p.2*y)).sup id) :
    8 ≤ (restrictedSumset (V.image (fun p => p.1*x+p.2*y))).card := by
  by_cases hy : y ≤ 5
  · exact CollisionSmallOK5 x (Finset.mem_Icc.mpr ⟨hx,by omega⟩)
      y (Finset.mem_Icc.mpr ⟨by omega,hy⟩) hcop V hV hdiam
  · have hf := FormalSmallOK5 V hV
    exact hf.1.trans (formal_specialization V x y 5 hf.2.1 hf.2.2
      (coefficient_injective x y 5 hx (by omega) hcop (by omega)))

set_option maxRecDepth 10000 in
def FormalSmallOK6 :
    ∀ V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)},{(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)}} : Finset (Finset (ℕ × ℕ))),
      11 ≤ (((V.product V).filter (fun p => p.1 ≠ p.2)).image (fun p => (p.1.1+p.2.1,p.1.2+p.2.2))).card ∧
      (∀ p ∈ V, p.1 ≤ 8 ∧ p.2 ≤ 8) ∧
      (∀ p ∈ ((V.product V).filter (fun p => p.1 ≠ p.2)).image (fun p => (p.1.1+p.2.1,p.1.2+p.2.2)), p.1 ≤ 8 ∧ p.2 ≤ 8) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def CollisionSmallOK6 :
    ∀ x ∈ Finset.Icc 1 8, ∀ y ∈ Finset.Icc (x+1) 8,
      Nat.Coprime x y → ∀ V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)},{(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)}} : Finset (Finset (ℕ × ℕ))),
      let X := V.image (fun p => p.1*x+p.2*y)
      10 ≤ X.sup id → 11 ≤ (restrictedSumset X).card := by
  intro x hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hx
  interval_cases x <;> decide

def formal_bound_6 (V : Finset (ℕ × ℕ))
    (hV : V ∈ ({{(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)},{(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)},{(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)},{(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)},{(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)}} : Finset (Finset (ℕ × ℕ))))
    (x y : ℕ) (hx : 0 < x) (hxy : x < y) (hcop : Nat.Coprime x y)
    (hdiam : 10 ≤ (V.image (fun p => p.1*x+p.2*y)).sup id) :
    11 ≤ (restrictedSumset (V.image (fun p => p.1*x+p.2*y))).card := by
  by_cases hy : y ≤ 8
  · exact CollisionSmallOK6 x (Finset.mem_Icc.mpr ⟨hx,by omega⟩)
      y (Finset.mem_Icc.mpr ⟨by omega,hy⟩) hcop V hV hdiam
  · have hf := FormalSmallOK6 V hV
    exact hf.1.trans (formal_specialization V x y 8 hf.2.1 hf.2.2
      (coefficient_injective x y 8 hx (by omega) hcop (by omega)))

def mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  aesop


def mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩


def generated_pair_earlier (A : Finset ℕ) {s : ℕ}
    (hs : s ∈ restrictedSumset (A.erase 0)) :
    ∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ a < b ∧ b < s ∧ a+b=s := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hs
  have ha0 := Finset.ne_of_mem_erase ha
  exact ⟨a,Finset.mem_of_mem_erase ha,b,Finset.mem_of_mem_erase hb,by omega,hab,by omega,he⟩


def generated_third (A : Finset ℕ) (x y z : ℕ) (hx : 0 < x) (hxy : x < y)
    (hz : z ∈ restrictedSumset (A.erase 0))
    (hprefix : ∀ a ∈ A, 0 < a → a < z → a=x ∨ a=y) : z=x+y := by
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A hz
  have ha' := hprefix a ha ha0 (by omega)
  have hb' := hprefix b hb (by omega) hbz
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> omega


def generated_fourth (A : Finset ℕ) (x y z : ℕ) (hx : 0 < x) (hxy : x < y)
    (hz : z ∈ restrictedSumset (A.erase 0)) (hzlarge : x+y < z)
    (hprefix : ∀ a ∈ A, 0 < a → a < z → a=x ∨ a=y ∨ a=x+y) :
    z=2*x+y ∨ z=x+2*y := by
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A hz
  have ha' := hprefix a ha ha0 (by omega)
  have hb' := hprefix b hb (by omega) hbz
  rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;> omega


def generated_coefficients (A : Finset ℕ) (x y : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A, ∃ u v : ℕ, a=u*x+v*y := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases h0 : a=0
    · exact ⟨0,0,by omega⟩
    by_cases hx : a=x
    · exact ⟨1,0,by omega⟩
    by_cases hy : a=y
    · exact ⟨0,1,by omega⟩
    obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a ha h0 hx hy)
    obtain ⟨u,v,huv⟩ := ih b (by omega) hb
    obtain ⟨w,z,hwz⟩ := ih c hca hc
    exact ⟨u+w,v+z,by rw [← he,huv,hwz]; ring⟩


def generated_gcd (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    A.gcd id = Nat.gcd x y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Finset.gcd_dvd hx (f := id)) (Finset.gcd_dvd hy (f := id))
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨u,v,he⟩ := generated_coefficients A x y hgen a ha
    change Nat.gcd x y ∣ a
    rw [he]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) u)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) v)


def generated_fifth (A : Finset ℕ) (x y z w v : ℕ)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w) (hwv : w < v)
    (hA : A = {0,x,y,z,w,v})
    (hz : z ∈ restrictedSumset (A.erase 0))
    (hw : w ∈ restrictedSumset (A.erase 0))
    (hv : v ∈ restrictedSumset (A.erase 0)) :
    z=x+y ∧ ((w=2*x+y ∧ (v=3*x+y ∨ v=x+2*y ∨ v=2*x+2*y ∨ v=3*x+2*y)) ∨
      (w=x+2*y ∧ (v=2*x+2*y ∨ v=x+3*y ∨ v=2*x+3*y))) := by
  have hez := generated_third A x y z hx hxy hz (by
    intro a ha ha0 haz
    simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  subst z
  have hew := generated_fourth A x y w hx hxy hw hzw (by
    intro a ha ha0 haw
    simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  refine ⟨rfl,?_⟩
  obtain ⟨a,ha,b,hb,ha0,hab,hbv,he⟩ := generated_pair_earlier A hv
  simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases hew with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · right
    refine ⟨rfl,?_⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

def generated_bound_5 (A : Finset ℕ) (x y z w : ℕ)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hA : A = {0,x,y,z,w}) (hg : A.gcd id = 1)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hdiam : 8 ≤ A.sup id) : 8 ≤ (restrictedSumset A).card := by
  have hcop : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one, ← generated_gcd A x y (by simp [hA]) (by simp [hA]) hgen]
    exact hg
  have hz := hgen z (by simp [hA]) (by omega) (by omega) (by omega)
  have hw := hgen w (by simp [hA]) (by omega) (by omega) (by omega)
  have hez := generated_third A x y z hx hxy hz (by
    intro a ha ha0 haz
    simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega)
  subst z
  have hew := generated_fourth A x y w hx hxy hw hzw (by
    intro a ha ha0 haw
    simp only [hA,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega)
  rcases hew with rfl | rfl
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_5 ({(0,0),(1,0),(0,1),(1,1),(2,1)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(1,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_5 ({(0,0),(1,0),(0,1),(1,1),(1,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh

def generated_bound_6 (A : Finset ℕ) (x y z w v : ℕ)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hwv : w < v)
    (hA : A = {0,x,y,z,w,v}) (hg : A.gcd id = 1)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hdiam : 10 ≤ A.sup id) : 11 ≤ (restrictedSumset A).card := by
  have hcop : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one, ← generated_gcd A x y (by simp [hA]) (by simp [hA]) hgen]
    exact hg
  have hz := hgen z (by simp [hA]) (by omega) (by omega) (by omega)
  have hw := hgen w (by simp [hA]) (by omega) (by omega) (by omega)
  have hv := hgen v (by simp [hA]) (by omega) (by omega) (by omega)
  obtain ⟨hez,he⟩ := generated_fifth A x y z w v hx hxy hyz hzw hwv hA hz hw hv
  subst z
  rcases he with ⟨rfl,rfl | rfl | rfl | rfl⟩ | ⟨rfl,rfl | rfl | rfl⟩
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(2,1),(3,1)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(2,1),(2,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(2,1),(3,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(1,2),(2,2)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(1,2),(1,3)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh
  · have he : ({(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)} : Finset (ℕ × ℕ)).image (fun p => p.1*x+p.2*y) = A := by
      rw [hA]
      simp
    have hh := formal_bound_6 ({(0,0),(1,0),(0,1),(1,1),(1,2),(2,3)} : Finset (ℕ × ℕ)) (by decide) x y hx hxy hcop (by rwa [he])
    rwa [he] at hh

def lemma29 (A : Finset ℕ) (a : ℕ → ℕ) (n : ℕ)
    (hn : n=4 ∨ n=5 ∨ n=6) (hc : A.card=n)
    (hA : A=(Finset.range n).image a) (hzero : a 0=0)
    (hstrict : ∀ i j, i<j → j<n → a i<a j) (hg : A.gcd id=1)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hdiam : 2*n-2 ≤ A.sup id) : 3*n-7 ≤ (restrictedSumset A).card := by
  rcases hn with rfl | rfl | rfl
  · simpa only [hc] using four_element_bound A hc
  · have he : A={0,a 1,a 2,a 3,a 4} := by
      have hr : Finset.range 5=({0,1,2,3,4} : Finset ℕ) := by decide
      rw [hA,hr]
      simp [hzero]
    exact generated_bound_5 A (a 1) (a 2) (a 3) (a 4)
      (by have := hstrict 0 1 (by decide) (by decide); omega)
      (hstrict 1 2 (by decide) (by decide)) (hstrict 2 3 (by decide) (by decide))
      (hstrict 3 4 (by decide) (by decide)) he hg hgen hdiam
  · have he : A={0,a 1,a 2,a 3,a 4,a 5} := by
      have hr : Finset.range 6=({0,1,2,3,4,5} : Finset ℕ) := by decide
      rw [hA,hr]
      simp [hzero]
    exact generated_bound_6 A (a 1) (a 2) (a 3) (a 4) (a 5)
      (by have := hstrict 0 1 (by decide) (by decide); omega)
      (hstrict 1 2 (by decide) (by decide)) (hstrict 2 3 (by decide) (by decide))
      (hstrict 3 4 (by decide) (by decide)) (hstrict 4 5 (by decide) (by decide)) he hg hgen hdiam

end H4SmallSuffix



namespace H4Density

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2

def mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a  ≠  b ∧ a + b = s := by
  constructor
  · intro hs
    obtain ⟨⟨a, b⟩, hp, he⟩ := Finset.mem_image.mp hs
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    exact ⟨a, ha, b, hb, hn, he⟩
  · rintro ⟨a, ha, b, hb, hn, rfl⟩
    exact add_mem_restrictedSumset ha hb hn

def restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

def restricted_pos {A : Finset ℕ} {s : ℕ} (hs : s ∈ restrictedSumset A) : 0 < s := by
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  omega

def restricted_insert (C : Finset ℕ) (l : ℕ) (hl : l ∉ C) :
    restrictedSumset (insert l C) = restrictedSumset C ∪ C.image (fun a => l + a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
    rcases Finset.mem_insert.mp ha with hla | haC
    · subst a
      have hbC : b ∈ C := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hn)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbC, rfl⟩)
    · rcases Finset.mem_insert.mp hb with hlb | hbC
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haC, Nat.add_comm _ _⟩)
      · exact Finset.mem_union_left _ (add_mem_restrictedSumset haC hbC hn)
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact restricted_mono (Finset.subset_insert _ _) hs
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      exact add_mem_restrictedSumset (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem ha) (fun he => hl (he ▸ ha))

def interval_reflection (C : Finset ℕ) (p t : ℕ) (hpt : 2 * p  ≤  t)
    (hmiss : t ∉ restrictedSumset C)
    (hdense : (Finset.Icc p (t - p)).card  ≤  2 * (C ∩ Finset.Icc p (t - p)).card) :
    (∀ x, p  ≤  x → x  ≤  t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) ∧
    2 * (C ∩ Finset.Icc p (t - p)).card = t - 2 * p + 1 + (t + 1) % 2 := by
  let I := Finset.Icc p (t - p)
  let E := C ∩ I
  let F := E.image (fun x => t - x)
  have hE (x : ℕ) (hx : x ∈ E) : x ∈ C ∧ p  ≤  x ∧ x  ≤  t - p := by
    obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
    exact ⟨hxC, Finset.mem_Icc.mp hxI⟩
  have hF : F.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hi := hE x hx
    have hj := hE y hy
    change t - x = t - y at he
    omega
  have hsub : E ∪ F ⊆ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxE | hxF
    · exact (Finset.mem_inter.mp hxE).2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxF
      have hyb := hE y hy
      exact Finset.mem_Icc.mpr (by omega)
  have hfixed : E ∩ F ⊆ (if t % 2 = 0 then {t / 2} else ∅) := by
    intro x hx
    obtain ⟨hxE, hxF⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hxF
    have hxb := hE x hxE
    have hyb := hE y hy
    have heq : x = y := by
      by_contra hn
      have hh := add_mem_restrictedSumset hxb.1 hyb.1 hn
      have hsum : x + y = t := by omega
      exact hmiss (hsum ▸ hh)
    have ht : 2 * x = t := by omega
    have hpar : t % 2 = 0 := by omega
    rw [if_pos hpar, Finset.mem_singleton]
    omega
  have hcap : (E ∩ F).card  ≤  (t + 1) % 2 := by
    have hh := Finset.card_le_card hfixed
    by_cases ht : t % 2 = 0
    · rw [if_pos ht, Finset.card_singleton] at hh
      omega
    · rw [if_neg ht, Finset.card_empty] at hh
      omega
  have huc := Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter E F
  rw [hF] at hsum
  have hIc : I.card = t - 2 * p + 1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  change I.card  ≤  2 * E.card at hdense
  have heuc : (E ∪ F).card = I.card := by omega
  have hecount : 2 * E.card = t - 2 * p + 1 + (t + 1) % 2 := by omega
  have heU : E ∪ F = I := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, hecount⟩
  intro x hxp hxt
  have hxI : x ∈ I := Finset.mem_Icc.mpr ⟨hxp, hxt⟩
  have href : x ∈ F ↔ t - x ∈ C := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      have hyb := hE y hy
      have he' : t - x = y := by omega
      exact he' ▸ hyb.1
    · intro hx
      refine Finset.mem_image.mpr ⟨t - x,
        Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩, by omega⟩
  have hor : x ∈ C ∨ t - x ∈ C := by
    have hxU : x ∈ E ∪ F := heU.symm ▸ hxI
    rcases Finset.mem_union.mp hxU with hxE | hxF
    · exact Or.inl (hE x hxE).1
    · exact Or.inr (href.mp hxF)
  refine ⟨hor, ?_⟩
  constructor
  · rintro ⟨hx, hy⟩
    by_contra hn
    have hne : x  ≠  t - x := by omega
    have hh := add_mem_restrictedSumset hx hy hne
    have he : x + (t - x) = t := by omega
    exact hmiss (he ▸ hh)
  · intro he
    have hx : t - x = x := by omega
    simpa only [hx, or_self, and_self] using hor

def prefix_missing (C : Finset ℕ) (N b : ℕ) (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbN : b  ≤  N) (hmiss : b ∉ restrictedSumset C) :
    b % 2 = 0 ∧ b ∉ C ∧ b / 2 ∈ C ∧
      (C ∩ Finset.Icc 0 b).card = b / 2 + 1 ∧
      (∀ x  ≤  b, x  ≠  b / 2 → (x ∈ C ↔ b - x ∉ C)) := by
  have hd := hdense b hbN
  have hr := interval_reflection C 0 b (by omega) hmiss (by
    rw [Nat.sub_zero, Nat.card_Icc]
    omega)
  simp only [Nat.sub_zero, Nat.mul_zero] at hr
  have hpar : b % 2 = 0 := by omega
  have hnot : b ∉ C := by
    intro hbC
    have hh := add_mem_restrictedSumset h0 hbC (by omega)
    exact hmiss (by simpa only [Nat.zero_add] using hh)
  have hmid : b / 2 ∈ C := ((hr.1 (b / 2) (by omega) (by omega)).2.mpr (by omega)).1
  refine ⟨hpar, hnot, hmid, by omega, ?_⟩
  intro x hxb hne
  have hx := hr.1 x (by omega) hxb
  constructor
  · intro hxC hrC
    have hh := hx.2.mp ⟨hxC, hrC⟩
    omega
  · intro hrC
    exact hx.1.resolve_right hrC

def missing_successor (C : Finset ℕ) (N b : ℕ)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : b < N) (hc : 2 * (C ∩ Finset.Icc 0 b).card = b + 2) : b + 1 ∈ C := by
  by_contra hn
  have he : C ∩ Finset.Icc 0 (b + 1) = C ∩ Finset.Icc 0 b := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc]
    constructor
    · rintro ⟨hxC, hx0, hxB⟩
      refine ⟨hxC, hx0, ?_⟩
      have hne : x  ≠  b + 1 := fun he => hn (he ▸ hxC)
      omega
    · rintro ⟨hxC, hx0, hxB⟩
      exact ⟨hxC, hx0, by omega⟩
  have hd := hdense (b + 1) (by omega)
  rw [he] at hd
  omega

def prefix_split (C : Finset ℕ) (b d : ℕ) (hbd : b  ≤  d) :
    (C ∩ Finset.Icc 0 b).card + (C ∩ Finset.Icc (b + 1) d).card =
      (C ∩ Finset.Icc 0 d).card := by
  have he : C ∩ Finset.Icc 0 d = (C ∩ Finset.Icc 0 b) ∪ (C ∩ Finset.Icc (b + 1) d) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨hxC, hx0, hxd⟩
      by_cases hxb : x  ≤  b
      · exact Or.inl ⟨hxC, hx0, hxb⟩
      · exact Or.inr ⟨hxC, by omega, hxd⟩
    · rintro (⟨hxC, hx0, hxb⟩ | ⟨hxC, hxb, hxd⟩)
      · exact ⟨hxC, hx0, by omega⟩
      · exact ⟨hxC, by omega, hxd⟩
  have hd : Disjoint (C ∩ Finset.Icc 0 b) (C ∩ Finset.Icc (b + 1) d) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
    have hyI := Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2
    omega
  rw [he, Finset.card_union_of_disjoint hd]

def complementary_interval_count (C : Finset ℕ) (p q t : ℕ) (hpq : p  ≤  q) (hqt : q  ≤  t)
    (hr : ∀ x, p  ≤  x → x  ≤  q → (x ∈ C ↔ t - x ∉ C)) :
    (C ∩ Finset.Icc p q).card + (C ∩ Finset.Icc (t - q) (t - p)).card = q - p + 1 := by
  classical
  let I := Finset.Icc p q
  have he : (I \ C).image (fun x => t - x) = C ∩ Finset.Icc (t - q) (t - p) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxI, hxC⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxp, hxq⟩ := Finset.mem_Icc.mp hxI
      have hyC : t - x ∈ C := by
        by_contra hyC
        exact hxC ((hr x hxp hxq).mpr hyC)
      exact Finset.mem_inter.mpr ⟨hyC, Finset.mem_Icc.mpr (by omega)⟩
    · intro hy
      obtain ⟨hyC, hyI⟩ := Finset.mem_inter.mp hy
      obtain ⟨hyp, hyq⟩ := Finset.mem_Icc.mp hyI
      have hxp : p  ≤  t - y := by omega
      have hxq : t - y  ≤  q := by omega
      have hxy : t - (t - y) = y := by omega
      refine Finset.mem_image.mpr ⟨t - y, Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨hxp, hxq⟩, ?_⟩, hxy⟩
      intro hxC
      exact ((hr (t - y) hxp hxq).mp hxC) (hxy.symm ▸ hyC)
  have hinj : Set.InjOn (fun x => t - x) (↑(I \ C) : Set ℕ) := by
    intro x hx y hy he
    have hxi := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
    have hyi := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hy).1
    change t - x = t - y at he
    omega
  have hc := Finset.card_image_of_injOn hinj
  rw [he] at hc
  have hd := Finset.card_sdiff_add_card_inter I C
  rw [Finset.inter_comm I C] at hd
  have hI : I.card = q - p + 1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  change (I \ C).card + (C ∩ Finset.Icc p q).card = I.card at hd
  omega

def missing_spacing (C : Finset ℕ) (N b d : ℕ) (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d  ≤  N)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C) :
    2 * b + 2  ≤  d := by
  have hi := prefix_missing C N b h0 hdense hb (by omega) hbmiss
  have hj := prefix_missing C N d h0 hdense (by omega) hdN hdmiss
  by_contra hn
  have hdb : d  ≤  2 * b := by omega
  have hc := complementary_interval_count C 0 (d - b - 1) d (by omega) (by omega) (by
    intro x hx0 hxb
    apply hj.2.2.2.2 x (by omega)
    omega)
  have hleft : d - (d - b - 1) = b + 1 := by omega
  rw [hleft, Nat.sub_zero] at hc
  have hsplit := prefix_split C b d (by omega)
  have hp := hdense (d - b - 1) (by omega)
  omega

def high_reflection (C : Finset ℕ) (n b u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbn : b < n - 1) (hu : 1  ≤  u) (hub : u  ≤  b)
    (hbmiss : b ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C) :
    (C ∩ Finset.Icc (b + 1) (2 * n - 2 + u - (b + 1))).card = n - b - 1 + u / 2 ∧
    (∀ x, b + 1  ≤  x → x  ≤  2 * n - 2 + u - (b + 1) →
      (x ∈ C ∨ 2 * n - 2 + u - x ∈ C) ∧
      (x ∈ C ∧ 2 * n - 2 + u - x ∈ C ↔ 2 * x = 2 * n - 2 + u)) := by
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  have hd := hdense (2 * n - 2 + u - (b + 1)) (by omega)
  have hc := prefix_split C b (2 * n - 2 + u - (b + 1)) (by omega)
  have hr := interval_reflection C (b + 1) (2 * n - 2 + u) (by omega) htmiss (by
    rw [Nat.card_Icc]
    omega)
  refine ⟨?_, hr.1⟩
  have he := hr.2
  omega

def reflection_step (C : Finset ℕ) (p t e x : ℕ)
    (hx : p  ≤  x) (hxt : x  ≤  t - p) (hne : 2 * x  ≠  t) (hne' : 2 * x + e  ≠  t)
    (hr : ∀ y, p  ≤  y → y  ≤  t - p →
      (y ∈ C ∨ t - y ∈ C) ∧ (y ∈ C ∧ t - y ∈ C ↔ 2 * y = t))
    (hr' : ∀ y, p  ≤  y → y  ≤  t + e - p →
      (y ∈ C ∨ t + e - y ∈ C) ∧ (y ∈ C ∧ t + e - y ∈ C ↔ 2 * y = t + e)) :
    x ∈ C ↔ x + e ∈ C := by
  have ht : p  ≤  t := by omega
  have hxle : x  ≤  t := by omega
  have h1 := hr x hx hxt
  have h2 := hr' (t - x) (by omega) (by omega)
  have he : t + e - (t - x) = x + e := by omega
  rw [he] at h2
  constructor
  · intro hxC
    have hyC : t - x ∉ C := fun hyC => hne (h1.2.mp ⟨hxC, hyC⟩)
    exact h2.1.resolve_left hyC
  · intro hxC
    have hyC : t - x ∉ C := by
      intro hyC
      have hh := h2.2.mp ⟨hyC, hxC⟩
      omega
    exact h1.1.resolve_right hyC

def parity_interval (C : Finset ℕ) (p r : ℕ) (hp : p ∈ C) (hp1 : p + 1 ∉ C)
    (hstep : ∀ x, p  ≤  x → x + 2  ≤  r → (x ∈ C ↔ x + 2 ∈ C)) :
    ∀ x, p  ≤  x → x  ≤  r → (x ∈ C ↔ x % 2 = p % 2) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxp hxr
    by_cases hx : x = p
    · subst x
      simp only [hp]
    by_cases hx1 : x = p + 1
    · subst x
      simp only [hp1, false_iff]
      omega
    have hx2 : p  ≤  x - 2 := by omega
    have hle : x - 2 + 2 = x := by omega
    have hs := hstep (x - 2) hx2 (by omega)
    rw [hle] at hs
    rw [← hs, ih (x - 2) (by omega) hx2 (by omega)]
    omega

def no_distance_two (C : Finset ℕ) (n b d u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d  ≤  2 * n - 2)
    (hu : 1  ≤  u) (hub : u + 2  ≤  b)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht2miss : 2 * n - 2 + u + 2 ∉ restrictedSumset C) : False := by
  have hspace := missing_spacing C (2 * n - 2) b d h0 hdense hb hbd hdN hbmiss hdmiss
  have hbn : b < n - 1 := by omega
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  have hdi := prefix_missing C (2 * n - 2) d h0 hdense (by omega) hdN hdmiss
  have hpC := missing_successor C (2 * n - 2) b hdense (by omega) (by omega)
  let p := b + 1
  let t := 2 * n - 2 + u
  have hpt : 2 * p < t := by dsimp [p, t]; omega
  have hr1 := high_reflection C n b u hn h0 hdense hb hbn hu (by omega) hbmiss htmiss
  have hr2 := high_reflection C n b (u + 2) hn h0 hdense hb hbn (by omega) hub hbmiss (by
    simpa only [Nat.add_assoc] using ht2miss)
  change (C ∩ Finset.Icc p (t - p)).card = n - b - 1 + u / 2 ∧
    (∀ x, p  ≤  x → x  ≤  t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) at hr1
  change (C ∩ Finset.Icc p (t + 2 - p)).card = n - b - 1 + (u + 2) / 2 ∧
    (∀ x, p  ≤  x → x  ≤  t + 2 - p →
      (x ∈ C ∨ t + 2 - x ∈ C) ∧ (x ∈ C ∧ t + 2 - x ∈ C ↔ 2 * x = t + 2)) at hr2
  have hw : t + 2 - p ∉ C := by
    intro hw
    have hh := add_mem_restrictedSumset hpC hw (by change p  ≠  t + 2 - p; omega)
    have he : b + 1 + (t + 2 - p) = t + 2 := by dsimp [p]; omega
    exact ht2miss (he ▸ hh)
  have hv : t + 1 - p ∈ C := by
    by_contra hv
    have he : C ∩ Finset.Icc p (t + 2 - p) = C ∩ Finset.Icc p (t - p) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hxC, hxp, hxt⟩
        have hn1 : x  ≠  t + 1 - p := fun he => hv (he ▸ hxC)
        have hn2 : x  ≠  t + 2 - p := fun he => hw (he ▸ hxC)
        exact ⟨hxC, hxp, by omega⟩
      · rintro ⟨hxC, hxp, hxt⟩
        exact ⟨hxC, hxp, by omega⟩
    have hc1 := hr1.1
    have hc2 := hr2.1
    rw [he] at hc2
    omega
  have hp1 : p + 1 ∉ C := by
    intro hp1
    have hh := add_mem_restrictedSumset hp1 hv (by omega : p + 1  ≠  t + 1 - p)
    have he : p + 1 + (t + 1 - p) = t + 2 := by omega
    exact ht2miss (he ▸ hh)
  have hmid : d / 2 ∈ C := hdi.2.2.1
  have hpMid : p  ≤  d / 2 := by dsimp [p]; omega
  have hMidSmall : d / 2  ≤  n - 1 := by omega
  have hnotEqual : d / 2  ≠  p := by
    intro he
    have hbne : b  ≠  d / 2 := by dsimp [p] at he; omega
    have hbr := hdi.2.2.2.2 b (by omega) hbne
    have hh : d - b ∈ C := by
      by_contra hh
      exact hbi.2.1 (hbr.mpr hh)
    have hsum : d - b = p + 1 := by dsimp [p] at *; omega
    exact hp1 (hsum ▸ hh)
  by_cases htodd : t % 2 = 1
  · have hpar := parity_interval C p (t + 2 - p) hpC hp1 (by
      intro x hxp hxr
      exact reflection_step C p t 2 x hxp (by omega) (by omega) (by omega) hr1.2 hr2.2)
    have hmidpar := (hpar (d / 2) hpMid (by dsimp [p, t] at *; omega)).mp hmid
    have hleft : p  ≤  d / 2 - 2 := by omega
    have hright : d / 2 + 2  ≤  t + 2 - p := by dsimp [p, t] at *; omega
    have hlC := (hpar (d / 2 - 2) hleft (by omega)).mpr (by omega)
    have hrC := (hpar (d / 2 + 2) (by omega) hright).mpr (by omega)
    have hh := add_mem_restrictedSumset hlC hrC (by omega)
    have he : d / 2 - 2 + (d / 2 + 2) = d := by omega
    exact hdmiss (he ▸ hh)
  · have htEven : t % 2 = 0 := by omega
    have hpar := parity_interval C p (t / 2) hpC hp1 (by
      intro x hxp hxr
      exact reflection_step C p t 2 x hxp (by omega) (by omega) (by omega) hr1.2 hr2.2)
    have hrC : t / 2 ∈ C := ((hr1.2 (t / 2) (by omega) (by omega)).2.mpr (by omega)).1
    have hrpar := (hpar (t / 2) (by omega) (by omega)).mp hrC
    have hmidlt : d / 2 < t / 2 := by dsimp [t] at *; omega
    have hmidpar := (hpar (d / 2) hpMid (by omega)).mp hmid
    have hleft : p  ≤  d / 2 - 2 := by omega
    have hright : d / 2 + 2  ≤  t / 2 := by omega
    have hlC := (hpar (d / 2 - 2) hleft (by omega)).mpr (by omega)
    have hrC := (hpar (d / 2 + 2) (by omega) hright).mpr (by omega)
    have hh := add_mem_restrictedSumset hlC hrC (by omega)
    have he : d / 2 - 2 + (d / 2 + 2) = d := by omega
    exact hdmiss (he ▸ hh)

def interval_restricted_mem (C : Finset ℕ) (p r z : ℕ)
    (hC : ∀ x, p  ≤  x → x  ≤  r → x ∈ C)
    (hzlo : 2 * p + 1  ≤  z) (hzhi : z  ≤  2 * r - 1) : z ∈ restrictedSumset C := by
  by_cases hz : z  ≤  p + r
  · have hp := hC p (by omega) (by omega)
    have hzp := hC (z - p) (by omega) (by omega)
    have hh := add_mem_restrictedSumset hp hzp (by omega)
    have he : p + (z - p) = z := by omega
    exact he ▸ hh
  · have hzC := hC (z - r) (by omega) (by omega)
    have hr := hC r (by omega) (by omega)
    have hh := add_mem_restrictedSumset hzC hr (by omega)
    have he : z - r + r = z := by omega
    exact he ▸ hh

def adjacent_structure (C : Finset ℕ) (n b d u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d  ≤  2 * n - 2)
    (hu : 1  ≤  u) (hub : u + 1  ≤  b)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht1miss : 2 * n - 2 + u + 1 ∉ restrictedSumset C) :
    u % 2 = 0 ∧ d = 2 * b + 2 ∧ 2 * n - 2 + u = 3 * b + 2 ∧
      (∀ x  ≤  b / 2, x ∈ C) ∧
      (∀ x, b + 1  ≤  x → x  ≤  3 * (b / 2) + 1 → x ∈ C) := by
  have hspace := missing_spacing C (2 * n - 2) b d h0 hdense hb hbd hdN hbmiss hdmiss
  have hbn : b < n - 1 := by omega
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  have hdi := prefix_missing C (2 * n - 2) d h0 hdense (by omega) hdN hdmiss
  have hpC := missing_successor C (2 * n - 2) b hdense (by omega) (by omega)
  let p := b + 1
  let t := 2 * n - 2 + u
  have hpt : 2 * p < t := by dsimp [p, t]; omega
  have hr1 := high_reflection C n b u hn h0 hdense hb hbn hu (by omega) hbmiss htmiss
  have hr2 := high_reflection C n b (u + 1) hn h0 hdense hb hbn (by omega) hub hbmiss (by
    simpa only [Nat.add_assoc] using ht1miss)
  change (C ∩ Finset.Icc p (t - p)).card = n - b - 1 + u / 2 ∧
    (∀ x, p  ≤  x → x  ≤  t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) at hr1
  change (C ∩ Finset.Icc p (t + 1 - p)).card = n - b - 1 + (u + 1) / 2 ∧
    (∀ x, p  ≤  x → x  ≤  t + 1 - p →
      (x ∈ C ∨ t + 1 - x ∈ C) ∧ (x ∈ C ∧ t + 1 - x ∈ C ↔ 2 * x = t + 1)) at hr2
  have hE : t + 1 - p ∉ C := by
    intro hE
    have hh := add_mem_restrictedSumset hpC hE (by change p  ≠  t + 1 - p; omega)
    have he : b + 1 + (t + 1 - p) = t + 1 := by dsimp [p]; omega
    exact ht1miss (he ▸ hh)
  have huEven : u % 2 = 0 := by
    have he : C ∩ Finset.Icc p (t + 1 - p) = C ∩ Finset.Icc p (t - p) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hxC, hxp, hxt⟩
        have hne : x  ≠  t + 1 - p := fun he => hE (he ▸ hxC)
        exact ⟨hxC, hxp, by omega⟩
      · rintro ⟨hxC, hxp, hxt⟩
        exact ⟨hxC, hxp, by omega⟩
    have hc1 := hr1.1
    have hc2 := hr2.1
    rw [he] at hc2
    omega
  have htEven : t % 2 = 0 := by dsimp [t]; omega
  let r := t / 2
  have htr : t = 2 * r := by dsimp [r]; omega
  have hpr : p < r := by omega
  have hpres : ∀ x, p  ≤  x → x  ≤  r → x ∈ C := by
    intro x hxp
    induction x, hxp using Nat.le_induction with
    | base => exact fun _ => hpC
    | succ x hxp ih =>
      intro hxr
      have hxC := ih (by omega)
      have hs := reflection_step C p t 1 x hxp (by omega) (by omega) (by omega) hr1.2 hr2.2
      exact hs.mp hxC
  have habs : ∀ x, r + 1  ≤  x → x  ≤  t + 1 - p → x ∉ C := by
    intro x hxr hxt hxC
    have hyC := hpres (t + 1 - x) (by omega) (by omega)
    have hh := (hr2.2 x (by omega) hxt).2.mp ⟨hxC, hyC⟩
    omega
  have hdEq : d = 2 * p := by
    by_contra hn
    have hh := interval_restricted_mem C p r d hpres (by dsimp [p] at *; omega)
      (by dsimp [t] at *; omega)
    exact hdmiss hh
  have hrd : r < d := by
    by_contra hn
    have hdC := hpres d (by omega) (by omega)
    exact hdi.2.1 hdC
  have hEd : t + 1 - p  ≤  d := by
    by_cases hd : d < 2 * n - 2
    · have hd1 := missing_successor C (2 * n - 2) d hdense hd (by omega)
      by_contra hn
      exact habs (d + 1) (by omega) (by omega) hd1
    · dsimp [t, p] at *
      omega
  let q := d - (t + 1 - p)
  have hqeq : q + (t + 1 - p) = d := by dsimp [q]; omega
  have hqbound : q  ≤  d - r - 1 ∧ d - r - 1  ≤  b := by dsimp [p] at *; omega
  have hlowPresent : ∀ x, q  ≤  x → x  ≤  d - r - 1 → x ∈ C := by
    intro x hxq hxr
    have hyAbs := habs (d - x) (by omega) (by omega)
    exact (hdi.2.2.2.2 x (by omega) (by omega)).mpr hyAbs
  have hlowAbsent : ∀ x, d - r  ≤  x → x  ≤  b → x ∉ C := by
    intro x hxlo hxhi hxC
    have hyC := hpres (d - x) (by dsimp [p] at *; omega) (by omega)
    have hh := add_mem_restrictedSumset hxC hyC (by dsimp [p] at *; omega)
    have he : x + (d - x) = d := by omega
    exact hdmiss (he ▸ hh)
  have hq0 : q = 0 := by
    by_contra hnq
    have hqpos : 0 < q := by omega
    have he : C ∩ Finset.Icc 0 b = (C ∩ Finset.Icc 0 (q - 1)) ∪ Finset.Icc q (d - r - 1) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Icc]
      constructor
      · rintro ⟨hxC, hx0, hxb⟩
        by_cases hxq : x < q
        · exact Or.inl ⟨hxC, hx0, by omega⟩
        · have hx : x < d - r := by
            by_contra hn
            exact hlowAbsent x (by omega) hxb hxC
          exact Or.inr ⟨by omega, by omega⟩
      · rintro (⟨hxC, hx0, hxq⟩ | ⟨hxq, hxr⟩)
        · exact ⟨hxC, hx0, by omega⟩
        · exact ⟨hlowPresent x hxq hxr, by omega, by omega⟩
    have hdisj : Disjoint (C ∩ Finset.Icc 0 (q - 1)) (Finset.Icc q (d - r - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
      have hyI := Finset.mem_Icc.mp hy
      omega
    have hc := congrArg Finset.card he
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at hc
    have hpref := hdense (q - 1) (by omega)
    have hcLow := hbi.2.2.2.1
    have hbEven := hbi.1
    clear * - hc hpref hcLow hbEven hqeq hqbound htr hdEq hrd hEd hpt hpr hqpos
    dsimp only [p] at *
    omega
  have htEq : t = 3 * b + 2 := by dsimp [p] at *; omega
  have hrEq : r = 3 * (b / 2) + 1 := by omega
  refine ⟨huEven, by dsimp [p] at hdEq; omega, htEq, ?_, ?_⟩
  · intro x hx
    exact hlowPresent x (by omega) (by dsimp [p] at *; omega)
  · intro x hx hy
    exact hpres x hx (by omega)

def no_adjacent (C : Finset ℕ) (n a b d u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (ha : 0 < a) (hab : a < b) (hbd : b < d) (hdN : d  ≤  2 * n - 2)
    (hu : 1  ≤  u) (hub : u + 1  ≤  b)
    (hamiss : a ∉ restrictedSumset C) (hbmiss : b ∉ restrictedSumset C)
    (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht1miss : 2 * n - 2 + u + 1 ∉ restrictedSumset C) : False := by
  have hs := adjacent_structure C n b d u hn h0 hdense (by omega) hbd hdN hu hub hbmiss hdmiss htmiss ht1miss
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense (by omega) (by omega) hbmiss
  exact hamiss (interval_restricted_mem C 0 (b / 2) a (fun x _ hx => hs.2.2.2.1 x hx)
    (by omega) (by omega))

def spaced_card (B : Finset ℕ) (b : ℕ)
    (hb : ∀ x ∈ B, 1  ≤  x ∧ x  ≤  b)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x < y → x + 3  ≤  y) :
    B.card  ≤  (b + 2) / 3 := by
  have hi : Set.InjOn (fun x => (x - 1) / 3) (B : Set ℕ) := by
    intro x hx y hy he
    have hxb := hb x hx
    have hyb := hb y hy
    change (x - 1) / 3 = (y - 1) / 3 at he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hh := hs x hx y hy hlt
      omega
    · have hh := hs y hy x hx hgt
      omega
  have hc := Finset.card_le_card_of_injOn (fun x => (x - 1) / 3)
    (t := Finset.range ((b + 2) / 3)) (by
      intro x hx
      have hxb := hb x hx
      apply Finset.mem_range.mpr
      change (x - 1) / 3 < (b + 2) / 3
      omega) hi
  simpa only [Finset.card_range] using hc

def count_three_regions (C : Finset ℕ) (n b l : ℕ) (hc : C.card = n)
    (hl : l ∉ C) (hNl : 2 * n  ≤  l) (hb : b % 2 = 0)
    (hprefix : (C ∩ Finset.Icc 0 b).card = b / 2 + 1)
    (hhigh : (2 * b) / 3  ≤  ((Finset.Icc 1 b).filter
      (fun u => 2 * n - 2 + u ∈ restrictedSumset C)).card) :
    3 * n + b / 6  ≤  (restrictedSumset (insert l C)).card +
      (Finset.Icc 1 (2 * n - 2) \ restrictedSumset C).card + 3 := by
  let N := 2 * n - 2
  let S := restrictedSumset C
  let L := S ∩ Finset.Icc 1 N
  let D := (Finset.Icc 1 b).filter (fun u => N + u ∈ S)
  let H := D.image (fun u => N + u)
  let T := (C \ Finset.Icc 0 b).image (fun x => l + x)
  have hLow (x : ℕ) (hx : x ∈ L) : x ∈ S ∧ 1  ≤  x ∧ x  ≤  N := by
    obtain ⟨hxS, hxI⟩ := Finset.mem_inter.mp hx
    exact ⟨hxS, Finset.mem_Icc.mp hxI⟩
  have hHigh (x : ℕ) (hx : x ∈ H) : x ∈ S ∧ N < x ∧ x  ≤  N + b := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨huI, huS⟩ := Finset.mem_filter.mp hu
    have hi := Finset.mem_Icc.mp huI
    exact ⟨huS, by omega, by omega⟩
  have hTop (x : ℕ) (hx : x ∈ T) : N + b < x ∧ x ∈ restrictedSumset (insert l C) := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨haC, haI⟩ := Finset.mem_sdiff.mp ha
    have hba : b < a := by
      by_contra hn
      exact haI (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    refine ⟨by dsimp [N]; omega, ?_⟩
    exact add_mem_restrictedSumset (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem haC) (fun he => hl (he ▸ haC))
  have hLH : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hi := hLow x hx
    have hj := hHigh x hy
    omega
  have hLT : Disjoint (L ∪ H) T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have ht := hTop x hy
    rcases Finset.mem_union.mp hx with hxL | hxH
    · have hi := hLow x hxL
      omega
    · have hi := hHigh x hxH
      omega
  have hsub : L ∪ H ∪ T ⊆ restrictedSumset (insert l C) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxLH | hxT
    · rcases Finset.mem_union.mp hxLH with hxL | hxH
      · exact restricted_mono (Finset.subset_insert _ _) (hLow x hxL).1
      · exact restricted_mono (Finset.subset_insert _ _) (hHigh x hxH).1
    · exact (hTop x hxT).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hLT, Finset.card_union_of_disjoint hLH] at hcard
  have hHc : H.card = D.card := Finset.card_image_of_injective _ (add_right_injective N)
  have hTc : T.card + (C ∩ Finset.Icc 0 b).card = n := by
    rw [Finset.card_image_of_injective _ (add_right_injective l)]
    simpa only [hc] using Finset.card_sdiff_add_card_inter C (Finset.Icc 0 b)
  have hLc := Finset.card_sdiff_add_card_inter (Finset.Icc 1 N) S
  rw [Nat.card_Icc, Finset.inter_comm (Finset.Icc 1 N) S] at hLc
  change (Finset.Icc 1 N \ S).card + L.card = N + 1 - 1 at hLc
  change (2 * b) / 3  ≤  D.card at hhigh
  change 3 * n + b / 6  ≤  (restrictedSumset (insert l C)).card + (Finset.Icc 1 N \ S).card + 3
  have hn : 1  ≤  n := by omega
  clear * - hcard hHc hTc hLc hhigh hb hprefix hn
  dsimp only [N] at *
  omega

def doubling_card_bound (B : Finset ℕ) (b : ℕ)
    (hb : ∀ x ∈ B, 2  ≤  x ∧ x  ≤  b)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x < y → 2 * x + 2  ≤  y) :
    2 ^ (B.card + 1)  ≤  b + 2 := by
  have main : ∀ c : ℕ, ∀ D : Finset ℕ, D.card = c → ∀ z : ℕ,
      (∀ x ∈ D, 2  ≤  x ∧ x  ≤  z) →
      (∀ x ∈ D, ∀ y ∈ D, x < y → 2 * x + 2  ≤  y) → 2 ^ (c + 1)  ≤  z + 2 := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro D hc z hz hspace
      by_cases hD : D.Nonempty
      · let m := D.max' hD
        have hm : m ∈ D := D.max'_mem hD
        have hmz := hz m hm
        have hec := Finset.card_erase_of_mem hm
        have hcpos : 0 < c := by simpa only [hc] using Finset.card_pos.mpr hD
        have hrec := ih (D.erase m).card (by omega) (D.erase m) rfl ((m - 2) / 2) (by
          intro x hx
          have hxD := Finset.mem_of_mem_erase hx
          have hxne := Finset.ne_of_mem_erase hx
          have hxm := D.le_max' x hxD
          have hstep := hspace x hxD m hm (by omega)
          exact ⟨(hz x hxD).1, by omega⟩) (by
          intro x hx y hy hxy
          exact hspace x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        by_cases hc1 : c = 1
        · rw [hc1]
          norm_num
          omega
        · have hpow : 2 ^ (c + 1) = 2 * 2 ^ ((D.erase m).card + 1) := by
            have he : c = (D.erase m).card + 1 := by omega
            rw [he, pow_succ]
            omega
          rw [hpow]
          have hEpos : 0 < (D.erase m).card := by omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hEpos
          have hxD := Finset.mem_of_mem_erase hx
          have hxm := D.le_max' x hxD
          have hxne := Finset.ne_of_mem_erase hx
          have hstep := hspace x hxD m hm (by omega)
          omega
      · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
        have hc0 : c = 0 := by simpa only [hDe, Finset.card_empty] using hc.symm
        rw [hc0]
        norm_num
  exact main B.card B rfl b hb hs

def reflected_prefix (C : Finset ℕ) (b : ℕ) (hb : 4  ≤  b) (hbe : b % 2 = 0)
    (h0 : 0 ∈ C) (h1 : 1 ∈ C) (hm : b / 2 ∈ C)
    (hr : ∀ x  ≤  b, x  ≠  b / 2 → (x ∈ C ↔ b - x ∉ C)) :
    C ∩ Finset.Icc 0 b = {0, 1, b / 2} ∪ (C ∩ Finset.Icc 2 (b / 2 - 1)) ∪
      ((Finset.Icc 2 (b / 2 - 1) \ (C ∩ Finset.Icc 2 (b / 2 - 1))).image (fun x => b - x)) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
    have hxb := (Finset.mem_Icc.mp hxI).2
    by_cases hx0 : x = 0
    · subst x
      simp
    by_cases hx1 : x = 1
    · subst x
      simp
    by_cases hxm : x = b / 2
    · subst x
      simp
    by_cases hxlo : x < b / 2
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_Icc.mpr (by omega)⟩
    · apply Finset.mem_union_right
      have hyNot := (hr x hxb hxm).mp hxC
      have hxNotb : x  ≠  b := by
        intro he
        have hy0 : b - x = 0 := by omega
        exact hyNot (hy0.symm ▸ h0)
      have hxNotb1 : x  ≠  b - 1 := by
        intro he
        have hy1 : b - x = 1 := by omega
        exact hyNot (hy1.symm ▸ h1)
      refine Finset.mem_image.mpr ⟨b - x, Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr (by omega), ?_⟩, by omega⟩
      exact fun hh => hyNot (Finset.mem_inter.mp hh).1
  · intro hx
    rcases Finset.mem_union.mp hx with hxL | hxR
    · rcases Finset.mem_union.mp hxL with hxF | hxC
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases hxF with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h0, Finset.mem_Icc.mpr (by omega)⟩
        · exact Finset.mem_inter.mpr ⟨h1, Finset.mem_Icc.mpr (by omega)⟩
        · exact Finset.mem_inter.mpr ⟨hm, Finset.mem_Icc.mpr (by omega)⟩
      · obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hxC
        have hi := Finset.mem_Icc.mp hxI
        exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_Icc.mpr (by omega)⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxR
      obtain ⟨hyI, hyN⟩ := Finset.mem_sdiff.mp hy
      have hyb := Finset.mem_Icc.mp hyI
      have hyNot : y ∉ C := fun hyC => hyN (Finset.mem_inter.mpr ⟨hyC, hyI⟩)
      have hxC : b - y ∈ C := by
        by_contra hxN
        exact hyNot ((hr y (by omega) (by omega)).mpr hxN)
      exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_Icc.mpr (by omega)⟩

def restricted_prefix (C : Finset ℕ) (b s : ℕ) (hs : s  ≤  b) :
    s ∈ restrictedSumset (C ∩ Finset.Icc 0 b) ↔ s ∈ restrictedSumset C := by
  constructor
  · intro h
    exact restricted_mono Finset.inter_subset_left h
  · intro h
    obtain ⟨x, hx, y, hy, hn, he⟩ := mem_restricted.mp h
    exact mem_restricted.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩,
      y, Finset.mem_inter.mpr ⟨hy, Finset.mem_Icc.mpr (by omega)⟩, hn, he⟩

def prefix_holes (C : Finset ℕ) (b : ℕ) :
    Finset.Icc 1 b \ restrictedSumset (C ∩ Finset.Icc 0 b) =
      Finset.Icc 1 b \ restrictedSumset C := by
  ext s
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hsI, hsR⟩
    exact ⟨hsI, fun h => hsR ((restricted_prefix C b s (Finset.mem_Icc.mp hsI).2).mpr h)⟩
  · rintro ⟨hsI, hsR⟩
    exact ⟨hsI, fun h => hsR ((restricted_prefix C b s (Finset.mem_Icc.mp hsI).2).mp h)⟩

def power_linear (h : ℕ) (hh : 5  ≤  h) : 6 * h + 2  ≤  2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ]
    omega

def prefix_prefix (C : Finset ℕ) (b t : ℕ) (ht : t  ≤  b) :
    (C ∩ Finset.Icc 0 b) ∩ Finset.Icc 0 t = C ∩ Finset.Icc 0 t := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hx, h0, hb⟩, ht⟩
    exact ⟨hx, ht⟩
  · rintro ⟨hx, h0, hxt⟩
    exact ⟨⟨hx, h0, by omega⟩, h0, hxt⟩

def outside_partition_count (C : Finset ℕ) (N l : ℕ) (hl : l ∉ C) (hNl : N < l) :
    (restrictedSumset (insert l C)).card + (Finset.Icc 1 N \ restrictedSumset C).card =
      N + C.card + ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)).card := by
  let S := restrictedSumset C
  let T := C.image (fun x => l + x)
  let L := S ∩ Finset.Icc 1 N
  let H := (S \ T).filter (fun s => N < s)
  have he : S \ T = L ∪ H := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsS, hsT⟩ := Finset.mem_sdiff.mp hs
      by_cases hsn : N < s
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsS, hsT⟩, hsn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨hsS, Finset.mem_Icc.mpr ⟨restricted_pos hsS, by omega⟩⟩)
    · intro hs
      rcases Finset.mem_union.mp hs with hsL | hsH
      · obtain ⟨hsS, hsI⟩ := Finset.mem_inter.mp hsL
        have hb := Finset.mem_Icc.mp hsI
        refine Finset.mem_sdiff.mpr ⟨hsS, ?_⟩
        intro hsT
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hsT
        omega
      · exact (Finset.mem_filter.mp hsH).1
  have hd : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hb := Finset.mem_Icc.mp (Finset.mem_inter.mp hs).2
    have htN := (Finset.mem_filter.mp ht).2
    omega
  have hc := Finset.card_sdiff_add_card_inter S T
  have hu := Finset.card_union_add_card_inter S T
  have htc : T.card = C.card := Finset.card_image_of_injective _ (add_right_injective l)
  have hpc := Finset.card_sdiff_add_card_inter (Finset.Icc 1 N) S
  rw [Nat.card_Icc, Finset.inter_comm (Finset.Icc 1 N) S] at hpc
  have hec : (S \ T).card = L.card + H.card := by rw [he, Finset.card_union_of_disjoint hd]
  rw [restricted_insert C l hl]
  change (S ∪ T).card + (Finset.Icc 1 N \ S).card = N + C.card + H.card
  change (Finset.Icc 1 N \ S).card + L.card = N + 1 - 1 at hpc
  omega

def density_support (C : Finset ℕ) (n : ℕ) (hn : 2  ≤  n) (hc : C.card = n)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card) :
    ∀ x ∈ C, x  ≤  2 * n - 3 := by
  have hp := hdense (2 * n - 3) (by omega)
  have he : C ∩ Finset.Icc 0 (2 * n - 3) = C :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  intro x hx
  have hxI := (Finset.mem_inter.mp (he.symm ▸ hx)).2
  exact (Finset.mem_Icc.mp hxI).2

def one_mem_of_density (C : Finset ℕ) (n : ℕ) (hn : 2  ≤  n) (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card) : 1 ∈ C := by
  exact missing_successor C (2 * n - 2) 0 hdense (by omega) (by simp [h0])

def prefix_membership (C P : Finset ℕ) (b : ℕ) (hp : C ∩ Finset.Icc 0 b = P)
    (x : ℕ) (hx : x  ≤  b) : x ∈ C ↔ x ∈ P := by
  rw [← hp]
  simp only [Finset.mem_inter, Finset.mem_Icc, Nat.zero_le, hx, and_self, and_true]

def offset_translate_iff (C P : Finset ℕ) (b delta u : ℕ)
    (hp : C ∩ Finset.Icc 0 b = P) (hu : u  ≤  b + delta) :
    u ∈ C.image (fun x => delta + x) ↔ delta  ≤  u ∧ u - delta ∈ P := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have hxu : x  ≤  b := by omega
    have hxp := (prefix_membership C P b hp x hxu).mp hx
    have hxEq : u - delta = x := by omega
    exact ⟨by omega, hxEq.symm ▸ hxp⟩
  · rintro ⟨hd, hxP⟩
    have hxC := (prefix_membership C P b hp (u - delta) (by omega)).mpr hxP
    exact Finset.mem_image.mpr ⟨u - delta, hxC, by omega⟩

def offset_outside_card (C D : Finset ℕ) (N l delta : ℕ) (hl : l = N + delta)
    (hD : ∀ u ∈ D, 0 < u ∧ N + u ∈ restrictedSumset C) :
    (D \ C.image (fun x => delta + x)).card  ≤ 
      ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)).card := by
  apply Finset.card_le_card_of_injOn (fun u => N + u)
  · intro u hu
    dsimp only
    obtain ⟨huD, huT⟩ := Finset.mem_sdiff.mp hu
    have hi := hD u huD
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi.2, ?_⟩, by omega⟩
    intro hsT
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hsT
    exact huT (Finset.mem_image.mpr ⟨x, hx, by omega⟩)
  · intro x hx y hy he
    change N + x = N + y at he
    omega

def odd_high_reflection (C : Finset ℕ) (n : ℕ) (hn : 2  ≤  n) (hc : C.card = n)
    (hbound : ∀ x ∈ C, x  ≤  2 * n - 3)
    (hmiss : 2 * n - 1 ∉ restrictedSumset C) :
    ∀ x  ≤  2 * n - 1, (x ∈ C ↔ 2 * n - 1 - x ∉ C) := by
  have he : C ∩ Finset.Icc 0 (2 * n - 1) = C := by
    apply Finset.inter_eq_left.mpr
    intro x hx
    have hb := hbound x hx
    exact Finset.mem_Icc.mpr (by omega)
  have hr := interval_reflection C 0 (2 * n - 1) (by omega) hmiss (by
    rw [Nat.sub_zero, he, hc, Nat.card_Icc]
    omega)
  simp only [Nat.sub_zero] at hr
  intro x hx
  have hh := hr.1 x (by omega) hx
  constructor
  · intro hxC hyC
    have hd := hh.2.mp ⟨hxC, hyC⟩
    omega
  · intro hyC
    exact hh.1.resolve_right hyC

def high_descent (C : Finset ℕ) (n t x : ℕ) (hn : 2  ≤  n) (hc : C.card = n)
    (hbound : ∀ a ∈ C, a  ≤  2 * n - 3)
    (hfirst : 2 * n - 1 ∉ restrictedSumset C)
    (hmiss : 2 * n - 2 + t ∉ restrictedSumset C)
    (hx : x ∈ C) (hlo : t  ≤  x + 1) (hhi : x  ≤  2 * n - 3)
    (hne : 2 * x  ≠  2 * n - 2 + t) : x + 1 - t ∈ C := by
  have hy : 2 * n - 2 + t - x ∉ C := by
    intro hy
    have hh := add_mem_restrictedSumset hx hy (by omega)
    have he : x + (2 * n - 2 + t - x) = 2 * n - 2 + t := by omega
    exact hmiss (he ▸ hh)
  have hr := odd_high_reflection C n hn hc hbound hfirst (x + 1 - t) (by omega)
  apply hr.mpr
  have he : 2 * n - 1 - (x + 1 - t) = 2 * n - 2 + t - x := by omega
  rwa [he]

def outside_offset_mem (C : Finset ℕ) (N l delta u : ℕ) (hl : l = N + delta)
    (hu : 0 < u) (hs : N + u ∈ restrictedSumset C)
    (hout : u ∉ C.image (fun x => delta + x)) :
    N + u ∈ ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hs, ?_⟩, by omega⟩
  intro ht
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
  exact hout (Finset.mem_image.mpr ⟨x, hx, by omega⟩)

def missing_if_no_outside (C : Finset ℕ) (N l delta u : ℕ) (hl : l = N + delta)
    (hu : 0 < u) (hout : u ∉ C.image (fun x => delta + x))
    (hzero : ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)).card = 0) :
    N + u ∉ restrictedSumset C := by
  intro hs
  have hh := Finset.card_pos.mpr ⟨N + u, outside_offset_mem C N l delta u hl hu hs hout⟩
  omega

def after_missing_next (C : Finset ℕ) (N b : ℕ)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : b % 2 = 0) (hbN : b + 3  ≤  N)
    (hc : (C ∩ Finset.Icc 0 b).card = b / 2 + 1) : b + 2 ∈ C ∨ b + 3 ∈ C := by
  by_contra hh
  have hnot2 : b + 2 ∉ C := fun h => hh (Or.inl h)
  have hnot3 : b + 3 ∉ C := fun h => hh (Or.inr h)
  have hsub : C ∩ Finset.Icc (b + 1) (b + 3) ⊆ {b + 1} := by
    intro x hx
    obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
    have hi := Finset.mem_Icc.mp hxI
    have hn2 : x  ≠  b + 2 := fun he => hnot2 (he ▸ hxC)
    have hn3 : x  ≠  b + 3 := fun he => hnot3 (he ▸ hxC)
    exact Finset.mem_singleton.mpr (by omega)
  have hupper : (C ∩ Finset.Icc (b + 1) (b + 3)).card  ≤  1 :=
    (Finset.card_le_card hsub).trans (by simp)
  have hsplit := prefix_split C b (b + 3) (by omega)
  have hd := hdense (b + 3) hbN
  omega

def spacing_trace (Q E T : Finset ℕ) (k : ℕ) (R : Finset ℕ → Prop)
    (hT : T ⊆ Q) (hE : E.card  ≤  k)
    (hs : ∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3  ≤  y)
    (htest : ∀ F ∈ T.powerset, F.card  ≤  k →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3  ≤  y) → F.card = k ∧ R F) : R E := by
  classical
  let F := E ∩ T
  have hsub : F ⊆ E := Finset.inter_subset_left
  have hcard : F.card  ≤  k := (Finset.card_le_card hsub).trans hE
  have hf := htest F (Finset.mem_powerset.mpr Finset.inter_subset_right) hcard (by
    intro x hx y hy hxy
    have hmem (z : ℕ) (hz : z ∈ T \ F) : z ∈ Q \ E := by
      obtain ⟨hzT, hzF⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨hT hzT, fun hzE => hzF (Finset.mem_inter.mpr ⟨hzE, hzT⟩)⟩
    exact hs x (hmem x hx) y (hmem y hy) hxy)
  have heq : F = E := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact heq ▸ hf.2


def prefixList (b : ℕ) (y : List ℕ) : List ℕ :=
  [0, 1, b / 2] ++ y ++
    ((List.range' 2 (b / 2 - 2)).filter (fun x => !y.contains x)).map (fun x => b - x)

def sumContains (p : List ℕ) (z : ℕ) : Bool :=
  p.any (fun x => p.any (fun y => decide (x ≠ y ∧ x + y = z)))

def prefixValid (b h : ℕ) (p : List ℕ) : Bool :=
  (List.range (b + 1)).all (fun t =>
    decide (t + 2 ≤ 2 * (p.dedup.filter (fun x => decide (x ≤ t))).length)) &&
  (if h = 0 then (List.range 8).all (fun x => decide (p.contains x = ([0,1,3,5,6,7] : List ℕ).contains x)) else if h = 2 then p.contains 2 else
    p.contains 2 || (p.contains 3 && p.contains 4 && p.contains 5)) &&
  decide (((List.range' 1 b).filter (fun z => !sumContains p z)).length = (if h = 0 then 2 else h - 1))

def prefixList_finset (b : ℕ) (hb : 4 ≤ b) (y : List ℕ) :
    (prefixList b y).toFinset = {0, 1, b / 2} ∪ y.toFinset ∪
      ((Finset.Icc 2 (b / 2 - 1) \ y.toFinset).image (fun x => b - x)) := by
  have hr : (List.range' 2 (b / 2 - 2)).toFinset = Finset.Icc 2 (b / 2 - 1) := by
    ext x
    simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  have hm (x : ℕ) : x ∈ List.range' 2 (b / 2 - 2) ↔ x ∈ Finset.Icc 2 (b / 2 - 1) := by
    rw [← hr, List.mem_toFinset]
  ext x
  simp [prefixList, hm]

def sumContains_iff (p : List ℕ) (z : ℕ) :
    sumContains p z = true ↔ z ∈ restrictedSumset p.toFinset := by
  simp [sumContains, restrictedSumset, List.any_eq_true, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product]
  aesop

def prefixValid_iff (b h : ℕ) (p : List ℕ) :
    prefixValid b h p = true ↔
      (∀ t ∈ Finset.range (b + 1), t + 2 ≤ 2 * (p.toFinset ∩ Finset.Icc 0 t).card) ∧
      (if h = 0 then p.toFinset ∩ Finset.Icc 0 7 = {0,1,3,5,6,7} else if h = 2 then 2 ∈ p.toFinset else
        2 ∈ p.toFinset ∨ (3 ∈ p.toFinset ∧ 4 ∈ p.toFinset ∧ 5 ∈ p.toFinset)) ∧
      (Finset.Icc 1 b \ restrictedSumset p.toFinset).card = (if h = 0 then 2 else h - 1) := by
  have hcount (t : ℕ) : (p.dedup.filter (fun x => decide (x ≤ t))).length =
      (p.toFinset ∩ Finset.Icc 0 t).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_dedup p).filter _)]
    congr 1
    ext x
    simp
  have hholes : ((List.range' 1 b).filter (fun z => !sumContains p z)).length =
      (Finset.Icc 1 b \ restrictedSumset p.toFinset).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range' (s := 1) (n := b)).filter _)]
    congr 1
    ext x
    have hn : sumContains p x = false ↔ x ∉ restrictedSumset p.toFinset := by
      rw [← sumContains_iff]
      cases sumContains p x <;> simp
    simp [List.mem_range'_1, hn]
    omega
  have hexc : ((List.range 8).all (fun x => decide (p.contains x =
      ([0,1,3,5,6,7] : List ℕ).contains x))) = true ↔
      p.toFinset ∩ Finset.Icc 0 7 = {0,1,3,5,6,7} := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro hh
      ext x
      by_cases hx : x < 8
      · have he := hh x hx
        have hb : p.contains x = true ↔ ([0,1,3,5,6,7] : List ℕ).contains x = true := by rw [he]
        simpa [show x ≤ 7 by omega] using hb
      · have hx7 : ¬ x ≤ 7 := by omega
        simp [hx7]
        omega
    · intro hh x hx
      have he := Finset.ext_iff.mp hh x
      have hb : p.contains x = true ↔ ([0,1,3,5,6,7] : List ℕ).contains x = true := by
        simpa [show x ≤ 7 by omega] using he
      cases hp : p.contains x <;> cases hq : ([0,1,3,5,6,7] : List ℕ).contains x <;> simp_all
  simp only [prefixValid, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, hcount, hholes, Finset.mem_range]
  by_cases hz : h = 0
  · simp only [hz, ite_true, hexc, and_assoc]
  · by_cases hh : h = 2 <;> simp [hz, hh, and_assoc]

def prefix_cover_from_list (b h : ℕ) (hb : 4 ≤ b)
    (base domain : List ℕ) (allowed : List (List ℕ))
    (hc : domain.sublists.all (fun y =>
      !prefixValid b h (prefixList b (base ++ y)) ||
        allowed.any (fun a => decide (base ++ y = a))) = true)
    (Z : Finset ℕ) (hZ : Z ⊆ domain.toFinset)
    (hv : let Y := base.toFinset ∪ Z
      let P := ({0, 1, b / 2} : Finset ℕ) ∪ Y ∪
        ((Finset.Icc 2 (b / 2 - 1) \ Y).image (fun x => b - x))
      (∀ t ∈ Finset.range (b + 1), t + 2 ≤ 2 * (P ∩ Finset.Icc 0 t).card) ∧
        (if h = 0 then P ∩ Finset.Icc 0 7 = {0,1,3,5,6,7} else if h = 2 then 2 ∈ P else 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧
        (Finset.Icc 1 b \ restrictedSumset P).card = (if h = 0 then 2 else h - 1)) :
    base.toFinset ∪ Z ∈ allowed.map List.toFinset := by
  classical
  let y := domain.filter (fun x => decide (x ∈ Z))
  have hy : y ∈ domain.sublists := List.mem_sublists.mpr List.filter_sublist
  have he : y.toFinset = Z := by
    ext x
    simp only [y, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => hx.2, fun hx => ⟨List.mem_toFinset.mp (hZ hx), hx⟩⟩
  have hp : (prefixList b (base ++ y)).toFinset =
      {0, 1, b / 2} ∪ (base.toFinset ∪ Z) ∪
      ((Finset.Icc 2 (b / 2 - 1) \ (base.toFinset ∪ Z)).image (fun x => b - x)) := by
    rw [prefixList_finset b hb, List.toFinset_append, he]
  have hvb : prefixValid b h (prefixList b (base ++ y)) = true := by
    rw [prefixValid_iff, hp]
    exact hv
  have hc' := List.all_eq_true.mp hc y hy
  simp only [hvb, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨a, ha, heq⟩ := hc'
  apply List.mem_map.mpr
  refine ⟨a, ha, ?_⟩
  rw [← heq, List.toFinset_append, he]

def traceValid (b delta k : ℕ) (p t : List ℕ) (allowed : List (List ℕ)) : Bool :=
  t.all (fun x => decide (1 ≤ x ∧ x ≤ b) &&
    !(p.any (fun y => decide (delta + y = x)))) &&
  t.sublists.all (fun f =>
    if decide (f.dedup.length ≤ k) &&
      (t.filter (fun x => !f.contains x)).all (fun x =>
        (t.filter (fun x => !f.contains x)).all (fun y => decide (x < y → x + 3 ≤ y)))
    then decide (f.dedup.length = k) && allowed.any (fun a => decide (f = a))
    else true)

def trace_from_list (b delta k : ℕ) (p t : List ℕ) (allowed : List (List ℕ))
    (hc : traceValid b delta k p t allowed = true) :
    t.toFinset ⊆ Finset.Icc 1 b \ p.toFinset.image (fun x => delta + x) ∧
    ∀ F ∈ t.toFinset.powerset, F.card ≤ k →
      (∀ x ∈ t.toFinset \ F, ∀ y ∈ t.toFinset \ F, x < y → x + 3 ≤ y) →
      F.card = k ∧ F ∈ allowed.map List.toFinset := by
  classical
  simp only [traceValid, Bool.and_eq_true] at hc
  obtain ⟨hcT, hcF⟩ := hc
  constructor
  · intro x hx
    have hh := List.all_eq_true.mp hcT x (List.mem_toFinset.mp hx)
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, decide_eq_false_iff_not, Finset.mem_sdiff,
      Finset.mem_Icc, Finset.mem_image, List.mem_toFinset, not_exists,
      not_and] using hh
  · intro F hF hcard hspace
    let f := t.filter (fun x => decide (x ∈ F))
    have hf : f ∈ t.sublists := List.mem_sublists.mpr List.filter_sublist
    have he : f.toFinset = F := by
      ext x
      simp only [f, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun hx => hx.2, fun hx =>
        ⟨List.mem_toFinset.mp (Finset.mem_powerset.mp hF hx), hx⟩⟩
    have hrem (x : ℕ) : x ∈ t.filter (fun x => !f.contains x) ↔ x ∈ t.toFinset \ F := by
      rw [← he]
      simp
    have hsmall : decide (f.dedup.length ≤ k) = true := by
      simpa only [decide_eq_true_eq, ← List.card_toFinset, he] using hcard
    have hsp : (t.filter (fun x => !f.contains x)).all (fun x =>
        (t.filter (fun x => !f.contains x)).all (fun y => decide (x < y → x + 3 ≤ y))) = true := by
      simpa only [List.all_eq_true, hrem, decide_eq_true_eq] using hspace
    have hh := List.all_eq_true.mp hcF f hf
    simp only [hsmall, hsp, true_and, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true] at hh
    constructor
    · simpa only [← List.card_toFinset, he] using hh.1
    · obtain ⟨a, ha, hfa⟩ := hh.2
      exact List.mem_map.mpr ⟨a, ha, by rw [← hfa, he]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_2_4 :
    ∀ Y ∈ (Finset.Icc 2 (4/2-1)).powerset,
    let P := ({0,1,4 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (4 / 2 - 1) \ Y).image (fun x => 4 - x))
    (∀ t ∈ Finset.range (4+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      2 ∈ P ∧ (Finset.Icc 1 4 \ restrictedSumset P).card = 1 →
      Y = ∅ := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([] : List ℕ).sublists.all (fun y =>
      !prefixValid 4 2 (prefixList 4 ([] ++ y)) ||
        ([[]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([] : List ℕ).toFinset = Finset.Icc 2 1 := by decide
  have hz : Y ⊆ ([] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 4 2 (by omega) [] [] [[]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_2_4_0 :
    ∀ delta ∈ Finset.Icc 2 (4+1),
    let P := ({0,1,2} : Finset ℕ)
    let T := (if delta = 2 then ∅ else if delta = 3 then {1,2} else if delta = 4 then {1,2} else {1,2} : Finset ℕ)
    T ⊆ Finset.Icc 1 4 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 0 ∧ (delta = 2 ∧ ((P = {0,1,2} ∧ F = ∅))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 4).all (fun delta => traceValid 4 delta 0 [0, 1, 2] (if delta = 2 then [] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else [1,2])
      (if delta = 2 then [[]] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 4 delta 0 [0, 1, 2] (if delta = 2 then [] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else [1,2])
    (if delta = 2 then [[]] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      List.toFinset_cons, List.toFinset_nil, or_false] at hallowed
    rcases hallowed with rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_2_4 :
    ∀ Y ∈ (Finset.Icc 2 (4/2-1)).powerset,
    let P := ({0,1,4 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (4 / 2 - 1) \ Y).image (fun x => 4 - x))
    if (∀ t ∈ Finset.range (4+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      2 ∈ P ∧ (Finset.Icc 1 4 \ restrictedSumset P).card = 1 then
    ∀ delta ∈ Finset.Icc 2 (4+1),
    let Q := Finset.Icc 1 4 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 1, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      delta = 2 ∧ ((P = {0,1,2} ∧ E = ∅))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_2_4 Y hY hvalid
  rcases hcover with rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,4 / 2} : Finset ℕ) ∪ ∅ ∪
      ((Finset.Icc 2 (4 / 2 - 1) \ ∅).image (fun x => 4 - x)) = {0,1,2} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  0 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_2_4_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_2_6 :
    ∀ Y ∈ (Finset.Icc 2 (6/2-1)).powerset,
    let P := ({0,1,6 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (6 / 2 - 1) \ Y).image (fun x => 6 - x))
    (∀ t ∈ Finset.range (6+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      2 ∈ P ∧ (Finset.Icc 1 6 \ restrictedSumset P).card = 1 →
      Y = {2} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2] : List ℕ).sublists.all (fun y =>
      !prefixValid 6 2 (prefixList 6 ([] ++ y)) ||
        ([[2]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2] : List ℕ).toFinset = Finset.Icc 2 2 := by decide
  have hz : Y ⊆ ([2] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 6 2 (by omega) [] [2] [[2]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_2_6_0 :
    ∀ delta ∈ Finset.Icc 2 (6+1),
    let P := ({0,1,2,3} : Finset ℕ)
    let T := (if delta = 2 then ∅ else if delta = 3 then {1,2} else if delta = 4 then {1,2} else if delta = 5 then {1,2} else if delta = 6 then {1,2} else {1,2} : Finset ℕ)
    T ⊆ Finset.Icc 1 6 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 0 ∧ (delta = 2 ∧ ((P = {0,1,2,3} ∧ F = ∅))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 6).all (fun delta => traceValid 6 delta 0 [0, 1, 2, 3] (if delta = 2 then [] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else [1,2])
      (if delta = 2 then [[]] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 6 delta 0 [0, 1, 2, 3] (if delta = 2 then [] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else [1,2])
    (if delta = 2 then [[]] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      List.toFinset_cons, List.toFinset_nil, or_false] at hallowed
    rcases hallowed with rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_2_6 :
    ∀ Y ∈ (Finset.Icc 2 (6/2-1)).powerset,
    let P := ({0,1,6 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (6 / 2 - 1) \ Y).image (fun x => 6 - x))
    if (∀ t ∈ Finset.range (6+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      2 ∈ P ∧ (Finset.Icc 1 6 \ restrictedSumset P).card = 1 then
    ∀ delta ∈ Finset.Icc 2 (6+1),
    let Q := Finset.Icc 1 6 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 1, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      delta = 2 ∧ ((P = {0,1,2,3} ∧ E = ∅))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_2_6 Y hY hvalid
  rcases hcover with rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,6 / 2} : Finset ℕ) ∪ {2} ∪
      ((Finset.Icc 2 (6 / 2 - 1) \ {2}).image (fun x => 6 - x)) = {0,1,2,3} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  0 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_2_6_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_2_8 :
    ∀ Y ∈ (Finset.Icc 2 (8/2-1)).powerset,
    let P := ({0,1,8 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (8 / 2 - 1) \ Y).image (fun x => 8 - x))
    (∀ t ∈ Finset.range (8+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      2 ∈ P ∧ (Finset.Icc 1 8 \ restrictedSumset P).card = 1 →
      Y = {2} ∨ Y = {2,3} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3] : List ℕ).sublists.all (fun y =>
      !prefixValid 8 2 (prefixList 8 ([] ++ y)) ||
        ([[2], [2, 3]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3] : List ℕ).toFinset = Finset.Icc 2 3 := by decide
  have hz : Y ⊆ ([2, 3] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 8 2 (by omega) [] [2, 3] [[2], [2, 3]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_2_8_0 :
    ∀ delta ∈ Finset.Icc 2 (8+1),
    let P := ({0,1,2,4,5} : Finset ℕ)
    let T := (if delta = 2 then ∅ else if delta = 3 then {1,2} else if delta = 4 then {1,2} else if delta = 5 then {1,2} else if delta = 6 then {1,2} else if delta = 7 then {1,2} else if delta = 8 then {1,2} else {1,2} : Finset ℕ)
    T ⊆ Finset.Icc 1 8 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 0 ∧ (delta = 2 ∧ ((P = {0,1,2,4,5} ∧ F = ∅))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 8).all (fun delta => traceValid 8 delta 0 [0, 1, 2, 4, 5] (if delta = 2 then [] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else [1,2])
      (if delta = 2 then [[]] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 8 delta 0 [0, 1, 2, 4, 5] (if delta = 2 then [] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else [1,2])
    (if delta = 2 then [[]] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      List.toFinset_cons, List.toFinset_nil, or_false] at hallowed
    rcases hallowed with rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_2_8_1 :
    ∀ delta ∈ Finset.Icc 2 (8+1),
    let P := ({0,1,2,3,4} : Finset ℕ)
    let T := (if delta = 2 then {7,8} else if delta = 3 then {1,2} else if delta = 4 then {1,2} else if delta = 5 then {1,2} else if delta = 6 then {1,2} else if delta = 7 then {1,2} else if delta = 8 then {1,2} else {1,2} : Finset ℕ)
    T ⊆ Finset.Icc 1 8 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 0 ∧ (delta = 2 ∧ ((P = {0,1,2,4,5} ∧ F = ∅))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 8).all (fun delta => traceValid 8 delta 0 [0, 1, 2, 3, 4] (if delta = 2 then [7,8] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else [1,2])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 8 delta 0 [0, 1, 2, 3, 4] (if delta = 2 then [7,8] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else [1,2])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_2_8 :
    ∀ Y ∈ (Finset.Icc 2 (8/2-1)).powerset,
    let P := ({0,1,8 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (8 / 2 - 1) \ Y).image (fun x => 8 - x))
    if (∀ t ∈ Finset.range (8+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      2 ∈ P ∧ (Finset.Icc 1 8 \ restrictedSumset P).card = 1 then
    ∀ delta ∈ Finset.Icc 2 (8+1),
    let Q := Finset.Icc 1 8 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 1, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      delta = 2 ∧ ((P = {0,1,2,4,5} ∧ E = ∅))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_2_8 Y hY hvalid
  rcases hcover with rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,8 / 2} : Finset ℕ) ∪ {2} ∪
      ((Finset.Icc 2 (8 / 2 - 1) \ {2}).image (fun x => 8 - x)) = {0,1,2,4,5} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  0 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_2_8_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,8 / 2} : Finset ℕ) ∪ {2,3} ∪
      ((Finset.Icc 2 (8 / 2 - 1) \ {2,3}).image (fun x => 8 - x)) = {0,1,2,3,4} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  0 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_2_8_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_2_10 :
    ∀ Y ∈ (Finset.Icc 2 (10/2-1)).powerset,
    let P := ({0,1,10 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (10 / 2 - 1) \ Y).image (fun x => 10 - x))
    (∀ t ∈ Finset.range (10+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      2 ∈ P ∧ (Finset.Icc 1 10 \ restrictedSumset P).card = 1 →
      Y = {2,3} ∨ Y = {2,4} ∨ Y = {2,3,4} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4] : List ℕ).sublists.all (fun y =>
      !prefixValid 10 2 (prefixList 10 ([] ++ y)) ||
        ([[2, 3], [2, 4], [2, 3, 4]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4] : List ℕ).toFinset = Finset.Icc 2 4 := by decide
  have hz : Y ⊆ ([2, 3, 4] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 10 2 (by omega) [] [2, 3, 4] [[2, 3], [2, 4], [2, 3, 4]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_2_10_0 :
    ∀ delta ∈ Finset.Icc 2 (10+1),
    let P := ({0,1,2,3,5,6} : Finset ℕ)
    let T := (if delta = 2 then {9,10} else if delta = 3 then {1,2} else if delta = 4 then {1,2} else if delta = 5 then {1,2} else if delta = 6 then {1,2} else if delta = 7 then {1,2} else if delta = 8 then {1,2} else if delta = 9 then {1,2} else if delta = 10 then {1,2} else {1,2} : Finset ℕ)
    T ⊆ Finset.Icc 1 10 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 0 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 10).all (fun delta => traceValid 10 delta 0 [0, 1, 2, 3, 5, 6] (if delta = 2 then [9,10] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else if delta = 9 then [1,2] else if delta = 10 then [1,2] else [1,2])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 10 delta 0 [0, 1, 2, 3, 5, 6] (if delta = 2 then [9,10] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else if delta = 9 then [1,2] else if delta = 10 then [1,2] else [1,2])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_2_10_1 :
    ∀ delta ∈ Finset.Icc 2 (10+1),
    let P := ({0,1,2,4,5,7} : Finset ℕ)
    let T := (if delta = 2 then {8,10} else if delta = 3 then {1,2} else if delta = 4 then {1,2} else if delta = 5 then {1,2} else if delta = 6 then {1,2} else if delta = 7 then {1,2} else if delta = 8 then {1,2} else if delta = 9 then {1,2} else if delta = 10 then {1,2} else {1,2} : Finset ℕ)
    T ⊆ Finset.Icc 1 10 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 0 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 10).all (fun delta => traceValid 10 delta 0 [0, 1, 2, 4, 5, 7] (if delta = 2 then [8,10] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else if delta = 9 then [1,2] else if delta = 10 then [1,2] else [1,2])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 10 delta 0 [0, 1, 2, 4, 5, 7] (if delta = 2 then [8,10] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else if delta = 9 then [1,2] else if delta = 10 then [1,2] else [1,2])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_2_10_2 :
    ∀ delta ∈ Finset.Icc 2 (10+1),
    let P := ({0,1,2,3,4,5} : Finset ℕ)
    let T := (if delta = 2 then {8,9} else if delta = 3 then {1,2} else if delta = 4 then {1,2} else if delta = 5 then {1,2} else if delta = 6 then {1,2} else if delta = 7 then {1,2} else if delta = 8 then {1,2} else if delta = 9 then {1,2} else if delta = 10 then {1,2} else {1,2} : Finset ℕ)
    T ⊆ Finset.Icc 1 10 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 0 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 10).all (fun delta => traceValid 10 delta 0 [0, 1, 2, 3, 4, 5] (if delta = 2 then [8,9] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else if delta = 9 then [1,2] else if delta = 10 then [1,2] else [1,2])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 10 delta 0 [0, 1, 2, 3, 4, 5] (if delta = 2 then [8,9] else if delta = 3 then [1,2] else if delta = 4 then [1,2] else if delta = 5 then [1,2] else if delta = 6 then [1,2] else if delta = 7 then [1,2] else if delta = 8 then [1,2] else if delta = 9 then [1,2] else if delta = 10 then [1,2] else [1,2])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_2_10 :
    ∀ Y ∈ (Finset.Icc 2 (10/2-1)).powerset,
    let P := ({0,1,10 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (10 / 2 - 1) \ Y).image (fun x => 10 - x))
    if (∀ t ∈ Finset.range (10+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      2 ∈ P ∧ (Finset.Icc 1 10 \ restrictedSumset P).card = 1 then
    ∀ delta ∈ Finset.Icc 2 (10+1),
    let Q := Finset.Icc 1 10 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 1, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_2_10 Y hY hvalid
  rcases hcover with rfl | rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,10 / 2} : Finset ℕ) ∪ {2,3} ∪
      ((Finset.Icc 2 (10 / 2 - 1) \ {2,3}).image (fun x => 10 - x)) = {0,1,2,3,5,6} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  0 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_2_10_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,10 / 2} : Finset ℕ) ∪ {2,4} ∪
      ((Finset.Icc 2 (10 / 2 - 1) \ {2,4}).image (fun x => 10 - x)) = {0,1,2,4,5,7} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  0 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_2_10_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,10 / 2} : Finset ℕ) ∪ {2,3,4} ∪
      ((Finset.Icc 2 (10 / 2 - 1) \ {2,3,4}).image (fun x => 10 - x)) = {0,1,2,3,4,5} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  0 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_2_10_2 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_3_6 :
    ∀ Y ∈ (Finset.Icc 2 (6/2-1)).powerset,
    let P := ({0,1,6 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (6 / 2 - 1) \ Y).image (fun x => 6 - x))
    (∀ t ∈ Finset.range (6+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 6 \ restrictedSumset P).card = 2 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2] : List ℕ).sublists.all (fun y =>
      !prefixValid 6 3 (prefixList 6 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2] : List ℕ).toFinset = Finset.Icc 2 2 := by decide
  have hz : Y ⊆ ([2] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 6 3 (by omega) [] [2] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_3_6 :
    ∀ Y ∈ (Finset.Icc 2 (6/2-1)).powerset,
    let P := ({0,1,6 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (6 / 2 - 1) \ Y).image (fun x => 6 - x))
    if (∀ t ∈ Finset.range (6+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 6 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ Finset.Icc 2 (6+1),
    let Q := Finset.Icc 1 6 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_3_6 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_3_8 :
    ∀ Y ∈ (Finset.Icc 2 (8/2-1)).powerset,
    let P := ({0,1,8 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (8 / 2 - 1) \ Y).image (fun x => 8 - x))
    (∀ t ∈ Finset.range (8+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 8 \ restrictedSumset P).card = 2 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3] : List ℕ).sublists.all (fun y =>
      !prefixValid 8 3 (prefixList 8 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3] : List ℕ).toFinset = Finset.Icc 2 3 := by decide
  have hz : Y ⊆ ([2, 3] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 8 3 (by omega) [] [2, 3] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_3_8 :
    ∀ Y ∈ (Finset.Icc 2 (8/2-1)).powerset,
    let P := ({0,1,8 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (8 / 2 - 1) \ Y).image (fun x => 8 - x))
    if (∀ t ∈ Finset.range (8+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 8 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ Finset.Icc 2 (8+1),
    let Q := Finset.Icc 1 8 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_3_8 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_3_10 :
    ∀ Y ∈ (Finset.Icc 2 (10/2-1)).powerset,
    let P := ({0,1,10 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (10 / 2 - 1) \ Y).image (fun x => 10 - x))
    (∀ t ∈ Finset.range (10+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 10 \ restrictedSumset P).card = 2 →
      Y = {2} ∨ Y = {3,4} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4] : List ℕ).sublists.all (fun y =>
      !prefixValid 10 3 (prefixList 10 ([] ++ y)) ||
        ([[2], [3, 4]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4] : List ℕ).toFinset = Finset.Icc 2 4 := by decide
  have hz : Y ⊆ ([2, 3, 4] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 10 3 (by omega) [] [2, 3, 4] [[2], [3, 4]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_10_0 :
    ∀ delta ∈ Finset.Icc 2 (10+1),
    let P := ({0,1,2,5,6,7} : Finset ℕ)
    let T := (if delta = 2 then {5,6} else if delta = 3 then {1,2,6,7} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 10 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0,1,2,5,6,7} ∧ F = {5}) ∨ (P = {0,1,2,5,6,7} ∧ F = {6}) ∨ (P = {0,1,3,4,5,8} ∧ F = {8}) ∨ (P = {0,1,3,4,5,8} ∧ F = {9}))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 10).all (fun delta => traceValid 10 delta 1 [0, 1, 2, 5, 6, 7] (if delta = 2 then [5,6] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else [1,2,3])
      (if delta = 2 then [[5], [6]] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 10 delta 1 [0, 1, 2, 5, 6, 7] (if delta = 2 then [5,6] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else [1,2,3])
    (if delta = 2 then [[5], [6]] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      List.toFinset_cons, List.toFinset_nil, or_false] at hallowed
    rcases hallowed with rfl | rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_10_1 :
    ∀ delta ∈ Finset.Icc 2 (10+1),
    let P := ({0,1,3,4,5,8} : Finset ℕ)
    let T := (if delta = 2 then {8,9} else if delta = 3 then {1,2,9,10} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 10 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0,1,2,5,6,7} ∧ F = {5}) ∨ (P = {0,1,2,5,6,7} ∧ F = {6}) ∨ (P = {0,1,3,4,5,8} ∧ F = {8}) ∨ (P = {0,1,3,4,5,8} ∧ F = {9}))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 10).all (fun delta => traceValid 10 delta 1 [0, 1, 3, 4, 5, 8] (if delta = 2 then [8,9] else if delta = 3 then [1,2,9,10] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else [1,2,3])
      (if delta = 2 then [[8], [9]] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 10 delta 1 [0, 1, 3, 4, 5, 8] (if delta = 2 then [8,9] else if delta = 3 then [1,2,9,10] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else [1,2,3])
    (if delta = 2 then [[8], [9]] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      List.toFinset_cons, List.toFinset_nil, or_false] at hallowed
    rcases hallowed with rfl | rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_3_10 :
    ∀ Y ∈ (Finset.Icc 2 (10/2-1)).powerset,
    let P := ({0,1,10 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (10 / 2 - 1) \ Y).image (fun x => 10 - x))
    if (∀ t ∈ Finset.range (10+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 10 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ Finset.Icc 2 (10+1),
    let Q := Finset.Icc 1 10 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      delta = 2 ∧ ((P = {0,1,2,5,6,7} ∧ E = {5}) ∨ (P = {0,1,2,5,6,7} ∧ E = {6}) ∨ (P = {0,1,3,4,5,8} ∧ E = {8}) ∨ (P = {0,1,3,4,5,8} ∧ E = {9}))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_3_10 Y hY hvalid
  rcases hcover with rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,10 / 2} : Finset ℕ) ∪ {2} ∪
      ((Finset.Icc 2 (10 / 2 - 1) \ {2}).image (fun x => 10 - x)) = {0,1,2,5,6,7} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_10_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,10 / 2} : Finset ℕ) ∪ {3,4} ∪
      ((Finset.Icc 2 (10 / 2 - 1) \ {3,4}).image (fun x => 10 - x)) = {0,1,3,4,5,8} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_10_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_3_12 :
    ∀ Y ∈ (Finset.Icc 2 (12/2-1)).powerset,
    let P := ({0,1,12 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (12 / 2 - 1) \ Y).image (fun x => 12 - x))
    (∀ t ∈ Finset.range (12+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 12 \ restrictedSumset P).card = 2 →
      Y = {2,5} ∨ Y = {3,4,5} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5] : List ℕ).sublists.all (fun y =>
      !prefixValid 12 3 (prefixList 12 ([] ++ y)) ||
        ([[2, 5], [3, 4, 5]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5] : List ℕ).toFinset = Finset.Icc 2 5 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 12 3 (by omega) [] [2, 3, 4, 5] [[2, 5], [3, 4, 5]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_12_0 :
    ∀ delta ∈ Finset.Icc 2 (12+1),
    let P := ({0,1,2,5,6,8,9} : Finset ℕ)
    let T := (if delta = 2 then {5,6} else if delta = 3 then {1,2,6,7} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 12 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0,1,2,5,6,8,9} ∧ F = {5}) ∨ (P = {0,1,2,5,6,8,9} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 12).all (fun delta => traceValid 12 delta 1 [0, 1, 2, 5, 6, 8, 9] (if delta = 2 then [5,6] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else [1,2,3])
      (if delta = 2 then [[5], [6]] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 12 delta 1 [0, 1, 2, 5, 6, 8, 9] (if delta = 2 then [5,6] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else [1,2,3])
    (if delta = 2 then [[5], [6]] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      List.toFinset_cons, List.toFinset_nil, or_false] at hallowed
    rcases hallowed with rfl | rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_12_1 :
    ∀ delta ∈ Finset.Icc 2 (12+1),
    let P := ({0,1,3,4,5,6,10} : Finset ℕ)
    let T := (if delta = 2 then {9,10,11} else if delta = 3 then {10,11,12} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 12 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0,1,2,5,6,8,9} ∧ F = {5}) ∨ (P = {0,1,2,5,6,8,9} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 12).all (fun delta => traceValid 12 delta 1 [0, 1, 3, 4, 5, 6, 10] (if delta = 2 then [9,10,11] else if delta = 3 then [10,11,12] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 12 delta 1 [0, 1, 3, 4, 5, 6, 10] (if delta = 2 then [9,10,11] else if delta = 3 then [10,11,12] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_3_12 :
    ∀ Y ∈ (Finset.Icc 2 (12/2-1)).powerset,
    let P := ({0,1,12 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (12 / 2 - 1) \ Y).image (fun x => 12 - x))
    if (∀ t ∈ Finset.range (12+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 12 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ Finset.Icc 2 (12+1),
    let Q := Finset.Icc 1 12 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      delta = 2 ∧ ((P = {0,1,2,5,6,8,9} ∧ E = {5}) ∨ (P = {0,1,2,5,6,8,9} ∧ E = {6}))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_3_12 Y hY hvalid
  rcases hcover with rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,12 / 2} : Finset ℕ) ∪ {2,5} ∪
      ((Finset.Icc 2 (12 / 2 - 1) \ {2,5}).image (fun x => 12 - x)) = {0,1,2,5,6,8,9} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_12_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,12 / 2} : Finset ℕ) ∪ {3,4,5} ∪
      ((Finset.Icc 2 (12 / 2 - 1) \ {3,4,5}).image (fun x => 12 - x)) = {0,1,3,4,5,6,10} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_12_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_3_14 :
    ∀ Y ∈ (Finset.Icc 2 (14/2-1)).powerset,
    let P := ({0,1,14 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (14 / 2 - 1) \ Y).image (fun x => 14 - x))
    (∀ t ∈ Finset.range (14+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 14 \ restrictedSumset P).card = 2 →
      Y = {2,3} ∨ Y = {2,5} ∨ Y = {2,5,6} ∨ Y = {3,4,5} ∨ Y = {3,4,5,6} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6] : List ℕ).sublists.all (fun y =>
      !prefixValid 14 3 (prefixList 14 ([] ++ y)) ||
        ([[2, 3], [2, 5], [2, 5, 6], [3, 4, 5], [3, 4, 5, 6]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6] : List ℕ).toFinset = Finset.Icc 2 6 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 14 3 (by omega) [] [2, 3, 4, 5, 6] [[2, 3], [2, 5], [2, 5, 6], [3, 4, 5], [3, 4, 5, 6]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_14_0 :
    ∀ delta ∈ Finset.Icc 2 (14+1),
    let P := ({0,1,2,3,7,8,9,10} : Finset ℕ)
    let T := (if delta = 2 then {6,7,8} else if delta = 3 then {7,8,9} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 14 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0,1,2,5,7,8,10,11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 14).all (fun delta => traceValid 14 delta 1 [0, 1, 2, 3, 7, 8, 9, 10] (if delta = 2 then [6,7,8] else if delta = 3 then [7,8,9] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 14 delta 1 [0, 1, 2, 3, 7, 8, 9, 10] (if delta = 2 then [6,7,8] else if delta = 3 then [7,8,9] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_14_1 :
    ∀ delta ∈ Finset.Icc 2 (14+1),
    let P := ({0,1,2,5,7,8,10,11} : Finset ℕ)
    let T := (if delta = 2 then {5,6,8} else if delta = 3 then {1,2,6,7} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 14 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0,1,2,5,7,8,10,11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 14).all (fun delta => traceValid 14 delta 1 [0, 1, 2, 5, 7, 8, 10, 11] (if delta = 2 then [5,6,8] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
      (if delta = 2 then [[6]] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 14 delta 1 [0, 1, 2, 5, 7, 8, 10, 11] (if delta = 2 then [5,6,8] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
    (if delta = 2 then [[6]] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      List.toFinset_cons, List.toFinset_nil, or_false] at hallowed
    rcases hallowed with rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_14_2 :
    ∀ delta ∈ Finset.Icc 2 (14+1),
    let P := ({0,1,2,5,6,7,10,11} : Finset ℕ)
    let T := (if delta = 2 then {5,6,10,11} else if delta = 3 then {1,2,6,7} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 14 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0,1,2,5,7,8,10,11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 14).all (fun delta => traceValid 14 delta 1 [0, 1, 2, 5, 6, 7, 10, 11] (if delta = 2 then [5,6,10,11] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 14 delta 1 [0, 1, 2, 5, 6, 7, 10, 11] (if delta = 2 then [5,6,10,11] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_14_3 :
    ∀ delta ∈ Finset.Icc 2 (14+1),
    let P := ({0,1,3,4,5,7,8,12} : Finset ℕ)
    let T := (if delta = 2 then {11,12,13} else if delta = 3 then {12,13,14} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 14 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0,1,2,5,7,8,10,11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 14).all (fun delta => traceValid 14 delta 1 [0, 1, 3, 4, 5, 7, 8, 12] (if delta = 2 then [11,12,13] else if delta = 3 then [12,13,14] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 14 delta 1 [0, 1, 3, 4, 5, 7, 8, 12] (if delta = 2 then [11,12,13] else if delta = 3 then [12,13,14] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_14_4 :
    ∀ delta ∈ Finset.Icc 2 (14+1),
    let P := ({0,1,3,4,5,6,7,12} : Finset ℕ)
    let T := (if delta = 2 then {10,11,12} else if delta = 3 then {11,12,13} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 14 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0,1,2,5,7,8,10,11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 14).all (fun delta => traceValid 14 delta 1 [0, 1, 3, 4, 5, 6, 7, 12] (if delta = 2 then [10,11,12] else if delta = 3 then [11,12,13] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 14 delta 1 [0, 1, 3, 4, 5, 6, 7, 12] (if delta = 2 then [10,11,12] else if delta = 3 then [11,12,13] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_3_14 :
    ∀ Y ∈ (Finset.Icc 2 (14/2-1)).powerset,
    let P := ({0,1,14 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (14 / 2 - 1) \ Y).image (fun x => 14 - x))
    if (∀ t ∈ Finset.range (14+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 14 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ Finset.Icc 2 (14+1),
    let Q := Finset.Icc 1 14 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      delta = 2 ∧ ((P = {0,1,2,5,7,8,10,11} ∧ E = {6}))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_3_14 Y hY hvalid
  rcases hcover with rfl | rfl | rfl | rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,14 / 2} : Finset ℕ) ∪ {2,3} ∪
      ((Finset.Icc 2 (14 / 2 - 1) \ {2,3}).image (fun x => 14 - x)) = {0,1,2,3,7,8,9,10} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_14_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,14 / 2} : Finset ℕ) ∪ {2,5} ∪
      ((Finset.Icc 2 (14 / 2 - 1) \ {2,5}).image (fun x => 14 - x)) = {0,1,2,5,7,8,10,11} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_14_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,14 / 2} : Finset ℕ) ∪ {2,5,6} ∪
      ((Finset.Icc 2 (14 / 2 - 1) \ {2,5,6}).image (fun x => 14 - x)) = {0,1,2,5,6,7,10,11} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_14_2 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,14 / 2} : Finset ℕ) ∪ {3,4,5} ∪
      ((Finset.Icc 2 (14 / 2 - 1) \ {3,4,5}).image (fun x => 14 - x)) = {0,1,3,4,5,7,8,12} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_14_3 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,14 / 2} : Finset ℕ) ∪ {3,4,5,6} ∪
      ((Finset.Icc 2 (14 / 2 - 1) \ {3,4,5,6}).image (fun x => 14 - x)) = {0,1,3,4,5,6,7,12} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_14_4 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_3_16 :
    ∀ Y ∈ (Finset.Icc 2 (16/2-1)).powerset,
    let P := ({0,1,16 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ Y).image (fun x => 16 - x))
    (∀ t ∈ Finset.range (16+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 16 \ restrictedSumset P).card = 2 →
      Y = {2,3,7} ∨ Y = {2,5,6} ∨ Y = {2,5,7} ∨ Y = {3,4,5} ∨ Y = {2,5,6,7} ∨ Y = {3,4,5,6} ∨ Y = {3,4,5,7} ∨ Y = {3,4,5,6,7} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6, 7] : List ℕ).sublists.all (fun y =>
      !prefixValid 16 3 (prefixList 16 ([] ++ y)) ||
        ([[2, 3, 7], [2, 5, 6], [2, 5, 7], [3, 4, 5], [2, 5, 6, 7], [3, 4, 5, 6], [3, 4, 5, 7], [3, 4, 5, 6, 7]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset = Finset.Icc 2 7 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 16 3 (by omega) [] [2, 3, 4, 5, 6, 7] [[2, 3, 7], [2, 5, 6], [2, 5, 7], [3, 4, 5], [2, 5, 6, 7], [3, 4, 5, 6], [3, 4, 5, 7], [3, 4, 5, 6, 7]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_16_0 :
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let P := ({0,1,2,3,7,8,10,11,12} : Finset ℕ)
    let T := (if delta = 2 then {6,7,8} else if delta = 3 then {7,8,9} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else if delta = 15 then {1,2,3} else if delta = 16 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 16).all (fun delta => traceValid 16 delta 1 [0, 1, 2, 3, 7, 8, 10, 11, 12] (if delta = 2 then [6,7,8] else if delta = 3 then [7,8,9] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 16 delta 1 [0, 1, 2, 3, 7, 8, 10, 11, 12] (if delta = 2 then [6,7,8] else if delta = 3 then [7,8,9] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_16_1 :
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let P := ({0,1,2,5,6,8,9,12,13} : Finset ℕ)
    let T := (if delta = 2 then {5,6,12,13} else if delta = 3 then {1,2,6,7} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else if delta = 15 then {1,2,3} else if delta = 16 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 16).all (fun delta => traceValid 16 delta 1 [0, 1, 2, 5, 6, 8, 9, 12, 13] (if delta = 2 then [5,6,12,13] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 16 delta 1 [0, 1, 2, 5, 6, 8, 9, 12, 13] (if delta = 2 then [5,6,12,13] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_16_2 :
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let P := ({0,1,2,5,7,8,10,12,13} : Finset ℕ)
    let T := (if delta = 2 then {5,6,11,13} else if delta = 3 then {1,2,6,7} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else if delta = 15 then {1,2,3} else if delta = 16 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 16).all (fun delta => traceValid 16 delta 1 [0, 1, 2, 5, 7, 8, 10, 12, 13] (if delta = 2 then [5,6,11,13] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 16 delta 1 [0, 1, 2, 5, 7, 8, 10, 12, 13] (if delta = 2 then [5,6,11,13] else if delta = 3 then [1,2,6,7] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_16_3 :
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let P := ({0,1,3,4,5,8,9,10,14} : Finset ℕ)
    let T := (if delta = 2 then {13,14,15} else if delta = 3 then {14,15,16} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else if delta = 15 then {1,2,3} else if delta = 16 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 16).all (fun delta => traceValid 16 delta 1 [0, 1, 3, 4, 5, 8, 9, 10, 14] (if delta = 2 then [13,14,15] else if delta = 3 then [14,15,16] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 16 delta 1 [0, 1, 3, 4, 5, 8, 9, 10, 14] (if delta = 2 then [13,14,15] else if delta = 3 then [14,15,16] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_16_4 :
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let P := ({0,1,2,5,6,7,8,12,13} : Finset ℕ)
    let T := (if delta = 2 then {11,12,13} else if delta = 3 then {12,13,14} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else if delta = 15 then {1,2,3} else if delta = 16 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 16).all (fun delta => traceValid 16 delta 1 [0, 1, 2, 5, 6, 7, 8, 12, 13] (if delta = 2 then [11,12,13] else if delta = 3 then [12,13,14] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 16 delta 1 [0, 1, 2, 5, 6, 7, 8, 12, 13] (if delta = 2 then [11,12,13] else if delta = 3 then [12,13,14] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_16_5 :
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let P := ({0,1,3,4,5,6,8,9,14} : Finset ℕ)
    let T := (if delta = 2 then {12,13,14} else if delta = 3 then {13,14,15} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else if delta = 15 then {1,2,3} else if delta = 16 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 16).all (fun delta => traceValid 16 delta 1 [0, 1, 3, 4, 5, 6, 8, 9, 14] (if delta = 2 then [12,13,14] else if delta = 3 then [13,14,15] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 16 delta 1 [0, 1, 3, 4, 5, 6, 8, 9, 14] (if delta = 2 then [12,13,14] else if delta = 3 then [13,14,15] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_16_6 :
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let P := ({0,1,3,4,5,7,8,10,14} : Finset ℕ)
    let T := (if delta = 2 then {13,14,15} else if delta = 3 then {14,15,16} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else if delta = 15 then {1,2,3} else if delta = 16 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 16).all (fun delta => traceValid 16 delta 1 [0, 1, 3, 4, 5, 7, 8, 10, 14] (if delta = 2 then [13,14,15] else if delta = 3 then [14,15,16] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 16 delta 1 [0, 1, 3, 4, 5, 7, 8, 10, 14] (if delta = 2 then [13,14,15] else if delta = 3 then [14,15,16] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_3_16_7 :
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let P := ({0,1,3,4,5,6,7,8,14} : Finset ℕ)
    let T := (if delta = 2 then {11,12,13} else if delta = 3 then {12,13,14} else if delta = 4 then {1,2,3} else if delta = 5 then {1,2,3} else if delta = 6 then {1,2,3} else if delta = 7 then {1,2,3} else if delta = 8 then {1,2,3} else if delta = 9 then {1,2,3} else if delta = 10 then {1,2,3} else if delta = 11 then {1,2,3} else if delta = 12 then {1,2,3} else if delta = 13 then {1,2,3} else if delta = 14 then {1,2,3} else if delta = 15 then {1,2,3} else if delta = 16 then {1,2,3} else {1,2,3} : Finset ℕ)
    T ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 16).all (fun delta => traceValid 16 delta 1 [0, 1, 3, 4, 5, 6, 7, 8, 14] (if delta = 2 then [11,12,13] else if delta = 3 then [12,13,14] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 16 delta 1 [0, 1, 3, 4, 5, 6, 7, 8, 14] (if delta = 2 then [11,12,13] else if delta = 3 then [12,13,14] else if delta = 4 then [1,2,3] else if delta = 5 then [1,2,3] else if delta = 6 then [1,2,3] else if delta = 7 then [1,2,3] else if delta = 8 then [1,2,3] else if delta = 9 then [1,2,3] else if delta = 10 then [1,2,3] else if delta = 11 then [1,2,3] else if delta = 12 then [1,2,3] else if delta = 13 then [1,2,3] else if delta = 14 then [1,2,3] else if delta = 15 then [1,2,3] else if delta = 16 then [1,2,3] else [1,2,3])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_3_16 :
    ∀ Y ∈ (Finset.Icc 2 (16/2-1)).powerset,
    let P := ({0,1,16 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ Y).image (fun x => 16 - x))
    if (∀ t ∈ Finset.range (16+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 16 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let Q := Finset.Icc 1 16 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_3_16 Y hY hvalid
  rcases hcover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,16 / 2} : Finset ℕ) ∪ {2,3,7} ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ {2,3,7}).image (fun x => 16 - x)) = {0,1,2,3,7,8,10,11,12} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_16_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,16 / 2} : Finset ℕ) ∪ {2,5,6} ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ {2,5,6}).image (fun x => 16 - x)) = {0,1,2,5,6,8,9,12,13} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_16_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,16 / 2} : Finset ℕ) ∪ {2,5,7} ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ {2,5,7}).image (fun x => 16 - x)) = {0,1,2,5,7,8,10,12,13} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_16_2 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,16 / 2} : Finset ℕ) ∪ {3,4,5} ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ {3,4,5}).image (fun x => 16 - x)) = {0,1,3,4,5,8,9,10,14} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_16_3 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,16 / 2} : Finset ℕ) ∪ {2,5,6,7} ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ {2,5,6,7}).image (fun x => 16 - x)) = {0,1,2,5,6,7,8,12,13} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_16_4 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,16 / 2} : Finset ℕ) ∪ {3,4,5,6} ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ {3,4,5,6}).image (fun x => 16 - x)) = {0,1,3,4,5,6,8,9,14} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_16_5 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,16 / 2} : Finset ℕ) ∪ {3,4,5,7} ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ {3,4,5,7}).image (fun x => 16 - x)) = {0,1,3,4,5,7,8,10,14} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_16_6 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,16 / 2} : Finset ℕ) ∪ {3,4,5,6,7} ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ {3,4,5,6,7}).image (fun x => 16 - x)) = {0,1,3,4,5,6,7,8,14} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  1 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_3_16_7 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_4_14 :
    ∀ Y ∈ (Finset.Icc 2 (14/2-1)).powerset,
    let P := ({0,1,14 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (14 / 2 - 1) \ Y).image (fun x => 14 - x))
    (∀ t ∈ Finset.range (14+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 14 \ restrictedSumset P).card = 3 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6] : List ℕ).sublists.all (fun y =>
      !prefixValid 14 4 (prefixList 14 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6] : List ℕ).toFinset = Finset.Icc 2 6 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 14 4 (by omega) [] [2, 3, 4, 5, 6] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_4_14 :
    ∀ Y ∈ (Finset.Icc 2 (14/2-1)).powerset,
    let P := ({0,1,14 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (14 / 2 - 1) \ Y).image (fun x => 14 - x))
    if (∀ t ∈ Finset.range (14+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 14 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ Finset.Icc 2 (14+1),
    let Q := Finset.Icc 1 14 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_4_14 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_4_16 :
    ∀ Y ∈ (Finset.Icc 2 (16/2-1)).powerset,
    let P := ({0,1,16 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ Y).image (fun x => 16 - x))
    (∀ t ∈ Finset.range (16+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 16 \ restrictedSumset P).card = 3 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6, 7] : List ℕ).sublists.all (fun y =>
      !prefixValid 16 4 (prefixList 16 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset = Finset.Icc 2 7 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 16 4 (by omega) [] [2, 3, 4, 5, 6, 7] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_4_16 :
    ∀ Y ∈ (Finset.Icc 2 (16/2-1)).powerset,
    let P := ({0,1,16 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (16 / 2 - 1) \ Y).image (fun x => 16 - x))
    if (∀ t ∈ Finset.range (16+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 16 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let Q := Finset.Icc 1 16 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_4_16 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_18_part_0 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ (∅ ∪ Z) ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ (∅ ∪ Z)).image (fun x => 18 - x))
    (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 4 (prefixList 18 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 4 (by omega) [] [5, 6, 7, 8] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_18_part_1 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ ({2} ∪ Z) ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ ({2} ∪ Z)).image (fun x => 18 - x))
    (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 4 (prefixList 18 ([2] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([2] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 4 (by omega) [2] [5, 6, 7, 8] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_18_part_2 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ ({3} ∪ Z) ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ ({3} ∪ Z)).image (fun x => 18 - x))
    (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 4 (prefixList 18 ([3] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 4 (by omega) [3] [5, 6, 7, 8] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_18_part_3 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ ({4} ∪ Z) ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ ({4} ∪ Z)).image (fun x => 18 - x))
    (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 4 (prefixList 18 ([4] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 4 (by omega) [4] [5, 6, 7, 8] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_18_part_4 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ ({2,3} ∪ Z) ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ ({2,3} ∪ Z)).image (fun x => 18 - x))
    (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 4 (prefixList 18 ([2, 3] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([2, 3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 4 (by omega) [2, 3] [5, 6, 7, 8] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_18_part_5 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ ({2,4} ∪ Z) ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ ({2,4} ∪ Z)).image (fun x => 18 - x))
    (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 4 (prefixList 18 ([2, 4] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([2, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 4 (by omega) [2, 4] [5, 6, 7, 8] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_18_part_6 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ ({3,4} ∪ Z) ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ ({3,4} ∪ Z)).image (fun x => 18 - x))
    (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 4 (prefixList 18 ([3, 4] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 4 (by omega) [3, 4] [5, 6, 7, 8] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_18_part_7 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ ({2,3,4} ∪ Z) ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ ({2,3,4} ∪ Z)).image (fun x => 18 - x))
    (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 4 (prefixList 18 ([2, 3, 4] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([2, 3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 4 (by omega) [2, 3, 4] [5, 6, 7, 8] []
    hc Z hz (by simpa using hv)
  simpa using hh

def density_prefix_cover_4_18 :
    ∀ Y ∈ (Finset.Icc 2 (18/2-1)).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ Y).image (fun x => 18 - x))
    (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Y hY
  let Z := Y ∩ Finset.Icc 5 8
  have hZ : Z ∈ (Finset.Icc 5 8).powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hsplit : Y=(Y ∩ Finset.Icc 2 4) ∪ Z := by
    ext x
    constructor
    · intro hx
      have hi := Finset.mem_Icc.mp (Finset.mem_powerset.mp hY hx)
      by_cases hx4 : x ≤ 4
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hh | hh
      · exact (Finset.mem_inter.mp hh).1
      · exact (Finset.mem_inter.mp hh).1
  rw [hsplit]
  have hlow : (Y ∩ Finset.Icc 2 4) ∈ (Finset.Icc 2 4).powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  generalize hH : Y ∩ Finset.Icc 2 4=H at hlow ⊢
  fin_cases hlow
  all_goals first
    | exact density_prefix_cover_4_18_part_0 Z hZ
    | exact density_prefix_cover_4_18_part_1 Z hZ
    | exact density_prefix_cover_4_18_part_2 Z hZ
    | exact density_prefix_cover_4_18_part_3 Z hZ
    | exact density_prefix_cover_4_18_part_4 Z hZ
    | exact density_prefix_cover_4_18_part_5 Z hZ
    | exact density_prefix_cover_4_18_part_6 Z hZ
    | exact density_prefix_cover_4_18_part_7 Z hZ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_4_18 :
    ∀ Y ∈ (Finset.Icc 2 (18/2-1)).powerset,
    let P := ({0,1,18 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (18 / 2 - 1) \ Y).image (fun x => 18 - x))
    if (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ Finset.Icc 2 (18+1),
    let Q := Finset.Icc 1 18 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_4_18 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_20_part_0 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ (∅ ∪ Z) ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ (∅ ∪ Z)).image (fun x => 20 - x))
    (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 4 (prefixList 20 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 4 (by omega) [] [5, 6, 7, 8, 9] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_20_part_1 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ ({2} ∪ Z) ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ ({2} ∪ Z)).image (fun x => 20 - x))
    (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 4 (prefixList 20 ([2] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([2] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 4 (by omega) [2] [5, 6, 7, 8, 9] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_20_part_2 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ ({3} ∪ Z) ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ ({3} ∪ Z)).image (fun x => 20 - x))
    (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 4 (prefixList 20 ([3] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 4 (by omega) [3] [5, 6, 7, 8, 9] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_20_part_3 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ ({4} ∪ Z) ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ ({4} ∪ Z)).image (fun x => 20 - x))
    (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 4 (prefixList 20 ([4] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 4 (by omega) [4] [5, 6, 7, 8, 9] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_20_part_4 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ ({2,3} ∪ Z) ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ ({2,3} ∪ Z)).image (fun x => 20 - x))
    (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 4 (prefixList 20 ([2, 3] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([2, 3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 4 (by omega) [2, 3] [5, 6, 7, 8, 9] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_20_part_5 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ ({2,4} ∪ Z) ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ ({2,4} ∪ Z)).image (fun x => 20 - x))
    (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 4 (prefixList 20 ([2, 4] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([2, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 4 (by omega) [2, 4] [5, 6, 7, 8, 9] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_20_part_6 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ ({3,4} ∪ Z) ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ ({3,4} ∪ Z)).image (fun x => 20 - x))
    (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 4 (prefixList 20 ([3, 4] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 4 (by omega) [3, 4] [5, 6, 7, 8, 9] []
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_prefix_cover_4_20_part_7 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ ({2,3,4} ∪ Z) ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ ({2,3,4} ∪ Z)).image (fun x => 20 - x))
    (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 4 (prefixList 20 ([2, 3, 4] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([2, 3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 4 (by omega) [2, 3, 4] [5, 6, 7, 8, 9] []
    hc Z hz (by simpa using hv)
  simpa using hh

def density_prefix_cover_4_20 :
    ∀ Y ∈ (Finset.Icc 2 (20/2-1)).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ Y).image (fun x => 20 - x))
    (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Y hY
  let Z := Y ∩ Finset.Icc 5 9
  have hZ : Z ∈ (Finset.Icc 5 9).powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hsplit : Y=(Y ∩ Finset.Icc 2 4) ∪ Z := by
    ext x
    constructor
    · intro hx
      have hi := Finset.mem_Icc.mp (Finset.mem_powerset.mp hY hx)
      by_cases hx4 : x ≤ 4
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hh | hh
      · exact (Finset.mem_inter.mp hh).1
      · exact (Finset.mem_inter.mp hh).1
  rw [hsplit]
  have hlow : (Y ∩ Finset.Icc 2 4) ∈ (Finset.Icc 2 4).powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  generalize hH : Y ∩ Finset.Icc 2 4=H at hlow ⊢
  fin_cases hlow
  all_goals first
    | exact density_prefix_cover_4_20_part_0 Z hZ
    | exact density_prefix_cover_4_20_part_1 Z hZ
    | exact density_prefix_cover_4_20_part_2 Z hZ
    | exact density_prefix_cover_4_20_part_3 Z hZ
    | exact density_prefix_cover_4_20_part_4 Z hZ
    | exact density_prefix_cover_4_20_part_5 Z hZ
    | exact density_prefix_cover_4_20_part_6 Z hZ
    | exact density_prefix_cover_4_20_part_7 Z hZ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_4_20 :
    ∀ Y ∈ (Finset.Icc 2 (20/2-1)).powerset,
    let P := ({0,1,20 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (20 / 2 - 1) \ Y).image (fun x => 20 - x))
    if (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ Finset.Icc 2 (20+1),
    let Q := Finset.Icc 1 20 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_4_20 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_cover22_part_0 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ (∅ ∪ Z) ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ (∅ ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 →
      (∅ ∪ Z) = {2,5,6,7} ∨ (∅ ∪ Z) = {3,4,5,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([] ++ y)) ||
        ([[2, 5, 6, 7], [3, 4, 5, 8]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 4, 5, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_cover22_part_1 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ ({2} ∪ Z) ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ ({2} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 →
      ({2} ∪ Z) = {2,5,6,7} ∨ ({2} ∪ Z) = {3,4,5,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([2] ++ y)) ||
        ([[2, 5, 6, 7], [3, 4, 5, 8]] : List (List ℕ)).any (fun a => decide ([2] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [2] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 4, 5, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_cover22_part_2 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ ({3} ∪ Z) ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ ({3} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 →
      ({3} ∪ Z) = {2,5,6,7} ∨ ({3} ∪ Z) = {3,4,5,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([3] ++ y)) ||
        ([[2, 5, 6, 7], [3, 4, 5, 8]] : List (List ℕ)).any (fun a => decide ([3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [3] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 4, 5, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_cover22_part_3 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ ({4} ∪ Z) ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ ({4} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 →
      ({4} ∪ Z) = {2,5,6,7} ∨ ({4} ∪ Z) = {3,4,5,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([4] ++ y)) ||
        ([[2, 5, 6, 7], [3, 4, 5, 8]] : List (List ℕ)).any (fun a => decide ([4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [4] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 4, 5, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_cover22_part_4 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ ({2,3} ∪ Z) ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ ({2,3} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 →
      ({2,3} ∪ Z) = {2,5,6,7} ∨ ({2,3} ∪ Z) = {3,4,5,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([2, 3] ++ y)) ||
        ([[2, 5, 6, 7], [3, 4, 5, 8]] : List (List ℕ)).any (fun a => decide ([2, 3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [2, 3] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 4, 5, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_cover22_part_5 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ ({2,4} ∪ Z) ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ ({2,4} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 →
      ({2,4} ∪ Z) = {2,5,6,7} ∨ ({2,4} ∪ Z) = {3,4,5,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([2, 4] ++ y)) ||
        ([[2, 5, 6, 7], [3, 4, 5, 8]] : List (List ℕ)).any (fun a => decide ([2, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [2, 4] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 4, 5, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_cover22_part_6 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ ({3,4} ∪ Z) ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ ({3,4} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 →
      ({3,4} ∪ Z) = {2,5,6,7} ∨ ({3,4} ∪ Z) = {3,4,5,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([3, 4] ++ y)) ||
        ([[2, 5, 6, 7], [3, 4, 5, 8]] : List (List ℕ)).any (fun a => decide ([3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [3, 4] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 4, 5, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_cover22_part_7 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ ({2,3,4} ∪ Z) ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ ({2,3,4} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 →
      ({2,3,4} ∪ Z) = {2,5,6,7} ∨ ({2,3,4} ∪ Z) = {3,4,5,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([2, 3, 4] ++ y)) ||
        ([[2, 5, 6, 7], [3, 4, 5, 8]] : List (List ℕ)).any (fun a => decide ([2, 3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [2, 3, 4] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 4, 5, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def density_prefix_cover_4_22 :
    ∀ Y ∈ (Finset.Icc 2 (22/2-1)).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ Y).image (fun x => 22 - x))
    (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 →
      Y = {2,5,6,7} ∨ Y = {3,4,5,8} := by
  intro Y hY
  let Z := Y ∩ Finset.Icc 5 10
  have hZ : Z ∈ (Finset.Icc 5 10).powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hsplit : Y = (Y ∩ Finset.Icc 2 4) ∪ Z := by
    ext x
    constructor
    · intro hx
      have hi := Finset.mem_Icc.mp (Finset.mem_powerset.mp hY hx)
      by_cases hx4 : x  ≤  4
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hh | hh
      · exact (Finset.mem_inter.mp hh).1
      · exact (Finset.mem_inter.mp hh).1
  rw [hsplit]
  have hlow : (Y ∩ Finset.Icc 2 4) ∈ (Finset.Icc 2 4).powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  generalize hH : Y ∩ Finset.Icc 2 4 = H at hlow ⊢
  fin_cases hlow
  all_goals first
    | exact density_cover22_part_0 Z hZ
    | exact density_cover22_part_1 Z hZ
    | exact density_cover22_part_2 Z hZ
    | exact density_cover22_part_3 Z hZ
    | exact density_cover22_part_4 Z hZ
    | exact density_cover22_part_5 Z hZ
    | exact density_cover22_part_6 Z hZ
    | exact density_cover22_part_7 Z hZ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_4_22_0 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,2,5,6,7,11,12,13,14,18,19} : Finset ℕ)
    let T := (if delta = 2 then {5,6,10,11,12} else if delta = 3 then {1,2,11,12,13} else if delta = 4 then {1,2,3,7,8} else if delta = 5 then {1,2,3,8,9} else if delta = 6 then {1,2,3,4,5} else if delta = 7 then {1,2,3,4,5} else if delta = 8 then {1,2,3,4,5} else if delta = 9 then {1,2,3,4,5} else if delta = 10 then {1,2,3,4,5} else if delta = 11 then {1,2,3,4,5} else if delta = 12 then {1,2,3,4,5} else if delta = 13 then {1,2,3,4,5} else if delta = 14 then {1,2,3,4,5} else if delta = 15 then {1,2,3,4,5} else if delta = 16 then {1,2,3,4,5} else if delta = 17 then {1,2,3,4,5} else if delta = 18 then {1,2,3,4,5} else if delta = 19 then {1,2,3,4,5} else if delta = 20 then {1,2,3,4,5} else if delta = 21 then {1,2,3,4,5} else if delta = 22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 2, 5, 6, 7, 11, 12, 13, 14, 18, 19] (if delta = 2 then [5,6,10,11,12] else if delta = 3 then [1,2,11,12,13] else if delta = 4 then [1,2,3,7,8] else if delta = 5 then [1,2,3,8,9] else if delta = 6 then [1,2,3,4,5] else if delta = 7 then [1,2,3,4,5] else if delta = 8 then [1,2,3,4,5] else if delta = 9 then [1,2,3,4,5] else if delta = 10 then [1,2,3,4,5] else if delta = 11 then [1,2,3,4,5] else if delta = 12 then [1,2,3,4,5] else if delta = 13 then [1,2,3,4,5] else if delta = 14 then [1,2,3,4,5] else if delta = 15 then [1,2,3,4,5] else if delta = 16 then [1,2,3,4,5] else if delta = 17 then [1,2,3,4,5] else if delta = 18 then [1,2,3,4,5] else if delta = 19 then [1,2,3,4,5] else if delta = 20 then [1,2,3,4,5] else if delta = 21 then [1,2,3,4,5] else if delta = 22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 2, 5, 6, 7, 11, 12, 13, 14, 18, 19] (if delta = 2 then [5,6,10,11,12] else if delta = 3 then [1,2,11,12,13] else if delta = 4 then [1,2,3,7,8] else if delta = 5 then [1,2,3,8,9] else if delta = 6 then [1,2,3,4,5] else if delta = 7 then [1,2,3,4,5] else if delta = 8 then [1,2,3,4,5] else if delta = 9 then [1,2,3,4,5] else if delta = 10 then [1,2,3,4,5] else if delta = 11 then [1,2,3,4,5] else if delta = 12 then [1,2,3,4,5] else if delta = 13 then [1,2,3,4,5] else if delta = 14 then [1,2,3,4,5] else if delta = 15 then [1,2,3,4,5] else if delta = 16 then [1,2,3,4,5] else if delta = 17 then [1,2,3,4,5] else if delta = 18 then [1,2,3,4,5] else if delta = 19 then [1,2,3,4,5] else if delta = 20 then [1,2,3,4,5] else if delta = 21 then [1,2,3,4,5] else if delta = 22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def density_trace_4_22_1 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,3,4,5,8,11,12,13,15,16,20} : Finset ℕ)
    let T := (if delta = 2 then {8,9,19,20,21} else if delta = 3 then {1,2,20,21,22} else if delta = 4 then {1,2,3,10,11} else if delta = 5 then {1,2,3,11,12} else if delta = 6 then {1,2,3,4,5} else if delta = 7 then {1,2,3,4,5} else if delta = 8 then {1,2,3,4,5} else if delta = 9 then {1,2,3,4,5} else if delta = 10 then {1,2,3,4,5} else if delta = 11 then {1,2,3,4,5} else if delta = 12 then {1,2,3,4,5} else if delta = 13 then {1,2,3,4,5} else if delta = 14 then {1,2,3,4,5} else if delta = 15 then {1,2,3,4,5} else if delta = 16 then {1,2,3,4,5} else if delta = 17 then {1,2,3,4,5} else if delta = 18 then {1,2,3,4,5} else if delta = 19 then {1,2,3,4,5} else if delta = 20 then {1,2,3,4,5} else if delta = 21 then {1,2,3,4,5} else if delta = 22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card  ≤  2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x+3  ≤  y) →
      F.card = 2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 3, 4, 5, 8, 11, 12, 13, 15, 16, 20] (if delta = 2 then [8,9,19,20,21] else if delta = 3 then [1,2,20,21,22] else if delta = 4 then [1,2,3,10,11] else if delta = 5 then [1,2,3,11,12] else if delta = 6 then [1,2,3,4,5] else if delta = 7 then [1,2,3,4,5] else if delta = 8 then [1,2,3,4,5] else if delta = 9 then [1,2,3,4,5] else if delta = 10 then [1,2,3,4,5] else if delta = 11 then [1,2,3,4,5] else if delta = 12 then [1,2,3,4,5] else if delta = 13 then [1,2,3,4,5] else if delta = 14 then [1,2,3,4,5] else if delta = 15 then [1,2,3,4,5] else if delta = 16 then [1,2,3,4,5] else if delta = 17 then [1,2,3,4,5] else if delta = 18 then [1,2,3,4,5] else if delta = 19 then [1,2,3,4,5] else if delta = 20 then [1,2,3,4,5] else if delta = 21 then [1,2,3,4,5] else if delta = 22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 4, 5, 8, 11, 12, 13, 15, 16, 20] (if delta = 2 then [8,9,19,20,21] else if delta = 3 then [1,2,20,21,22] else if delta = 4 then [1,2,3,10,11] else if delta = 5 then [1,2,3,11,12] else if delta = 6 then [1,2,3,4,5] else if delta = 7 then [1,2,3,4,5] else if delta = 8 then [1,2,3,4,5] else if delta = 9 then [1,2,3,4,5] else if delta = 10 then [1,2,3,4,5] else if delta = 11 then [1,2,3,4,5] else if delta = 12 then [1,2,3,4,5] else if delta = 13 then [1,2,3,4,5] else if delta = 14 then [1,2,3,4,5] else if delta = 15 then [1,2,3,4,5] else if delta = 16 then [1,2,3,4,5] else if delta = 17 then [1,2,3,4,5] else if delta = 18 then [1,2,3,4,5] else if delta = 19 then [1,2,3,4,5] else if delta = 20 then [1,2,3,4,5] else if delta = 21 then [1,2,3,4,5] else if delta = 22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def density_certificate_4_22 :
    ∀ Y ∈ (Finset.Icc 2 (22/2-1)).powerset,
    let P := ({0,1,22 / 2} : Finset ℕ) ∪ Y ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ Y).image (fun x => 22 - x))
    if (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P)) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let Q := Finset.Icc 1 22 \ P.image (fun x => delta+x)
    ∀ e ∈ Finset.range 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x+3  ≤  y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := density_prefix_cover_4_22 Y hY hvalid
  rcases hcover with rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,22 / 2} : Finset ℕ) ∪ {2,5,6,7} ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ {2,5,6,7}).image (fun x => 22 - x)) = {0,1,2,5,6,7,11,12,13,14,18,19} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  2 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_4_22_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0,1,22 / 2} : Finset ℕ) ∪ {3,4,5,8} ∪
      ((Finset.Icc 2 (22 / 2 - 1) \ {3,4,5,8}).image (fun x => 22 - x)) = {0,1,3,4,5,8,11,12,13,15,16,20} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card  ≤  2 := by
      have hec := (Finset.mem_powersetCard.mp hE).2
      have hei := Finset.mem_range.mp he
      omega
    have ht := density_trace_4_22_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2

set_option maxHeartbeats 2000000 in
def density_patterns (h b delta : ℕ) (P E Y : Finset ℕ)
    (hconfig : (h, b) ∈ ({(2, 4), (2, 6), (2, 8), (2, 10), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14), (3, 16), (4, 14), (4, 16), (4, 18), (4, 20), (4, 22)} : Finset (ℕ × ℕ)))
    (hY : Y ⊆ Finset.Icc 2 (b / 2 - 1))
    (hP : P = {0, 1, b / 2} ∪ Y ∪ ((Finset.Icc 2 (b / 2 - 1) \ Y).image (fun x => b - x)))
    (hdense : ∀ t ∈ Finset.range (b + 1), t + 2  ≤  2 * (P ∩ Finset.Icc 0 t).card)
    (hbad : if h = 2 then 2 ∈ P else 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P))
    (hholes : (Finset.Icc 1 b \ restrictedSumset P).card = h - 1)
    (hdelta : delta ∈ Finset.Icc 2 (b + 1))
    (hE : E ⊆ Finset.Icc 1 b \ P.image (fun x => delta + x))
    (hEc : E.card  ≤  h - 2)
    (hspace : ∀ x ∈ (Finset.Icc 1 b \ P.image (fun x => delta + x)) \ E,
      ∀ y ∈ (Finset.Icc 1 b \ P.image (fun x => delta + x)) \ E, x < y → x + 3  ≤  y) :
    delta = 2 ∧ (h, b, P, E) ∈ ({(2, 4, {0, 1, 2}, ∅),
        (2, 6, {0, 1, 2, 3}, ∅),
        (2, 8, {0, 1, 2, 4, 5}, ∅),
        (3, 10, {0, 1, 2, 5, 6, 7}, {5}),
        (3, 10, {0, 1, 2, 5, 6, 7}, {6}),
        (3, 10, {0, 1, 3, 4, 5, 8}, {8}),
        (3, 10, {0, 1, 3, 4, 5, 8}, {9}),
        (3, 12, {0, 1, 2, 5, 6, 8, 9}, {5}),
        (3, 12, {0, 1, 2, 5, 6, 8, 9}, {6}),
        (3, 14, {0, 1, 2, 5, 7, 8, 10, 11}, {6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hconfig
  rcases hconfig with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hh := density_certificate_2_4 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ <;> decide
  · have hh := density_certificate_2_6 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ <;> decide
  · have hh := density_certificate_2_8 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ <;> decide
  · have hh := density_certificate_2_10 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := density_certificate_3_6 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := density_certificate_3_8 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := density_certificate_3_10 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have hh := density_certificate_3_12 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have hh := density_certificate_3_14 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ <;> decide
  · have hh := density_certificate_3_16 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := density_certificate_4_14 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := density_certificate_4_16 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := density_certificate_4_18 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := density_certificate_4_20 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := density_certificate_4_22 Y (Finset.mem_powerset.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∈ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (Finset.mem_range.mpr (by omega)) E
      (Finset.mem_powersetCard.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr

def adjacent_first_present (C : Finset ℕ) (n b d u : ℕ) (hn : 2  ≤  n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d  ≤  2 * n - 2)
    (hu : 1  ≤  u) (hub : u + 1  ≤  b)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht1miss : 2 * n - 2 + u + 1 ∉ restrictedSumset C) :
    2 * n - 1 ∈ restrictedSumset C := by
  have hh := adjacent_structure C n b d u hn h0 hdense hb hbd hdN hu hub hbmiss hdmiss htmiss ht1miss
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  apply interval_restricted_mem C (b + 1) (3 * (b / 2) + 1) (2 * n - 1) hh.2.2.2.2
  · omega
  · omega

def high_count_of_spacing (C : Finset ℕ) (N b : ℕ)
    (hs : ∀ u v, 1  ≤  u → u < v → v  ≤  b → N + u ∉ restrictedSumset C →
      N + v ∉ restrictedSumset C → u + 3  ≤  v) :
    (2 * b) / 3  ≤  ((Finset.Icc 1 b).filter (fun u => N + u ∈ restrictedSumset C)).card := by
  let B := (Finset.Icc 1 b).filter (fun u => N + u ∉ restrictedSumset C)
  have hB (u : ℕ) (hu : u ∈ B) : 1  ≤  u ∧ u  ≤  b ∧ N + u ∉ restrictedSumset C := by
    obtain ⟨huI, huR⟩ := Finset.mem_filter.mp hu
    exact ⟨(Finset.mem_Icc.mp huI).1, (Finset.mem_Icc.mp huI).2, huR⟩
  have hc := spaced_card B b (fun u hu => ⟨(hB u hu).1, (hB u hu).2.1⟩) (by
    intro u hu v hv huv
    exact hs u v (hB u hu).1 huv (hB v hv).2.1 (hB u hu).2.2 (hB v hv).2.2)
  have hp := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 b) (p := fun u => N + u ∈ restrictedSumset C)
  rw [Nat.card_Icc] at hp
  change _ + B.card = b + 1 - 1 at hp
  omega

def two_holes_bad_initial (C : Finset ℕ) (n l : ℕ) (hn : 5  ≤  n) (hc : C.card = n)
    (hNl : 2 * n  ≤  l) (hbound : ∀ x ∈ C, x  ≤  2 * n - 3)
    (hfirst : 2 * n - 1 ∉ restrictedSumset C)
    (h2 : 2 ∉ C) (h3 : 3 ∈ C) (h5 : 5 ∈ C)
    (hout : ((restrictedSumset C \ C.image (fun x => l + x)).filter
      (fun s => 2 * n - 2 < s)).card = 0) : False := by
  have hlast : 2 * n - 3 ∈ C := by
    apply (odd_high_reflection C n (by omega) hc hbound hfirst (2 * n - 3) (by omega)).mpr
    have he : 2 * n - 1 - (2 * n - 3) = 2 := by omega
    rwa [he]
  have hs : 2 * n ∈ restrictedSumset C := by
    have hh := add_mem_restrictedSumset h3 hlast (by omega)
    have he : 3 + (2 * n - 3) = 2 * n := by omega
    exact he ▸ hh
  have hsT : 2 * n ∈ C.image (fun x => l + x) := by
    by_contra hh
    have hpos : 0 < ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)).card := Finset.card_pos.mpr ⟨2 * n, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hs, hh⟩, by omega⟩⟩
    omega
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hsT
  have hl : l = 2 * n := by omega
  have hm := missing_if_no_outside C (2 * n - 2) l 2 4 (by omega) (by omega) (by
    intro hh
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hh
    have he' : x = 2 := by omega
    exact h2 (he' ▸ hx)) hout
  have hh := add_mem_restrictedSumset h5 hlast (by omega)
  have he' : 5 + (2 * n - 3) = 2 * n - 2 + 4 := by omega
  exact hm (he' ▸ hh)

def equality_parameters (h b : ℕ) (hh : 2  ≤  h) (hb : b % 2 = 0)
    (hpow : 2 ^ h  ≤  b + 2) (hbound : b / 6  ≤  h - 1) (h2 : h = 2 → 4  ≤  b) :
    (h, b) ∈ ({(2,4),(2,6),(2,8),(2,10),
      (3,6),(3,8),(3,10),(3,12),(3,14),(3,16),
      (4,14),(4,16),(4,18),(4,20),(4,22)} : Finset (ℕ × ℕ)) := by
  have hlt : h < 5 := by
    by_contra hn
    have hp := power_linear h (by omega)
    omega
  have hcases : h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  all_goals
    norm_num at hpow
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    norm_num
    omega

set_option maxHeartbeats 2000000 in
def strict_equality_reduction (C : Finset ℕ) (n l : ℕ) (hn : 3  ≤  n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hl : l ∉ C) (hNl : 2 * n  ≤  l)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (heq : (restrictedSumset (insert l C)).card  ≤  3 * n - 4)
    (hbad : 2 ∈ C ∨ (3 ∈ C ∧ 4 ∈ C ∧ 5 ∈ C)) :
    ∃ h b : ℕ, ∃ P E : Finset ℕ,
      l = 2 * n ∧ 2 * b + 2  ≤  2 * n - 2 ∧ C ∩ Finset.Icc 0 b = P ∧
      (Finset.Icc 1 (2 * n - 2) \ restrictedSumset C).card = h ∧
      ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)).card + 2  ≤  h ∧
      b ∉ restrictedSumset C ∧
      (∀ u ∈ E, 2 * n - 2 + u ∈ ((restrictedSumset C \ C.image (fun x => l + x)).filter
        (fun s => 2 * n - 2 < s))) ∧
      (∀ u, 1  ≤  u → u  ≤  b → u ∉ P.image (fun x => 2 + x) → u ∉ E →
        2 * n - 2 + u ∉ restrictedSumset C) ∧
      (h, b, P, E) ∈ ({(2,4,{0,1,2},∅),(2,6,{0,1,2,3},∅),(2,8,{0,1,2,4,5},∅),
        (3,10,{0,1,2,5,6,7},{5}),(3,10,{0,1,2,5,6,7},{6}),
        (3,10,{0,1,3,4,5,8},{8}),(3,10,{0,1,3,4,5,8},{9}),
        (3,12,{0,1,2,5,6,8,9},{5}),(3,12,{0,1,2,5,6,8,9},{6}),
        (3,14,{0,1,2,5,7,8,10,11},{6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ)) := by
  classical
  let B := Finset.Icc 1 (2 * n - 2) \ restrictedSumset C
  let H := (restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)
  have hcount := outside_partition_count C (2 * n - 2) l hl (by omega)
  change (restrictedSumset (insert l C)).card + B.card = 2 * n - 2 + C.card + H.card at hcount
  have hH : H.card + 2  ≤  B.card := by omega
  have hBc : 2  ≤  B.card := by omega
  have hB (x : ℕ) (hx : x ∈ B) : 0 < x ∧ x  ≤  2 * n - 2 ∧ x ∉ restrictedSumset C := by
    obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
    have hi := Finset.mem_Icc.mp hxI
    exact ⟨by omega, hi.2, hxS⟩
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  let d := B.max' hne
  have hdB : d ∈ B := B.max'_mem hne
  have hdi := hB d hdB
  let F := B.erase d
  have hFc : F.card = B.card - 1 := Finset.card_erase_of_mem hdB
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let b := F.max' hFne
  have hbF : b ∈ F := F.max'_mem hFne
  have hbB : b ∈ B := Finset.mem_of_mem_erase hbF
  have hbi := hB b hbB
  have hbd : b < d := by
    have hle := B.le_max' b hbB
    have hne := Finset.ne_of_mem_erase hbF
    omega
  have hbinfo := prefix_missing C (2 * n - 2) b h0 hdense hbi.1 hbi.2.1 hbi.2.2
  have hdinfo := prefix_missing C (2 * n - 2) d h0 hdense hdi.1 hdi.2.1 hdi.2.2
  have hbdspace := missing_spacing C (2 * n - 2) b d h0 hdense hbi.1 hbd hdi.2.1 hbi.2.2 hdi.2.2
  have h1 := one_mem_of_density C n (by omega) h0 hdense
  have hbound := density_support C n (by omega) hc hdense
  let delta := l - (2 * n - 2)
  have hdelta : 2  ≤  delta := by dsimp [delta]; omega
  have hleq : l = 2 * n - 2 + delta := by dsimp [delta]; omega
  have hfirst (hh : B.card = 2) : 2 * n - 1 ∉ restrictedSumset C := by
    have hzero : H.card = 0 := by omega
    have hm := missing_if_no_outside C (2 * n - 2) l delta 1 hleq (by omega) (by
      intro ht
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
      omega) hzero
    have he : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rwa [he] at hm
  have hbad2 (hh : B.card = 2) : 2 ∈ C := by
    by_contra h2
    obtain ⟨h3, h4, h5⟩ := hbad.resolve_left h2
    have h6 := add_mem_restrictedSumset h1 h5 (by decide : (1 : ℕ)  ≠  5)
    have hd6 : d  ≠  6 := fun he => hdi.2.2 (he.symm ▸ h6)
    have hn5 : 5  ≤  n := by omega
    exact two_holes_bad_initial C n l hn5 hc hNl hbound (hfirst hh) h2 h3 h5 (by change H.card = 0; omega)
  have hnoadj (u : ℕ) (hu : 1  ≤  u) (hub : u + 1  ≤  b)
      (hm1 : 2 * n - 2 + u ∉ restrictedSumset C)
      (hm2 : 2 * n - 2 + u + 1 ∉ restrictedSumset C) : False := by
    by_cases hh : B.card = 2
    · exact hfirst hh (adjacent_first_present C n b d u (by omega) h0 hdense hbi.1 hbd hdi.2.1 hu hub hbi.2.2 hdi.2.2 hm1 hm2)
    · have hcb := Finset.card_erase_of_mem hbF
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase b).card)
      have haF := Finset.mem_of_mem_erase ha
      have hai := hB a (Finset.mem_of_mem_erase haF)
      have hab : a < b := by
        have hle := F.le_max' a haF
        have hne := Finset.ne_of_mem_erase ha
        omega
      exact no_adjacent C n a b d u (by omega) h0 hdense hai.1 hab hbd hdi.2.1 hu hub
        hai.2.2 hbi.2.2 hdi.2.2 hm1 hm2
  have hspacing : ∀ u v, 1  ≤  u → u < v → v  ≤  b →
      2 * n - 2 + u ∉ restrictedSumset C → 2 * n - 2 + v ∉ restrictedSumset C → u + 3  ≤  v := by
    intro u v hu huv hvb huM hvM
    by_contra hh
    have hv : v = u + 1 ∨ v = u + 2 := by omega
    rcases hv with rfl | rfl
    · exact hnoadj u hu hvb huM (by simpa only [Nat.add_assoc] using hvM)
    · exact no_distance_two C n b d u (by omega) h0 hdense hbi.1 hbd hdi.2.1 hu hvb
        hbi.2.2 hdi.2.2 huM (by simpa only [Nat.add_assoc] using hvM)
  have hhigh := high_count_of_spacing C (2 * n - 2) b hspacing
  have hthree := count_three_regions C n b l hc hl hNl hbinfo.1 hbinfo.2.2.2.1 hhigh
  change 3 * n + b / 6  ≤  (restrictedSumset (insert l C)).card + B.card + 3 at hthree
  have hsmall : b / 6  ≤  B.card - 1 := by omega
  have hpow : 2 ^ B.card  ≤  b + 2 := by
    have hp := doubling_card_bound F b (by
      intro x hx
      have hxi := hB x (Finset.mem_of_mem_erase hx)
      have hpar := (prefix_missing C (2 * n - 2) x h0 hdense hxi.1 hxi.2.1 hxi.2.2).1
      exact ⟨by omega, F.le_max' x hx⟩) (by
      intro x hx y hy hxy
      have hxi := hB x (Finset.mem_of_mem_erase hx)
      have hyi := hB y (Finset.mem_of_mem_erase hy)
      exact missing_spacing C (2 * n - 2) x y h0 hdense hxi.1 hxy hyi.2.1 hxi.2.2 hyi.2.2)
    have he : F.card + 1 = B.card := by omega
    rwa [he] at hp
  have hconfig := equality_parameters B.card b hBc hbinfo.1 hpow hsmall (by
    intro hh
    have h2 := hbad2 hh
    have h2sum := add_mem_restrictedSumset h0 h2 (by decide : (0 : ℕ)  ≠  2)
    have hb2 : b  ≠  2 := by intro he; exact hbi.2.2 (by simpa only [he, Nat.zero_add] using h2sum)
    omega)
  have hnum : 4  ≤  b ∧ 2 * B.card  ≤  b ∧ (B.card  ≠  2 → 6  ≤  b) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hconfig
    omega
  have hdeltaHi : delta  ≤  b + 1 := by
    by_contra hh
    let D := (Finset.Icc 1 b).filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
    have he : D \ C.image (fun x => delta + x) = D := by
      apply Finset.Subset.antisymm Finset.sdiff_subset
      intro u hu
      refine Finset.mem_sdiff.mpr ⟨hu,?_⟩
      intro ht
      have hui := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
      omega
    have hout := offset_outside_card C D (2 * n - 2) l delta hleq (by
      intro u hu
      obtain ⟨huI, huS⟩ := Finset.mem_filter.mp hu
      exact ⟨(Finset.mem_Icc.mp huI).1, huS⟩)
    rw [he] at hout
    change D.card  ≤  H.card at hout
    change 2 * b / 3  ≤  D.card at hhigh
    omega
  let P := C ∩ Finset.Icc 0 b
  let Q := Finset.Icc 1 b \ P.image (fun x => delta + x)
  let E := Q.filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
  have hQ (u : ℕ) (hu : u ∈ Q) : 1  ≤  u ∧ u  ≤  b ∧ u ∉ C.image (fun x => delta + x) := by
    obtain ⟨huI, huT⟩ := Finset.mem_sdiff.mp hu
    have hi := Finset.mem_Icc.mp huI
    refine ⟨hi.1, hi.2, ?_⟩
    intro ht
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
    have hxP : x ∈ P := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩
    exact huT (Finset.mem_image.mpr ⟨x, hxP, he⟩)
  have hEout : ∀ u ∈ E, 2 * n - 2 + u ∈ H := by
    intro u hu
    obtain ⟨huQ, huS⟩ := Finset.mem_filter.mp hu
    have hi := hQ u huQ
    exact outside_offset_mem C (2 * n - 2) l delta u hleq hi.1 huS hi.2.2
  have hEc : E.card  ≤  B.card - 2 := by
    have hh := Finset.card_le_card_of_injOn (fun u => 2 * n - 2 + u) hEout (by
      intro x hx y hy he
      change 2 * n - 2 + x = 2 * n - 2 + y at he
      omega)
    omega
  have hEmissing (u : ℕ) (hu : u ∈ Q \ E) : 2 * n - 2 + u ∉ restrictedSumset C := by
    obtain ⟨huQ, huE⟩ := Finset.mem_sdiff.mp hu
    exact fun hs => huE (Finset.mem_filter.mpr ⟨huQ, hs⟩)
  have hF : F = Finset.Icc 1 b \ restrictedSumset C := by
    ext x
    constructor
    · intro hx
      have hi := hB x (Finset.mem_of_mem_erase hx)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, F.le_max' x hx⟩, hi.2.2⟩
    · intro hx
      obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
      have hi := Finset.mem_Icc.mp hxI
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, hxS⟩⟩
  have hform := reflected_prefix C b hnum.1 hbinfo.1 h0 h1 hbinfo.2.2.1 hbinfo.2.2.2.2
  have hpat := density_patterns B.card b delta P E (C ∩ Finset.Icc 2 (b / 2 - 1))
    hconfig Finset.inter_subset_right hform (by
      intro t ht
      rw [prefix_prefix C b t (by have := Finset.mem_range.mp ht; omega)]
      exact hdense t (by have := Finset.mem_range.mp ht; omega)) (by
      by_cases hh : B.card = 2
      · rw [if_pos hh]
        exact (prefix_membership C P b rfl 2 (by omega)).mp (hbad2 hh)
      · rw [if_neg hh]
        have hb6 := hnum.2.2 hh
        simpa only [← prefix_membership C P b rfl 2 (by omega),
          ← prefix_membership C P b rfl 3 (by omega),
          ← prefix_membership C P b rfl 4 (by omega),
          ← prefix_membership C P b rfl 5 (by omega)] using hbad)
    (by rw [prefix_holes, ← hF]; exact hFc) (Finset.mem_Icc.mpr ⟨hdelta, hdeltaHi⟩)
    (Finset.filter_subset _ _) hEc (by
      intro x hx y hy hxy
      have hxi := hQ x (Finset.mem_sdiff.mp hx).1
      have hyi := hQ y (Finset.mem_sdiff.mp hy).1
      exact hspacing x y hxi.1 hxy hyi.2.1 (hEmissing x hx) (hEmissing y hy))
  refine ⟨B.card, b, P, E, by omega, by omega, rfl, rfl, hH, hbi.2.2, hEout, ?_, hpat.2⟩
  intro u hu hub huT huE
  apply hEmissing u
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hu, hub⟩, ?_⟩, huE⟩
  simpa only [hpat.1] using huT

def density_force (C D : Finset ℕ) (N t x : ℕ)
    (hdense : ∀ t  ≤  N, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (ht : t  ≤  N) (hsmall : 2 * (Finset.Icc 0 t \ insert x D).card < t + 2)
    (hD : ∀ d ∈ D, d ∉ C) : x ∈ C := by
  by_contra hn
  have hsub : C ∩ Finset.Icc 0 t ⊆ Finset.Icc 0 t \ insert x D := by
    intro y hy
    obtain ⟨hyC, hyI⟩ := Finset.mem_inter.mp hy
    refine Finset.mem_sdiff.mpr ⟨hyI, ?_⟩
    intro hh
    rcases Finset.mem_insert.mp hh with rfl | hyD
    · exact hn hyC
    · exact hD y hyD hyC
  have hc := Finset.card_le_card hsub
  have hd := hdense t ht
  omega

def descent_diagonal (C : Finset ℕ) (n t x : ℕ) (hn : 2  ≤  n) (hc : C.card = n)
    (hbound : ∀ a ∈ C, a  ≤  2 * n - 3)
    (hfirst : 2 * n - 1 ∉ restrictedSumset C)
    (hmiss : 2 * n - 2 + t ∉ restrictedSumset C)
    (hx : x ∈ C) (hlo : t  ≤  x + 1) (habs : x + 1 - t ∉ C) :
    2 * x = 2 * n - 2 + t := by
  by_contra hnEq
  exact habs (high_descent C n t x hn hc hbound hfirst hmiss hx hlo (hbound x hx) hnEq)

set_option maxHeartbeats 3000000 in
def equality_rows_impossible (C : Finset ℕ) (n h b : ℕ) (P E : Finset ℕ)
    (hn : 3  ≤  n) (hc : C.card = n) (h0 : 0 ∈ C)
    (hdense : ∀ t  ≤  2 * n - 2, t + 2  ≤  2 * (C ∩ Finset.Icc 0 t).card)
    (hbN : 2 * b + 2  ≤  2 * n - 2) (hp : C ∩ Finset.Icc 0 b = P)
    (hholes : (Finset.Icc 1 (2 * n - 2) \ restrictedSumset C).card = h)
    (hout : ((restrictedSumset C \ C.image (fun x => 2 * n + x)).filter
      (fun s => 2 * n - 2 < s)).card + 2  ≤  h)
    (hbmiss : b ∉ restrictedSumset C)
    (hEout : ∀ u ∈ E, 2 * n - 2 + u ∈ ((restrictedSumset C \ C.image
      (fun x => 2 * n + x)).filter (fun s => 2 * n - 2 < s)))
    (hmissing : ∀ u, 1  ≤  u → u  ≤  b → u ∉ P.image (fun x => 2 + x) → u ∉ E →
      2 * n - 2 + u ∉ restrictedSumset C)
    (hrow : (h, b, P, E) ∈ ({(2,4,{0,1,2},∅),(2,6,{0,1,2,3},∅),(2,8,{0,1,2,4,5},∅),
      (3,10,{0,1,2,5,6,7},{5}),(3,10,{0,1,2,5,6,7},{6}),
      (3,10,{0,1,3,4,5,8},{8}),(3,10,{0,1,3,4,5,8},{9}),
      (3,12,{0,1,2,5,6,8,9},{5}),(3,12,{0,1,2,5,6,8,9},{6}),
      (3,14,{0,1,2,5,7,8,10,11},{6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ))) : False := by
  have hbound := density_support C n (by omega) hc hdense
  have hnext := after_missing_next C (2 * n - 2) b hdense
  have hzero (hh : h = 2) (u : ℕ) (hu : 0 < u) (hup : u  ≤  b + 2)
      (huT : u ∉ P.image (fun x => 2 + x)) : 2 * n - 2 + u ∉ restrictedSumset C := by
    apply missing_if_no_outside C (2 * n - 2) (2 * n) 2 u (by omega) hu
    · intro ht
      exact huT ((offset_translate_iff C P b 2 u hp hup).mp ht |>.2 |> fun h =>
        Finset.mem_image.mpr ⟨u - 2, h, by have := (offset_translate_iff C P b 2 u hp hup).mp ht; omega⟩)
    · omega
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrow
  rcases hrow with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals
    have hfirst' := hmissing 1 (by decide) (by decide) (by decide) (by decide)
    have hfirst : 2 * n - 1 ∉ restrictedSumset C := by
      have he : 2 * n - 2 + 1 = 2 * n - 1 := by omega
      rwa [he] at hfirst'
    have hpm := prefix_membership C _ _ hp
  · have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have h5 := missing_successor C (2 * n - 2) 4 hdense (by omega) (by rw [hp]; decide)
    have hm5 := hzero rfl 5 (by decide) (by decide) (by decide)
    have hm6 := hzero rfl 6 (by decide) (by decide) (by decide)
    have h7 : 7 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 5 7 (by omega) hc hbound hfirst hm5 hh (by decide) (by simpa using h3)
      omega
    have h6 : 6 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_right h7
    have h8 : 8 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 5 8 (by omega) hc hbound hfirst hm5 hh (by decide) (by simpa using h4)
      omega
    have h9 : 9 ∈ C := density_force C {3,4,7,8} (2 * n - 2) 9 9 hdense (by omega) (by decide) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    have hdiag := descent_diagonal C n 6 9 (by omega) hc hbound hfirst hm6 h9 (by decide) (by simpa using h4)
    have hn7 : n = 7 := by omega
    have h10 : 10 ∈ C := by
      have hr := odd_high_reflection C n (by omega) hc hbound hfirst 10 (by omega)
      apply hr.mpr
      have he : 2 * n - 1 - 10 = 3 := by omega
      rwa [he]
    have hsub : ({0,1,2,5,6,9,10} : Finset ℕ) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact (hpm 1 (by decide)).mpr (by decide)
      · exact (hpm 2 (by decide)).mpr (by decide)
      · exact h5
      · exact h6
      · exact h9
      · exact h10
    have hle := Finset.card_le_card (show
      Finset.Icc 1 (2 * n - 2) \ restrictedSumset C ⊆
        Finset.Icc 1 (2 * n - 2) \ restrictedSumset {0,1,2,5,6,9,10} from by
      intro x hx
      obtain ⟨hxI,hxS⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxI, fun hh => hxS (restricted_mono hsub hh)⟩)
    have hsmall : (Finset.Icc 1 (2 * n - 2) \ restrictedSumset {0,1,2,5,6,9,10}).card = 1 := by rw [hn7]; decide
    omega
  · have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have h5 : 5 ∉ C := by rw [hpm 5 (by decide)]; decide
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have hm6 := hzero rfl 6 (by decide) (by decide) (by decide)
    have hm7 := hzero rfl 7 (by decide) (by decide) (by decide)
    have h9 : 9 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 6 9 (by omega) hc hbound hfirst hm6 hh (by decide) (by simpa using h4)
      omega
    have h8 : 8 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_right h9
    have h11 : 11 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 7 11 (by omega) hc hbound hfirst hm7 hh (by decide) (by simpa using h5)
      omega
    have h10 : 10 ∈ C := density_force C {4,5,6,9,11} (2 * n - 2) 11 10 hdense (by omega) (by decide) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    have hdiag := descent_diagonal C n 6 10 (by omega) hc hbound hfirst hm6 h10 (by decide) (by simpa using h5)
    have hn8 : n = 8 := by omega
    apply h11
    have hr := odd_high_reflection C n (by omega) hc hbound hfirst 11 (by omega)
    apply hr.mpr
    have he : 2 * n - 1 - 11 = 4 := by omega
    rwa [he]
  · have hm5 := hzero rfl 5 (by decide) (by decide) (by decide)
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have h7 : 7 ∉ C := by rw [hpm 7 (by decide)]; decide
    rcases hnext (by decide) (by omega) (by rw [hp]; decide) with h10 | h11
    · have hdiag := descent_diagonal C n 5 10 (by omega) hc hbound hfirst hm5 h10 (by decide) (by simpa using h6)
      omega
    · have hdiag := descent_diagonal C n 5 11 (by omega) hc hbound hfirst hm5 h11 (by decide) (by simpa using h7)
      omega
  · have hm10 := hmissing 10 (by decide) (by decide) (by decide) (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    rcases hnext (by decide) (by omega) (by rw [hp]; decide) with h12 | h13
    · have hdiag := descent_diagonal C n 10 12 (by omega) hc hbound hfirst hm10 h12 (by decide) (by simpa using h3)
      omega
    · have hdiag := descent_diagonal C n 10 13 (by omega) hc hbound hfirst hm10 h13 (by decide) (by simpa using h4)
      omega
  · have hm5 := hmissing 5 (by decide) (by decide) (by decide) (by decide)
    have h7 : 7 ∈ C := (hpm 7 (by decide)).mpr (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have hdiag := descent_diagonal C n 5 7 (by omega) hc hbound hfirst hm5 h7 (by decide) (by simpa using h3)
    omega
  · have hm4 := hmissing 4 (by decide) (by decide) (by decide) (by decide)
    have h9 : 9 ∉ C := by rw [hpm 9 (by decide)]; decide
    have h10 : 10 ∉ C := by rw [hpm 10 (by decide)]; decide
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have h12 : 12 ∉ C := by
      intro hh
      have hd := descent_diagonal C n 4 12 (by omega) hc hbound hfirst hm4 hh (by decide) (by simpa using h9)
      omega
    have h13 : 13 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_left h12
    have hd := descent_diagonal C n 4 13 (by omega) hc hbound hfirst hm4 h13 (by decide) (by simpa using h10)
    have hn12 : n = 12 := by omega
    have hm9 := hmissing 9 (by decide) (by decide) (by decide) (by decide)
    have h14 : 14 ∉ C := by
      intro hh
      have hd := descent_diagonal C n 9 14 (by omega) hc hbound hfirst hm9 hh (by decide) (by simpa using h6)
      omega
    have h15 : 15 ∉ C := by
      intro hh
      have hd := descent_diagonal C n 4 15 (by omega) hc hbound hfirst hm4 hh (by decide) (by simpa using h12)
      omega
    have hh : 15 ∈ C := density_force C {2,6,7,9,10,12,14} (2*n-2) 15 15 hdense (by omega) (by decide) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hpm 2 (by decide)]; decide
      · exact h6
      · rw [hpm 7 (by decide)]; decide
      · exact h9
      · exact h10
      · exact h12
      · exact h14)
    exact h15 hh
  · have hm4 := hmissing 4 (by decide) (by decide) (by decide) (by decide)
    have h9 : 9 ∉ C := by rw [hpm 9 (by decide)]; decide
    have h10 : 10 ∉ C := by rw [hpm 10 (by decide)]; decide
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have h12 : 12 ∉ C := by
      intro hh
      have hd := descent_diagonal C n 4 12 (by omega) hc hbound hfirst hm4 hh (by decide) (by simpa using h9)
      omega
    have h13 : 13 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_left h12
    have hd := descent_diagonal C n 4 13 (by omega) hc hbound hfirst hm4 h13 (by decide) (by simpa using h10)
    have hn12 : n = 12 := by omega
    have hm8 := hmissing 8 (by decide) (by decide) (by decide) (by decide)
    have hh := descent_diagonal C n 8 13 (by omega) hc hbound hfirst hm8 h13 (by decide) (by simpa using h6)
    omega
  · have hm6 := hmissing 6 (by decide) (by decide) (by decide) (by decide)
    have h8 : 8 ∈ C := (hpm 8 (by decide)).mpr (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have hdiag := descent_diagonal C n 6 8 (by omega) hc hbound hfirst hm6 h8 (by decide) (by simpa using h3)
    omega
  · have hm5 := hmissing 5 (by decide) (by decide) (by decide) (by decide)
    have h8 : 8 ∈ C := (hpm 8 (by decide)).mpr (by decide)
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have hdiag := descent_diagonal C n 5 8 (by omega) hc hbound hfirst hm5 h8 (by decide) (by simpa using h4)
    omega
  · have hm5 := hmissing 5 (by decide) (by decide) (by decide) (by decide)
    have h7 : 7 ∈ C := (hpm 7 (by decide)).mpr (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have hdiag := descent_diagonal C n 5 7 (by omega) hc hbound hfirst hm5 h7 (by decide) (by simpa using h3)
    omega

def lemma31 (C : Finset ℕ) (n l : ℕ) (hn : 3  ≤  n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hNl : 2*n  ≤  l)
    (hdense : ∀ t  ≤  2*n-2, t+2  ≤  2*(C ∩ Finset.Icc 0 t).card)
    (hseed : 2 ∈ C ∨ (3 ∈ C ∧ 4 ∈ C ∧ 5 ∈ C)) :
    3*n-3  ≤  (restrictedSumset (insert l C)).card := by
  have hbound := density_support C n (by omega) hc hdense
  have hl : l ∉ C := by intro hh; have := hbound l hh; omega
  by_contra hbad
  have heq : (restrictedSumset (insert l C)).card  ≤  3*n-4 := by omega
  obtain ⟨h,b,P,E,hell,hbN,hp,hholes,hout,hbmiss,hEout,hmissing,hrow⟩ :=
    strict_equality_reduction C n l hn hc h0 hl hNl hdense heq hseed
  subst l
  exact equality_rows_impossible C n h b P E hn hc h0 hdense hbN hp hholes hout hbmiss hEout hmissing hrow

-- Lemma 31: the finite predicate is an inline equivalence, with both coverage and validity.

def density_of_indexed (C : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) (hn : 1  ≤  n)
    (hC : C=(Finset.range n).image a) (hzero : a 0=0)
    (hstrict : ∀ i j, i<j → j<n → a i<a j)
    (hdense : ∀ i, 0 < i → i<n → a i<2*i) :
    ∀ t  ≤  2*n-2, t+2  ≤  2*(C ∩ Finset.Icc 0 t).card := by
  intro t ht
  let r := (t+1)/2
  have hr : r<n := by dsimp [r]; omega
  have hsub : (Finset.range (r+1)).image a ⊆ C ∩ Finset.Icc 0 t := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    refine Finset.mem_inter.mpr ⟨?_,Finset.mem_Icc.mpr ⟨by omega,?_⟩⟩
    · rw [hC]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
    · by_cases hi0 : i=0
      · simpa only [hi0,hzero] using Nat.zero_le t
      · have hd := hdense i (by omega) (by omega)
        dsimp [r] at hi
        omega
  have hcard : ((Finset.range (r+1)).image a).card = r+1 := by
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj he
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hh | hh | hh
    · have := hstrict i j hh (by omega); omega
    · exact hh
    · have := hstrict j i hh (by omega); omega
  have hh := Finset.card_le_card hsub
  rw [hcard] at hh
  dsimp [r] at hh
  omega

def lemma31_indexed (C : Finset ℕ) (a : ℕ → ℕ) (n l : ℕ)
    (hn : 3  ≤  n) (hc : C.card=n) (hC : C=(Finset.range n).image a)
    (hzero : a 0=0) (hstrict : ∀ i j, i<j → j<n → a i<a j)
    (hdense : ∀ i, 0 < i → i<n → a i<2*i) (hNl : 2*n  ≤  l)
    (hseed : 2 ∈ C ∨ (3 ∈ C ∧ 4 ∈ C ∧ 5 ∈ C)) :
    3*(n+1)-6  ≤  (restrictedSumset (insert l C)).card := by
  have h0 : 0 ∈ C := by
    rw [hC]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),hzero⟩
  have h := lemma31 C n l hn hc h0 hNl
    (density_of_indexed C a n (by omega) hC hzero hstrict hdense) hseed
  omega

-- Lemma 30(6), with spacing stated explicitly for both of its cases.

def exceptional_prefix_sums :
    restrictedSumset ({0,1,3,5,6,7} : Finset ℕ) = Finset.Icc 1 13 \ {2} := by decide

def exceptional_low_coverage (C : Finset ℕ)
    (hprefix : ({0,1,3,5,6,7} : Finset ℕ) ⊆ C) :
    Finset.Icc 1 13 \ {2} ⊆ restrictedSumset C := by
  rw [← exceptional_prefix_sums]
  exact restricted_mono hprefix

-- Lemma 33 includes q=7. This proof uses its particular prefix, with no seven-element induction.

def lemma33_one_hole (C : Finset ℕ) (n l : ℕ) (hn : 6 ≤ n) (hc : C.card=n)
    (hNl : 2*n ≤ l) (hbound : ∀ x ∈ C, x ≤ 2*n-3)
    (h2 : 2 ∉ C) (h3 : 3 ∈ C) (h5 : 5 ∈ C)
    (hholes : (Finset.Icc 1 (2*n-2) \ restrictedSumset C).card ≤ 1) :
    3*(n+1)-5  ≤  (restrictedSumset (insert l C)).card := by
  have hl : l ∉ C := by intro hh; have := hbound l hh; omega
  have hcount := outside_partition_count C (2*n-2) l hl (by omega)
  by_contra hbad
  have hout : ((restrictedSumset C \ C.image (fun x => l+x)).filter
      (fun s => 2*n-2 < s)).card=0 := by omega
  have hfirst : 2*n-1 ∉ restrictedSumset C := by
    have hh := missing_if_no_outside C (2*n-2) l (l-(2*n-2)) 1
      (by omega) (by decide) (by
        intro hs
        obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hs
        omega) hout
    have he : 2*n-2+1=2*n-1 := by omega
    rwa [he] at hh
  exact two_holes_bad_initial C n l (by omega) hc hNl hbound hfirst h2 h3 h5 hout

def exceptional_high_two (C : Finset ℕ) (n l : ℕ) (hn : 6 ≤ n) (hc : C.card=n)
    (hNl : 2*n ≤ l) (hbound : ∀ x ∈ C, x ≤ 2*n-3)
    (hfirst : 2*n-1 ∉ restrictedSumset C)
    (h2 : 2 ∉ C) (h4 : 4 ∉ C) (h3 : 3 ∈ C) (h5 : 5 ∈ C)
    (h6 : 6 ∈ C) (h7 : 7 ∈ C) :
    2  ≤  ((restrictedSumset C \ C.image (fun x => l+x)).filter
      (fun s => 2*n-2 < s)).card := by
  have hlast : 2*n-3 ∈ C := by
    apply (odd_high_reflection C n (by omega) hc hbound hfirst (2*n-3) (by omega)).mpr
    have he : 2*n-1-(2*n-3)=2 := by omega
    rwa [he]
  have hs2 : 2*n-2+2 ∈ restrictedSumset C := by
    have h := add_mem_restrictedSumset h3 hlast (by omega)
    convert h using 1 <;> omega
  have hs4 : 2*n-2+4 ∈ restrictedSumset C := by
    have h := add_mem_restrictedSumset h5 hlast (by omega)
    convert h using 1 <;> omega
  have hs5 : 2*n-2+5 ∈ restrictedSumset C := by
    have h := add_mem_restrictedSumset h6 hlast (by omega)
    convert h using 1 <;> omega
  have hs6 : 2*n-2+6 ∈ restrictedSumset C := by
    have h := add_mem_restrictedSumset h7 hlast (by omega)
    convert h using 1 <;> omega
  let delta := l-(2*n-2)
  have hd : 2 ≤ delta := by dsimp [delta]; omega
  have hl : l=2*n-2+delta := by dsimp [delta]; omega
  let H := (restrictedSumset C \ C.image (fun x => l+x)).filter (fun s => 2*n-2 < s)
  have hout (u : ℕ) (hu : 0 < u) (hs : 2*n-2+u ∈ restrictedSumset C)
      (hT : u ∉ C.image (fun x => delta+x)) : 2*n-2+u ∈ H :=
    outside_offset_mem C (2*n-2) l delta u hl hu hs hT
  have hp (u v : ℕ) (hu : 2*n-2+u ∈ H) (hv : 2*n-2+v ∈ H) (hne : u ≠ v) : 2 ≤ H.card := by
    have hh := Finset.one_lt_card.mpr ⟨_,hu,_,hv,by omega⟩
    omega
  change 2 ≤ H.card
  by_cases hd2 : delta=2
  · apply hp 4 6 (hout 4 (by decide) hs4 ?_) (hout 6 (by decide) hs6 ?_) (by decide)
    · intro ht
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=2 := by omega
      exact h2 (he ▸ hx)
    · intro ht
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=4 := by omega
      exact h4 (he ▸ hx)
  by_cases hd3 : delta=3
  · apply hp 2 5 (hout 2 (by decide) hs2 ?_) (hout 5 (by decide) hs5 ?_) (by decide)
    · intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega
    · intro ht
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=2 := by omega
      exact h2 (he ▸ hx)
  by_cases hd4 : delta=4
  · apply hp 2 6 (hout 2 (by decide) hs2 ?_) (hout 6 (by decide) hs6 ?_) (by decide)
    · intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega
    · intro ht
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=2 := by omega
      exact h2 (he ▸ hx)
  · apply hp 2 4 (hout 2 (by decide) hs2 ?_) (hout 4 (by decide) hs4 ?_) (by decide)
    all_goals intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega

def unique_outside_missing (C : Finset ℕ) (N l s z : ℕ)
    (hcard : ((restrictedSumset C \ C.image (fun x => l+x)).filter (fun x => N<x)).card ≤ 1)
    (hs : s ∈ restrictedSumset C) (hsN : N<s) (hsl : s<l)
    (hzN : N<z) (hz : z ≠ s) (hzout : z ∉ C.image (fun x => l+x)) :
    z ∉ restrictedSumset C := by
  intro hzS
  have hsout : s ∉ C.image (fun x => l+x) := by
    intro hh; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hh; omega
  have htwo := Finset.one_lt_card.mpr ⟨s,Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hs,hsout⟩,hsN⟩,z,Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hzS,hzout⟩,hzN⟩,hz.symm⟩
  change 1 < ((restrictedSumset C \ C.image (fun x => l+x)).filter (fun x => N<x)).card at htwo
  omega

def tail_count (C : Finset ℕ) (n N p : ℕ) (hc : C.card=n) (hp : 0 < p)
    (hpN : p ≤ N) (hbound : ∀ x ∈ C, x ≤ N) :
    (C ∩ Finset.Icc p N).card + (C ∩ Finset.Icc 0 (p-1)).card = n := by
  have hfull : C ∩ Finset.Icc 0 N=C := Finset.inter_eq_left.mpr (by
    intro x hx; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,hbound x hx⟩)
  have hh := prefix_split C (p-1) N (by omega)
  have he : p-1+1=p := by omega
  rw [he,hfull,hc] at hh
  omega

def exceptional_even_sums (C : Finset ℕ) (n : ℕ) (hn : 8 ≤ n)
    (hprog : ∀ x, 5 ≤ x → x ≤ n+1 → x%2=(n+1)%2 → x ∈ C) :
    ∀ d, 14 ≤ d → d ≤ 2*n-2 → d%2=0 → d ∈ restrictedSumset C := by
  intro d hd hdN heven
  let b := d/2+1+(d/2+n)%2
  let a := d-b
  have hab : 5 ≤ a ∧ a<b ∧ b ≤ n+1 ∧ a%2=(n+1)%2 ∧ b%2=(n+1)%2 ∧ a+b=d := by
    dsimp [a,b]
    omega
  have ha := hprog a hab.1 (by omega) hab.2.2.2.1
  have hb := hprog b (by omega) hab.2.2.1 hab.2.2.2.2.1
  exact hab.2.2.2.2.2 ▸ add_mem_restrictedSumset ha hb (by omega)

-- The difficult two-hole case in Lemma 33, with the first high sum present.

def exceptional_two_holes_present (C : Finset ℕ) (n l : ℕ) (hn : 8 ≤ n) (hc : C.card=n)
    (hNl : 2*n ≤ l) (hbound : ∀ x ∈ C, x ≤ 2*n-3)
    (hprefix : C ∩ Finset.Icc 0 7={0,1,3,5,6,7})
    (hfirst : 2*n-1 ∈ restrictedSumset C)
    (hout : ((restrictedSumset C \ C.image (fun x => l+x)).filter (fun s => 2*n-2 < s)).card ≤ 1) :
    ∀ d, 14 ≤ d → d ≤ 2*n-2 → d%2=0 → d ∈ restrictedSumset C := by
  have hm := prefix_membership C {0,1,3,5,6,7} 7 hprefix
  have h2 : 2 ∉ C := by rw [hm 2 (by decide)]; decide
  have h4 : 4 ∉ C := by rw [hm 4 (by decide)]; decide
  have h3 : 3 ∈ C := (hm 3 (by decide)).mpr (by decide)
  have h7 : 7 ∈ C := (hm 7 (by decide)).mpr (by decide)
  let N := 2*n-2
  have hmiss (u : ℕ) (hu : 2 ≤ u) (hT : N+u ∉ C.image (fun x => l+x)) :
      N+u ∉ restrictedSumset C := by
    apply unique_outside_missing C N l (2*n-1) (N+u) hout hfirst
      (by dsimp [N]; omega) (by omega) (by omega) (by dsimp [N]; omega) hT
  have hlower (p M : ℕ) (hp : p=3 ∨ p=5) (hM : 2*n-3 ≤ M) (hpM : p ≤ M) :
      (C ∩ Finset.Icc p M).card = n-(if p=3 then 2 else 3) := by
    have hlow : C ∩ Finset.Icc 0 (p-1) = if p=3 then {0,1} else {0,1,3} := by
      rcases hp with rfl | rfl
      · rw [← prefix_prefix C 7 2 (by decide),hprefix]; decide
      · rw [← prefix_prefix C 7 4 (by decide),hprefix]; decide
    have hh := tail_count C n M p hc (by omega) hpM (by intro x hx; have := hbound x hx; omega)
    rw [hlow] at hh
    rcases hp with rfl | rfl <;> norm_num at hh ⊢ <;> omega
  have hcase (hL : N+4 ≤ l) : False := by
    have hm2 := hmiss 2 (by decide) (by intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega)
    have hm3 := hmiss 3 (by decide) (by intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega)
    have hc3 := hlower 3 N (by simp) (by dsimp [N]; omega) (by dsimp [N]; omega)
    have hr := interval_reflection C 3 (N+3) (by dsimp [N]; omega) hm3 (by
      have he : N+3-3=N := by omega
      rw [he,Nat.card_Icc,hc3]
      dsimp [N]; omega)
    have hN1 : N-1 ∉ C := by
      intro hh
      have hs := add_mem_restrictedSumset h3 hh (by dsimp [N]; omega)
      apply hm2
      convert hs using 1 <;> dsimp [N] <;> omega
    have hh := (hr.1 4 (by decide) (by dsimp [N]; omega)).1
    have he : N+3-4=N-1 := by omega
    rw [he] at hh
    exact h4 (hh.resolve_right hN1)
  have hl3 : l ≤ N+3 := by by_contra hh; exact hcase (by omega)
  have hcase3 (hL : l=N+3) : False := by
    have hm2 := hmiss 2 (by decide) (by intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht; omega)
    have hm5 := hmiss 5 (by decide) (by
      intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have he : x=2 := by omega
      exact h2 (he ▸ hx))
    have hc3 := hlower 3 (N-1) (by simp) (by dsimp [N]; omega) (by dsimp [N]; omega)
    have hr := interval_reflection C 3 (N+2) (by dsimp [N]; omega) hm2 (by
      have he : N+2-3=N-1 := by omega
      rw [he,Nat.card_Icc,hc3]
      dsimp [N]; omega)
    have hN2 : N-2 ∉ C := by
      intro hh
      have hs := add_mem_restrictedSumset h7 hh (by dsimp [N]; omega)
      apply hm5
      convert hs using 1 <;> dsimp [N] <;> omega
    have hh := (hr.1 4 (by decide) (by dsimp [N]; omega)).1
    have he : N+2-4=N-2 := by omega
    rw [he] at hh
    exact h4 (hh.resolve_right hN2)
  have hL : l=N+2 := by
    have hh : l ≠ N+3 := hcase3
    dsimp [N] at *
    omega
  have hm4 := hmiss 4 (by decide) (by
    intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
    have he : x=2 := by omega
    exact h2 (he ▸ hx))
  have hm6 := hmiss 6 (by decide) (by
    intro ht; obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
    have he : x=4 := by omega
    exact h4 (he ▸ hx))
  have hc5 := hlower 5 (N-1) (by simp) (by dsimp [N]; omega) (by dsimp [N]; omega)
  have hr := interval_reflection C 5 (N+4) (by dsimp [N]; omega) hm4 (by
    have he : N+4-5=N-1 := by omega
    rw [he,Nat.card_Icc,hc5]
    dsimp [N]; omega)
  have hmid : n+1 ∈ C :=
    ((hr.1 (n+1) (by omega) (by dsimp [N]; omega)).2.mpr (by dsimp [N]; omega)).1
  have hprog : ∀ d x, n+1-x=d → 5 ≤ x → x ≤ n+1 → x%2=(n+1)%2 → x ∈ C := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hd hx hxN hpar
      by_cases he : x=n+1
      · exact he ▸ hmid
      have hx2 : x+2 ≤ n+1 := by omega
      have hxc := ih (n+1-(x+2)) (by omega) (x+2) rfl (by omega) hx2 (by omega)
      have hy : N+4-x ∉ C := by
        intro hh
        have hs := add_mem_restrictedSumset hxc hh (by dsimp [N]; omega)
        apply hm6
        convert hs using 1 <;> dsimp [N] <;> omega
      exact ((hr.1 x hx (by dsimp [N]; omega)).1).resolve_right hy
  exact exceptional_even_sums C n hn (fun x hx hxN hp => hprog (n+1-x) x rfl hx hxN hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_14 :
    ∀ Y ∈ (Finset.Icc 2 (14/2-1)).powerset,
    let P := ({0,1,14/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (14/2-1) \ Y).image (fun x => 14-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (14+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 14 \ restrictedSumset P).card=2 → Y={3,5,6} := by
  intro Y hY
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([2, 3, 4, 5, 6] : List ℕ).sublists.all (fun y =>
      !prefixValid 14 0 (prefixList 14 ([] ++ y)) ||
        ([[3, 5, 6]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6] : List ℕ).toFinset = Finset.Icc 2 6 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 14 0 (by omega) [] [2, 3, 4, 5, 6] [[3, 5, 6]]
    hc Y hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_14_0 :
    ∀ delta ∈ Finset.Icc 2 (14+1),
    let P := ({0,1,3,5,6,7,10,12} : Finset ℕ)
    let T := (if delta=2 then {4,6,10,11,13} else if delta=3 then {1,2,5,7,11,12} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 14 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (delta=2 ∧ P={0,1,3,5,6,7,10,12} ∧ (F={4,11} ∨ F={6,11})) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 14).all (fun delta => traceValid 14 delta 2 [0, 1, 3, 5, 6, 7, 10, 12] (if delta=2 then [4,6,10,11,13] else if delta=3 then [1,2,5,7,11,12] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [[4, 11], [6, 11]] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 14 delta 2 [0, 1, 3, 5, 6, 7, 10, 12] (if delta=2 then [4,6,10,11,13] else if delta=3 then [1,2,5,7,11,12] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [[4, 11], [6, 11]] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      List.toFinset_cons, List.toFinset_nil, or_false] at hallowed
    rcases hallowed with rfl | rfl <;> decide
  · simp at hallowed

set_option maxHeartbeats 2000000 in
def exceptional_certificate_14 (Y P E : Finset ℕ) (delta : ℕ)
    (hY : Y ∈ (Finset.Icc 2 (14/2-1)).powerset)
    (hP : P=({0,1,14/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (14/2-1) \ Y).image (fun x => 14-x))) (hvalid : (∀ t ∈ Finset.range (14+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧ (Finset.Icc 1 14 \ restrictedSumset P).card=2)
    (hd : delta ∈ Finset.Icc 2 (14+1))
    (hE : E ⊆ Finset.Icc 1 14 \ P.image (fun x => delta+x)) (hEc : E.card ≤ 2)
    (hs : ∀ x ∈ (Finset.Icc 1 14 \ P.image (fun x => delta+x)) \ E,
      ∀ y ∈ (Finset.Icc 1 14 \ P.image (fun x => delta+x)) \ E, x<y → x+3 ≤ y) :
    delta=2 ∧ P={0,1,3,5,6,7,10,12} ∧ (E={4,11} ∨ E={6,11}) := by
  have hh := exceptional_cover_14 Y hY
  dsimp only at hh
  rw [← hP] at hh
  have hcover := hh ⟨hvalid.2.1,hvalid.1,hvalid.2.2⟩
  rcases hcover with rfl
  · have he : P={0,1,3,5,6,7,10,12} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_14_0 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_16 :
    ∀ Y ∈ (Finset.Icc 2 (16/2-1)).powerset,
    let P := ({0,1,16/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (16/2-1) \ Y).image (fun x => 16-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (16+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 16 \ restrictedSumset P).card=2 → Y={3,5,6,7} := by
  intro Y hY
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([2, 3, 4, 5, 6, 7] : List ℕ).sublists.all (fun y =>
      !prefixValid 16 0 (prefixList 16 ([] ++ y)) ||
        ([[3, 5, 6, 7]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset = Finset.Icc 2 7 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hY
  have hh := prefix_cover_from_list 16 0 (by omega) [] [2, 3, 4, 5, 6, 7] [[3, 5, 6, 7]]
    hc Y hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_16_0 :
    ∀ delta ∈ Finset.Icc 2 (16+1),
    let P := ({0,1,3,5,6,7,8,12,14} : Finset ℕ)
    let T := (if delta=2 then {4,6,11,12,13} else if delta=3 then {1,2,12,13,14} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 16).all (fun delta => traceValid 16 delta 2 [0, 1, 3, 5, 6, 7, 8, 12, 14] (if delta=2 then [4,6,11,12,13] else if delta=3 then [1,2,12,13,14] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 16 delta 2 [0, 1, 3, 5, 6, 7, 8, 12, 14] (if delta=2 then [4,6,11,12,13] else if delta=3 then [1,2,12,13,14] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxHeartbeats 2000000 in
def exceptional_certificate_16 (Y P E : Finset ℕ) (delta : ℕ)
    (hY : Y ∈ (Finset.Icc 2 (16/2-1)).powerset)
    (hP : P=({0,1,16/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (16/2-1) \ Y).image (fun x => 16-x))) (hvalid : (∀ t ∈ Finset.range (16+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧ (Finset.Icc 1 16 \ restrictedSumset P).card=2)
    (hd : delta ∈ Finset.Icc 2 (16+1))
    (hE : E ⊆ Finset.Icc 1 16 \ P.image (fun x => delta+x)) (hEc : E.card ≤ 2)
    (hs : ∀ x ∈ (Finset.Icc 1 16 \ P.image (fun x => delta+x)) \ E,
      ∀ y ∈ (Finset.Icc 1 16 \ P.image (fun x => delta+x)) \ E, x<y → x+3 ≤ y) :
    False := by
  have hh := exceptional_cover_16 Y hY
  dsimp only at hh
  rw [← hP] at hh
  have hcover := hh ⟨hvalid.2.1,hvalid.1,hvalid.2.2⟩
  rcases hcover with rfl
  · have he : P={0,1,3,5,6,7,8,12,14} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_16_0 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_18_part_0 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18/2} : Finset ℕ) ∪ (∅ ∪ Z) ∪ ((Finset.Icc 2 (18/2-1) \ (∅ ∪ Z)).image (fun x => 18-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2 → (∅ ∪ Z)={3,5,6,7} ∨ (∅ ∪ Z)={3,5,6,7,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 0 (prefixList 18 ([] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 0 (by omega) [] [5, 6, 7, 8] [[3, 5, 6, 7], [3, 5, 6, 7, 8]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_18_part_1 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18/2} : Finset ℕ) ∪ ({2} ∪ Z) ∪ ((Finset.Icc 2 (18/2-1) \ ({2} ∪ Z)).image (fun x => 18-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2 → ({2} ∪ Z)={3,5,6,7} ∨ ({2} ∪ Z)={3,5,6,7,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 0 (prefixList 18 ([2] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8]] : List (List ℕ)).any (fun a => decide ([2] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 0 (by omega) [2] [5, 6, 7, 8] [[3, 5, 6, 7], [3, 5, 6, 7, 8]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_18_part_2 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18/2} : Finset ℕ) ∪ ({3} ∪ Z) ∪ ((Finset.Icc 2 (18/2-1) \ ({3} ∪ Z)).image (fun x => 18-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2 → ({3} ∪ Z)={3,5,6,7} ∨ ({3} ∪ Z)={3,5,6,7,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 0 (prefixList 18 ([3] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8]] : List (List ℕ)).any (fun a => decide ([3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 0 (by omega) [3] [5, 6, 7, 8] [[3, 5, 6, 7], [3, 5, 6, 7, 8]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_18_part_3 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18/2} : Finset ℕ) ∪ ({4} ∪ Z) ∪ ((Finset.Icc 2 (18/2-1) \ ({4} ∪ Z)).image (fun x => 18-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2 → ({4} ∪ Z)={3,5,6,7} ∨ ({4} ∪ Z)={3,5,6,7,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 0 (prefixList 18 ([4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8]] : List (List ℕ)).any (fun a => decide ([4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 0 (by omega) [4] [5, 6, 7, 8] [[3, 5, 6, 7], [3, 5, 6, 7, 8]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_18_part_4 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18/2} : Finset ℕ) ∪ ({2,3} ∪ Z) ∪ ((Finset.Icc 2 (18/2-1) \ ({2,3} ∪ Z)).image (fun x => 18-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2 → ({2,3} ∪ Z)={3,5,6,7} ∨ ({2,3} ∪ Z)={3,5,6,7,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 0 (prefixList 18 ([2, 3] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8]] : List (List ℕ)).any (fun a => decide ([2, 3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 0 (by omega) [2, 3] [5, 6, 7, 8] [[3, 5, 6, 7], [3, 5, 6, 7, 8]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_18_part_5 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18/2} : Finset ℕ) ∪ ({2,4} ∪ Z) ∪ ((Finset.Icc 2 (18/2-1) \ ({2,4} ∪ Z)).image (fun x => 18-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2 → ({2,4} ∪ Z)={3,5,6,7} ∨ ({2,4} ∪ Z)={3,5,6,7,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 0 (prefixList 18 ([2, 4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8]] : List (List ℕ)).any (fun a => decide ([2, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 0 (by omega) [2, 4] [5, 6, 7, 8] [[3, 5, 6, 7], [3, 5, 6, 7, 8]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_18_part_6 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18/2} : Finset ℕ) ∪ ({3,4} ∪ Z) ∪ ((Finset.Icc 2 (18/2-1) \ ({3,4} ∪ Z)).image (fun x => 18-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2 → ({3,4} ∪ Z)={3,5,6,7} ∨ ({3,4} ∪ Z)={3,5,6,7,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 0 (prefixList 18 ([3, 4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8]] : List (List ℕ)).any (fun a => decide ([3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 0 (by omega) [3, 4] [5, 6, 7, 8] [[3, 5, 6, 7], [3, 5, 6, 7, 8]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_18_part_7 :
    ∀ Z ∈ (Finset.Icc 5 8).powerset,
    let P := ({0,1,18/2} : Finset ℕ) ∪ ({2,3,4} ∪ Z) ∪ ((Finset.Icc 2 (18/2-1) \ ({2,3,4} ∪ Z)).image (fun x => 18-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2 → ({2,3,4} ∪ Z)={3,5,6,7} ∨ ({2,3,4} ∪ Z)={3,5,6,7,8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 0 (prefixList 18 ([2, 3, 4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8]] : List (List ℕ)).any (fun a => decide ([2, 3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8] : List ℕ).toFinset = Finset.Icc 5 8 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 18 0 (by omega) [2, 3, 4] [5, 6, 7, 8] [[3, 5, 6, 7], [3, 5, 6, 7, 8]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

def exceptional_cover_18 :
    ∀ Y ∈ (Finset.Icc 2 (18/2-1)).powerset,
    let P := ({0,1,18/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (18/2-1) \ Y).image (fun x => 18-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2 → Y={3,5,6,7} ∨ Y={3,5,6,7,8} := by
  intro Y hY
  let Z := Y ∩ Finset.Icc 5 8
  have hZ : Z ∈ (Finset.Icc 5 8).powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hsplit : Y=(Y ∩ Finset.Icc 2 4) ∪ Z := by
    ext x
    constructor
    · intro hx
      have hi := Finset.mem_Icc.mp (Finset.mem_powerset.mp hY hx)
      by_cases hx4 : x ≤ 4
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hh | hh
      · exact (Finset.mem_inter.mp hh).1
      · exact (Finset.mem_inter.mp hh).1
  rw [hsplit]
  have hlow : (Y ∩ Finset.Icc 2 4) ∈ (Finset.Icc 2 4).powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  generalize hH : Y ∩ Finset.Icc 2 4=H at hlow ⊢
  fin_cases hlow
  all_goals first
    | exact exceptional_cover_18_part_0 Z hZ
    | exact exceptional_cover_18_part_1 Z hZ
    | exact exceptional_cover_18_part_2 Z hZ
    | exact exceptional_cover_18_part_3 Z hZ
    | exact exceptional_cover_18_part_4 Z hZ
    | exact exceptional_cover_18_part_5 Z hZ
    | exact exceptional_cover_18_part_6 Z hZ
    | exact exceptional_cover_18_part_7 Z hZ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_18_0 :
    ∀ delta ∈ Finset.Icc 2 (18+1),
    let P := ({0,1,3,5,6,7,9,10,14,16} : Finset ℕ)
    let T := (if delta=2 then {4,6,13,14,15} else if delta=3 then {1,2,14,15,16} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 18 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 18).all (fun delta => traceValid 18 delta 2 [0, 1, 3, 5, 6, 7, 9, 10, 14, 16] (if delta=2 then [4,6,13,14,15] else if delta=3 then [1,2,14,15,16] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 18 delta 2 [0, 1, 3, 5, 6, 7, 9, 10, 14, 16] (if delta=2 then [4,6,13,14,15] else if delta=3 then [1,2,14,15,16] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_18_1 :
    ∀ delta ∈ Finset.Icc 2 (18+1),
    let P := ({0,1,3,5,6,7,8,9,14,16} : Finset ℕ)
    let T := (if delta=2 then {4,6,12,13,14} else if delta=3 then {1,2,13,14,15} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 18 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 18).all (fun delta => traceValid 18 delta 2 [0, 1, 3, 5, 6, 7, 8, 9, 14, 16] (if delta=2 then [4,6,12,13,14] else if delta=3 then [1,2,13,14,15] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 18 delta 2 [0, 1, 3, 5, 6, 7, 8, 9, 14, 16] (if delta=2 then [4,6,12,13,14] else if delta=3 then [1,2,13,14,15] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxHeartbeats 2000000 in
def exceptional_certificate_18 (Y P E : Finset ℕ) (delta : ℕ)
    (hY : Y ∈ (Finset.Icc 2 (18/2-1)).powerset)
    (hP : P=({0,1,18/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (18/2-1) \ Y).image (fun x => 18-x))) (hvalid : (∀ t ∈ Finset.range (18+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧ (Finset.Icc 1 18 \ restrictedSumset P).card=2)
    (hd : delta ∈ Finset.Icc 2 (18+1))
    (hE : E ⊆ Finset.Icc 1 18 \ P.image (fun x => delta+x)) (hEc : E.card ≤ 2)
    (hs : ∀ x ∈ (Finset.Icc 1 18 \ P.image (fun x => delta+x)) \ E,
      ∀ y ∈ (Finset.Icc 1 18 \ P.image (fun x => delta+x)) \ E, x<y → x+3 ≤ y) :
    False := by
  have hh := exceptional_cover_18 Y hY
  dsimp only at hh
  rw [← hP] at hh
  have hcover := hh ⟨hvalid.2.1,hvalid.1,hvalid.2.2⟩
  rcases hcover with rfl | rfl
  · have he : P={0,1,3,5,6,7,9,10,14,16} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_18_0 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,8,9,14,16} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_18_1 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_20_part_0 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20/2} : Finset ℕ) ∪ (∅ ∪ Z) ∪ ((Finset.Icc 2 (20/2-1) \ (∅ ∪ Z)).image (fun x => 20-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2 → (∅ ∪ Z)={3,5,6,7} ∨ (∅ ∪ Z)={3,5,6,7,8} ∨ (∅ ∪ Z)={3,5,6,7,9} ∨ (∅ ∪ Z)={3,5,6,7,8,9} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 0 (prefixList 20 ([] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 0 (by omega) [] [5, 6, 7, 8, 9] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_20_part_1 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20/2} : Finset ℕ) ∪ ({2} ∪ Z) ∪ ((Finset.Icc 2 (20/2-1) \ ({2} ∪ Z)).image (fun x => 20-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2 → ({2} ∪ Z)={3,5,6,7} ∨ ({2} ∪ Z)={3,5,6,7,8} ∨ ({2} ∪ Z)={3,5,6,7,9} ∨ ({2} ∪ Z)={3,5,6,7,8,9} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 0 (prefixList 20 ([2] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]] : List (List ℕ)).any (fun a => decide ([2] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 0 (by omega) [2] [5, 6, 7, 8, 9] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_20_part_2 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20/2} : Finset ℕ) ∪ ({3} ∪ Z) ∪ ((Finset.Icc 2 (20/2-1) \ ({3} ∪ Z)).image (fun x => 20-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2 → ({3} ∪ Z)={3,5,6,7} ∨ ({3} ∪ Z)={3,5,6,7,8} ∨ ({3} ∪ Z)={3,5,6,7,9} ∨ ({3} ∪ Z)={3,5,6,7,8,9} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 0 (prefixList 20 ([3] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]] : List (List ℕ)).any (fun a => decide ([3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 0 (by omega) [3] [5, 6, 7, 8, 9] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_20_part_3 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20/2} : Finset ℕ) ∪ ({4} ∪ Z) ∪ ((Finset.Icc 2 (20/2-1) \ ({4} ∪ Z)).image (fun x => 20-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2 → ({4} ∪ Z)={3,5,6,7} ∨ ({4} ∪ Z)={3,5,6,7,8} ∨ ({4} ∪ Z)={3,5,6,7,9} ∨ ({4} ∪ Z)={3,5,6,7,8,9} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 0 (prefixList 20 ([4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]] : List (List ℕ)).any (fun a => decide ([4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 0 (by omega) [4] [5, 6, 7, 8, 9] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_20_part_4 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20/2} : Finset ℕ) ∪ ({2,3} ∪ Z) ∪ ((Finset.Icc 2 (20/2-1) \ ({2,3} ∪ Z)).image (fun x => 20-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2 → ({2,3} ∪ Z)={3,5,6,7} ∨ ({2,3} ∪ Z)={3,5,6,7,8} ∨ ({2,3} ∪ Z)={3,5,6,7,9} ∨ ({2,3} ∪ Z)={3,5,6,7,8,9} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 0 (prefixList 20 ([2, 3] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]] : List (List ℕ)).any (fun a => decide ([2, 3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 0 (by omega) [2, 3] [5, 6, 7, 8, 9] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_20_part_5 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20/2} : Finset ℕ) ∪ ({2,4} ∪ Z) ∪ ((Finset.Icc 2 (20/2-1) \ ({2,4} ∪ Z)).image (fun x => 20-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2 → ({2,4} ∪ Z)={3,5,6,7} ∨ ({2,4} ∪ Z)={3,5,6,7,8} ∨ ({2,4} ∪ Z)={3,5,6,7,9} ∨ ({2,4} ∪ Z)={3,5,6,7,8,9} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 0 (prefixList 20 ([2, 4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]] : List (List ℕ)).any (fun a => decide ([2, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 0 (by omega) [2, 4] [5, 6, 7, 8, 9] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_20_part_6 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20/2} : Finset ℕ) ∪ ({3,4} ∪ Z) ∪ ((Finset.Icc 2 (20/2-1) \ ({3,4} ∪ Z)).image (fun x => 20-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2 → ({3,4} ∪ Z)={3,5,6,7} ∨ ({3,4} ∪ Z)={3,5,6,7,8} ∨ ({3,4} ∪ Z)={3,5,6,7,9} ∨ ({3,4} ∪ Z)={3,5,6,7,8,9} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 0 (prefixList 20 ([3, 4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]] : List (List ℕ)).any (fun a => decide ([3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 0 (by omega) [3, 4] [5, 6, 7, 8, 9] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_20_part_7 :
    ∀ Z ∈ (Finset.Icc 5 9).powerset,
    let P := ({0,1,20/2} : Finset ℕ) ∪ ({2,3,4} ∪ Z) ∪ ((Finset.Icc 2 (20/2-1) \ ({2,3,4} ∪ Z)).image (fun x => 20-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2 → ({2,3,4} ∪ Z)={3,5,6,7} ∨ ({2,3,4} ∪ Z)={3,5,6,7,8} ∨ ({2,3,4} ∪ Z)={3,5,6,7,9} ∨ ({2,3,4} ∪ Z)={3,5,6,7,8,9} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 0 (prefixList 20 ([2, 3, 4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]] : List (List ℕ)).any (fun a => decide ([2, 3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9] : List ℕ).toFinset = Finset.Icc 5 9 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 20 0 (by omega) [2, 3, 4] [5, 6, 7, 8, 9] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 8, 9]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

def exceptional_cover_20 :
    ∀ Y ∈ (Finset.Icc 2 (20/2-1)).powerset,
    let P := ({0,1,20/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (20/2-1) \ Y).image (fun x => 20-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2 → Y={3,5,6,7} ∨ Y={3,5,6,7,8} ∨ Y={3,5,6,7,9} ∨ Y={3,5,6,7,8,9} := by
  intro Y hY
  let Z := Y ∩ Finset.Icc 5 9
  have hZ : Z ∈ (Finset.Icc 5 9).powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hsplit : Y=(Y ∩ Finset.Icc 2 4) ∪ Z := by
    ext x
    constructor
    · intro hx
      have hi := Finset.mem_Icc.mp (Finset.mem_powerset.mp hY hx)
      by_cases hx4 : x ≤ 4
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hh | hh
      · exact (Finset.mem_inter.mp hh).1
      · exact (Finset.mem_inter.mp hh).1
  rw [hsplit]
  have hlow : (Y ∩ Finset.Icc 2 4) ∈ (Finset.Icc 2 4).powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  generalize hH : Y ∩ Finset.Icc 2 4=H at hlow ⊢
  fin_cases hlow
  all_goals first
    | exact exceptional_cover_20_part_0 Z hZ
    | exact exceptional_cover_20_part_1 Z hZ
    | exact exceptional_cover_20_part_2 Z hZ
    | exact exceptional_cover_20_part_3 Z hZ
    | exact exceptional_cover_20_part_4 Z hZ
    | exact exceptional_cover_20_part_5 Z hZ
    | exact exceptional_cover_20_part_6 Z hZ
    | exact exceptional_cover_20_part_7 Z hZ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_20_0 :
    ∀ delta ∈ Finset.Icc 2 (20+1),
    let P := ({0,1,3,5,6,7,10,11,12,16,18} : Finset ℕ)
    let T := (if delta=2 then {4,6,15,16,17} else if delta=3 then {1,2,16,17,18} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 20 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 20).all (fun delta => traceValid 20 delta 2 [0, 1, 3, 5, 6, 7, 10, 11, 12, 16, 18] (if delta=2 then [4,6,15,16,17] else if delta=3 then [1,2,16,17,18] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 20 delta 2 [0, 1, 3, 5, 6, 7, 10, 11, 12, 16, 18] (if delta=2 then [4,6,15,16,17] else if delta=3 then [1,2,16,17,18] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_20_1 :
    ∀ delta ∈ Finset.Icc 2 (20+1),
    let P := ({0,1,3,5,6,7,8,10,11,16,18} : Finset ℕ)
    let T := (if delta=2 then {4,6,14,15,16} else if delta=3 then {1,2,15,16,17} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 20 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 20).all (fun delta => traceValid 20 delta 2 [0, 1, 3, 5, 6, 7, 8, 10, 11, 16, 18] (if delta=2 then [4,6,14,15,16] else if delta=3 then [1,2,15,16,17] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 20 delta 2 [0, 1, 3, 5, 6, 7, 8, 10, 11, 16, 18] (if delta=2 then [4,6,14,15,16] else if delta=3 then [1,2,15,16,17] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_20_2 :
    ∀ delta ∈ Finset.Icc 2 (20+1),
    let P := ({0,1,3,5,6,7,9,10,12,16,18} : Finset ℕ)
    let T := (if delta=2 then {4,6,15,16,17} else if delta=3 then {1,2,16,17,18} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 20 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 20).all (fun delta => traceValid 20 delta 2 [0, 1, 3, 5, 6, 7, 9, 10, 12, 16, 18] (if delta=2 then [4,6,15,16,17] else if delta=3 then [1,2,16,17,18] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 20 delta 2 [0, 1, 3, 5, 6, 7, 9, 10, 12, 16, 18] (if delta=2 then [4,6,15,16,17] else if delta=3 then [1,2,16,17,18] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_20_3 :
    ∀ delta ∈ Finset.Icc 2 (20+1),
    let P := ({0,1,3,5,6,7,8,9,10,16,18} : Finset ℕ)
    let T := (if delta=2 then {4,6,13,14,15} else if delta=3 then {1,2,14,15,16} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 20 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 20).all (fun delta => traceValid 20 delta 2 [0, 1, 3, 5, 6, 7, 8, 9, 10, 16, 18] (if delta=2 then [4,6,13,14,15] else if delta=3 then [1,2,14,15,16] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 20 delta 2 [0, 1, 3, 5, 6, 7, 8, 9, 10, 16, 18] (if delta=2 then [4,6,13,14,15] else if delta=3 then [1,2,14,15,16] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxHeartbeats 2000000 in
def exceptional_certificate_20 (Y P E : Finset ℕ) (delta : ℕ)
    (hY : Y ∈ (Finset.Icc 2 (20/2-1)).powerset)
    (hP : P=({0,1,20/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (20/2-1) \ Y).image (fun x => 20-x))) (hvalid : (∀ t ∈ Finset.range (20+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧ (Finset.Icc 1 20 \ restrictedSumset P).card=2)
    (hd : delta ∈ Finset.Icc 2 (20+1))
    (hE : E ⊆ Finset.Icc 1 20 \ P.image (fun x => delta+x)) (hEc : E.card ≤ 2)
    (hs : ∀ x ∈ (Finset.Icc 1 20 \ P.image (fun x => delta+x)) \ E,
      ∀ y ∈ (Finset.Icc 1 20 \ P.image (fun x => delta+x)) \ E, x<y → x+3 ≤ y) :
    False := by
  have hh := exceptional_cover_20 Y hY
  dsimp only at hh
  rw [← hP] at hh
  have hcover := hh ⟨hvalid.2.1,hvalid.1,hvalid.2.2⟩
  rcases hcover with rfl | rfl | rfl | rfl
  · have he : P={0,1,3,5,6,7,10,11,12,16,18} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_20_0 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,8,10,11,16,18} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_20_1 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,9,10,12,16,18} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_20_2 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,8,9,10,16,18} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_20_3 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_22_part_0 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22/2} : Finset ℕ) ∪ (∅ ∪ Z) ∪ ((Finset.Icc 2 (22/2-1) \ (∅ ∪ Z)).image (fun x => 22-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2 → (∅ ∪ Z)={3,5,6,7} ∨ (∅ ∪ Z)={3,5,6,7,8} ∨ (∅ ∪ Z)={3,5,6,7,9} ∨ (∅ ∪ Z)={3,5,6,7,10} ∨ (∅ ∪ Z)={3,5,6,7,8,9} ∨ (∅ ∪ Z)={3,5,6,7,8,10} ∨ (∅ ∪ Z)={3,5,6,7,9,10} ∨ (∅ ∪ Z)={3,5,6,7,8,9,10} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 0 (prefixList 22 ([] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 0 (by omega) [] [5, 6, 7, 8, 9, 10] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_22_part_1 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22/2} : Finset ℕ) ∪ ({2} ∪ Z) ∪ ((Finset.Icc 2 (22/2-1) \ ({2} ∪ Z)).image (fun x => 22-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2 → ({2} ∪ Z)={3,5,6,7} ∨ ({2} ∪ Z)={3,5,6,7,8} ∨ ({2} ∪ Z)={3,5,6,7,9} ∨ ({2} ∪ Z)={3,5,6,7,10} ∨ ({2} ∪ Z)={3,5,6,7,8,9} ∨ ({2} ∪ Z)={3,5,6,7,8,10} ∨ ({2} ∪ Z)={3,5,6,7,9,10} ∨ ({2} ∪ Z)={3,5,6,7,8,9,10} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 0 (prefixList 22 ([2] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).any (fun a => decide ([2] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 0 (by omega) [2] [5, 6, 7, 8, 9, 10] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_22_part_2 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22/2} : Finset ℕ) ∪ ({3} ∪ Z) ∪ ((Finset.Icc 2 (22/2-1) \ ({3} ∪ Z)).image (fun x => 22-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2 → ({3} ∪ Z)={3,5,6,7} ∨ ({3} ∪ Z)={3,5,6,7,8} ∨ ({3} ∪ Z)={3,5,6,7,9} ∨ ({3} ∪ Z)={3,5,6,7,10} ∨ ({3} ∪ Z)={3,5,6,7,8,9} ∨ ({3} ∪ Z)={3,5,6,7,8,10} ∨ ({3} ∪ Z)={3,5,6,7,9,10} ∨ ({3} ∪ Z)={3,5,6,7,8,9,10} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 0 (prefixList 22 ([3] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).any (fun a => decide ([3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 0 (by omega) [3] [5, 6, 7, 8, 9, 10] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_22_part_3 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22/2} : Finset ℕ) ∪ ({4} ∪ Z) ∪ ((Finset.Icc 2 (22/2-1) \ ({4} ∪ Z)).image (fun x => 22-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2 → ({4} ∪ Z)={3,5,6,7} ∨ ({4} ∪ Z)={3,5,6,7,8} ∨ ({4} ∪ Z)={3,5,6,7,9} ∨ ({4} ∪ Z)={3,5,6,7,10} ∨ ({4} ∪ Z)={3,5,6,7,8,9} ∨ ({4} ∪ Z)={3,5,6,7,8,10} ∨ ({4} ∪ Z)={3,5,6,7,9,10} ∨ ({4} ∪ Z)={3,5,6,7,8,9,10} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 0 (prefixList 22 ([4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).any (fun a => decide ([4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 0 (by omega) [4] [5, 6, 7, 8, 9, 10] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_22_part_4 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22/2} : Finset ℕ) ∪ ({2,3} ∪ Z) ∪ ((Finset.Icc 2 (22/2-1) \ ({2,3} ∪ Z)).image (fun x => 22-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2 → ({2,3} ∪ Z)={3,5,6,7} ∨ ({2,3} ∪ Z)={3,5,6,7,8} ∨ ({2,3} ∪ Z)={3,5,6,7,9} ∨ ({2,3} ∪ Z)={3,5,6,7,10} ∨ ({2,3} ∪ Z)={3,5,6,7,8,9} ∨ ({2,3} ∪ Z)={3,5,6,7,8,10} ∨ ({2,3} ∪ Z)={3,5,6,7,9,10} ∨ ({2,3} ∪ Z)={3,5,6,7,8,9,10} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 0 (prefixList 22 ([2, 3] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).any (fun a => decide ([2, 3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 0 (by omega) [2, 3] [5, 6, 7, 8, 9, 10] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_22_part_5 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22/2} : Finset ℕ) ∪ ({2,4} ∪ Z) ∪ ((Finset.Icc 2 (22/2-1) \ ({2,4} ∪ Z)).image (fun x => 22-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2 → ({2,4} ∪ Z)={3,5,6,7} ∨ ({2,4} ∪ Z)={3,5,6,7,8} ∨ ({2,4} ∪ Z)={3,5,6,7,9} ∨ ({2,4} ∪ Z)={3,5,6,7,10} ∨ ({2,4} ∪ Z)={3,5,6,7,8,9} ∨ ({2,4} ∪ Z)={3,5,6,7,8,10} ∨ ({2,4} ∪ Z)={3,5,6,7,9,10} ∨ ({2,4} ∪ Z)={3,5,6,7,8,9,10} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 0 (prefixList 22 ([2, 4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).any (fun a => decide ([2, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 0 (by omega) [2, 4] [5, 6, 7, 8, 9, 10] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_22_part_6 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22/2} : Finset ℕ) ∪ ({3,4} ∪ Z) ∪ ((Finset.Icc 2 (22/2-1) \ ({3,4} ∪ Z)).image (fun x => 22-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2 → ({3,4} ∪ Z)={3,5,6,7} ∨ ({3,4} ∪ Z)={3,5,6,7,8} ∨ ({3,4} ∪ Z)={3,5,6,7,9} ∨ ({3,4} ∪ Z)={3,5,6,7,10} ∨ ({3,4} ∪ Z)={3,5,6,7,8,9} ∨ ({3,4} ∪ Z)={3,5,6,7,8,10} ∨ ({3,4} ∪ Z)={3,5,6,7,9,10} ∨ ({3,4} ∪ Z)={3,5,6,7,8,9,10} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 0 (prefixList 22 ([3, 4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).any (fun a => decide ([3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 0 (by omega) [3, 4] [5, 6, 7, 8, 9, 10] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_cover_22_part_7 :
    ∀ Z ∈ (Finset.Icc 5 10).powerset,
    let P := ({0,1,22/2} : Finset ℕ) ∪ ({2,3,4} ∪ Z) ∪ ((Finset.Icc 2 (22/2-1) \ ({2,3,4} ∪ Z)).image (fun x => 22-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2 → ({2,3,4} ∪ Z)={3,5,6,7} ∨ ({2,3,4} ∪ Z)={3,5,6,7,8} ∨ ({2,3,4} ∪ Z)={3,5,6,7,9} ∨ ({2,3,4} ∪ Z)={3,5,6,7,10} ∨ ({2,3,4} ∪ Z)={3,5,6,7,8,9} ∨ ({2,3,4} ∪ Z)={3,5,6,7,8,10} ∨ ({2,3,4} ∪ Z)={3,5,6,7,9,10} ∨ ({2,3,4} ∪ Z)={3,5,6,7,8,9,10} := by
  intro Z hZ
  dsimp only
  intro hv
  have hv_reordered := And.intro hv.2.1 (And.intro hv.1 hv.2.2)
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 0 (prefixList 22 ([2, 3, 4] ++ y)) ||
        ([[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).any (fun a => decide ([2, 3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = Finset.Icc 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact Finset.mem_powerset.mp hZ
  have hh := prefix_cover_from_list 22 0 (by omega) [2, 3, 4] [5, 6, 7, 8, 9, 10] [[3, 5, 6, 7], [3, 5, 6, 7, 8], [3, 5, 6, 7, 9], [3, 5, 6, 7, 10], [3, 5, 6, 7, 8, 9], [3, 5, 6, 7, 8, 10], [3, 5, 6, 7, 9, 10], [3, 5, 6, 7, 8, 9, 10]]
    hc Z hz (by simpa using hv_reordered)
  simpa using hh

def exceptional_cover_22 :
    ∀ Y ∈ (Finset.Icc 2 (22/2-1)).powerset,
    let P := ({0,1,22/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (22/2-1) \ Y).image (fun x => 22-x))
    P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧
      (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2 → Y={3,5,6,7} ∨ Y={3,5,6,7,8} ∨ Y={3,5,6,7,9} ∨ Y={3,5,6,7,10} ∨ Y={3,5,6,7,8,9} ∨ Y={3,5,6,7,8,10} ∨ Y={3,5,6,7,9,10} ∨ Y={3,5,6,7,8,9,10} := by
  intro Y hY
  let Z := Y ∩ Finset.Icc 5 10
  have hZ : Z ∈ (Finset.Icc 5 10).powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hsplit : Y=(Y ∩ Finset.Icc 2 4) ∪ Z := by
    ext x
    constructor
    · intro hx
      have hi := Finset.mem_Icc.mp (Finset.mem_powerset.mp hY hx)
      by_cases hx4 : x ≤ 4
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr (by omega)⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hh | hh
      · exact (Finset.mem_inter.mp hh).1
      · exact (Finset.mem_inter.mp hh).1
  rw [hsplit]
  have hlow : (Y ∩ Finset.Icc 2 4) ∈ (Finset.Icc 2 4).powerset :=
    Finset.mem_powerset.mpr Finset.inter_subset_right
  generalize hH : Y ∩ Finset.Icc 2 4=H at hlow ⊢
  fin_cases hlow
  all_goals first
    | exact exceptional_cover_22_part_0 Z hZ
    | exact exceptional_cover_22_part_1 Z hZ
    | exact exceptional_cover_22_part_2 Z hZ
    | exact exceptional_cover_22_part_3 Z hZ
    | exact exceptional_cover_22_part_4 Z hZ
    | exact exceptional_cover_22_part_5 Z hZ
    | exact exceptional_cover_22_part_6 Z hZ
    | exact exceptional_cover_22_part_7 Z hZ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_22_0 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,3,5,6,7,11,12,13,14,18,20} : Finset ℕ)
    let T := (if delta=2 then {4,6,10,11,12} else if delta=3 then {1,2,11,12,13} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else if delta=21 then {1,2,3,4,5} else if delta=22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 3, 5, 6, 7, 11, 12, 13, 14, 18, 20] (if delta=2 then [4,6,10,11,12] else if delta=3 then [1,2,11,12,13] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 5, 6, 7, 11, 12, 13, 14, 18, 20] (if delta=2 then [4,6,10,11,12] else if delta=3 then [1,2,11,12,13] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_22_1 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,3,5,6,7,8,11,12,13,18,20} : Finset ℕ)
    let T := (if delta=2 then {4,6,16,17,18} else if delta=3 then {1,2,17,18,19} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else if delta=21 then {1,2,3,4,5} else if delta=22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 3, 5, 6, 7, 8, 11, 12, 13, 18, 20] (if delta=2 then [4,6,16,17,18] else if delta=3 then [1,2,17,18,19] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 5, 6, 7, 8, 11, 12, 13, 18, 20] (if delta=2 then [4,6,16,17,18] else if delta=3 then [1,2,17,18,19] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_22_2 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,3,5,6,7,9,11,12,14,18,20} : Finset ℕ)
    let T := (if delta=2 then {4,6,17,18,19} else if delta=3 then {1,2,18,19,20} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else if delta=21 then {1,2,3,4,5} else if delta=22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 3, 5, 6, 7, 9, 11, 12, 14, 18, 20] (if delta=2 then [4,6,17,18,19] else if delta=3 then [1,2,18,19,20] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 5, 6, 7, 9, 11, 12, 14, 18, 20] (if delta=2 then [4,6,17,18,19] else if delta=3 then [1,2,18,19,20] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_22_3 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,3,5,6,7,10,11,13,14,18,20} : Finset ℕ)
    let T := (if delta=2 then {4,6,17,18,19} else if delta=3 then {1,2,18,19,20} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else if delta=21 then {1,2,3,4,5} else if delta=22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 3, 5, 6, 7, 10, 11, 13, 14, 18, 20] (if delta=2 then [4,6,17,18,19] else if delta=3 then [1,2,18,19,20] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 5, 6, 7, 10, 11, 13, 14, 18, 20] (if delta=2 then [4,6,17,18,19] else if delta=3 then [1,2,18,19,20] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_22_4 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,3,5,6,7,8,9,11,12,18,20} : Finset ℕ)
    let T := (if delta=2 then {4,6,15,16,17} else if delta=3 then {1,2,16,17,18} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else if delta=21 then {1,2,3,4,5} else if delta=22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 3, 5, 6, 7, 8, 9, 11, 12, 18, 20] (if delta=2 then [4,6,15,16,17] else if delta=3 then [1,2,16,17,18] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 5, 6, 7, 8, 9, 11, 12, 18, 20] (if delta=2 then [4,6,15,16,17] else if delta=3 then [1,2,16,17,18] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_22_5 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,3,5,6,7,8,10,11,13,18,20} : Finset ℕ)
    let T := (if delta=2 then {4,6,16,17,18} else if delta=3 then {1,2,17,18,19} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else if delta=21 then {1,2,3,4,5} else if delta=22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 3, 5, 6, 7, 8, 10, 11, 13, 18, 20] (if delta=2 then [4,6,16,17,18] else if delta=3 then [1,2,17,18,19] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 5, 6, 7, 8, 10, 11, 13, 18, 20] (if delta=2 then [4,6,16,17,18] else if delta=3 then [1,2,17,18,19] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_22_6 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,3,5,6,7,9,10,11,14,18,20} : Finset ℕ)
    let T := (if delta=2 then {4,6,17,18,19} else if delta=3 then {1,2,18,19,20} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else if delta=21 then {1,2,3,4,5} else if delta=22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 3, 5, 6, 7, 9, 10, 11, 14, 18, 20] (if delta=2 then [4,6,17,18,19] else if delta=3 then [1,2,18,19,20] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 5, 6, 7, 9, 10, 11, 14, 18, 20] (if delta=2 then [4,6,17,18,19] else if delta=3 then [1,2,18,19,20] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def exceptional_trace_22_7 :
    ∀ delta ∈ Finset.Icc 2 (22+1),
    let P := ({0,1,3,5,6,7,8,9,10,11,18,20} : Finset ℕ)
    let T := (if delta=2 then {4,6,14,15,16} else if delta=3 then {1,2,15,16,17} else if delta=4 then {1,2,3,6,8} else if delta=5 then {1,2,3,7,9} else if delta=6 then {1,2,3,4,5} else if delta=7 then {1,2,3,4,5} else if delta=8 then {1,2,3,4,5} else if delta=9 then {1,2,3,4,5} else if delta=10 then {1,2,3,4,5} else if delta=11 then {1,2,3,4,5} else if delta=12 then {1,2,3,4,5} else if delta=13 then {1,2,3,4,5} else if delta=14 then {1,2,3,4,5} else if delta=15 then {1,2,3,4,5} else if delta=16 then {1,2,3,4,5} else if delta=17 then {1,2,3,4,5} else if delta=18 then {1,2,3,4,5} else if delta=19 then {1,2,3,4,5} else if delta=20 then {1,2,3,4,5} else if delta=21 then {1,2,3,4,5} else if delta=22 then {1,2,3,4,5} else {1,2,3,4,5} : Finset ℕ)
    T ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x<y → x+3 ≤ y) →
      F.card=2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hall : (List.range' 2 22).all (fun delta => traceValid 22 delta 2 [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 18, 20] (if delta=2 then [4,6,14,15,16] else if delta=3 then [1,2,15,16,17] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
      (if delta = 2 then [] else [])) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp hall delta (by
    simp only [List.mem_range'_1]
    have hh := Finset.mem_Icc.mp hd
    omega)
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 18, 20] (if delta=2 then [4,6,14,15,16] else if delta=3 then [1,2,15,16,17] else if delta=4 then [1,2,3,6,8] else if delta=5 then [1,2,3,7,9] else if delta=6 then [1,2,3,4,5] else if delta=7 then [1,2,3,4,5] else if delta=8 then [1,2,3,4,5] else if delta=9 then [1,2,3,4,5] else if delta=10 then [1,2,3,4,5] else if delta=11 then [1,2,3,4,5] else if delta=12 then [1,2,3,4,5] else if delta=13 then [1,2,3,4,5] else if delta=14 then [1,2,3,4,5] else if delta=15 then [1,2,3,4,5] else if delta=16 then [1,2,3,4,5] else if delta=17 then [1,2,3,4,5] else if delta=18 then [1,2,3,4,5] else if delta=19 then [1,2,3,4,5] else if delta=20 then [1,2,3,4,5] else if delta=21 then [1,2,3,4,5] else if delta=22 then [1,2,3,4,5] else [1,2,3,4,5])
    (if delta = 2 then [] else []) hc
  simp only [List.toFinset_cons, List.toFinset_nil, apply_ite List.toFinset] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxHeartbeats 2000000 in
def exceptional_certificate_22 (Y P E : Finset ℕ) (delta : ℕ)
    (hY : Y ∈ (Finset.Icc 2 (22/2-1)).powerset)
    (hP : P=({0,1,22/2} : Finset ℕ) ∪ Y ∪ ((Finset.Icc 2 (22/2-1) \ Y).image (fun x => 22-x))) (hvalid : (∀ t ∈ Finset.range (22+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card) ∧
      P ∩ Finset.Icc 0 7={0,1,3,5,6,7} ∧ (Finset.Icc 1 22 \ restrictedSumset P).card=2)
    (hd : delta ∈ Finset.Icc 2 (22+1))
    (hE : E ⊆ Finset.Icc 1 22 \ P.image (fun x => delta+x)) (hEc : E.card ≤ 2)
    (hs : ∀ x ∈ (Finset.Icc 1 22 \ P.image (fun x => delta+x)) \ E,
      ∀ y ∈ (Finset.Icc 1 22 \ P.image (fun x => delta+x)) \ E, x<y → x+3 ≤ y) :
    False := by
  have hh := exceptional_cover_22 Y hY
  dsimp only at hh
  rw [← hP] at hh
  have hcover := hh ⟨hvalid.2.1,hvalid.1,hvalid.2.2⟩
  rcases hcover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : P={0,1,3,5,6,7,11,12,13,14,18,20} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_22_0 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,8,11,12,13,18,20} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_22_1 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,9,11,12,14,18,20} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_22_2 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,10,11,13,14,18,20} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_22_3 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,8,9,11,12,18,20} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_22_4 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,8,10,11,13,18,20} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_22_5 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,9,10,11,14,18,20} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_22_6 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · have he : P={0,1,3,5,6,7,8,9,10,11,18,20} := by rw [hP]; decide
    simp only [he] at hE hs ⊢
    have ht := exceptional_trace_22_7 delta hd
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2

def exceptional_patterns (b delta : ℕ) (P E Y : Finset ℕ)
    (hb : b=14 ∨ b=16 ∨ b=18 ∨ b=20 ∨ b=22)
    (hY : Y ⊆ Finset.Icc 2 (b/2-1))
    (hP : P={0,1,b/2} ∪ Y ∪ ((Finset.Icc 2 (b/2-1) \ Y).image (fun x => b-x)))
    (hdense : ∀ t ∈ Finset.range (b+1), t+2  ≤  2*(P ∩ Finset.Icc 0 t).card)
    (hprefix : P ∩ Finset.Icc 0 7={0,1,3,5,6,7})
    (hholes : (Finset.Icc 1 b \ restrictedSumset P).card=2)
    (hd : delta ∈ Finset.Icc 2 (b+1))
    (hE : E ⊆ Finset.Icc 1 b \ P.image (fun x => delta+x)) (hEc : E.card ≤ 2)
    (hs : ∀ x ∈ (Finset.Icc 1 b \ P.image (fun x => delta+x)) \ E,
      ∀ y ∈ (Finset.Icc 1 b \ P.image (fun x => delta+x)) \ E, x<y → x+3 ≤ y) :
    b=14 ∧ delta=2 ∧ P={0,1,3,5,6,7,10,12} ∧ (E={4,11} ∨ E={6,11}) := by
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl,exceptional_certificate_14 Y P E delta (Finset.mem_powerset.mpr hY)
      hP ⟨hdense,hprefix,hholes⟩ hd hE hEc hs⟩
  · exact False.elim (exceptional_certificate_16 Y P E delta (Finset.mem_powerset.mpr hY)
      hP ⟨hdense,hprefix,hholes⟩ hd hE hEc hs)
  · exact False.elim (exceptional_certificate_18 Y P E delta (Finset.mem_powerset.mpr hY)
      hP ⟨hdense,hprefix,hholes⟩ hd hE hEc hs)
  · exact False.elim (exceptional_certificate_20 Y P E delta (Finset.mem_powerset.mpr hY)
      hP ⟨hdense,hprefix,hholes⟩ hd hE hEc hs)
  · exact False.elim (exceptional_certificate_22 Y P E delta (Finset.mem_powerset.mpr hY)
      hP ⟨hdense,hprefix,hholes⟩ hd hE hEc hs)

def doubling_card_bound_fourteen (B : Finset ℕ) (b : ℕ) (hne : B.Nonempty)
    (hb : ∀ x ∈ B, 14 ≤ x ∧ x ≤ b)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x<y → 2*x+2 ≤ y) :
    2^(B.card+3) ≤ b+2 := by
  have main : ∀ c, ∀ D : Finset ℕ, D.card=c → D.Nonempty → ∀ z,
      (∀ x ∈ D, 14 ≤ x ∧ x ≤ z) →
      (∀ x ∈ D, ∀ y ∈ D, x<y → 2*x+2 ≤ y) → 2^(c+3) ≤ z+2 := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro D hc hD z hz hspace
      let m := D.max' hD
      have hm : m ∈ D := D.max'_mem hD
      have hmz := hz m hm
      have hec := Finset.card_erase_of_mem hm
      have hcpos : 0 < c := by simpa only [hc] using Finset.card_pos.mpr hD
      by_cases hc1 : c=1
      · rw [hc1]
        norm_num
        omega
      · have hEn : (D.erase m).Nonempty := Finset.card_pos.mp (by omega)
        have hrec := ih (D.erase m).card (by omega) (D.erase m) rfl hEn ((m-2)/2) (by
          intro x hx
          have hxD := Finset.mem_of_mem_erase hx
          have hxne := Finset.ne_of_mem_erase hx
          have hxm := D.le_max' x hxD
          have hstep := hspace x hxD m hm (by omega)
          exact ⟨(hz x hxD).1,by omega⟩) (by
          intro x hx y hy hxy
          exact hspace x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        have hpow : 2^(c+3)=2*2^((D.erase m).card+3) := by
          have he : c+3=((D.erase m).card+3)+1 := by omega
          rw [he,pow_succ]
          omega
        rw [hpow]
        omega
  exact main B.card B rfl hne b hb hs

set_option maxHeartbeats 2000000 in
def exceptional_many_holes (C : Finset ℕ) (n l : ℕ) (hn : 6 ≤ n) (hc : C.card=n)
    (h0 : 0 ∈ C) (hl : l ∉ C) (hNl : 2*n ≤ l)
    (hdense : ∀ t ≤ 2*n-2, t+2 ≤ 2*(C ∩ Finset.Icc 0 t).card)
    (hprefix : C ∩ Finset.Icc 0 7={0,1,3,5,6,7})
    (heq : (restrictedSumset (insert l C)).card ≤ 3*n-3)
    (hmany : 3 ≤ (Finset.Icc 1 (2*n-2) \ restrictedSumset C).card) : False := by
  classical
  let B := Finset.Icc 1 (2 * n - 2) \ restrictedSumset C
  let H := (restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)
  have hcount := outside_partition_count C (2 * n - 2) l hl (by omega)
  change (restrictedSumset (insert l C)).card + B.card = 2 * n - 2 + C.card + H.card at hcount
  have hH : H.card + 1  ≤  B.card := by omega
  have hBc : 3  ≤  B.card := hmany
  have hB (x : ℕ) (hx : x ∈ B) : 0 < x ∧ x  ≤  2 * n - 2 ∧ x ∉ restrictedSumset C := by
    obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
    have hi := Finset.mem_Icc.mp hxI
    exact ⟨by omega, hi.2, hxS⟩
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  let d := B.max' hne
  have hdB : d ∈ B := B.max'_mem hne
  have hdi := hB d hdB
  let F := B.erase d
  have hFc : F.card = B.card - 1 := Finset.card_erase_of_mem hdB
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let b := F.max' hFne
  have hbF : b ∈ F := F.max'_mem hFne
  have hbB : b ∈ B := Finset.mem_of_mem_erase hbF
  have hbi := hB b hbB
  have hbd : b < d := by
    have hle := B.le_max' b hbB
    have hne := Finset.ne_of_mem_erase hbF
    omega
  have hbinfo := prefix_missing C (2 * n - 2) b h0 hdense hbi.1 hbi.2.1 hbi.2.2
  have hdinfo := prefix_missing C (2 * n - 2) d h0 hdense hdi.1 hdi.2.1 hdi.2.2
  have hbdspace := missing_spacing C (2 * n - 2) b d h0 hdense hbi.1 hbd hdi.2.1 hbi.2.2 hdi.2.2
  have h1 := one_mem_of_density C n (by omega) h0 hdense
  have hbound := density_support C n (by omega) hc hdense
  let delta := l - (2 * n - 2)
  have hdelta : 2  ≤  delta := by dsimp [delta]; omega
  have hleq : l = 2 * n - 2 + delta := by dsimp [delta]; omega
  have hnoadj (u : ℕ) (hu : 1  ≤  u) (hub : u+1 ≤ b)
      (hm1 : 2*n-2+u ∉ restrictedSumset C)
      (hm2 : 2*n-2+u+1 ∉ restrictedSumset C) : False := by
    have hcb := Finset.card_erase_of_mem hbF
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase b).card)
    have haF := Finset.mem_of_mem_erase ha
    have hai := hB a (Finset.mem_of_mem_erase haF)
    have hab : a<b := by
      have hle := F.le_max' a haF
      have hne := Finset.ne_of_mem_erase ha
      omega
    exact no_adjacent C n a b d u (by omega) h0 hdense hai.1 hab hbd hdi.2.1 hu hub
      hai.2.2 hbi.2.2 hdi.2.2 hm1 hm2
  have hspacing : ∀ u v, 1  ≤  u → u < v → v  ≤  b →
      2 * n - 2 + u ∉ restrictedSumset C → 2 * n - 2 + v ∉ restrictedSumset C → u + 3  ≤  v := by
    intro u v hu huv hvb huM hvM
    by_contra hh
    have hv : v = u + 1 ∨ v = u + 2 := by omega
    rcases hv with rfl | rfl
    · exact hnoadj u hu hvb huM (by simpa only [Nat.add_assoc] using hvM)
    · exact no_distance_two C n b d u (by omega) h0 hdense hbi.1 hbd hdi.2.1 hu hvb
        hbi.2.2 hdi.2.2 huM (by simpa only [Nat.add_assoc] using hvM)
  have hhigh := high_count_of_spacing C (2 * n - 2) b hspacing
  have hthree := count_three_regions C n b l hc hl hNl hbinfo.1 hbinfo.2.2.2.1 hhigh
  change 3 * n + b / 6  ≤  (restrictedSumset (insert l C)).card + B.card + 3 at hthree
  have hsmall : b/6 ≤ B.card := by omega
  have h2miss : 2 ∉ restrictedSumset C := by
    rw [← restricted_prefix C 7 2 (by decide),hprefix]
    decide
  have h2B : 2 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),h2miss⟩
  have hdlarge : 14 ≤ d := by
    by_contra hh
    have hd2 : d ≠ 2 := by
      intro he
      have hb2 := B.le_max' b hbB
      have hbinfo := prefix_missing C (2*n-2) b h0 hdense hbi.1 hbi.2.1 hbi.2.2
      omega
    have hcov := exceptional_low_coverage C (by
      intro x hx
      exact (Finset.mem_inter.mp (hprefix.symm ▸ hx)).1)
    exact hdi.2.2 (hcov (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),by simpa using hd2⟩))
  have h2F : 2 ∈ F := Finset.mem_erase.mpr ⟨by omega,h2B⟩
  have hFc2 := Finset.card_erase_of_mem h2F
  have hpow : 2^(B.card+1) ≤ b+2 := by
    have hp := doubling_card_bound_fourteen (F.erase 2) b (Finset.card_pos.mp (by omega)) (by
      intro x hx
      have hxF := Finset.mem_of_mem_erase hx
      have hxi := hB x (Finset.mem_of_mem_erase hxF)
      have hx2 := Finset.ne_of_mem_erase hx
      have hx14 : 14 ≤ x := by
        by_contra hh
        have hcov := exceptional_low_coverage C (by
          intro z hz
          exact (Finset.mem_inter.mp (hprefix.symm ▸ hz)).1)
        exact hxi.2.2 (hcov (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),by simpa using hx2⟩))
      exact ⟨hx14,F.le_max' x hxF⟩) (by
      intro x hx y hy hxy
      have hxi := hB x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hyi := hB y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      exact missing_spacing C (2*n-2) x y h0 hdense hxi.1 hxy hyi.2.1 hxi.2.2 hyi.2.2)
    have he : (F.erase 2).card+3=B.card+1 := by omega
    rwa [he] at hp
  have hh3 : B.card=3 := by
    by_contra hh
    have hp := power_linear (B.card+1) (by omega)
    omega
  have hnum : b=14 ∨ b=16 ∨ b=18 ∨ b=20 ∨ b=22 := by
    rw [hh3] at hpow hsmall
    norm_num at hpow
    have heven := hbinfo.1
    omega
  have hb14 : 14 ≤ b := by omega
  have hdeltaHi : delta  ≤  b + 1 := by
    by_contra hh
    let D := (Finset.Icc 1 b).filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
    have he : D \ C.image (fun x => delta + x) = D := by
      apply Finset.Subset.antisymm Finset.sdiff_subset
      intro u hu
      refine Finset.mem_sdiff.mpr ⟨hu,?_⟩
      intro ht
      have hui := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
      omega
    have hout := offset_outside_card C D (2 * n - 2) l delta hleq (by
      intro u hu
      obtain ⟨huI, huS⟩ := Finset.mem_filter.mp hu
      exact ⟨(Finset.mem_Icc.mp huI).1, huS⟩)
    rw [he] at hout
    change D.card  ≤  H.card at hout
    change 2 * b / 3  ≤  D.card at hhigh
    omega
  let P := C ∩ Finset.Icc 0 b
  let Q := Finset.Icc 1 b \ P.image (fun x => delta + x)
  let E := Q.filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
  have hQ (u : ℕ) (hu : u ∈ Q) : 1  ≤  u ∧ u  ≤  b ∧ u ∉ C.image (fun x => delta + x) := by
    obtain ⟨huI, huT⟩ := Finset.mem_sdiff.mp hu
    have hi := Finset.mem_Icc.mp huI
    refine ⟨hi.1, hi.2, ?_⟩
    intro ht
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
    have hxP : x ∈ P := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩
    exact huT (Finset.mem_image.mpr ⟨x, hxP, he⟩)
  have hEout : ∀ u ∈ E, 2 * n - 2 + u ∈ H := by
    intro u hu
    obtain ⟨huQ, huS⟩ := Finset.mem_filter.mp hu
    have hi := hQ u huQ
    exact outside_offset_mem C (2 * n - 2) l delta u hleq hi.1 huS hi.2.2
  have hEc : E.card  ≤  2 := by
    have hh := Finset.card_le_card_of_injOn (fun u => 2 * n - 2 + u) hEout (by
      intro x hx y hy he
      change 2 * n - 2 + x = 2 * n - 2 + y at he
      omega)
    omega
  have hEmissing (u : ℕ) (hu : u ∈ Q \ E) : 2 * n - 2 + u ∉ restrictedSumset C := by
    obtain ⟨huQ, huE⟩ := Finset.mem_sdiff.mp hu
    exact fun hs => huE (Finset.mem_filter.mpr ⟨huQ, hs⟩)
  have hF : F = Finset.Icc 1 b \ restrictedSumset C := by
    ext x
    constructor
    · intro hx
      have hi := hB x (Finset.mem_of_mem_erase hx)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, F.le_max' x hx⟩, hi.2.2⟩
    · intro hx
      obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.mp hx
      have hi := Finset.mem_Icc.mp hxI
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, hxS⟩⟩
  have hform := reflected_prefix C b (by omega) hbinfo.1 h0 h1 hbinfo.2.2.1 hbinfo.2.2.2.2
  have hpat := exceptional_patterns b delta P E (C ∩ Finset.Icc 2 (b/2-1)) hnum
    Finset.inter_subset_right hform (by
      intro t ht
      rw [prefix_prefix C b t (by have := Finset.mem_range.mp ht; omega)]
      exact hdense t (by have := Finset.mem_range.mp ht; omega))
    (by change (C ∩ Finset.Icc 0 b) ∩ Finset.Icc 0 7=_
        rw [prefix_prefix C b 7 (by omega)]
        exact hprefix)
    (by rw [prefix_holes,← hF]; omega)
    (Finset.mem_Icc.mpr ⟨hdelta,hdeltaHi⟩) (Finset.filter_subset _ _) hEc (by
      intro x hx y hy hxy
      have hxi := hQ x (Finset.mem_sdiff.mp hx).1
      have hyi := hQ y (Finset.mem_sdiff.mp hy).1
      exact hspacing x y hxi.1 hxy hyi.2.1 (hEmissing x hx) (hEmissing y hy))
  have hmissing (u : ℕ) (hu : u ∈ (Finset.Icc 1 14 \ ({0,1,3,5,6,7,10,12} : Finset ℕ).image (fun x => 2+x)) \ E) :
      2*n-2+u ∉ restrictedSumset C := by
    apply hEmissing u
    change u ∈ (Finset.Icc 1 b \ P.image (fun x => delta+x)) \ E
    rwa [hpat.1,hpat.2.1,hpat.2.2.1]
  have hfirst : 2*n-1 ∉ restrictedSumset C := by
    have hh : 2*n-2+1 ∉ restrictedSumset C := hmissing 1 (by
      rcases hpat.2.2.2 with he | he <;> rw [he] <;> decide)
    have he : 2*n-2+1=2*n-1 := by omega
    rwa [he] at hh
  have hm := prefix_membership C {0,1,3,5,6,7} 7 hprefix
  have h2 : 2 ∉ C := by rw [hm 2 (by decide)]; decide
  rcases hpat.2.2.2 with he | he
  · have h7 : 7 ∈ C := (hm 7 (by decide)).mpr (by decide)
    have hs := hmissing 6 (by rw [he]; decide)
    have hh := high_descent C n 6 7 (by omega) hc hbound hfirst hs h7
      (by decide) (by omega) (by omega)
    exact h2 hh
  · have h5 : 5 ∈ C := (hm 5 (by decide)).mpr (by decide)
    have hs := hmissing 4 (by rw [he]; decide)
    have hh := high_descent C n 4 5 (by omega) hc hbound hfirst hs h5
      (by decide) (by omega) (by omega)
    exact h2 hh

def lemma33 (C : Finset ℕ) (n l : ℕ) (hn : 6 ≤ n) (hc : C.card=n)
    (hNl : 2*n ≤ l)
    (hdense : ∀ t ≤ 2*n-2, t+2 ≤ 2*(C ∩ Finset.Icc 0 t).card)
    (hprefix : C ∩ Finset.Icc 0 7={0,1,3,5,6,7}) :
    3*(n+1)-5  ≤  (restrictedSumset (insert l C)).card := by
  have hm := prefix_membership C {0,1,3,5,6,7} 7 hprefix
  have h0 : 0 ∈ C := (hm 0 (by decide)).mpr (by decide)
  have h2 : 2 ∉ C := by rw [hm 2 (by decide)]; decide
  have h4 : 4 ∉ C := by rw [hm 4 (by decide)]; decide
  have h3 : 3 ∈ C := (hm 3 (by decide)).mpr (by decide)
  have h5 : 5 ∈ C := (hm 5 (by decide)).mpr (by decide)
  have h6 : 6 ∈ C := (hm 6 (by decide)).mpr (by decide)
  have h7 : 7 ∈ C := (hm 7 (by decide)).mpr (by decide)
  have hbound := density_support C n (by omega) hc hdense
  have hl : l ∉ C := by intro hh; have := hbound l hh; omega
  let B := Finset.Icc 1 (2*n-2) \ restrictedSumset C
  by_cases hone : B.card ≤ 1
  · exact lemma33_one_hole C n l hn hc hNl hbound h2 h3 h5 hone
  by_contra hbad
  have heq : (restrictedSumset (insert l C)).card ≤ 3*n-3 := by omega
  by_cases hmany : 3 ≤ B.card
  · exact exceptional_many_holes C n l hn hc h0 hl hNl hdense hprefix heq hmany
  have hBc : B.card=2 := by omega
  have hcount := outside_partition_count C (2*n-2) l hl (by omega)
  have hout : ((restrictedSumset C \ C.image (fun x => l+x)).filter (fun s => 2*n-2 < s)).card ≤ 1 := by
    change (restrictedSumset (insert l C)).card+B.card = _ at hcount
    omega
  have hcov := exceptional_low_coverage C (by
    intro x hx
    exact (Finset.mem_inter.mp (hprefix.symm ▸ hx)).1)
  have hB (x : ℕ) (hx : x ∈ B) : 1 ≤ x ∧ x ≤ 2*n-2 ∧ x ∉ restrictedSumset C := by
    obtain ⟨hxI,hxS⟩ := Finset.mem_sdiff.mp hx
    exact ⟨(Finset.mem_Icc.mp hxI).1,(Finset.mem_Icc.mp hxI).2,hxS⟩
  have hlarge (x : ℕ) (hx : x ∈ B) (hx2 : x ≠ 2) : 14 ≤ x := by
    have hi := hB x hx
    by_contra hh
    exact hi.2.2 (hcov (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),by simpa using hx2⟩))
  have hn8 : 8 ≤ n := by
    by_contra hh
    have hsub : B ⊆ {2} := by
      intro x hx
      have hi := hB x hx
      by_contra hx2
      have h14 := hlarge x hx (by simpa using hx2)
      omega
    have hh := Finset.card_le_card hsub
    rw [Finset.card_singleton,hBc] at hh
    omega
  by_cases hfirst : 2*n-1 ∈ restrictedSumset C
  · have heven := exceptional_two_holes_present C n l hn8 hc hNl hbound hprefix hfirst hout
    have hsub : B ⊆ {2} := by
      intro x hx
      by_contra hx2
      have hi := hB x hx
      have h14 := hlarge x hx (by simpa using hx2)
      have hp := prefix_missing C (2*n-2) x h0 hdense (by omega) hi.2.1 hi.2.2
      exact hi.2.2 (heven x h14 hi.2.1 hp.1)
    have hh := Finset.card_le_card hsub
    rw [Finset.card_singleton,hBc] at hh
    omega
  · have hh := exceptional_high_two C n l hn hc hNl hbound hfirst h2 h4 h3 h5 h6 h7
    omega

end H4Density

namespace H4Density

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2

-- The exact adjacent-missing classification in Lemma 30(5).
end H4Density


namespace H4Seeds

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

-- Theorems 32 and 34: the common choice of suffix, including the repair at seven.
def seven_suffix_repair (k t : ℕ) (hk : 14  ≤  k) (ht : 5  ≤  t) (htk : t+2  ≤  k) :
    let i := if k-t+2=7 then t-3 else t-2
    0  <  i ∧ i < t ∧ 4 ≤ k-i ∧ k-i < k ∧ k-i ≠ 7 ∧
      (t+1-i=3 ∨ t+1-i=4) ∧
      (k-t+2=7 → k-i=8) := by
  dsimp only
  split_ifs <;> omega

-- Equation (32.1), valid for both suffix choices.
def suffix_diameter (k i l ai : ℕ) (hi : i < k) (hl : 2*k ≤ l+2)
    (hai : ai < 2*i) : 2*(k-i)-1  ≤  l-ai := by omega

def restricted_card_le_choose (X : Finset ℕ) :
    (restrictedSumset X).card  ≤  X.card.choose 2 := by
  have hsub : restrictedSumset X ⊆ (X.powersetCard 2).image (fun Y => Y.sum id) := by
    intro s hs
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hs
    refine Finset.mem_image.mpr ⟨{a,b},Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨ha,hb⟩
    · simp [hn]
    · simp [hn]
  have hh := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  simpa only [Finset.card_powersetCard] using hh

-- The overlap calculation used at the end of both seed theorems.
def seed_gluing (A : Finset ℕ) (u v : ℕ) (huv : u ≤ v)
    (hp : 3  ≤  (A.filter (fun a => a ≤ v)).card)
    (hq : 4  ≤  (A.filter (fun a => u ≤ a)).card)
    (hoverlap : (A.filter (fun a => u ≤ a ∧ a ≤ v)).card=3 ∨
      (A.filter (fun a => u ≤ a ∧ a ≤ v)).card=4)
    (hP : 3*(A.filter (fun a => a ≤ v)).card-6  ≤ 
      (restrictedSumset (A.filter (fun a => a ≤ v))).card)
    (hQ : 3*(A.filter (fun a => u ≤ a)).card-7  ≤ 
      (restrictedSumset (A.filter (fun a => u ≤ a))).card) :
    3*A.card-7  ≤  (restrictedSumset A).card := by
  let P := A.filter (fun a => a ≤ v)
  let Q := A.filter (fun a => u ≤ a)
  let I := A.filter (fun a => u ≤ a ∧ a ≤ v)
  have hunion : P ∪ Q=A := by
    ext a
    simp only [P,Q,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨ha,_⟩ | ⟨ha,_⟩) <;> exact ha
    · intro ha
      by_cases h : a ≤ v
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨ha,by omega⟩
  have hinter : P ∩ Q=I := by
    ext a
    simp only [P,Q,I,Finset.mem_inter,Finset.mem_filter]
    tauto
  have hc := Finset.card_union_add_card_inter P Q
  rw [hunion,hinter] at hc
  have hcount := H4Overlap.overlap_count A u v
  have hI := restricted_card_le_choose I
  change (restrictedSumset P).card+(restrictedSumset Q).card  ≤ 
    (restrictedSumset A).card+(restrictedSumset I).card at hcount
  change 3*P.card-6  ≤  (restrictedSumset P).card at hP
  change 3*Q.card-7  ≤  (restrictedSumset Q).card at hQ
  change 3 ≤ P.card at hp
  change 4 ≤ Q.card at hq
  change I.card=3 ∨ I.card=4 at hoverlap
  have hthree : Nat.choose 3 2=3 := by decide
  have hfour : Nat.choose 4 2=6 := by decide
  rcases hoverlap with hs | hs <;> rw [hs] at hI hc <;> simp only [hthree,hfour] at hI <;> omega

-- All suffix invocations have an explicit smaller-cardinality assumption.
def generated_suffix_bound (k : ℕ) (hH1 : H1) (hH2 : H2) (hH3 : H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7  ≤  (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (a : ℕ → ℕ)
    (hn : 4 ≤ X.card) (hnk : X.card < k) (hseven : X.card ≠ 7)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ z ∈ X, z ≤ d) (hg : X.gcd id=1)
    (hA : X=(Finset.range X.card).image a) (hzero : a 0=0)
    (hstrict : ∀ i j, i < j → j < X.card → a i < a j)
    (hgen : ∀ z ∈ X, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (X.erase 0))
    (hdiam : 2*X.card-2 ≤ d) : 3*X.card-7  ≤  (restrictedSumset X).card := by
  by_cases hbig : 8 ≤ X.card
  · exact H4Induction.usable_induction k hH1 hH2 hH3 SmallerH4 X d hbig hnk h0 hd hb hg (by omega)
  · have hsmall : X.card=4 ∨ X.card=5 ∨ X.card=6 := by omega
    have hmax : d ≤ X.sup id := Finset.le_sup (f := id) hd
    exact H4SmallSuffix.lemma29 X a X.card hsmall rfl hA hzero hstrict hg hgen (by omega)

-- Equation (34.1), separating the exceptional density input from the endpoint count.
def exceptional_prefix_gain (P : Finset ℕ) (t : ℕ) (ht : 7 ≤ t)
    (h0 : 0 ∈ P) (hmin : ∀ a ∈ P.erase 0, 2 ≤ a)
    (hexposed : (P.erase 0 \ restrictedSumset (P.erase 0)).card=2)
    (hB : 3*t-5  ≤  (restrictedSumset ((P.erase 0).image (fun a => a-2))).card) :
    3*(t+1)-6  ≤  (restrictedSumset P).card := by
  have hc := normalized_left_count P 2 h0 hmin
  rw [hexposed] at hc
  omega

end H4Seeds

namespace H4Seeds

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

def index_le_iff (a : ℕ → ℕ) (k i j : ℕ)
    (hs : ∀ u v, u < v → v < k → a u < a v) (hi : i < k) (hj : j < k) :
    a i ≤ a j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hh
    have := hs j i (by omega) hi
    omega
  · intro h
    rcases eq_or_lt_of_le h with rfl | h
    · omega
    · exact (hs i j h hj).le

def indexed_card (a : ℕ → ℕ) (k : ℕ) (J : Finset ℕ)
    (hs : ∀ u v, u < v → v < k → a u < a v) (hJ : ∀ j ∈ J, j < k) :
    (J.image a).card=J.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  have h1 := (index_le_iff a k i j hs (hJ i hi) (hJ j hj)).mp he.le
  have h2 := (index_le_iff a k j i hs (hJ j hj) (hJ i hi)).mp he.ge
  omega

def indexed_prefix (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v) (ht : t < k) :
    A.filter (fun x => x ≤ a t)=(Finset.range (t+1)).image a := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hx,hle⟩
    rw [hA] at hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi := Finset.mem_range.mp hi
    exact ⟨i,Finset.mem_range.mpr (by have := (index_le_iff a k i t hs hi ht).mp hle; omega),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have hi := Finset.mem_range.mp hi
    refine ⟨?_,(index_le_iff a k i t hs (by omega) ht).mpr (by omega)⟩
    rw [hA]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩

def indexed_suffix (A : Finset ℕ) (a : ℕ → ℕ) (k i : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v) (hi : i < k) :
    A.filter (fun x => a i ≤ x)=(Finset.Icc i (k-1)).image a := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hx,hle⟩
    rw [hA] at hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hj := Finset.mem_range.mp hj
    exact ⟨j,Finset.mem_Icc.mpr ⟨(index_le_iff a k i j hs hi hj).mp hle,by omega⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_Icc.mp hj
    refine ⟨?_,(index_le_iff a k i j hs hi (by omega)).mpr hj.1⟩
    rw [hA]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩

def indexed_overlap (A : Finset ℕ) (a : ℕ → ℕ) (k i t : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hit : i ≤ t) (ht : t < k) :
    A.filter (fun x => a i ≤ x ∧ x ≤ a t)=(Finset.Icc i t).image a := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hx,hlo,hhi⟩
    rw [hA] at hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hj := Finset.mem_range.mp hj
    exact ⟨j,Finset.mem_Icc.mpr ⟨(index_le_iff a k i j hs (by omega) hj).mp hlo,
      (index_le_iff a k j t hs hj ht).mp hhi⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_Icc.mp hj
    refine ⟨?_,(index_le_iff a k i j hs (by omega) (by omega)).mpr hj.1,
      (index_le_iff a k j t hs (by omega) ht).mpr hj.2⟩
    rw [hA]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩

def indexed_reflected_suffix (A : Finset ℕ) (a : ℕ → ℕ) (k i l : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hi : i < k) (hlast : a (k-1)=l) :
    ((A.filter (fun x => a i ≤ x)).image (fun x => l-x)) =
      (Finset.range (k-i)).image (fun j => l-a (k-1-j)) := by
  rw [indexed_suffix A a k i hA hs hi,Finset.image_image]
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_Icc.mp hj
    refine ⟨k-1-j,Finset.mem_range.mpr (by omega),?_⟩
    have he : k-1-(k-1-j)=j := by omega
    simp only [he,Function.comp_apply]
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_range.mp hj
    exact ⟨k-1-j,Finset.mem_Icc.mpr (by omega),rfl⟩

end H4Seeds

namespace H4Seeds

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

-- The common unbounded suffix argument in Theorems 32 and 34.
set_option maxHeartbeats 2000000 in
def seed_cut_bound (k : ℕ) (hH1 : H1) (hH2 : H2) (hH3 : H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7  ≤  (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l t : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlast : a (k-1)=l) (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (ht : 5 ≤ t) (htk : t+2 ≤ k) (hlow : ∀ j, 2 ≤ j → j < t → a j < 2*j)
    (hprefix : 3*(t+1)-6  ≤  (restrictedSumset (A.filter (fun x => x ≤ a t))).card)
    (hgen : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0)) :
    3*k-7  ≤  (restrictedSumset A).card := by
  let i := if k-t+2=7 then t-3 else t-2
  have hi := seven_suffix_repair k t hk ht htk
  change 0  <  i ∧ i < t ∧ 4 ≤ k-i ∧ k-i < k ∧ k-i ≠ 7 ∧
    (t+1-i=3 ∨ t+1-i=4) ∧ (k-t+2=7 → k-i=8) at hi
  have hi2 : i ≤ k-3 := by omega
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have hbound : ∀ x ∈ A, x ≤ l := by
    intro x hx
    rw [hA] at hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hj := Finset.mem_range.mp hj
    rw [← hlast]
    exact (index_le_iff a k j (k-1) hs hj (by omega)).mpr (by omega)
  have h0 : 0 ∈ A := hzero ▸ ha 0 (by omega)
  have hl : l ∈ A := hlast ▸ ha (k-1) (by omega)
  let P := A.filter (fun x => x ≤ a t)
  let Q := A.filter (fun x => a i ≤ x)
  let X := Q.image (fun x => l-x)
  let d := l-a i
  let R := A.image (fun x => l-x)
  have hPc : P.card=t+1 := by
    change (A.filter (fun x => x ≤ a t)).card=t+1
    rw [indexed_prefix A a k t hA hs (by omega),indexed_card a k _ hs (by
      intro j hj; have := Finset.mem_range.mp hj; omega),Finset.card_range]
  have hQc : Q.card=k-i := by
    change (A.filter (fun x => a i ≤ x)).card=k-i
    rw [indexed_suffix A a k i hA hs (by omega),indexed_card a k _ hs (by
      intro j hj; have := Finset.mem_Icc.mp hj; omega),Nat.card_Icc]
    omega
  have hXc : X.card=k-i := by
    rw [reflect_card Q l (by intro x hx; exact hbound x (Finset.mem_filter.mp hx).1),hQc]
  have hX : X=R.filter (fun x => x ≤ d) := by
    ext x
    simp only [X,Q,R,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨z,⟨hz,hzi⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,by dsimp [d]; omega⟩
    · rintro ⟨⟨z,hz,rfl⟩,hzi⟩
      have hzl := hbound z hz
      have hil := hbound (a i) (ha i (by omega))
      exact ⟨z,⟨hz,by dsimp [d] at hzi; omega⟩,rfl⟩
  have hxR : l-a (k-2) ∈ R := Finset.mem_image.mpr ⟨a (k-2),ha (k-2) (by omega),rfl⟩
  have hyR : l-a (k-3) ∈ R := Finset.mem_image.mpr ⟨a (k-3),ha (k-3) (by omega),rfl⟩
  have hxD : l-a (k-2) ≤ d := by
    have hh := (index_le_iff a k i (k-2) hs (by omega) (by omega)).mpr (by omega)
    dsimp [d]; omega
  have hyD : l-a (k-3) ≤ d := by
    have hh := (index_le_iff a k i (k-3) hs (by omega) (by omega)).mpr hi2
    dsimp [d]; omega
  have hXg : X.gcd id=1 := by
    rw [hX,generated_prefix_gcd R (l-a (k-2)) (l-a (k-3)) d hxR hyR hxD hyD hgen]
    exact (reflect_gcd A l h0 hl hbound).trans hg
  have hX0 : 0 ∈ X := by
    have hil := hbound (a i) (ha i (by omega))
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hil⟩,by omega⟩
  have hXd : d ∈ X := Finset.mem_image.mpr ⟨a i,Finset.mem_filter.mpr ⟨ha i (by omega),by omega⟩,rfl⟩
  have hXbound : ∀ x ∈ X, x ≤ d := by
    intro x hx
    rw [hX] at hx
    exact (Finset.mem_filter.mp hx).2
  let b := fun j => l-a (k-1-j)
  have hbimage : X=(Finset.range X.card).image b := by
    rw [hXc]
    exact indexed_reflected_suffix A a k i l hA hs (by omega) hlast
  have hbzero : b 0=0 := by dsimp [b]; rw [hlast]; omega
  have hbstrict : ∀ u v, u < v → v < X.card → b u < b v := by
    intro u v huv hv
    rw [hXc] at hv
    have hh := hs (k-1-v) (k-1-u) (by omega) (by omega)
    have hbu := hbound (a (k-1-u)) (ha (k-1-u) (by omega))
    dsimp [b]
    omega
  have hbgen : ∀ z ∈ X, z ≠ 0 → z ≠ b 1 → z ≠ b 2 → z ∈ restrictedSumset (X.erase 0) := by
    rw [hX]
    have he1 : k-1-1=k-2 := by omega
    have he2 : k-1-2=k-3 := by omega
    simpa only [b,he1,he2] using generated_prefix R (l-a (k-2)) (l-a (k-3)) d hgen
  have hdiam : 2*X.card-2 ≤ d := by
    have hh := suffix_diameter k i l (a i) (by omega) hlarge (hlow i (by dsimp [i]; split_ifs <;> omega) hi.2.1)
    rw [hXc]
    omega
  have hXsum := generated_suffix_bound k hH1 hH2 hH3 SmallerH4 X d b
    (by omega) (by omega) (by omega) hX0 hXd hXbound hXg hbimage hbzero hbstrict hbgen hdiam
  have hQsum : 3*Q.card-7 ≤ (restrictedSumset Q).card := by
    have he := reflect_sum_card Q l (by intro x hx; exact hbound x (Finset.mem_filter.mp hx).1)
    change (restrictedSumset X).card=(restrictedSumset Q).card at he
    rw [he,hXc,← hQc] at hXsum
    exact hXsum
  have hIc : (A.filter (fun x => a i ≤ x ∧ x ≤ a t)).card=t+1-i := by
    rw [indexed_overlap A a k i t hA hs (by omega) (by omega),indexed_card a k _ hs (by
      intro j hj; have := Finset.mem_Icc.mp hj; omega),Nat.card_Icc]
  have hglue := seed_gluing A (a i) (a t)
    ((index_le_iff a k i t hs (by omega) (by omega)).mpr (by omega))
    (by change 3 ≤ P.card; omega) (by change 4 ≤ Q.card; omega)
    (by rw [hIc]; exact hi.2.2.2.2.2.1)
    (by change 3*P.card-6 ≤ _; rw [hPc]; exact hprefix) hQsum
  rwa [hc] at hglue

end H4Seeds

namespace H4Seeds

-- The least index used in both seed proofs. The start index is one or two.
def first_density_failure (a : ℕ → ℕ) (k r m : ℕ)
    (hrm : r  ≤  m) (hmk : m ≤ k-2)
    (hinitial : ∀ i, r ≤ i → i < m → a i < 2*i)
    (hsecond : 2*(k-2) ≤ a (k-2)) :
    ∃ t, m ≤ t ∧ t ≤ k-2 ∧ 2*t ≤ a t ∧ ∀ i, r ≤ i → i < t → a i < 2*i := by
  have hex : ∃ t, m ≤ t ∧ t ≤ k-2 ∧ 2*t ≤ a t := ⟨k-2,hmk,le_rfl,hsecond⟩
  let t := Nat.find hex
  have ht := Nat.find_spec hex
  refine ⟨t,ht.1,ht.2.1,ht.2.2,?_⟩
  intro i hir hit
  by_cases him : i < m
  · exact hinitial i hir him
  · have hh := Nat.find_min hex hit
    by_contra hbad
    exact hh ⟨by omega,by omega,by omega⟩

end H4Seeds



namespace H4Seeds

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

def range_insert_last (t : ℕ) : Finset.range (t+1)=insert t (Finset.range t) := by
  ext i
  simp only [Finset.mem_range,Finset.mem_insert]
  omega

def indexed_prefix_insert (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v) (ht : t < k) :
    A.filter (fun x => x ≤ a t)=insert (a t) ((Finset.range t).image a) := by
  rw [indexed_prefix A a k t hA hs ht,range_insert_last,Finset.image_insert]

def indexed_generation_initial (A : Finset ℕ) (a : ℕ → ℕ) (k : ℕ) (hk : 5 ≤ k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) :
    a 3=a 1+a 2 ∧ (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) := by
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have h01 := hs 0 1 (by decide) (by omega)
  have h12 := hs 1 2 (by decide) (by omega)
  have h23 := hs 2 3 (by decide) (by omega)
  have h34 := hs 3 4 (by decide) (by omega)
  have hz := hgen (a 3) (ha 3 (by omega)) (by omega) (by omega) (by omega)
  have hw := hgen (a 4) (ha 4 (by omega)) (by omega) (by omega) (by omega)
  have he3 := generated_third A (a 1) (a 2) (a 3) (by omega) h12 hz (by
    intro z hz hz0 hz3
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj3 : j < 3 := by
      by_contra hh
      have := (index_le_iff a k 3 j hs (by omega) hj).mpr (by omega)
      omega
    interval_cases j <;> simp_all)
  refine ⟨he3,?_⟩
  apply generated_fourth A (a 1) (a 2) (a 4) (by omega) h12 hw (by omega)
  intro z hz hz0 hz4
  rw [hA] at hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  have hj := Finset.mem_range.mp hj
  have hj4 : j < 4 := by
    by_contra hh
    have := (index_le_iff a k 4 j hs (by omega) hj).mpr (by omega)
    omega
  interval_cases j <;> simp_all

def indexed_exposure_two (A : Finset ℕ) (a : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) :
    (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 := by
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  apply (left_generated_iff A (a 1) (a 2) (ha 1 (by omega)) (ha 2 (by omega))
    (by have := hs 0 1 (by decide) (by omega); omega)
    (hs 1 2 (by decide) (by omega)) ?_ ?_).mpr hgen
  · intro z hz
    have hz0 := Finset.ne_of_mem_erase hz
    have hz := Finset.mem_of_mem_erase hz
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj0 : j ≠ 0 := by intro hh; subst j; exact hz0 hzero
    exact (index_le_iff a k 1 j hs (by omega) hj).mpr (by omega)
  · intro z hz hz1
    have hz0 := Finset.ne_of_mem_erase hz
    have hz := Finset.mem_of_mem_erase hz
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj0 : j ≠ 0 := by intro hh; subst j; exact hz0 hzero
    have hj1 : j ≠ 1 := by intro hh; subst j; exact hz1 rfl
    exact (index_le_iff a k 2 j hs (by omega) hj).mpr (by omega)

def dense_prefix_gain (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ) (ht : 3 ≤ t) (htk : t < k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlow : ∀ j, 0  <  j → j < t → a j < 2*j) (hlarge : 2*t ≤ a t)
    (hseed : 2 ∈ (Finset.range t).image a ∨
      (3 ∈ (Finset.range t).image a ∧ 4 ∈ (Finset.range t).image a ∧ 5 ∈ (Finset.range t).image a)) :
    3*(t+1)-6  ≤  (restrictedSumset (A.filter (fun x => x ≤ a t))).card := by
  rw [indexed_prefix_insert A a k t hA hs htk]
  exact H4Density.lemma31_indexed _ a t (a t) ht
    (by rw [indexed_card a k _ hs (by intro j hj; have := Finset.mem_range.mp hj; omega),Finset.card_range])
    rfl hzero (by intro i j hij hj; exact hs i j hij (by omega)) hlow hlarge hseed

set_option maxHeartbeats 2000000 in
def theorem32 (k : ℕ) (hH1 : H1) (hH2 : H2) (hH3 : H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7  ≤  (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlast : a (k-1)=l) (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hsecond : 2*(k-2) ≤ a (k-2)) (hseed : a 1=1 ∧ (a 2=2 ∨ a 2=3))
    (hleft : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hright : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0)) :
    3*k-7  ≤  (restrictedSumset A).card := by
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have hbound : ∀ z ∈ A, z ≤ l := by
    intro z hz
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    rw [← hlast]
    exact (index_le_iff a k j (k-1) hs hj (by omega)).mpr (by omega)
  have hi := indexed_generation_initial A a k (by omega) hA hs hzero hleft
  by_cases h7 : a 2=3 ∧ a 4=7
  · have h3 : a 3=4 := by omega
    have he := indexed_exposure_two A a k (by omega) hA hs hzero hleft
    apply H4Induction.four_new_branch k hH1 hH2 hH3 SmallerH4 A l 1 3 (by omega) hc
      (hzero ▸ ha 0 (by omega)) (hlast ▸ ha (k-1) (by omega)) hbound
      (by decide) (by decide) (hseed.1 ▸ ha 1 (by omega)) (h7.1 ▸ ha 2 (by omega))
      (by simpa using h3 ▸ ha 3 (by omega)) (by simpa using h7.2 ▸ ha 4 (by omega))
      ?_ hg he (by decide) (Or.inr (by omega))
    intro z hz hz7
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj4 : j < 4 := by
      by_contra hh
      have hh := (index_le_iff a k 4 j hs (by omega) hj).mpr (by omega)
      omega
    interval_cases j <;> simp_all
  have hinitial : ∀ j, 1 ≤ j → j < 5 → a j < 2*j := by
    intro j hj hj5
    interval_cases j <;> omega
  obtain ⟨t,ht,htk,htlarge,hlow⟩ := first_density_failure a k 1 5 (by decide) (by omega) hinitial hsecond
  have hp : 2 ∈ (Finset.range t).image a ∨
      (3 ∈ (Finset.range t).image a ∧ 4 ∈ (Finset.range t).image a ∧ 5 ∈ (Finset.range t).image a) := by
    have hm (j : ℕ) (hj : j < t) : a j ∈ (Finset.range t).image a :=
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    rcases hseed.2 with h2 | h2
    · left; exact h2 ▸ hm 2 (by omega)
    · right
      have h3 : a 3=4 := by omega
      have h4 : a 4=5 := by omega
      exact ⟨h2 ▸ hm 2 (by omega),h3 ▸ hm 3 (by omega),h4 ▸ hm 4 (by omega)⟩
  have hprefix := dense_prefix_gain A a k t (by omega) (by omega) hA hs hzero hlow htlarge hp
  exact seed_cut_bound k hH1 hH2 hH3 SmallerH4 A a l t hk hc hA hs hzero hlast hg hlarge
    ht (by omega) (fun j hj hjt => hlow j (by omega) hjt) hprefix hright

end H4Seeds



namespace H4Seeds

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

def normalized_positive_prefix (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ) (ht : t < k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v) (hzero : a 0=0) :
    (((A.filter (fun x => x ≤ a t)).erase 0).image (fun x => x-a 1)) =
      (Finset.range t).image (fun j => a (j+1)-a 1) := by
  rw [indexed_prefix A a k t hA hs ht]
  ext z
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨x,⟨hx0,j,hj,rfl⟩,rfl⟩
    have hj := Finset.mem_range.mp hj
    have hj0 : j ≠ 0 := by intro he; subst j; exact hx0 hzero
    refine ⟨j-1,Finset.mem_range.mpr (by omega),?_⟩
    have he : j-1+1=j := by omega
    rw [he]
  · rintro ⟨j,hj,rfl⟩
    have hj := Finset.mem_range.mp hj
    refine ⟨a (j+1),⟨?_,j+1,Finset.mem_range.mpr (by omega),rfl⟩,rfl⟩
    have hh := hs 0 (j+1) (by omega) (by omega)
    omega

set_option maxHeartbeats 2000000 in
def exceptional_indexed_prefix_gain (A : Finset ℕ) (a : ℕ → ℕ) (k t : ℕ)
    (ht : 7 ≤ t) (htk : t < k) (hA : A=(Finset.range k).image a)
    (hs : ∀ u v, u < v → v < k → a u < a v) (hzero : a 0=0)
    (hseed : a 1=2 ∧ a 2=3 ∧ a 3=5 ∧ a 4=7 ∧ a 5=8 ∧ a 6=9)
    (hlow : ∀ j, 2 ≤ j → j < t → a j < 2*j) (hlarge : 2*t ≤ a t)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) :
    3*(t+1)-6  ≤  (restrictedSumset (A.filter (fun x => x ≤ a t))).card := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hseed
  let P := A.filter (fun x => x ≤ a t)
  let b := fun j => a (j+1)-2
  let C := (Finset.range (t-1)).image b
  have hb0 : b 0=0 := by dsimp [b]; omega
  have hbs : ∀ u v, u < v → v < t → b u < b v := by
    intro u v huv hv
    have hh := hs (u+1) (v+1) (by omega) (by omega)
    have hlo := (index_le_iff a k 1 (u+1) hs (by omega) (by omega)).mpr (by omega)
    dsimp [b]; omega
  have hCb : C.card=t-1 := by
    rw [indexed_card b t _ hbs (by intro j hj; have := Finset.mem_range.mp hj; omega),Finset.card_range]
  have hC0 : 0 ∈ C := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),hb0⟩
  have hb5 : b 5=7 := by dsimp [b]; omega
  have hCprefix : C ∩ Finset.Icc 0 7={0,1,3,5,6,7} := by
    have he : C ∩ Finset.Icc 0 7=C.filter (fun x => x ≤ b 5) := by
      ext x; simp [Finset.mem_inter,Finset.mem_Icc,Finset.mem_filter,hb5]
    rw [he,indexed_prefix C b (t-1) 5 rfl (by intro u v huv hv; exact hbs u v huv (by omega)) (by omega)]
    have hr : Finset.range 6=({0,1,2,3,4,5} : Finset ℕ) := by decide
    rw [hr]
    simp [b,h1,h2,h3,h4,h5,h6]
  have hCdense := H4Density.density_of_indexed C b (t-1) (by omega) rfl hb0
    (by intro u v huv hv; exact hbs u v huv (by omega)) (by
      intro j hj hjt
      have hh := hlow (j+1) (by omega) (by omega)
      dsimp [b]
      omega)
  have hBt : b (t-1)=a t-2 := by
    have he : t-1+1=t := by omega
    dsimp [b]
    rw [he]
  have hBsum := H4Density.lemma33 C (t-1) (b (t-1)) (by omega) hCb
    (by rw [hBt]; omega) hCdense hCprefix
  have hB : ((P.erase 0).image (fun x => x-2))=insert (b (t-1)) C := by
    have hh := normalized_positive_prefix A a k t htk hA hs hzero
    rw [h1] at hh
    change ((P.erase 0).image (fun x => x-2))=(Finset.range t).image b at hh
    rw [hh]
    have he : t=(t-1)+1 := by omega
    conv_lhs => rw [he,range_insert_last,Finset.image_insert]
  have hnorm : 3*t-5  ≤  (restrictedSumset ((P.erase 0).image (fun x => x-2))).card := by
    rw [hB]
    omega
  have hPimage : P=(Finset.range (t+1)).image a := indexed_prefix A a k t hA hs htk
  have hPgen := generated_prefix A (a 1) (a 2) (a t) hgen
  have hEx := indexed_exposure_two P a (t+1) (by omega) hPimage
    (by intro u v huv hv; exact hs u v huv (by omega)) hzero hPgen
  have hP0 : 0 ∈ P := by
    rw [hPimage]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),hzero⟩
  have hmin : ∀ z ∈ P.erase 0, 2 ≤ z := by
    intro z hz
    have hz0 := Finset.ne_of_mem_erase hz
    have hz := Finset.mem_of_mem_erase hz
    rw [hPimage] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    have hj0 : j ≠ 0 := by intro hh; subst j; exact hz0 hzero
    have hh := (index_le_iff a k 1 j hs (by omega) (by omega)).mpr (by omega)
    omega
  exact exceptional_prefix_gain P t ht hP0 hmin hEx hnorm

set_option maxHeartbeats 2000000 in
lemma theorem34 (k : ℕ) (hH1 : H1) (hH2 : H2) (hH3 : H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7  ≤  (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlast : a (k-1)=l) (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hsecond : 2*(k-2) ≤ a (k-2))
    (hseed : a 1=2 ∧ a 2=3 ∧ a 3=5 ∧ a 4=7 ∧ a 5=8 ∧ a 6=9)
    (hleft : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hright : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0)) :
    3*k-7  ≤  (restrictedSumset A).card := by
  have hinitial : ∀ j, 2 ≤ j → j < 7 → a j < 2*j := by
    intro j hj hj7
    interval_cases j <;> omega
  obtain ⟨t,ht,htk,htlarge,hlow⟩ := first_density_failure a k 2 7 (by decide) (by omega) hinitial hsecond
  have hprefix := exceptional_indexed_prefix_gain A a k t ht (by omega) hA hs hzero hseed hlow htlarge hleft
  exact seed_cut_bound k hH1 hH2 hH3 SmallerH4 A a l t hk hc hA hs hzero hlast hg hlarge
    (by omega) (by omega) hlow hprefix hright

end H4Seeds



namespace H4Seeds

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

set_option maxHeartbeats 2000000 in
lemma theorem32_either_orientation (k : ℕ) (hH1 : H1) (hH2 : H2) (hH3 : H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7  ≤  (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ u v, u < v → v < k → a u < a v)
    (hzero : a 0=0) (hlast : a (k-1)=l) (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hsecond : 2*(k-2) ≤ a (k-2))
    (hseed : (a 1=1 ∧ (a 2=2 ∨ a 2=3)) ∨
      (l-a (k-2)=1 ∧ (l-a (k-3)=2 ∨ l-a (k-3)=3)))
    (hleft : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hright : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0)) :
    3*k-7  ≤  (restrictedSumset A).card := by
  rcases hseed with hseed | hseed
  · exact theorem32 k hH1 hH2 hH3 SmallerH4 A a l hk hc hA hs hzero hlast hg hlarge hsecond hseed hleft hright
  have ha (j : ℕ) (hj : j < k) : a j ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have hbound : ∀ z ∈ A, z ≤ l := by
    intro z hz
    rw [hA] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj := Finset.mem_range.mp hj
    rw [← hlast]
    exact (index_le_iff a k j (k-1) hs hj (by omega)).mpr (by omega)
  have h0 : 0 ∈ A := hzero ▸ ha 0 (by omega)
  have hl : l ∈ A := hlast ▸ ha (k-1) (by omega)
  by_cases hsmall : l-a 1+5 ≤ 2*k
  · have hh := reflection_h3 hH3 A l (a 1) (by omega) h0 hl hbound hg (by omega) (by
      intro z hz hz0
      rw [hA] at hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      have hj := Finset.mem_range.mp hj
      have hj0 : j ≠ 0 := by intro hh; subst j; exact hz0 hzero
      exact (index_le_iff a k 1 j hs (by omega) hj).mpr (by omega)) (by omega)
    rwa [hc] at hh
  let R := A.image (fun x => l-x)
  let b := fun j => l-a (k-1-j)
  have hRc : R.card=k := (reflect_card A l hbound).trans hc
  have hRimage : R=(Finset.range k).image b := by
    change A.image (fun x => l-x)=_
    rw [hA]
    exact sorted_reflection a k l
  have hbs := sorted_reflection_strict a k l hs (fun j hj => hbound (a j) (ha j hj))
  have hb0 : b 0=0 := by dsimp [b]; rw [hlast]; omega
  have hblast : b (k-1)=l := by dsimp [b]; rw [Nat.sub_self,hzero]; omega
  have hRg : R.gcd id=1 := (reflect_gcd A l h0 hl hbound).trans hg
  have hb1 : b 1=l-a (k-2) := by
    dsimp [b]
    have he : k-1-1=k-2 := by omega
    rw [he]
  have hb2 : b 2=l-a (k-3) := by
    dsimp [b]
    have he : k-1-2=k-3 := by omega
    rw [he]
  have hbpen : b (k-2)=l-a 1 := by
    dsimp [b]
    have he : k-1-(k-2)=1 := by omega
    rw [he]
  have hbpre : b (k-3)=l-a 2 := by
    dsimp [b]
    have he : k-1-(k-3)=2 := by omega
    rw [he]
  have hRtwice : R.image (fun x => l-x)=A := reflect_twice A l hbound
  have hRleft : ∀ z ∈ R, z ≠ 0 → z ≠ b 1 → z ≠ b 2 → z ∈ restrictedSumset (R.erase 0) := by
    simpa only [hb1,hb2] using hright
  have hRright : ∀ z ∈ R.image (fun x => l-x), z ≠ 0 → z ≠ l-b (k-2) → z ≠ l-b (k-3) →
      z ∈ restrictedSumset ((R.image (fun x => l-x)).erase 0) := by
    rw [hRtwice,hbpen,hbpre,Nat.sub_sub_self (hbound (a 1) (ha 1 (by omega))),
      Nat.sub_sub_self (hbound (a 2) (ha 2 (by omega)))]
    exact hleft
  have hh := theorem32 k hH1 hH2 hH3 SmallerH4 R b l hk hRc hRimage hbs hb0 hblast hRg hlarge
    (by rw [hbpen]; omega) (by simpa only [hb1,hb2] using hseed) hRleft hRright
  have he := reflect_sum_card A l hbound
  change (restrictedSumset R).card=(restrictedSumset A).card at he
  rwa [he] at hh

end H4Seeds

theorem OMA.solution : OMA.R_arxiv_2402_01471_R2_H4_R1_H4_R1.H1 := by
  intro r3 k hk S A a l hc hA hs hz hlast hg hlarge hsecond hseed hleft hright
  rcases hseed with h | h | h
  · exact H4Seeds.theorem32_either_orientation k OMA.R_arxiv_2402_01471_R2_H4_R1.Step1.proved OMA.R_arxiv_2402_01471_R2_H4_R1.Step2.proved r3 S
      A a l hk hc hA hs hz hlast hg hlarge hsecond (Or.inl h) hleft hright
  · exact H4Seeds.theorem32_either_orientation k OMA.R_arxiv_2402_01471_R2_H4_R1.Step1.proved OMA.R_arxiv_2402_01471_R2_H4_R1.Step2.proved r3 S
      A a l hk hc hA hs hz hlast hg hlarge hsecond (Or.inr h) hleft hright
  · exact H4Seeds.theorem34 k OMA.R_arxiv_2402_01471_R2_H4_R1.Step1.proved OMA.R_arxiv_2402_01471_R2_H4_R1.Step2.proved r3 S
      A a l hk hc hA hs hz hlast hg hlarge hsecond h hleft hright
