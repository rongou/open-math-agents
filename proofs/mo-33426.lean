import OMAStatements.S_mo_33426

namespace OMA.WordCert33426
open OMA.S_mo_33426

def letters : ℕ := 0x11114322214513333015116622521646636154064222201604305555402136062353362455a5703a31865bb5803b31966823b40baaaa71920a686802715a3bbb704732966a05a4280a0a24751b207676905915a0b36b5489a5a37a693474862b749999a04a3276681b999385175076a6a23845809369549ab789a272781b4b21b6486091b23b01717b6a52a070724951b50b69690281b06a468128481a23a01b1ba6952938ab85290b0b24851a5473b51a20b6b680581593a45869a18bbbb43869b3959874576370b54b782a2ab197773b1470a89ab5b38b6a3484962784aaa39b7952a3914a08b78583a86734a4b6071965775903731a6476081a65885a03831b65995b03931766b23901a1a92927ba7094183945708368528080b25a87a3b25b98b37257a973840877774a926b469129491b66a12a4a172370181876b527090924b51823801919867528371480b9ab28289174721764960a17b2b298790b41a3b4590a36a5671a8888375192394098884ba2674b49826a4943b6793757ba456666051232044443520563410000

def word (i : Fin 796) : Fin 12 := Fin.ofNat 12 ((letters >>> (4 * i.val)) % 16)

def key (i : Fin 793) : ℕ := ∑ x ∈ window word i, 2 ^ x.val

def fresh : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, used => !used.testBit x && fresh xs (used ||| 2 ^ x)

theorem fresh_sound (xs : List ℕ) (used : ℕ) (h : fresh xs used = true) :
    xs.Nodup ∧ ∀ x ∈ xs, used.testBit x = false := by
  induction xs generalizing used with
  | nil => simp
  | cons x xs ih =>
    simp only [fresh, Bool.and_eq_true] at h
    obtain ⟨hn, hm⟩ := ih _ h.2
    have ht (y : ℕ) (hy : y ∈ xs) := hm y hy
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff] at ht
    refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
    · intro hx
      simpa using (ht x hx).2
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · cases hb : used.testBit y
        · rfl
        · simp [hb] at h
      · exact (ht y hy).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem checked : fresh (List.ofFn key) 0 = true := by decide +kernel

theorem distinct : Function.Injective key :=
  List.nodup_ofFn.mp (fresh_sound _ _ checked).1

abbrev Supports := {s : Finset (Fin 12) // s.Nonempty ∧ s.card ≤ 4}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem count_supports : Fintype.card Supports = 793 := by decide +kernel

def support (i : Fin 793) : Supports :=
  ⟨window word i, Finset.image_nonempty.mpr Finset.univ_nonempty,
    Finset.card_image_le.trans (by decide)⟩

theorem bijective : Function.Bijective support := by
  apply (Fintype.bijective_iff_injective_and_card support).2
  refine ⟨?_, by rw [Fintype.card_fin, count_supports]⟩
  intro i j h
  apply distinct
  exact congrArg (fun s : Supports => ∑ x ∈ s.val, 2 ^ x.val) h

end OMA.WordCert33426

open OMA.S_mo_33426 OMA.WordCert33426

theorem OMA.solution : type_of% @OMA.S_mo_33426.main := by
  refine ⟨word, by decide +kernel, by decide +kernel, ?_⟩
  intro s hn hs
  obtain ⟨i, hi⟩ := bijective.surjective (⟨s, hn, hs⟩ : Supports)
  refine ⟨i, congrArg Subtype.val hi, ?_⟩
  intro j hj
  exact bijective.injective ((Subtype.ext hj).trans hi.symm)
