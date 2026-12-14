import OMAStatements.S_arxiv_2202_08169
import Mathlib
open OMA.S_arxiv_2202_08169

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  classical
  constructor
  · intro hf
    letI := Fintype.ofFinite G
    refine ⟨Fintype.card G, by exact_mod_cast Fintype.card_pos, ?_⟩
    intro n
    simp [powerWord, zpow_add, pow_card_eq_one]
  · intro hr n hn
    have hh : powerWord g n ∉ (⊥ : Subgroup G) := hn
    rw [← hr.iInf_eq_bot, Subgroup.mem_iInf] at hh
    push_neg at hh
    obtain ⟨H, hH⟩ := hh
    let Q := G ⧸ H.toSubgroup
    letI := Fintype.ofFinite Q
    let q : G →* Q := QuotientGroup.mk' H.toSubgroup
    refine ⟨Fintype.card Q, by exact_mod_cast Fintype.card_pos, ?_⟩
    intro j he
    apply hH
    apply (QuotientGroup.eq_one_iff _).mp
    change q (powerWord g n) = 1
    have he' := congrArg q he
    simpa [powerWord, MonoidHom.map_list_prod, List.map_map, Function.comp_def, zpow_add, zpow_mul, pow_card_eq_one] using he'
