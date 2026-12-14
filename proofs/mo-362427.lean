import OMAStatements.S_mo_362427

open OMA.S_mo_362427

theorem OMA.solution : type_of% @OMA.S_mo_362427.main := by
  constructor
  · let nxt : Fin 4 → Fin 4 := ![1, 2, 3, 0]
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun a b => b = nxt a ∨ a = nxt b
        symm := by
          constructor
          intro a b h
          exact h.symm
        loopless := by
          constructor
          intro a
          fin_cases a <;> simp [nxt] }
    let d : DecidableRel G.Adj := by
      intro a b
      change Decidable (b = nxt a ∨ a = nxt b)
      infer_instance
    refine ⟨G, d, ?_⟩
    let _ := d
    change CircleFlag G ∧ G.edgeFinset.card = 4
    have reach_of_adj :
        ∀ {a b : Fin 4}, G.Adj a b → G.Reachable a b := by
      intro a b h
      exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil⟩
    have h01 : G.Adj (0 : Fin 4) 1 := by simp [G, nxt]
    have h12 : G.Adj (1 : Fin 4) 2 := by simp [G, nxt]
    have h23 : G.Adj (2 : Fin 4) 3 := by simp [G, nxt]
    have r01 : G.Reachable 0 1 := reach_of_adj h01
    have r02 : G.Reachable 0 2 := r01.trans (reach_of_adj h12)
    have r03 : G.Reachable 0 3 := r02.trans (reach_of_adj h23)
    have hreach : ∀ u : Fin 4, G.Reachable 0 u := by
      intro u
      fin_cases u
      · exact ⟨SimpleGraph.Walk.nil⟩
      · exact r01
      · exact r02
      · exact r03
    have hconn : G.Connected := by
      exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
    have hdeg4 : ∀ v, G.degree v = 2 := by
      intro v
      fin_cases v <;> decide
    have htri4 : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a := by
      decide
    refine ⟨⟨hconn, hdeg4, htri4⟩, ?_⟩
    have hsum : (8 : ℕ) = 2 * G.edgeFinset.card := by
      calc
        (8 : ℕ) = ∑ v : Fin 4, G.degree v := by simp [hdeg4]
        _ = 2 * G.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges G
    omega
  · intro V _ G _ hflag
    classical
    rcases hflag with ⟨hconn, hdeg, htri⟩
    obtain ⟨a⟩ := hconn.2
    have hcard (v : V) : (G.neighborFinset v).card = 2 := hdeg v
    have hbN : (G.neighborFinset a).Nonempty := by
      rw [← Finset.card_pos, hcard a]
      decide
    obtain ⟨b, hb⟩ := hbN
    have hab : G.Adj a b := by simpa using hb
    have hcN : ((G.neighborFinset a).erase b).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hb, hcard a]
      decide
    obtain ⟨c, hc⟩ := hcN
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have hc' : c ∈ G.neighborFinset a := Finset.mem_of_mem_erase hc
    have hac : G.Adj a c := by simpa using hc'
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hac_ne : a ≠ c := G.ne_of_adj hac
    have hbc : ¬G.Adj b c := by
      intro hbc
      exact htri a b c hab hbc hac.symm
    have hba_mem : a ∈ G.neighborFinset b := by simpa using hab.symm
    have hdN : ((G.neighborFinset b).erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hba_mem, hcard b]
      decide
    obtain ⟨d, hd⟩ := hdN
    have hda : d ≠ a := Finset.ne_of_mem_erase hd
    have hd' : d ∈ G.neighborFinset b := Finset.mem_of_mem_erase hd
    have hbd : G.Adj b d := by simpa using hd'
    have hbd_ne : b ≠ d := G.ne_of_adj hbd
    have hdc : d ≠ c := by
      intro h
      subst d
      exact hbc hbd
    have hcard4 : ({a, b, c, d} : Finset V).card = 4 := by
      simp [hab_ne, hac_ne, hda.symm, hcb.symm, hbd_ne, hdc.symm]
    have hV : 4 ≤ Fintype.card V := by
      calc
        4 = ({a, b, c, d} : Finset V).card := hcard4.symm
        _ ≤ (Finset.univ : Finset V).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    refine ⟨hV, ?_⟩
    have hsum : Fintype.card V * 2 = 2 * G.edgeFinset.card := by
      calc
        Fintype.card V * 2 = ∑ v : V, G.degree v := by simp [hdeg]
        _ = 2 * G.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges G
    omega
