module

public import BitTapeArenaMemoryRun

@[expose] public section

namespace BitTape.Arena
set_option maxHeartbeats 3000000

theorem table_bound (g : ℕ → ℕ) (t u : ℕ) (small : ∀ i≤t, g i≤u) :
    (table g t).length ≤ (t+1)*(u+1) := by
  induction t with
  | zero =>
    simpa [table,List.range_succ] using small 0 le_rfl
  | succ t ih =>
    have h := ih (fun i hi => small i (by omega))
    have eq : table g (t+1) = table g t ++ record (g (t+1)) := by
      unfold table
      rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [eq,List.length_append,length_record,Nat.succ_mul (t+1)]
    have := small (t+1) le_rfl
    omega

theorem table_ext (g h : ℕ → ℕ) (t : ℕ) (agree : ∀ i≤t, g i=h i) :
    table g t = table h t := by
  unfold table
  rw [←List.flatMap_map (g:=record) (f:=g),←List.flatMap_map (g:=record) (f:=h)]
  congr 1
  exact List.map_congr_left (fun i hi => agree i (Nat.le_of_lt_succ (List.mem_range.mp hi)))

theorem table_extend (g h : ℕ → ℕ) (t : ℕ) (agree : ∀ i≤t, h i=g i) (zero : h (t+1)=0) :
    table h (t+1)=table g t ++ [.last] := by
  rw [←table_ext h g t agree]
  unfold table
  rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,zero]
  rfl

namespace Memory

theorem split_table (g : ℕ → ℕ) {t p : ℕ} (le : p≤t) :
    ∃ xs s, xs.length=p ∧ ∀ h : ℕ → ℕ, (∀ j≤t, j≠p → h j=g j) →
      table h t=serial xs ++ (record (h p) ++ s) := by
  induction t with
  | zero =>
    have hp : p=0 := by omega
    subst p
    refine ⟨[],[],rfl,?_⟩
    intro h _
    rfl
  | succ t ih =>
    have e (h : ℕ → ℕ) : table h (t+1) = table h t ++ record (h (t+1)) := by
      unfold table
      rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    by_cases low : p≤t
    · obtain ⟨xs,s,l,H⟩ := ih low
      refine ⟨xs,s ++ record (g (t+1)),l,?_⟩
      intro h f
      rw [e,H h (fun j hj ne => f j (by omega) ne),f (t+1) le_rfl (by omega),
        List.append_assoc,List.append_assoc]
    · have eq : p=t+1 := by omega
      subst p
      refine ⟨(List.range (t+1)).map g,[],by simp,?_⟩
      intro h f
      rw [e,table_ext h g t (fun j hj => f j (by omega) (by omega))]
      simp [table,serial,List.flatMap_map]

theorem load_run (g : ℕ → ℕ) {t p : ℕ} (le : p≤t) :
    Run false .find (setup (table g t) (tally p) []) .done
      (setup (table g t) [] (tally (g p))) (2*(table g t).length+4) := by
  obtain ⟨xs,s,l,H⟩ := split_table g le
  have h := read_run xs (g p) s
  rw [H g (fun _ _ _ => rfl)]
  dsimp only at h
  rw [l] at h
  exact h

theorem save_run (g h : ℕ → ℕ) {t p d : ℕ} (le : p≤t)
    (atP : p ≠ 0 → h p=d) (rest : ∀ j≤t, j≠p ∨ p=0 → h j=g j) :
    Run true .replace (setup (table g t) (tally p) (tally d)) .done
      (setup (table h t) [] []) (2*(table g t).length+d+5) := by
  cases p with
  | zero =>
    rw [table_ext h g t (fun j e => rest j e (.inr rfl))]
    have b : Run true .replace (setup (table g t) [] (tally d)) .discard (setup (table g t) [] (tally d)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact (b.trans (discard _ _)).mono (by omega)
  | succ p =>
    have b : Run true .replace (setup (table g t) (tally (p+1)) (tally d)) .find
        (setup (table g t) (tally (p+1)) (tally d)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    obtain ⟨xs,s,l,H⟩ := split_table g le
    have e := replace_run xs (g (p+1)) d s
    dsimp only at e
    rw [l,←H g (fun _ _ _ => rfl),←atP (by omega),←H h (fun j hj ne => rest j hj (.inl ne)),
      atP (by omega)] at e
    exact (b.trans e).mono (by omega)

end Memory
end BitTape.Arena
#print axioms BitTape.Arena.Memory.save_run
