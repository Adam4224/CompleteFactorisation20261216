module

public import BitTapeLookup

@[expose] public section

/-! Assigning a positional ticket to each request allows repeated
source keys and preserves the position of every successful response. -/
namespace BitTape.Lookup
open SparseSequentialJoin (lookup attach Ordered)

theorem zip_ticket_bounds {K : Type} {ks : List K} {e : K × ℕ} {i : ℕ}
    (he : e ∈ ks.zipIdx i) : e.1 ∈ ks ∧ i ≤ e.2 ∧ e.2 < i+ks.length := by
  induction ks generalizing i with
  | nil => simp at he
  | cons k ks ih =>
    rw [List.zipIdx_cons] at he
    rcases List.mem_cons.mp he with eq | mem
    · subst e
      exact ⟨List.mem_cons_self,le_rfl,by simp⟩
    · obtain ⟨hk,le,upper⟩ := ih mem
      refine ⟨List.mem_cons_of_mem _ hk,by omega,?_⟩
      rw [List.length_cons]
      omega

theorem zip_tickets (ks : List ℕ) (i : ℕ) : Tickets (ks.zipIdx i) := by
  induction ks generalizing i with
  | nil => exact .nil
  | cons k ks ih =>
    rw [List.zipIdx_cons]
    apply List.pairwise_cons.mpr
    exact ⟨fun e he => (Nat.lt_succ_self i).trans_le (zip_ticket_bounds he).2.1,ih (i+1)⟩

theorem zip_fit {w : ℕ} {ks : List ℕ}
    (keys : ∀ k ∈ ks, k < 2^w) (count : ks.length ≤ 2^w) : RequestFit w ks.zipIdx := by
  intro e he
  have bound := zip_ticket_bounds he
  exact ⟨keys _ bound.1,(by simpa only [Nat.zero_add] using bound.2.2 : e.2 < ks.length).trans_le count⟩

theorem reply_iff {V : Type} {es : List Request} {xs : List (ℕ × V)} {i : ℕ} {v : V} :
    (i,v) ∈ attach es xs ↔ ∃ k, (k,i) ∈ es ∧ lookup k xs = some v := by
  constructor
  · intro h
    obtain ⟨⟨key,ticket⟩,mem,hit⟩ := List.mem_filterMap.mp h
    cases e : lookup key xs with
    | none => simp [e] at hit
    | some x =>
      have result : (ticket,x) = (i,v) := by simpa [e] using hit
      have eq := Prod.mk.inj result
      rw [←eq.1,←eq.2]
      exact ⟨key,mem,e⟩
  · rintro ⟨key,mem,hit⟩
    exact List.mem_filterMap.mpr ⟨(key,i),mem,by simp [hit]⟩

theorem runs_keys {w b : ℕ} {ks : List ℕ} {xs : List Row}
    (keys : ∀ k ∈ ks, k < 2^w) (count : ks.length ≤ 2^w)
    (table : TableFit w b xs) (order : Ordered xs) :
    Runs rule start (store (requests w ks.zipIdx) (output w xs) [])
      done (store [] (output w xs) (output w (attach ks.zipIdx xs))) (price w b ks.length xs.length) := by
  simpa using runs (zip_fit keys count) table order (zip_tickets ks 0)

theorem halts_keys {w b : ℕ} {ks : List ℕ} {xs : List Row}
    (keys : ∀ k ∈ ks, k < 2^w) (count : ks.length ≤ 2^w)
    (table : TableFit w b xs) (order : Ordered xs) (p : ℕ) (stream : Stream) :
    (compile rule done).Halts stream (enter start (store (requests w ks.zipIdx) (output w xs) []) p)
      (enter done (store [] (output w xs) (output w (attach ks.zipIdx xs))) p)
      (2*price w b ks.length xs.length) :=
  (runs_keys keys count table order).halts stopped p stream

end BitTape.Lookup
#print axioms BitTape.Lookup.halts_keys
