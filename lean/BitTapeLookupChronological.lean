module

public import BitTapeLookupPrice
public import BitPublicFinalClock

@[expose] public section

/-! A successful chronological selection determines the exact answer
payloads of the positional lookup on the retained scalar log. -/
namespace BitTape.Lookup
open SparseSequentialJoin (lookup attach Ordered)

private theorem lookup_exists {V : Type} {i : ℕ} {x : V} {xs : List (ℕ × V)} (h : (i,x) ∈ xs) :
    ∃ y, lookup i xs = some y := by
  induction xs with
  | nil => cases h
  | cons p ps ih =>
    by_cases e : i=p.1
    · exact ⟨p.2,by simp only [lookup,ite_eq_left e]⟩
    · have rest : (i,x) ∈ ps := (List.mem_cons.mp h).resolve_left (fun eq => e (congrArg Prod.fst eq))
      obtain ⟨y,hy⟩ := ih rest
      exact ⟨y,by simp only [lookup,ite_eq_right e,hy]⟩

private theorem lookup_payload {V : Type} (encode : V → List Bool) {xs : List (ℕ × V)}
    (order : (xs.map Prod.fst).Pairwise (· < ·)) {z : ℕ × V} (hz : z ∈ xs) :
    lookup z.1 (Sparse.payloads encode xs) = some (encode z.2) := by
  have mem : (z.1,encode z.2) ∈ Sparse.payloads encode xs := List.mem_map.mpr ⟨z,hz,rfl⟩
  have sorted : (Sparse.payloads encode xs).Pairwise (fun a b => a.1 < b.1) := by
    simpa only [Sparse.payloads,List.pairwise_map] using order
  obtain ⟨y,hy⟩ := lookup_exists mem
  have eq := strict_unique sorted (lookup_mem hy) mem rfl
  rw [hy]
  exact congrArg some (congrArg Prod.snd eq)

private theorem attached_picked {V : Type} (encode : V → List Bool) (picked xs : List (ℕ × V))
    (order : (xs.map Prod.fst).Pairwise (· < ·)) (seen : ∀ x ∈ picked, x ∈ xs) (i : ℕ) :
    attach ((picked.map Prod.fst).zipIdx i) (Sparse.payloads encode xs) =
      (picked.zipIdx i).map (fun p => (p.2,encode p.1.2)) := by
  induction picked generalizing i with
  | nil => rfl
  | cons x picked ih =>
    have xh := lookup_payload encode order (seen x List.mem_cons_self)
    have tail := ih (fun r hr => seen r (List.mem_cons_of_mem _ hr)) (i+1)
    simpa [attach,xh] using congrArg (List.cons (i,encode x.2)) tail

theorem chronological_result {V : Type} (encode : V → List Bool) {ids : List ℕ}
    {xs picked : List (ℕ × V)} (order : (xs.map Prod.fst).Pairwise (· < ·))
    (hit : PrivateChronologicalScalars.select ids xs = some picked) :
    attach ids.zipIdx (Sparse.payloads encode xs) = (picked.zipIdx).map (fun p => (p.2,encode p.1.2)) := by
  obtain ⟨keys,seen⟩ := PrivateChronologicalScalars.select_exact hit
  rw [←keys]
  exact attached_picked encode picked xs order seen 0

/-- The addressed selector's successful value agrees with the physical
lookup of any chosen payload encoding of the chronological rows. -/
theorem chronological_halts {V : Type} (encode : V → List Bool) {w b clock : ℕ} {ids : List ℕ}
    {xs picked : List (ℕ × V)} (order : (xs.map Prod.fst).Pairwise (· < ·))
    (hit : (BitPublicFinalClock.selectRun clock ids xs).1 = some picked)
    (keys : ∀ i ∈ ids, i < 2^w) (count : ids.length ≤ 2^w)
    (fit : ∀ x ∈ xs, x.1 < 2^w ∧ (encode x.2).length ≤ b) (p : ℕ) (stream : Stream) :
    let table := output w (Sparse.payloads encode xs)
    let answer := output w ((picked.zipIdx).map (fun u => (u.2,encode u.1.2)))
    (compile rule done).Halts stream (enter start (store (requests w ids.zipIdx) table []) p)
      (enter done (store [] table answer) p) (2*price w b ids.length xs.length) := by
  have ok : TableFit w b (Sparse.payloads encode xs) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact fit u hu
  have strict : (Sparse.payloads encode xs).Pairwise (fun a b => a.1 < b.1) := by
    simpa only [Sparse.payloads,List.pairwise_map] using order
  have work := halts_keys keys count ok (strict.imp Nat.le_of_lt) p stream
  have value : PrivateChronologicalScalars.select ids xs = some picked := by
    simpa only [BitPublicFinalClock.select_value] using hit
  rw [chronological_result encode order value,Sparse.length_payloads] at work
  exact work

end BitTape.Lookup
#print axioms BitTape.Lookup.chronological_halts
