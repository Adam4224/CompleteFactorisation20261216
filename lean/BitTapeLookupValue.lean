module

public import BitTapeSparseLayout
public import BitTapeMerge

@[expose] public section

/-! A request carries its original position as its destination key.
Sorting the successful replies by that position restores request order. -/
namespace BitTape.Lookup
open SparseSequentialJoin (lookup attach merge Ordered)

abbrev Request := ℕ × ℕ

def requests (w : ℕ) (es : List Request) := input w (Sparse.payloads (fun t => low t w) es)

def Tickets (es : List Request) : Prop := es.Pairwise (fun a b => a.2 < b.2)

def RequestFit (w : ℕ) (es : List Request) : Prop := ∀ e ∈ es, e.1 < 2^w ∧ e.2 < 2^w

def TableFit (w b : ℕ) (xs : List Row) : Prop := ∀ x ∈ xs, x.1 < 2^w ∧ x.2.length ≤ b

def matched (w : ℕ) (es : List Request) (xs : List Row) :=
  let sorted := radix w es
  merge (sorted.length+xs.length) sorted xs

theorem lookup_mem {V : Type} {i : ℕ} {x : V} {xs : List (ℕ × V)}
    (h : lookup i xs = some x) : (i,x) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p ps ih =>
    by_cases e : i = p.1
    · simp only [lookup,ite_eq_left e,Option.some.injEq] at h
      exact List.mem_cons.mpr (.inl (Prod.ext e h.symm))
    · exact List.mem_cons_of_mem _ (ih (by simpa only [lookup,ite_eq_right e] using h))

theorem attach_mem {V : Type} {es : List Request} {xs : List (ℕ × V)} {y : ℕ × V}
    (h : y ∈ attach es xs) : ∃ e ∈ es, y.1 = e.2 ∧ (e.1,y.2) ∈ xs := by
  obtain ⟨e,he,evaluate⟩ := List.mem_filterMap.mp h
  cases out : lookup e.1 xs with
  | none => simp [out] at evaluate
  | some x =>
    have eq : (e.2,x) = y := by simpa [out] using evaluate
    subst y
    exact ⟨e,he,rfl,lookup_mem out⟩

theorem attach_length {V : Type} (es : List Request) (xs : List (ℕ × V)) :
    (attach es xs).length ≤ es.length := List.length_filterMap_le _ _

theorem attach_fit {w b : ℕ} {es : List Request} {xs : List Row}
    (requestsFit : RequestFit w es) (tableFit : TableFit w b xs) : TableFit w b (attach es xs) := by
  intro y hy
  obtain ⟨e,he,key,found⟩ := attach_mem hy
  exact ⟨key ▸ (requestsFit e he).2,(tableFit _ found).2⟩

theorem attach_order {V : Type} {es : List Request} (xs : List (ℕ × V)) (order : Tickets es) :
    (attach es xs).Pairwise (fun a b => a.1 < b.1) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    have ⟨head,tail⟩ := List.pairwise_cons.mp order
    cases found : lookup e.1 xs with
    | none => simpa [attach,found] using ih tail
    | some x =>
      have rest : (attach es xs).Pairwise (fun a b => a.1 < b.1) := ih tail
      have before : ∀ y ∈ attach es xs, e.2 < y.1 := by
        intro y hy
        obtain ⟨d,hd,eq,_⟩ := attach_mem hy
        exact eq ▸ head d hd
      simpa [attach,found] using (List.pairwise_cons.mpr ⟨before,rest⟩ :
        ((e.2,x) :: attach es xs).Pairwise (fun a b => a.1 < b.1))

theorem strict_unique {V : Type} {xs : List (ℕ × V)}
    (order : xs.Pairwise (fun a b => a.1 < b.1)) {a b : ℕ × V} (ha : a ∈ xs) (hb : b ∈ xs)
    (key : a.1 = b.1) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    have ⟨head,tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp ha with ea | ha
    · rcases List.mem_cons.mp hb with eb | hb
      · exact ea.trans eb.symm
      · exact False.elim ((head _ hb).ne ((congrArg Prod.fst ea).symm.trans key))
    · rcases List.mem_cons.mp hb with eb | hb
      · exact False.elim ((head _ ha).ne ((congrArg Prod.fst eb).symm.trans key.symm))
      · exact ih tail ha hb

theorem matched_eq {w : ℕ} {es : List Request} {xs : List Row}
    (fit : RequestFit w es) (order : Ordered xs) : matched w es xs = attach (radix w es) xs :=
  SparseSequentialJoin.merge_correct _ _ _ (radix_pairwise (fun e he => (fit e he).1)) order le_rfl

theorem matched_fit {w b : ℕ} {es : List Request} {xs : List Row}
    (fit : RequestFit w es) (table : TableFit w b xs) (order : Ordered xs) :
    TableFit w b (matched w es xs) := by
  rw [matched_eq fit order]
  exact attach_fit (fun e he => fit e ((radix_perm w es).subset he)) table

theorem matched_length {w : ℕ} {es : List Request} {xs : List Row}
    (fit : RequestFit w es) (order : Ordered xs) : (matched w es xs).length ≤ es.length := by
  rw [matched_eq fit order, ←length_radix w es]
  exact attach_length _ _

theorem restored {w b : ℕ} {es : List Request} {xs : List Row}
    (fit : RequestFit w es) (table : TableFit w b xs) (order : Ordered xs) (tickets : Tickets es) :
    radix w (matched w es xs) = attach es xs := by
  have same : (radix w (matched w es xs)).Perm (attach es xs) := by
    apply (radix_perm _ _).trans
    rw [matched_eq fit order]
    exact (radix_perm w es).filterMap _
  have strict := attach_order xs tickets
  apply List.Perm.eq_of_pairwise _ (radix_pairwise (fun x hx => (matched_fit fit table order x hx).1))
    (strict.imp Nat.le_of_lt) same
  intro a b ha hb ab ba
  exact strict_unique strict (same.subset ha) hb (Nat.le_antisymm ab ba)

end BitTape.Lookup
#print axioms BitTape.Lookup.restored
