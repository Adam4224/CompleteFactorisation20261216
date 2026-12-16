module

public import BitFlagScanLabels

@[expose] public section

/-! Count the reached input bits and list links of a single matrix row.
The traversal visits its own field, including each coefficient and probe.
A read charges the payload and its delimiter, a join charges one counter
addition. The work bound uses the width of the current counter. -/
namespace BitFlagScan
open NativeMixedLedger (Family FieldSlot slotID)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open BitFlagEmitterProfile
set_option autoImplicit false
set_option maxHeartbeats 1700000

def tick (n : ℕ) := 128*(n.size+3)^2

theorem tick_mono {x y : ℕ} (h : x ≤ y) : tick x ≤ tick y := by
  unfold tick
  have := Nat.size_le_size h
  gcongr

structure Meter where
  bits : ℕ
  work : ℕ
  bound : work ≤ bits * tick bits

def read (x : ℕ) : Meter :=
  let b := x.size+1
  ⟨b, b * tick b, le_rfl⟩

def join (x y : Meter) : Meter :=
  let b := x.bits+y.bits+1
  ⟨b, x.work+y.work+tick b, by
    have l := x.bound.trans (Nat.mul_le_mul_left _ (tick_mono (show x.bits ≤ b by unfold b; omega)))
    have r := y.bound.trans (Nat.mul_le_mul_left _ (tick_mono (show y.bits ≤ b by unfold b; omega)))
    exact (Nat.add_le_add_right (Nat.add_le_add l r) _).trans_eq
      (by rw [← Nat.add_mul, ← Nat.succ_mul])⟩

def walk {α : Type} (f : α → Meter) : List α → Meter
  | [] => read 0
  | x::xs => join (f x) (walk f xs)

theorem parts {x y : Meter} {n : ℕ} (h : (join x y).bits ≤ n) :
    x.bits ≤ n ∧ y.bits ≤ n := by
  change x.bits + y.bits + 1 ≤ n at h
  omega

theorem length_le {α : Type} (f : α → Meter) (xs : List α) :
    xs.length ≤ (walk f xs).bits := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change xs.length+1 ≤ (f x).bits+(walk f xs).bits+1
    omega

theorem hit {α : Type} {f : α → Meter} {xs : List α} {n : ℕ}
    (h : (walk f xs).bits ≤ n) {x : α} (hx : x ∈ xs) : (f x).bits ≤ n := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    rw [walk] at h
    rcases List.mem_cons.mp hx with rfl|tail
    · exact (parts h).1
    · exact ih (parts h).2 tail

def pair (p : ℕ × ℕ) : Meter := join (read p.1) (read p.2)
def atom (a : Atom) : Meter :=
  join (pair a.point) (join (walk pair a.algebraic) (walk pair a.rational))
def record (r : BitFlagEntries.RowWord) := join (read r.1.2) (walk atom r.2)

def field {N k : ℕ} (F : Family N k) (j : FieldSlot k) : Meter :=
  join (join (read (slotID j)) (read (F.bad j).natAbs))
    (join (read (F.probeCount j))
      (join (walk (fun i => read (F.probes j i).p) (List.finRange (F.probeCount j)))
        (walk (fun i => read ((F.proposal j).form i).natAbs) (List.finRange (F.level j+2+1)))))

def row {N k : ℕ} (F : Family N k) (j : FieldSlot k) (rs : Records) :=
  join (field F j) (walk record rs)

private theorem width {x n : ℕ} (h : (read x).bits ≤ n) : x.size ≤ n :=
  (Nat.le_succ _).trans h

private theorem factors {ps : SmallPart.Factors} {n : ℕ} (h : (walk pair ps).bits ≤ n) :
    ∀ p ∈ ps, p.1.size ≤ n ∧ p.2.size ≤ n := by
  intro p hp
  have f := parts (show (join (read p.1) (read p.2)).bits ≤ n from hit h hp)
  exact ⟨width f.1, width f.2⟩

private theorem words {rs : Records} {n : ℕ} (h : (walk record rs).bits ≤ n) :
    BitFlagRowData.Words rs n n ∧ (∀ r ∈ rs, ∀ a ∈ r.2, a.point.1.size+1 ≤ n) := by
  have get (r) (hr : r ∈ rs) := parts (show (join (read r.1.2) (walk atom r.2)).bits ≤ n from hit h hr)
  constructor
  · intro r hr
    have recs := get r hr
    refine ⟨width recs.1,(length_le _ _).trans recs.2,?_⟩
    intro a ha
    have atBound := hit recs.2 ha
    unfold atom pair at atBound
    have top := parts atBound
    have pt := parts top.1
    have fs := parts top.2
    exact ⟨⟨(length_le _ _).trans fs.1, width pt.1, width pt.2, factors fs.1⟩,
      (length_le _ _).trans fs.2, factors fs.2⟩
  · intro r hr a ha
    have b := hit (get r hr).2 ha
    unfold atom pair at b
    exact (parts (parts b).1).1

private theorem max_width {α : Type} (f : α → ℕ) (xs : List α) (n : ℕ) (one : 1 ≤ n)
    (h : ∀ x ∈ xs, (f x).size ≤ n) :
    (xs.foldr (fun x m => max (f x) m) 1).size ≤ n := by
  induction xs with
  | nil => exact (by decide : Nat.size 1 ≤ 1).trans one
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.foldr_cons, max_def]
    split <;> assumption

private theorem coordinates {rs : Records} {n : ℕ} (one : 1 ≤ n)
    (h : BitFlagRowData.Words rs n n) : (BitFlagSignCost.maxCoord rs).size ≤ n := by
  apply max_width (fun r : BitFlagEntries.RowWord => BitFlagSignCost.coord r.2) _ _ one
  intro r hr
  apply max_width (fun a : Atom => max a.point.1 a.point.2) _ _ one
  intro a ha
  have pt := ((h r hr).2.2 a ha).1.2

  rw [max_def]
  split
  · exact pt.2.1
  · exact pt.1

theorem room {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k)
    (rs : Records) (priv : Bool) (n : ℕ) (tags : 3 ≤ n) (fit : (row F j rs).bits ≤ n) :
    BitFlagArchiveProfile.RowRoom A F j rs priv (outputCount n n) n (cap A n n n n) := by
  unfold row at fit
  obtain ⟨fd,recs⟩ := parts fit
  unfold field at fd
  obtain ⟨labels,tail⟩ := parts fd
  obtain ⟨slot,bad⟩ := parts labels
  obtain ⟨count,tabs⟩ := parts tail
  obtain ⟨probes,form⟩ := parts tabs
  obtain ⟨ws,coord⟩ := words recs
  have one : 1 ≤ n := by omega
  apply local_bound A F j rs priv n one ((length_le _ _).trans recs) ws coord
    (width slot) (width count) (width bad) _ _ (coordinates one ws)
  · have b := (length_le _ _).trans form
    rw [List.length_finRange] at b
    exact (Nat.le_succ _).trans b
  · have b := (length_le _ _).trans probes
    rwa [List.length_finRange] at b
  · intro i
    exact width (hit probes (List.mem_finRange i))
  · apply max_width (fun i => ((F.proposal j).form i).natAbs) _ _ one
    intro i hi
    exact width (hit form hi)

end BitFlagScan
set_option linter.hashCommand false in
#print axioms BitFlagScan.room
