module

public import BitTapePickSort

@[expose] public section

/-! Connect the validated vector to the ordered rows and sorted list
of absolute private IDs in the public backend. The success bit remains
available separately even when every selected stream is empty. -/
namespace BitTape.Pick
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 16384
variable {X : Type}

open NativeMixedLedger (Archive)
open RetainedBitPreparation (orderedRows)
open LiteralSelectedRows (privateID absolute pickRows)
variable {raw k : ℕ}

def tickets (rs : List (ℕ × ZMod 2)) : List Row :=
  Sparse.payloads (fun b=>[decide (b≠0)]) rs

theorem binary_eq (w : ℕ) (ans : Answer) : Validate.binary w ans=output w (tickets (ans.getD [])) := by
  cases ans <;> rfl

theorem tags_eq (rs : List (ℕ × ZMod 2)) : Chrono.flat (tickets rs) = tags rs := by
  rw [Chrono.flat,tickets,Sparse.payloads,List.flatMap_map,tags]
  apply congrArg (fun f=>rs.flatMap f)
  funext a
  have eq (v : ZMod 2) : decide (v≠0)=decide (v=1) := by revert v;decide
  simp [maskRow,bits,eq]

theorem ticket_length (w : ℕ) (rs : List (ℕ × ZMod 2)) :
    (output w (tickets rs)).length=rs.length*(w+4) := by
  simpa only [output,tickets,Nat.zero_add,Nat.add_assoc] using
    Sparse.length_staged w 0 rs (fun b=>[decide (b≠0)]) (k:=1) (fun _=>rfl)

theorem strip_run (w : ℕ) (m : L) (ans : Answer) :
    strip.Exec (initial w m ans) (bank m (tags (ans.getD [])) [.bit ans.isSome] [] [])
      (2*((ans.getD []).length*(w+4))+2) := by
  have h := Chrono.Strip.run w (tickets (ans.getD []))
  rw [tags_eq,ticket_length,←binary_eq] at h
  apply stripLink.invoke Chrono.Strip.stopped h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem pick_run (W : ℕ) (id : X → Option ℕ) (f : X → List Bool)
    (xs : List X) (rs : List (ℕ × ZMod 2)) (s : L) :
    let m := archive W id f xs
    let got := chosen xs rs
    pick.Exec (bank m (tags rs) s [] []) (bank m [] s (bodies f got) (batch W (got.filterMap id)))
      (Filter.price rs.length xs.length m.length) := by
  intro m got
  apply filterLink.invoke Filter.stopped (Filter.run W id f xs rs)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

def source (W : ℕ) (A : Archive raw k) (f : A.Row → List Bool) :=
  archive W (privateID A) f (orderedRows A)

def selected (A : Archive raw k) (ans : Answer) := pickRows A (ans.getD [])
def ids (A : Archive raw k) (ans : Answer) := absolute A (selected A ans)
def count (A : Archive raw k) := A.privateRows.length+A.pivotRows.length

def result (W : ℕ) (A : Archive raw k) (f : A.Row → List Bool) (ans : Answer) :=
  bank (source W A f) [] [.bit ans.isSome] (bodies f (selected A ans)) (Tickets.plain W (ids A ans))

def price (w W q n cells : ℕ) := 12*(q+n+1)*(w+W+2)^2 + 5*cells

theorem count_eq (A : Archive raw k) : (orderedRows A).length = count A := by
  simp [orderedRows,count]

theorem selected_le (A : Archive raw k) (ans : Answer) : (selected A ans).length ≤ count A := by
  rw [←count_eq]
  exact chosen_length _ _

theorem slot (A : Archive raw k) {rs : List A.Row} {i : ℕ} (h : i ∈ rs.filterMap (privateID A)) :
    i<raw := by
  obtain ⟨r,_,hr⟩ := List.mem_filterMap.mp h
  cases r with
  | inr => cases hr
  | inl r =>
    rw [←Option.some.inj hr]
    exact (A.privateRows.get r).1.isLt

theorem ids_le (A : Archive raw k) (ans : Answer) : (ids A ans).length ≤ count A := by
  rw [ids,absolute,List.length_mergeSort]
  exact (List.length_filterMap_le _ _).trans (selected_le A ans)

theorem ids_lt (A : Archive raw k) (ans : Answer) : ∀ i∈ids A ans,i<raw := by
  intro i hi
  exact slot A ((List.mergeSort_perm _ _).subset hi)

theorem priced {w W q n cells j : ℕ} (le : j≤n) :
    2*(q*(w+4))+2+1+Filter.price q n cells+1+orderPrice W j ≤ price w W q n cells := by
  have h : orderPrice W j ≤ orderPrice W n := by
    unfold orderPrice sortPrice Unkey.price
    gcongr
  apply (Nat.add_le_add_left h _).trans
  unfold Filter.price orderPrice sortPrice Unkey.price price
  ring_nf
  omega

theorem run (w : ℕ) {W : ℕ} (A : Archive raw k) (f : A.Row → List Bool) (ans : Answer)
    (fit : raw≤2^W) :
    program.Exec (initial w (source W A f) ans) (result W A f ans)
      (price w W (ans.getD []).length (count A) (source W A f).length) := by
  let m := source W A f
  let s : L := [.bit ans.isSome]
  let chosenRows := selected A ans
  let js := chosenRows.filterMap (privateID A)
  have bound : js.length≤count A := (List.length_filterMap_le _ _).trans (selected_le A ans)
  have ht : ∀ i∈js,i<2^W := fun i hi=>(slot A hi).trans_le fit
  have h := strip_run w m ans
  have g := pick_run W (privateID A) f (orderedRows A) (ans.getD []) s
  dsimp only at g
  rw [count_eq] at g
  have u := organize_run ht m s (bodies f chosenRows)
  exact ((h.seq g).seq u).mono (priced bound)

theorem halts (w : ℕ) {W : ℕ} (A : Archive raw k) (f : A.Row → List Bool) (ans : Answer)
    (fit : raw≤2^W) :
    program.Paid (initial w (source W A f) ans) (result W A f ans)
      (2*price w W (ans.getD []).length (count A) (source W A f).length) :=
  (run w A f ans fit).paid

end BitTape.Pick
#print axioms BitTape.Pick.halts
