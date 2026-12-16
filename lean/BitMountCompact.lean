module

public import BitMountColumns
public import BitMountForward
public import BitSparsePaidScan

@[expose] public section

/-! Astra 6.2. Build the compact code array once for all reached row searches. -/
namespace BitMountCompact
open BitSparsePaidFold
open BitMountForward (visits)
open BitSparseIndexed (tabulate)
open SparseSupportTranspose (Table)
set_option autoImplicit false
set_option maxHeartbeats 4400000

def flatten {α : Type} (xs : List (List α)) :
    Paid xs.flatten (3*xs.flatten.length+6*xs.length+1) :=
  match xs with
  | [] => by simpa using charge ([] : List α) 1
  | row::tl => by
    let r := flatten tl
    let p := BitSparsePaidScan.append row r.value
    refine ⟨p.value,p.work+r.work+3,?_,?_⟩
    · rw [p.agrees,r.agrees]; rfl
    · have hp := p.fits; have hr := r.fits
      simp only [List.flatten_cons,List.length_cons,List.length_append]
      omega

def keys {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (xs : List (List α)) :
    Paid (LatePublicSparseErasure.keys code xs)
      (3*xs.flatten.length+6*xs.length+1+BitMountColumns.bill xs.flatten.length k) := by
  let flat := flatten xs
  let p := BitMountColumns.ordered encode flat.value
  refine ⟨p.value,flat.work+p.work,?_,?_⟩
  · rw [p.agrees,flat.agrees]; rfl
  · exact Nat.add_le_add flat.fits (p.fits.trans_eq (congrArg
      (fun a : List α=>BitMountColumns.bill a.length k) flat.agrees))

abbrev Shape (m : ℕ) := Σ n,Table m (List (Fin n))

def fromKeys {α : Type} (code : α→ℕ) (xs : List (List α)) (m : ℕ) (cs : List α) : Shape m :=
  let a : Table cs.length ℕ := ⟨(cs.map code).toArray,by simp⟩
  ⟨cs.length,tabulate (fun i : Fin m=>(BitMountForward.row xs.toArray i.val).filterMap
     (fun x=>SparseOrderedColumns.lookup a.get (code x)))⟩

abbrev searchBill (m n reads k : ℕ) :=
  (n*(k+4)+1+4*(n+1))+(reads*(k+16*Nat.clog 2 (n+1)+8)+m+4*m)+
    8*(m+n+Nat.clog 2 (n+1)+1)

def search {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (xs : List (List α)) (m : ℕ) (cs : List α) : Paid (fromKeys code xs m cs)
      (searchBill m cs.length (visits xs.toArray m) k+4*xs.length) := by
  let a := BitMountForward.array encode cs
  let n := cs.length
  let depth := Nat.clog 2 (n+1)
  let p := BitMountForward.forward encode xs.toArray m a.value depth
  refine ⟨⟨n,p.value⟩,a.work+p.work+8*(m+n+depth+1)+4*xs.length,?_,?_⟩
  · rw [p.agrees,a.agrees]; rfl
  · have ha := a.fits
    have hp := p.fits
    dsimp only [searchBill,n,depth] at hp ⊢
    omega

def compact {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (xs : List (List α)) (m : ℕ) :
    Paid (⟨(LatePublicSparseErasure.keys code xs).length,
      tabulate (LatePublicSparseErasure.supports code xs m)⟩ : Shape m)
      ((3*xs.flatten.length+6*xs.length+1+BitMountColumns.bill xs.flatten.length k)+
        (searchBill m (LatePublicSparseErasure.keys code xs).length (visits xs.toArray m) k+4*xs.length)) := by
  let cs := keys encode xs
  let p := search encode xs m cs.value
  refine ⟨p.value,cs.work+p.work,?_,?_⟩
  · exact p.agrees.trans ((congrArg (fromKeys code xs m) cs.agrees).trans rfl)
  · exact Nat.add_le_add cs.fits (p.fits.trans_eq (congrArg (fun l : List α=>
      searchBill m l.length (visits xs.toArray m) k+4*xs.length) cs.agrees))

end BitMountCompact
set_option linter.hashCommand false in
#print axioms BitMountCompact.compact
