module

public import BitYPrivateColumnFold

@[expose] public section

/-! Prepare the base once and total the columns of the actual table. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open RoughReachedSetupData (ProbeNumbers)
open NativeMixedLedger (FieldSlot)
open BitYMetadata (output)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem column_base_fast : BitYSeed.Binary (fun k N => num (2^BitPrivateNumberSchedule.baseBits k N)) :=
  (BitYSeed.betaCost BitYSeed.firstArg BitYSeed.secondArg).power.fast

def columnFixed (n B : ℕ) := (n+2)*B+2

def columnFixedTerm (n B : T) : T :=
  .app (.app addCode (.app (.app mulCode (.app (.app addCode n) (.literal (num 2)))) B)) (.literal (num 2))

theorem column_fixed_apply {p q ρ : T} {n B a b : ℕ} (hn : Within p ρ (num n) a) (hB : Within q ρ (num B) b) :
    Within (columnFixedTerm p q) ρ (num (columnFixed n B))
      (a+b+15*n.size+(n+2).size*(64*B.size+60)+15*((n+2)*B).size+330) := by
  have z := add_apply (mul_apply (add_apply hn (Within.literal (y := num 2))) hB) (Within.literal (y := num 2))
  refine z.mono ?_
  have two : (2:ℕ).size=2 := rfl
  rw [two]
  omega

def columnFixedPrice (n B : ℕ) :=
  15*n.size+(n+2).size*(64*B.size+60)+15*((n+2)*B).size+330

def columnAfterBase : T :=
  let B := T.arg
  let table := index 1
  let n := index 3
  let m := index 2
  let main := T.app (.lam columnPart) (.mk (columnFixedTerm n B) (.app table (.literal .nil)))
  let aux := T.app (.mk (.literal columnFold) (.mk table (columnFixedTerm m B))) (.app sizeCode (index 4))
  let twice := T.app (.app mulCode (.literal (num 2))) B
  let oneMore := T.app (.app addCode (.literal (num 1))) twice
  let pad := T.app (.app addCode oneMore) (.literal (num 2))
  .app (.app addCode pad) (.app (.app addCode main) aux)

def columnsBody : T := .app (.lam columnAfterBase) (.app (.app (BitYSeed.binary column_base_fast) (index 4)) (index 3))
def columnsCode : T := .lam (.lam (.lam (.lam (.lam columnsBody))))

def columnsEnv (k N n m : ℕ) (table ρ : T) : T :=
  let kEnv := T.pair (num k) (.pair (.lam (.lam (.lam (.lam columnsBody)))) ρ)
  let NEnv := T.pair (num N) (.pair (.lam (.lam (.lam columnsBody))) kEnv)
  let nEnv := T.pair (num n) (.pair (.lam (.lam columnsBody)) NEnv)
  let mEnv := T.pair (num m) (.pair (.lam columnsBody) nEnv)
  .pair table (.pair columnsBody mEnv)

theorem columns_source (k N n m : ℕ) (table : FieldSlot N.size → ProbeNumbers) :
    let B := 2^BitPrivateNumberSchedule.baseBits k N
    BitPrivateInitializedSlot.columns k N n m table =
      1+2*B+2+(columnValue (columnFixed n B) (table none)+columnPrefix (columnFixed m B) table N.size) := by
  dsimp only
  rw [column_prefix_full]
  rfl

def columnsPrice (k N n m : ℕ) (a : FieldSlot N.size → ProbeNumbers) (fee entryFee W : ℕ) : ℕ :=
  let B := 2^BitPrivateNumberSchedule.baseBits k N
  let p := columnValue (columnFixed n B) (a none)
  let q := columnPrefix (columnFixed m B) a N.size
  (k+N.size+2)^BitYSeed.exp column_base_fast+columnFixedPrice n B+columnFixedPrice m B+
    fee+columnPartPrice (columnFixed n B) (a none)+(N.size+1)*(fee+entryFee+79*W+15*N.size.size+130)+
    38*N.size+150*B.size+15*(1+2*B).size+64*(2*B).size+15*p.size+64*q.size+15*(1+2*B+2).size+64*(p+q).size+900

theorem columns_counted (k N n m : ℕ) (a : FieldSlot N.size → ProbeNumbers) (table ρ : T) (fee entryFee W : ℕ)
    (call : ColumnReads a table fee)
    (entry : ∀ i, columnPartPrice (columnFixed m (2^BitPrivateNumberSchedule.baseBits k N)) (a i)≤entryFee ∧
      (columnValue (columnFixed m (2^BitPrivateNumberSchedule.baseBits k N)) (a i)).size≤W)
    (sum : ∀ j≤N.size, (columnPrefix (columnFixed m (2^BitPrivateNumberSchedule.baseBits k N)) a j).size≤W) :
    Within columnsBody (columnsEnv k N n m table ρ) (num (BitPrivateInitializedSlot.columns k N n m a))
      (columnsPrice k N n m a fee entryFee W) := by
  let B := 2^BitPrivateNumberSchedule.baseBits k N
  let env := columnsEnv k N n m table ρ
  let work := T.pair (num B) (.pair columnAfterBase env)
  have base := BitYSeed.binary_count column_base_fast (indexed 4 (ρ := env) (x := num k) rfl) (indexed 3 (x := num N) rfl)
  have b : Within .arg work (num B) 2 := .arg
  have nRep := indexed 3 (ρ := work) (x := num n) rfl
  have mRep := indexed 2 (ρ := work) (x := num m) rfl
  have nFixed := column_fixed_apply nRep b
  have mFixed := column_fixed_apply mRep b
  have tableRep := indexed 1 (ρ := work) (x := table) rfl
  obtain ⟨_,hit,shape⟩ := call none
  have main := Within.app Within.lam (Within.mk nFixed (hit.run tableRep Within.literal))
    (column_part (columnFixed n B) (a none) shape (.pair columnPart work))
  have aux := (column_fold_counted (columnFixed m B) a table W fee entryFee call entry sum N.size le_rfl).run
    (Within.mk (Within.literal (y := columnFold)) (Within.mk tableRep mFixed))
    (size_apply (indexed 4 (ρ := work) (x := num N) rfl))
  have pad := add_apply (add_apply (Within.literal (y := num 1))
    (mul_apply (Within.literal (y := num 2)) b)) (Within.literal (y := num 2))
  rw [columns_source]
  have after : Within columnAfterBase work
      (num (1+2*B+2+(columnValue (columnFixed n B) (a none)+columnPrefix (columnFixed m B) a N.size))) _ :=
    add_apply pad (add_apply main aux)
  refine (Within.app Within.lam base after).mono ?_
  unfold columnsPrice columnFixedPrice
  dsimp only [B]
  have one : (1:ℕ).size=1 := rfl
  have two : (2:ℕ).size=2 := rfl
  rw [one,two]
  omega

end BitYPrivate
