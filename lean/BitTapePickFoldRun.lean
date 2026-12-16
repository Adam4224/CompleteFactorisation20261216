module

public import BitTapePickFold
public import BitTapePickStage

@[expose] public section

/-! The surviving scalar result and its validity flag are the exact
first component of the chronological fold. On absence the stream is
empty and the accumulator remains a unit. -/
namespace BitTape.Pick.Fold
open Scalar (num)
open Tickets (plain)
open BitTape.Mod
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 45000
variable {N w : ℕ}

open BitPublicFinalClock (selectRun select_value foldRun)
open BitYBackend (Rate Cost)

def input (N start : ℕ) (stream : L) :=
  bank (num N.size (start%N)) (num N.size N) stream []

def output (start : ℕ) (v : Option (ZMod N)) :=
  bank (num N.size (start%N)) (num N.size N) [] (num N.size ((v.getD 1).val))

def validity (v : Option (ZMod N)) : L := if v.isSome then [.mark] else []

def steps (N n : ℕ) := price N.size n

theorem steps_mono {a b : ℕ} (h : a≤b) : steps N a≤steps N b := by
  unfold steps price Scalar.price Pairing.price
  gcongr

theorem selected (pos : 1<N) (clock start : ℕ) (ids : List ℕ) (rows : Stage.Log N) :
    let o := (selectRun clock ids rows).1
    let v := (foldRun clock start ids rows).1
    Stage.success o = validity v ∧
    program.Exec (input N start (Stage.scalarWords o)) (output start v) (steps N ids.length) := by
  let _ : NeZero N := ⟨by omega⟩
  dsimp only [foldRun]
  cases eq : (selectRun clock ids rows).1 with
  | none =>
    refine ⟨rfl,?_⟩
    have h := run pos (Nat.lt_size_self N) (start : ZMod N) []
    rw [ZMod.val_natCast,List.prod_nil,List.length_nil,show 0/2=0 by rfl,pow_zero,one_mul] at h
    exact h.mono (steps_mono (Nat.zero_le ids.length))
  | some picked =>
    refine ⟨rfl,?_⟩
    have h := run pos (Nat.lt_size_self N) (start : ZMod N) (picked.map fun p=>p.2.scalar)
    rw [select_value] at eq
    have len : picked.length=ids.length := by
      simpa only [List.length_map] using congrArg List.length
        (PrivateChronologicalScalars.select_exact eq).1
    rw [ZMod.val_natCast,List.length_map,len,List.map_map] at h
    simp only [Stage.scalarWords,Option.getD_some,Chrono.Scalar.values,
      BitPublicModularClock.natPower_value]
    exact h

theorem rate {X : ℕ → Type} {a : ℝ} {q : Cost X} (req : Rate a q) :
    Rate a (fun N z=>steps N (q N z)) := by
  have b := Rate.bits (X:=X)
  have op := (((Rate.c 6).left (b.pow 2)).add ((Rate.c 27).left b)).add (Rate.c 28)
  have one := (Rate.c (X:=X) 1).widen req.sign
  have init := (((Rate.c 2).left b).add (Rate.c 2)).widen req.sign
  have expand := (req.right (((Rate.c 4).left b).add (Rate.c 4))).add ((Rate.c 2).widen req.sign)
  have mult := ((Rate.c 2).left req).right ((((Rate.c 2).left b).add (Rate.c 5)).add op)
  simp only [steps,price,Pairing.price,Scalar.price,Update.price_eq]
  exact (((init.add one).add expand).add one).add (mult.add one)

end BitTape.Pick.Fold
#print axioms BitTape.Pick.Fold.selected
#print axioms BitTape.Pick.Fold.rate
