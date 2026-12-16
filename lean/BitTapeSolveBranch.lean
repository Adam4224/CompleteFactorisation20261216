module

public import BitTapeSolveCalls

@[expose] public section

/-! Make the absent-validation branch explicit. A failed shape test
leaves the answer blank. The sealing transition writes a negative
status in that case and preserves either validation status otherwise. -/
namespace BitTape.Solve
open SparseRecoveryCodec (Code PolyTape)
open SparseRecoveryEuclid (trim recover)
open SparseSequentialEvaluation (shape)
open SparseSupportTranspose (Table)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Field (word poly literal)
open BitTape.Pass (vector weight zeroRows)
open BitSparseIndexed (replay)
set_option maxHeartbeats 5600000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 100000
variable {m n k w : ℕ}

def sealRule : Rule Unit Cell Bool
  | true,_ => (true,fun _ => .stay)
  | false,h => (true,fun _ => if (h ()).isSome then .stay else .push (.bit false))

theorem sealStop : Stopped sealRule true := fun _ => rfl

def sealLink : Link Unit Stack where
  toSlot _ := some .status
  fromSlot
    | .status => some ()
    | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by intro j i h; cases j <;> cases h; rfl

def recordStatus := sealLink.call sealRule false true sealStop
def once := ((Block.clear .flag).seq evaluate).seq check
def branch := (once.loop .flag).seq recordStatus

theorem seal_run (r : Fixed) (v : Data) (ok : Bool) (h : v.status = [.bit ok] ∨ v.status=[] ∧ ok=false) :
    recordStatus.Exec (bank r v) (bank r {v with status := [.bit ok]}) 1 := by
  have g : Runs sealRule false (fun _ => v.status) true (fun _ => [.bit ok]) 1 := by
    rcases h with e|⟨e,rfl⟩ <;> rw [e] <;> exact Runs.one rfl (by intro i; rfl)
  apply sealLink.invoke sealStop g
  · intro i; rfl
  · intro i; rfl
  · intro j h; cases j <;> first | rfl | cases h

def branchPrice (a b m n w k : ℕ) :=
  500*(m+1)*(a+b+m+n+1)*(w+k+3)^3 + 120*(b+m+n+1)*(w+k+3)^2 + 10

theorem reject (r : Fixed) (x : L) (p : PolyTape k) (bad : shape p ≠ true) :
    branch.Exec (bank r (opened x p)) (bank r {opened x p with status := [.bit false]}) 3 := by
  have h : bank r (opened x p) .flag = [] := by simp [bank,opened,PolyShape.flag,bad]
  exact (Block.exit once h).seq (seal_run r (opened x p) false (.inr ⟨rfl,rfl⟩))

variable (s : Seed k) (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
variable (i : Fin m) (d : Table m (Code k)) (e : Table n (Code k))

theorem positive (hm : m≤2^w) (hn : n≤2^w) (p : PolyTape k) (x : Table m (Code k))
    (good : shape p = true) (le : (trim p.tail).length ≤ m) :
    let r := fixed s fw bw i d e w
    let t := trim p.tail
    let z := (replay (seedWord s) fw bw d e t x).1
    let ans := (BitSparseCost.check bw i z).1
    branch.Exec (bank r (opened (vector w x) p))
      (bank r (result w (vector w z) (poly p) (poly t) ans))
      (branchPrice (weight fw) (weight bw) m n w k) := by
  intro r t z ans
  let v := opened (vector w x) p
  let v' := result w (vector w z) (poly p) (poly t) ans
  have mark : bank r v .flag = [.mark] := by simp [bank,v,opened,PolyShape.flag,good]
  have a : (Block.clear .flag).Exec (bank r v)
      (bank r (checking (vector w x) (poly p) (poly t))) 3 :=
    Block.clear_exec _ mark rfl (by intro j h; cases j <;> first | rfl | contradiction)
  have b := evaluate_run s fw bw i d e hm hn (poly p) t x
  have c := check_run s fw bw i d e hm hn (poly p) (poly t) z
  have u := ((a.seq b).seq c).iter (i:=Stack.flag) (by rw [mark]; simp)
    (Block.exit once (m:=bank r v') rfl)
  have g := seal_run r v' ans.isSome (.inl rfl)
  apply (u.seq g).mono
  have rp := ReplayLoad.price_le (weight fw) (weight bw) m n w k t.length
  have cap : 500*(t.length+1)*(weight fw+weight bw+m+n+1)*(w+k+3)^3 ≤
      500*(m+1)*(weight fw+weight bw+m+n+1)*(w+k+3)^3 := by gcongr
  have vp := Validate.price_le (weight bw) m n w k
  unfold branchPrice
  omega

end BitTape.Solve
#print axioms BitTape.Solve.positive
