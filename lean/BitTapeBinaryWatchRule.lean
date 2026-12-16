module

public import BitTapeBinaryWatchCore

@[expose] public section

/-! One physical controller. With no restart control it halts after
the first attempt. With a restart control it reuses the restored bank
and the same binary deadline after every rejection or timeout. -/
namespace BitTape.BinaryWatch
open Watch (Log Moves Move keep command entry back restored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool) (restart : Option Q)

def enabled (q : Q) (v : View (Stack I) Cell) : Bool := !M.stop q && budget v

def machine : Machine (Stack I) Cell (PC I Q) where
  stop
    | .inl (.inr (.inr (.inr q))) => restart.isNone || keep M accept q
    | _ => false
  ask
    | .inl (.inl (.inl q)),v => enabled M q v && M.ask q (main v)
    | _,_ => false
  table
    | .inl (.inl (.inl q)),v,b =>
      if enabled M q v then
        let z := M.table q (main v) b
        let d := Watch.inverse z.2 (main v)
        (.inl (Watch.save z.1 d),core (Watch.phase1 z.2 (grow d)))
      else (.inl (Watch.clean q),Watch.stay)
    | .inl (.inl (.inr (q,d))),_,_ =>
      (.inr (q,false,.inl (.scan false)),core (Watch.phase2 (grow d)))
    | .inl (.inr (.inl q)),v,_ =>
      if Watch.spent (inner v) then
        (.inl (Watch.erase q),core (Watch.phase1
          (if keep M accept q then Watch.stay else Watch.read (inner v)) shrink))
      else (.inl (Watch.done q),Watch.stay)
    | .inl (.inr (.inr (.inl q))),_,_ =>
      (.inr (q,true,.inl (.scan true)),core (Watch.phase2 shrink))
    | .inl (.inr (.inr (.inr q))),_,_ =>
      (.inl (Watch.run (restart.getD q)),Watch.stay)
    | .inr (q,up,.inl pc),v,_ =>
      if pc = Countdown.PC.done then
        (.inl (if up then Watch.clean q else Watch.run q),Watch.stay)
      else
        let z := Countdown.rule pc (small v)
        (.inr (q,up,.inr z),countMove (fun i => first (z.2 i)))
    | .inr (q,up,.inr z),_,_ =>
      (.inr (q,up,.inl z.1),countMove (fun i => second (z.2 i)))

variable (w : Stream)

theorem leave (x : Watch.Inner I Q) (n : ℕ) (l : Log I)
    (h : M.stop x.control=true ∨ n=0) :
    (machine M accept restart).next w (active x n l) = clearing x n l := by
  have e : enabled M x.control (heads (frame (Watch.surface x.tapes 0 l) n))=false := by
    rcases h with e|rfl
    · simp [enabled,e]
    · simp only [enabled,show budget (heads (frame (Watch.surface x.tapes 0 l) 0))=false from rfl,
        Bool.and_false]
  simp only [Machine.next,machine,active,lift,Watch.active,Watch.run,Bool.false_eq_true,ite_false,e,
    Bool.false_and,Bool.toNat_false,Nat.add_zero]
  rfl

theorem finish_clean (x : Watch.Inner I Q) (n : ℕ) :
    (machine M accept restart).next w (clearing x n []) = finish x n := rfl

theorem stopped (x : Watch.Inner I Q) (n : ℕ) :
    (machine M accept none).stop (finish x n).control=true := rfl

theorem again (x : Watch.Inner I Q) (n : ℕ) (q : Q) (h : keep M accept x.control=false) :
    (machine M accept (some q)).next w (finish x n) = start {x with control:=q} n := by
  have no : (machine M accept (some q)).stop (finish x n).control=false := h
  rw [Machine.next,no,ite_eq_right (by decide)]
  rfl

end BitTape.BinaryWatch
#print axioms BitTape.BinaryWatch.again
