module

public import LatePrivatePhysicalTranscript

@[expose] public section

/-! Astra 6.2. A reached private entry is reduced once. Its public
screen reply is computed once and supplies both retention and
continuation. The shared norm is taken from the first actual draw. -/
namespace PrivateSinglePass
open PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver
open MainPrivateStoppedDriver (keep)
open KalaiAdaptiveTranscript
variable {N : ℕ} {RowData CoinState : Type*}
abbrev Reply (N : ℕ) (R : Type*) := ℕ → Counts → ℕ → SlotReply N R
def body (draw : CoinState → Option PairCode × CoinState)
    (screen : Reply N RowData) (caps : Caps) (I : PairCode) :
    ℕ → ℕ → Counts → CoinState → Outcome N RowData (Halt N) × CoinState
  | left,b,used,s =>
    if caps.rows≤used.rows then (.returned [] [] .rows [],s) else
    match left with
    | 0 => (.returned [] [] (.exhaustion .raw) [],s)
    | t+1 =>
      let packet := draw s
      match packet.1 with
      | none => (.exhausted [b],packet.2)
      | some T =>
        match step N I T with
        | .factor d => (.factor d [b],packet.2)
        | .accepted row =>
          let reply := screen b used row.endpoint.a
          let tail : Outcome N RowData (Halt N) × CoinState :=
            match reply with
            | .discarded c => body draw screen caps I t (b+1) c packet.2
            | .retained c _ => body draw screen caps I t (b+1) c packet.2
            | .halted r => (.returned [] [] r [],packet.2)
          (prepend b (fun _=>keep reply) row tail.1,tail.2)

def execute (draw : CoinState → Option PairCode × CoinState)
    (screen : Reply N RowData) (caps : Caps) (raw : ℕ) (s : CoinState) :
    Outcome N RowData (Halt N) × CoinState :=
  let p:=draw s
  match p.1 with
  | none=>(.exhausted [],p.2)
  | some I=>match guard N I.a with
    | some d=>(.factor d [],p.2)
    | none=>body draw screen caps I raw 0 zeroCounts p.2

open LateAddressedSlots LateNumericPrivateDriver
open PrivateWordProduct (Records)
open RamifiedTranslation
variable {u v k raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : Caps)

private theorem saved (b : ℕ) (row : Row N) (f : ℕ→Option RowData) (out : Outcome N RowData (Halt N)) :
    prepend b (fun _=>f row.endpoint.a) row out=prepend b f row out := by
  cases out <;> rfl

theorem body_exact (draw : CoinState → Option PairCode × CoinState) (I : PairCode)
    (n b : ℕ) (used : Counts) (s : CoinState) :
    body draw (attemptNat X book caps) caps I n b used s =
      continueRun draw I (numericBody X book caps n b used) b s := by
  induction n generalizing b used s with
  | zero =>
    by_cases done_ : caps.rows≤used.rows <;> simp [body,numericBody,done_,continueRun]
  | succ n ih =>
    by_cases done_ : caps.rows≤used.rows
    · simp [body,numericBody,done_,continueRun]
    · rw [body,if_neg done_,numericBody,if_neg done_,continueRun]
      dsimp only
      cases (draw s).1 with
      | none => rfl
      | some T =>
        dsimp only
        cases step (u*v) I T with
        | factor d => rfl
        | accepted row =>
          dsimp only
          have join (o : Outcome (u*v) Records (Halt (u*v))) := saved b row (fun a=>keep (attemptNat X book caps b used a)) o
          cases re : attemptNat X book caps b used row.endpoint.a with
          | discarded c =>
            dsimp only
            rw [ih]
            exact Prod.ext (by simpa only [re] using join _) rfl
          | retained c data =>
            dsimp only
            rw [ih]
            exact Prod.ext (by simpa only [re] using join _) rfl
          | halted r => exact Prod.ext (by simpa only [re] using! join (.returned [] [] r [])) rfl

theorem agrees (draw : CoinState → Option PairCode × CoinState) (s : CoinState) (I : PairCode)
    (start : (draw s).1=some I) :
    execute draw (attemptNat X book caps) caps raw s=
      PrivateChronologicalLinear.execute draw (numeric X book caps I.a) s := by
  unfold execute PrivateChronologicalLinear.execute
  dsimp only
  rw [start]
  dsimp only
  cases g : guard (u*v) I.a with
  | some d => rfl
  | none =>
    have hu := guard_succeeds.mp g
    have cop := (ZMod.isUnit_iff_coprime I.a (u*v)).mp hu
    rw [numeric,if_pos cop]
    exact body_exact X book caps draw I raw 0 zeroCounts _

end PrivateSinglePass
set_option linter.hashCommand false in
#print axioms PrivateSinglePass.agrees
