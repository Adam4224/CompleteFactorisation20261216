module

public import BitTapeOpeningStep

@[expose] public section

noncomputable section
namespace BitTape.Opening
open BitXCode (T num)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open BitYPre (reportedTree)
open BitPublicAttempt (Ready)
open MainInternalChildLoop (Outcome)
open TreeIO (width tape)
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 23000
variable {k N : ℕ} {w t u : List Bool}

variable [NeZero N] (r : Ready k N) {o : Outcome N (record k N)}

def current (r : Ready k N) (w : List Bool) :=
  let y := returned k N w ((reader r).read w)
  state w y.1 y.2

theorem advance (hit : (reader r).read (w++u)=some (o,[]))
    (short : ∀ v : List Bool, v <+: u → v.length < u.length →
      (reader r).read (w++v)=none)
    (lim : (w++u).length≤limit k N) :
    (lap.again .second).Exec (current r w) (stopped (w++u) o) u
      (u.length*(fee k N+9)+1) := by
  induction u generalizing w with
  | nil =>
    rw [List.append_nil] at hit ⊢
    rw [List.length_nil,Nat.zero_mul]
    unfold current
    rw [hit]
    exact Draw.Block.Travel.exit (P:=lap) (i:=.second)
      (s:=stopped w o) (n:=0) (Draw.Runs.refl _ _) rfl
  | cons b u ih =>
    have miss := short [] (by simp) (by simp)
    rw [List.append_nil] at miss
    have e : current r w=waiting k N w := by unfold current;rw [miss];rfl
    have h : w++(b::u)=(w++[b])++u := by simp
    rw [h] at hit lim ⊢
    rw [e]
    have pay := ih (w:=w++[b]) hit (by
      intro v hv lt
      obtain ⟨t,g⟩ := hv
      rw [List.append_assoc,List.singleton_append]
      exact short (b::v) ⟨t,by rw [List.cons_append,g]⟩ (by simpa using lt)) lim
    have one := step r b (w:=w) (by simp at lim ⊢;omega)
    have t := Draw.Runs.trans (Draw.Block.Exec.travel (P:=lap) (i:=Port.second)
      one (by nofun)) pay
    apply Draw.Runs.mono t
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem run (hit : (reader r).read u=some (o,[])) :
    process.Exec (waiting k N []) (stopped u o) u (work k N) := by
  have lim : u.length≤limit k N := Observe.limit (parses r) hit
  obtain ⟨v,e,_,short⟩ := Observe.trace hit
  rw [List.append_nil] at e
  subst v
  have g := advance r (w:=[]) (u:=u) hit short lim
  exact ((ask r (w:=[]) (Nat.zero_le _)).draw.seq g).mono
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ lim) _) _)

def finish := process.seq (link.subcall SmallDivisor.decode).draw
def cost (k N : ℕ) := work k N+1+(5*N.size+10)
def output (u : List Bool) (o : Outcome N (record k N)) :=
  setup (bin (SmallDivisor.out (divisor o))) (bits u.reverse) [] []

theorem exec (hit : (reader r).read u=some (o,[])) :
    finish.Exec (waiting k N []) (output u o) u (cost k N) := by
  have h := link.subrun (m:=stopped u o) (s:=output u o) (SmallDivisor.decode_exec (divisor o))
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;cases i <;> first | rfl | cases e)
  have x := (run r hit).seq h.draw
  rw [List.append_nil] at x
  exact x
end BitTape.Opening
#print axioms BitTape.Opening.exec
