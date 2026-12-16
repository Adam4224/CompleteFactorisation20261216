module

public import BitTapeLookupValue
public import BitTapeLookupPorts

@[expose] public section

/-! The two radix sorts and ordered merge form one finite controller.
Missing keys leave no output record, so their ticket gaps survive. -/
namespace BitTape.Lookup
open SparseSequentialJoin (Ordered attach merge)

def sortRequests (w q : ℕ) := w*(3*(q*(2*w+3))+3)+1
def sortReplies (w b q : ℕ) := w*(3*(q*(w+b+3))+3)+1

def price (w b q n : ℕ) :=
  sortRequests w q + (q+n+1)*(10*(w+b)+30) + sortReplies w b q + q*(2*w+3)+5

theorem requests_length (w : ℕ) (es : List Request) : (requests w es).length = es.length*(2*w+3) := by
  simpa only [requests,input,Nat.add_zero,two_mul] using Sparse.edge_length 0 w es

theorem support_length (w : ℕ) (es : List Request) :
    (Merge.support w es).length = es.length*(2*w+3) := by
  simpa only [Merge.support,output,Sparse.payloads,Nat.zero_add,two_mul] using Sparse.edge_length w 0 es

private theorem reply_length {w b : ℕ} {xs : List Row} (fit : TableFit w b xs) :
    (input w xs).length ≤ xs.length*(w+b+3) := by
  induction xs with
  | nil => simp [input,block]
  | cons x xs ih =>
    rw [Merge.in_cons,List.length_append,incoming,length_stage,List.length_cons,Nat.add_mul,one_mul]
    have head := (fit x List.mem_cons_self).2
    have tail := ih (fun y hy => fit y (List.mem_cons_of_mem _ hy))
    omega

private theorem sort_run (w : ℕ) (es : List Request) (table : List Cell) :
    Runs (requestPort.wire StableRadix.rule) .start (store (requests w es) table [])
      .done (store (Merge.support w (radix w es)) table []) (sortRequests w es.length) := by
  have work := (StableRadix.runs_sharp w (Sparse.payloads (fun t => low t w) es)).wire requestPort (store [] table [])
  simp only [request_store,←Sparse.payloads_radix] at work
  change Runs _ _ (store (requests w es) table []) _
    (store (Merge.support w (radix w es)) table []) (w*(3*(requests w es).length+3)+1) at work
  rw [requests_length] at work
  exact work

theorem runs {w b : ℕ} {es : List Request} {xs : List Row}
    (req : RequestFit w es) (table : TableFit w b xs) (order : Ordered xs) (tickets : Tickets es) :
    Runs rule start (store (requests w es) (output w xs) [])
      done (store [] (output w xs) (output w (attach es xs))) (price w b es.length xs.length) := by
  let e := Merge.support w (radix w es)
  let t := output w xs
  let answer := output w (attach es xs)
  have first := sort_run w es t
  have found := Merge.run (fun p hp => (req p ((radix_perm w es).subset hp)).1) table
  change Runs Merge.rule .start (store e t []) .done (store e t (input w (matched w es xs)))
    (((radix w es).length+xs.length+1)*(10*(w+b)+30)) at found
  rw [length_radix] at found
  have ans := StableRadix.runs_sharp w (matched w es xs)
  rw [restored req table order tickets] at ans
  have replySize : (input w (matched w es xs)).length ≤ es.length*(w+b+3) :=
    (reply_length (matched_fit req table order)).trans
      (Nat.mul_le_mul_right _ (matched_length req order))
  have priceBound : w*(3*(input w (matched w es xs)).length+3)+1 ≤ sortReplies w b es.length := by
    unfold sortReplies
    gcongr
  have sorted := (ans.mono priceBound).wire answerPort (store e t [])
  simp only [answer_store] at sorted
  have clear := (Erase.run e []).wire erasePort (store [] t answer)
  simp only [erase_store,List.length_nil,Nat.add_zero] at clear
  have wiped : e.length = es.length*(2*w+3) := by simp only [e,support_length,length_radix]
  rw [wiped] at clear
  have last := sorted.follow (answerPort.stopped StableRadix.stopped) clear
  have all := first.follow (requestPort.stopped StableRadix.stopped) (found.follow Merge.stopped last)
  exact all.mono (by unfold price; omega)

theorem halts {w b : ℕ} {es : List Request} {xs : List Row}
    (req : RequestFit w es) (table : TableFit w b xs) (order : Ordered xs) (tickets : Tickets es)
    (p : ℕ) (stream : Stream) :
    (compile rule done).Halts stream (enter start (store (requests w es) (output w xs) []) p)
      (enter done (store [] (output w xs) (output w (attach es xs))) p)
      (2*price w b es.length xs.length) :=
  (runs req table order tickets).halts stopped p stream

end BitTape.Lookup
#print axioms BitTape.Lookup.runs
#print axioms BitTape.Lookup.halts
