module

public import BitTapeRankOrder
public import BitTapeRankScan
public import BitTapeRankReset
public import BitTapeSparseLayout
public import BitTapeSweep

@[expose] public section

/-! Sort on code, replace a code by its dense index, sort on row and
restore the low-first format. The new label dictionary remains available. -/
namespace BitTape.Rank
open BitTape.Zero (bump bump_low)
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

variable {w : ℕ} {es : List Edge}

def route : Link StableRadix.Stack Port where
  toSlot | .src => some .src | _=>none
  fromSlot | .src => some .src | _=>none
  forward := by intro i j e;cases i <;> cases e;rfl
  backward := by intro j i e;cases j <;> cases e;rfl

def sort := route.call StableRadix.rule .start .done StableRadix.stopped
def reset := route.call Reset.code .start .done Reset.stopped
def scan := (Sweep.identity Port).call rule (.start false) .done stopped
def prepare := sort.seq scan
def assign := (prepare.seq sort).seq reset

def encoded (w : ℕ) (es : List Edge) := input w (Sparse.payloads (fun i=>low i w) es)
def sortFee (w n : ℕ) := w*(3*(n*(w+w+3))+3)+1
def resetFee (w n : ℕ) := 2*(n*(w+w+3))+n*(w+2)+2
def assignFee (w n : ℕ) := sortFee w n+1+scanPrice w n+1+sortFee w n+1+resetFee w n

theorem encoded_len (w : ℕ) (es : List Edge) : (encoded w es).length=es.length*(w+w+3) :=
  Sparse.edge_length 0 w es

theorem sortedExec (w : ℕ) (es : List Edge) (a c : L) :
    sort.Exec (setup (encoded w es) a c) (setup (feed w (radix w es)) a c) (sortFee w es.length) := by
  have r := StableRadix.runs_sharp w (Sparse.payloads (fun i=>low i w) es)
  rw [←Sparse.payloads_radix,show (input w (Sparse.payloads (fun i=>low i w) es)).length=_ from encoded_len w es] at r
  apply route.invoke StableRadix.stopped r
  · intro i;cases i <;> rfl
  · intro i;cases i <;> try rfl
    change output w (Sparse.payloads (fun i=>low i w) (radix w es))=feed w (radix w es)
    simp [feed,output,BitTape.block,piece,ready,Sparse.payloads,List.flatMap_map,Function.comp_def]
  · intro i h;cases i <;> first | rfl | cases h

theorem resetExec (w : ℕ) (es : List Edge) (a c : L) :
    reset.Exec (setup (feed w es) a c) (setup (encoded w es) a c) (resetFee w es.length) := by
  have r := Reset.run w (Sparse.payloads (fun i=>low i w) es)
  rw [show (input w (Sparse.payloads (fun i=>low i w) es)).length=_ from encoded_len w es,
    Sparse.length_payloads] at r
  apply route.invoke Reset.stopped r
  · intro i;cases i <;> try rfl
    change output w (Sparse.payloads (fun i=>low i w) es)=feed w es
    simp [feed,output,BitTape.block,piece,ready,Sparse.payloads,List.flatMap_map,Function.comp_def]
  · intro i;cases i <;> rfl
  · intro i h;cases i <;> first | rfl | cases h

theorem prepared (f : Fit w es) (s : es.length<2^w) :
    prepare.Exec (setup (encoded w (es.map Prod.swap)) [] (zeros w))
      (setup (encoded w ((byCode w es).map (tag (order es)))) (labels w (order es))
        (Compact.bin (order es).length)) (sortFee w es.length+1+scanPrice w es.length) := by
  have l : (byCode w es).length=es.length := by simp [byCode]
  have z := scanned (es:=byCode w es) (fun e he=>(fit_sort f e he).1) (l.trans_lt s) (sorted f)
  have h : targets w 0 (order es) (byCode w es) = encoded w ((byCode w es).map (tag (order es))) := by
    simp [encoded,targets,tag,stream,incoming,input,BitTape.block,Sparse.payloads,
      List.flatMap_map,Function.comp_def]
  rw [ordered_keys f,l,h] at z
  have t := sortedExec w (es.map Prod.swap) [] (zeros w)
  rw [List.length_map] at t
  exact t.seq ((Sweep.identity Port).invoke stopped z (fun _=>rfl) (fun _=>rfl)
    (by intro i h;cases h))

theorem assigned (f : Fit w es) (s : es.length<2^w) (h : Ordered es) :
    assign.Exec (setup (encoded w (es.map Prod.swap)) [] (zeros w))
      (setup (encoded w (withRank es)) (labels w (order es)) (Compact.bin (order es).length))
      (assignFee w es.length) := by
  have a := (prepared f s).seq (sortedExec w _ _ _)
  rw [restored f h,List.length_map,show (byCode w es).length=es.length by simp [byCode]] at a
  have b := a.seq (resetExec w _ _ _)
  rw [show (withRank es).length=es.length from List.length_map _] at b
  exact b

end BitTape.Rank
#print axioms BitTape.Rank.assigned
