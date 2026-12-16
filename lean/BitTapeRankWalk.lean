module

public import BitTapeRankStep
public import BitTapeModUpdate
public import Mathlib.Data.List.Destutter

@[expose] public section

/-! After a nonempty prefix, the counter stores the index of the
last distinct code. Each subsequent index is relative to that prefix. -/
namespace BitTape.Rank
open BitTape.Zero (bump bump_low)
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

variable {w p k n i : ℕ}
def feed (w : ℕ) (es : List Edge) := es.flatMap (fun e=>piece w e.1 e.2)
def ks (es : List Edge) := (es.map Prod.fst).destutter (· < ·)
def targets (w n : ℕ) (K : List ℕ) (es : List Edge) :=
  es.flatMap fun e => stream w (e.2,n+K.idxOf e.1)
def labels (w : ℕ) (K : List ℕ) := K.flatMap (label w)
def stage (w p n : ℕ) (es : List Edge) (d a : L) :=
  mem (feed w es) (key w p) (bin w n) [] d.reverse a.reverse
def per (w : ℕ) := 5*w+7

theorem feed_cons (w k i : ℕ) (es : List Edge) : feed w ((k,i)::es) =
    .mark::(bits (high k w)++(.sep::(bits (low i w)++(.last::feed w es)))) := by
  simp [feed,piece,ready,BitTape.stage,pack,digits,bits]

theorem high_eq (hk : k<2^w) (hp : p<2^w) : (high k w=high p w) ↔ k=p := by
  refine ⟨fun e=>?_,by rintro rfl;rfl⟩
  have h := congrArg (fun l : List Bool => BitXHeap.value l.reverse) e
  simpa only [high,List.reverse_reverse,Mod.Update.low_eq,BitXHeap.value_encode hk,
    BitXHeap.value_encode hp] using h

theorem nextRow (hk : k<2^w) (hp : p<2^w) (n i : ℕ) (es : List Edge) (d a : L) :
    let c := !(decide (k=p))
    Runs rule (.start true) (stage w p n ((k,i)::es) d a) (.start true)
      (stage w k (n+c.toNat) es (d++stream w (i,n+c.toNat)) (a++if c then label w k else []))
      (per w) := by
  let r := bits (low i w)++(.last::feed w es)
  have h : Runs rule (.start true) (stage w p n ((k,i)::es) d a)
      (.key true true) (mem (bits (high k w)++(.sep::r)) (key w p) (bin w n) [] d.reverse a.reverse) 1 :=
    by rw [stage,feed_cons];exact .one rfl (by intro j;cases j <;> rfl)
  have t := compare (high k w) (high p w) true r (bin w n) [] d.reverse a.reverse (by simp [high,low])
  simp only [Bool.true_and,high_eq hk hp,List.append_nil,show (high k w).length=w by simp [high,low]] at t
  have z := (h.trans t).trans (emit w k i n (feed w es) d.reverse a.reverse _ _)
  dsimp only
  rw [stage,stage,List.reverse_append,List.reverse_append]
  cases dec : decide (k=p) <;> simp only [dec,Bool.not_false,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false,List.reverse_nil] at z ⊢ <;>
    exact z.mono (by unfold per;omega)

theorem beginAt (w k i : ℕ) (es : List Edge) :
    Runs rule (.start false) (mem (feed w ((k,i)::es)) [] (bin w 0) [] [] []) (.start true)
      (stage w k 0 es (stream w (i,0)) (label w k)) (per w) := by
  let r := bits (low i w)++(.last::feed w es)
  have h : Runs rule (.start false) (mem (feed w ((k,i)::es)) [] (bin w 0) [] [] [])
      (.key false true) (mem (bits (high k w)++(.sep::r)) [] (bin w 0) [] [] []) 1 :=
    by rw [feed_cons];exact .one rfl (by intro j;cases j <;> rfl)
  have t := first (high k w) true r (bin w 0) [] [] []
  rw [List.append_nil,show (high k w).length=w by simp [high,low]] at t
  have z := (h.trans t).trans (emit w k i 0 (feed w es) [] [] true false)
  simp only [ite_true,List.append_nil,Bool.toNat_false,Nat.add_zero] at z
  exact z.mono (by unfold per;omega)

def more (p : ℕ) (es : List Edge) := (es.map Prod.fst).destutter' (· < ·) p

theorem head (p : ℕ) (es : List Edge) : ∃ K,more p es=p::K := by
  induction es generalizing p with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    unfold more
    rw [List.map_cons,List.destutter'_cons]
    split
    · exact ⟨_,rfl⟩
    · exact ih p

theorem shift (w p n : ℕ) (es : List Edge) (K : List ℕ) (up : ∀ e ∈ es,p<e.1) :
    targets w n (p::K) es = targets w (n+1) K es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have neq := (up e List.mem_cons_self).ne
    change stream w (e.2,n+(p::K).idxOf e.1) ++ targets w n (p::K) es =
      stream w (e.2,n+1+K.idxOf e.1) ++ targets w (n+1) K es
    rw [ih (fun t h=>up t (List.mem_cons_of_mem _ h))]
    simp [neq,add_assoc,add_comm 1]

theorem walk (es : List Edge) (hw : ∀ e∈es,e.1<2^w) (hp : p<2^w)
    (sort : es.Pairwise (fun a b => a.1≤b.1)) (lo : ∀ e ∈ es, p ≤ e.1)
    (n : ℕ) (d a : L) :
    ∃ q, Runs rule (.start true) (stage w p n es d a) (.start true)
      (stage w q (n+(more p es).tail.length) []
        (d++targets w n (more p es) es) (a++labels w (more p es).tail))
      (es.length*per w) := by
  induction es generalizing n d a p with
  | nil => exact ⟨p,by simp [more,targets,labels];exact Runs.refl _ _⟩
  | cons e es ih =>
    obtain ⟨k,i⟩ := e
    have hk : k<2^w := hw _ List.mem_cons_self
    have hp' : p≤k := lo _ List.mem_cons_self
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sort
    have next := ih (fun e he=>hw e (List.mem_cons_of_mem _ he)) hk rest first
    have t := nextRow hk hp n i es d a
    have eq : more p ((k,i)::es) = if p<k then p::more k es else more p es := by
      simp [more,List.destutter'_cons]
    obtain ⟨K,hK⟩ := head k es
    rw [eq,List.length_cons,Nat.succ_mul,Nat.add_comm (es.length*per w)]
    rcases hp'.eq_or_lt with rfl|lt
    · simp only [decide_true,Bool.not_true,Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,
        ite_false,List.append_nil] at t
      obtain ⟨q,h⟩ := next n (d++stream w (i,n)) a
      refine ⟨q,?_⟩
      rw [ite_eq_right (by omega)]
      have z := t.trans h
      simpa [hK,targets] using z
    · simp only [decide_eq_false lt.ne',Bool.not_false,Bool.toNat_true,ite_true] at t
      obtain ⟨q,h⟩ := next (n+1) (d++stream w (i,n+1)) (a++label w k)
      refine ⟨q,?_⟩
      rw [ite_eq_left lt,shift _ _ _ _ _ (by
        intro e he
        rcases List.mem_cons.mp he with rfl|g
        · exact lt
        · exact lt.trans_le (first e g))]
      have z := t.trans h
      simpa [hK,targets,labels,add_assoc,add_comm 1] using z

end BitTape.Rank
#print axioms BitTape.Rank.walk
