module

public import BitTapeRankWalk
public import BitTapeRankFinish
public import BitTapeCompact

@[expose] public section

/-! The auxiliary tape records the sorted distinct keys including
the first one. The main tape contains row, rank pairs. -/
namespace BitTape.Rank
open BitTape.Zero (bump bump_low)
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

variable {w : ℕ} {es : List Edge}

theorem spec (w : ℕ) (x y : ℕ) : stream w (x,y)=
    bits (low x w)++(.mark::.sep::(bits (low y w)++[Cell.last])) := by
  simp [stream,incoming,BitTape.stage,high,pack,bits,low,digits]

theorem outlen (es : List Edge) (w n : ℕ) (K : List ℕ) :
    (targets w n K es).length=es.length*(w+w+3) := by
  induction es with
  | nil => simp [targets]
  | cons e es ih =>
    unfold targets at *
    rw [List.flatMap_cons,List.length_append,spec,List.length_cons,Nat.succ_mul es.length,ih]
    simp [low,add_comm,add_assoc,add_left_comm]

theorem lablen (w : ℕ) (K : List ℕ) : (labels w K).length=K.length*(w+1) := by
  induction K with
  | nil => simp [labels]
  | cons e K ih =>
    unfold labels at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul K.length,ih]
    simp [label,low,add_comm,add_assoc]

theorem ks_le (es : List Edge) : (ks es).length ≤ es.length :=
  (List.destutter_sublist _ _).length_le.trans_eq (List.length_map _)

def scanPrice (w n : ℕ) := n*per w+(3*w+w+n*(w+w+3)+n*(w+1)+7)
def setup (s a c : L) := mem s a c [] [] []
def zeros (w : ℕ) := List.replicate w (Cell.bit false)

theorem scanned (hw : ∀ e ∈ es,e.1<2^w) (sz : es.length<2^w)
    (sort : es.Pairwise (fun a b => a.1≤b.1)) :
    Runs rule (.start false) (setup (feed w es) [] (zeros w)) .done
      (setup (targets w 0 (ks es) es) (labels w (ks es)) (Compact.bin (ks es).length))
      (scanPrice w es.length) := by
  have eq : zeros w = bin w 0 := by simp [bin,Zero.low_zero,zeros,bits]
  rw [eq]
  have le := ks_le es
  cases es with
  | nil =>
    have h := ended [] [] [] w 0 false (by simp)
    exact h.mono (by simp [scanPrice])
  | cons e es =>
    obtain ⟨k,i⟩ := e
    have q : ks ((k,i)::es)=more k es := rfl
    obtain ⟨K,hK⟩ := head k es
    have fit : (more k es).tail.length+true.toNat<2^w := by
      rw [q,hK,List.length_cons] at le
      rw [hK,List.tail_cons]
      exact le.trans_lt sz
    obtain ⟨prev,h⟩ := walk es (fun e he=>hw e (List.mem_cons_of_mem _ he))
      (hw _ List.mem_cons_self) (List.pairwise_cons.mp sort).2
      (List.pairwise_cons.mp sort).1 0 (stream w (i,0)) (label w k)
    have z := (beginAt w k i es).trans h
    have out : targets w 0 (ks ((k,i)::es)) ((k,i)::es) =
        stream w (i,0)++targets w 0 (more k es) es := by simp [q,hK,targets]
    have labs : labels w (ks ((k,i)::es)) =
        label w k++labels w (more k es).tail := by simp [q,hK,labels]
    rw [←out,←labs,Nat.zero_add] at z
    have f := ended (key w prev) (targets w 0 (ks ((k,i)::es)) ((k,i)::es))
      (labels w (ks ((k,i)::es))) _ _ _ fit
    rw [show (more k es).tail.length+true.toNat=(ks ((k,i)::es)).length by
      rw [q,hK];rfl] at f
    apply (z.trans f).mono
    have len := Nat.mul_le_mul_right (w+1) le
    rw [scanPrice,List.length_cons,Nat.succ_mul es.length,outlen,lablen]
    simp only [List.length_cons] at len ⊢
    rw [show (key w prev).length=w by simp [key,high,low]]
    omega

end BitTape.Rank
#print axioms BitTape.Rank.scanned
