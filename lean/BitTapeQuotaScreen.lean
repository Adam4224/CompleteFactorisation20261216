module

public import BitTapeQuotaTrim

@[expose] public section

namespace BitTape.Quota
open BitTape.Compact (Stack bin setup)
open BitXHeap (Safe encode value verify)
open Panel (mid guessed guessed_iff yes checkLink check_guess)
open Arena (L)
set_option maxHeartbeats 1600000

noncomputable section

def screen := trim.draw.seq ((checkLink.subcall Verify.block).draw.seq
  (Draw.Block.choose yes (Block.clear .clock).draw (Block.clear .d).draw))

def screenCost (n k : ℕ) := 2*n+k+3+1+(Verify.price n+1+(n+2+2))

def answer (N : ℕ) (d : L) := guessed N (word N.size d)

theorem screen_exec (N : ℕ) (d : L) :
    screen.Exec (raw N d) (Compact.output N (answer N d)) [] (screenCost N.size d.length) := by
  let t := encode N.size N
  let x := word N.size d
  have e : t.length=x.length := by simp [t,x]
  have a := checkLink.subrun (Verify.exec t x e) (m:=mid N x [])
    (s:=mid N x [.bit (verify t x)]) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have b := (trim_exec N d).draw.seq (a.draw.seq (check_guess N x (length_word _ _)))
  rw [e,show x.length=N.size from length_word _ _] at b
  exact b

theorem safe {N d : ℕ} {x : L} (h : answer N x=some d) : Safe N d := by
  unfold answer guessed at h
  split at h
  next t => cases h; exact (guessed_iff N _ (length_word _ _)).mp t
  next => contradiction

theorem accept {N d : ℕ} (h : Safe N d) :
    answer N (bits (encode N.size d))=some d := by
  have w : word N.size (bits (encode N.size d))=encode N.size d := by
    simpa only [BitXHeap.encode_length] using exact_word (encode N.size d)
  have e := BitXHeap.value_encode (h.2.1.trans (Nat.lt_size_self _))
  have ok := (guessed_iff N (encode N.size d) (by simp)).mpr (by rw [e];exact h)
  simp only [answer,w,guessed,ok,ite_true,e]

end
end BitTape.Quota
#print axioms BitTape.Quota.screen_exec
