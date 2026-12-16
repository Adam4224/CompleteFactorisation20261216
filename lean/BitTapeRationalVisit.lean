module

public import BitTapeRationalRound

@[expose] public section

namespace BitTape.Rational
open BitTape.Reduce (L header row row_form output_eq)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code grouped)
open FifthSignedSourceWord (RationalKey)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 11000
variable {N w d : ℕ} {a : Entry} {xs : List Entry}

namespace Round
open MainInternalChildLoop (Outcome)
open Branch (choose choose_yes choose_no)
open LiteralPublicRationalEval (power)
set_option maxHeartbeats 800000

def visitPrice (n d u : ℕ) := Guard.price n + Signed.price n d u + 2*n+d+35

variable {P : Block Signed.Port} {u : ℕ} (s : L) (z x : ZMod N)

theorem odd_exec (P : Block Signed.Port) (d u : ℕ) (oddZ : a.2%2 ≠ 0) :
    (visit P).Exec (raw s z x d a) (result (N:=N) .failed) (visitPrice N.size d u+s.length) := by
  unfold raw
  rw [decide_eq_true oddZ]
  refine (choose_yes (cond:=odd) rfl (P:=abort) (D:=even P)
      (m:=loaded s z x d a [.bit true] []) (s:=result (N:=N) .failed)
      (abort_exec (s:=s) (z:=num N.size z.val) (m:=num N.size N) (b:=num N.size x.val)
        (e:=num (d-1) (a.2.natAbs/2)) (n:=[.bit (negative a.1)]) (f:=[.bit true])
        (t:=[.bit (decide (0<a.2.natAbs/2))]) (g:=[]))).mono ?_
  simp only [num_length,List.length_singleton,visitPrice];omega

theorem even_exec {out : Store Port Cell} {n : ℕ} (evenZ : a.2%2=0)
    (h : (choose active (guardUnit P) drain).Exec (loaded s z x d a [] []) out n) :
    (visit P).Exec (raw s z x d a) out (n+6) := by
  have c : clearParity.Exec (raw s z x d a) (loaded s z x d a [] []) (1+2) :=
    Block.clear_exec _ (a:=[.bit (decide (a.2%2≠0))]) rfl rfl
      (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  refine (choose_no (cond:=odd) (P:=abort) ?_ (c.seq h)).mono (by omega)
  simp [odd,peek,raw,loaded,bank,evenZ]

theorem zero_exec (P : Block Signed.Port) (d u : ℕ) (zero : a.2=0) :
    (visit P).Exec (raw s z x d a) (frame s z) (visitPrice N.size d u) := by
  have h : drain.Exec (loaded s z x d a [] []) (frame s z) (N.size+d+13) := by
    refine (drain_exec (s:=s) (z:=num N.size z.val) (m:=num N.size N) (b:=num N.size x.val)
        (e:=num (d-1) (a.2.natAbs/2)) (n:=[.bit (negative a.1)]) (f:=[])
        (t:=[.bit (decide (0<a.2.natAbs/2))]) (g:=[])).mono ?_
    simp only [num_length,List.length_singleton];omega
  refine (even_exec s z x (P:=P) (by omega) (choose_no ?_ h)).mono ?_
  · simp [active,peek,loaded,bank,zero]
  · unfold visitPrice;omega

theorem reached {out : Store Port Cell} {n : ℕ} (big : 1<N) [NeZero N]
    (evenZ : a.2%2=0) (nz : a.2 ≠ 0)
    (h : (choose success (applyPower P) abort).Exec
      (loaded s z x d a (Classify.failure (decide (x.val=0)))
        (Classify.divisor N.size x.val (x.val.gcd N))) out n) :
    (visit P).Exec (raw s z x d a) out (Guard.price N.size+1+n+8) := by
  have t := (test_exec big z x d a s).seq h
  refine (even_exec s z x (P:=P) evenZ (choose_yes ?_ t)).mono (by omega)
  simp [active,peek,loaded,bank,show 0<a.2.natAbs/2 by omega]

theorem nonunit_exec (P : Block Signed.Port) (d u : ℕ) (big : 1<N) [NeZero N]
    (evenZ : a.2%2=0) (nz : a.2 ≠ 0) (bad : x.val.gcd N ≠ 1) :
    (visit P).Exec (raw s z x d a) (setup [] [] (num N.size N)
      (Classify.failure (decide (x.val=0))) (Classify.divisor N.size x.val (x.val.gcd N)))
      (visitPrice N.size d u+s.length) := by
  let f := Classify.failure (decide (x.val=0))
  let g := Classify.divisor N.size x.val (x.val.gcd N)
  have h : abort.Exec (loaded s z x d a f g)
      (setup [] [] (num N.size N) f g) (2*N.size+d+19+s.length) := by
    refine (abort_exec (s:=s) (z:=num N.size z.val) (m:=num N.size N) (b:=num N.size x.val)
        (e:=num (d-1) (a.2.natAbs/2)) (n:=[.bit (negative a.1)]) (f:=f)
        (t:=[.bit (decide (0<a.2.natAbs/2))]) (g:=g)).mono ?_
    simp only [num_length,List.length_singleton];omega
  refine (reached s z x (P:=P) big evenZ nz (choose_no ?_ h)).mono ?_
  · by_cases zero : x.val=0
    · simp [success,peek,loaded,bank,Classify.failure,zero]
    have ne : num N.size (x.val.gcd N) ≠ [] := by
      intro empty
      have eq := congrArg List.length empty
      rw [num_length,List.length_nil] at eq
      have h := Nat.lt_size_self N
      rw [eq,pow_zero] at h
      omega
    cases e : num N.size (x.val.gcd N) with
    | nil => contradiction
    | cons c l => simp [success,peek,loaded,bank,Classify.divisor,zero,bad,e]
  · unfold visitPrice;omega

theorem unit_exec [NeZero N] (inv : Signed.Inverts P N u) (big : 1<N)
    (evenZ : a.2%2=0) (nz : a.2≠0) (unit : x.val.gcd N=1)
    (ok : Proper a) (fit : a.2.natAbs<2^d) :
    (visit P).Exec (raw s z x d a) (frame s (z * power x (a.2/2))) (visitPrice N.size d u) := by
  let y := z * power x (a.2/2)
  let flag : L := [.bit (decide (0<a.2.natAbs/2))]
  let mid := bank s (num N.size y.val) (num N.size N) [] [] [] [] flag []
  have q : (powerLink.subcall (Signed.program P)).Exec (loaded s z x d a [] []) mid
      (Signed.price N.size d u) :=
    powerLink.subrun (Signed.exec inv z x unit ok evenZ fit)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have c : (Block.clear Port.active).Exec mid (frame s y) (1+2) :=
    Block.clear_exec _ (a:=flag) rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have nonzero : x.val ≠ 0 := by
    intro h
    rw [h,Nat.gcd_zero_left] at unit
    omega
  refine (reached s z x (P:=P) big evenZ nz (n:=Signed.price N.size d u+1+(1+2)+2) ?_).mono ?_
  · simp only [Classify.failure,Classify.divisor,nonzero,unit,decide_false,Bool.false_eq_true,
      ite_false,or_true,ite_true]
    exact choose_yes rfl (q.seq c)
  · unfold visitPrice;omega

end Round
end BitTape.Rational
#print axioms BitTape.Rational.Round.unit_exec
#print axioms BitTape.Rational.Round.nonunit_exec
