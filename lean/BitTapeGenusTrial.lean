module

public import BitTapeGenusInput
public import BitYPreTrialPrice

@[expose] public section

noncomputable section
namespace BitTape.Genus
open BitXCode (T num succCode sizeCode)
open BitYCost (Call Within)
open BitYPre
open TreeIO (frame width)
open BitCantorDenseSetup (setup Prepared)
open BitCantorDenseTrial (reported)
open GuardedCantorArithmetic (Result)
open GenusTwoCompositeDraw (Bits fromBits inRange)
open SmallFactorStreamedTrials (tuple digitInput)
open scoped Classical
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
variable {n z : ℕ}

open BitYFeasible (Small)
open BitYArithmetic (size_add)

def introRoom (n z : ℕ) :=
  100*(n.size+(z+1).size+z.size+1)+entryPrice n z

def unit (n z : ℕ) :=
  TreeIO.fee entry (introRoom n z) + TreeIO.fee code (room n (z+1)) + 1

def trial := (TreeIO.body entry).seq program

theorem run (pos : 0<n) (big : 1<n) {b : Bits n} {w t : List Bool}
    (h : tuple (digitInput n.size) 8 w=some (b,t)) (len : w.length=8*n.size) (z : ℕ) :
    trial.Exec (TreeIO.state (input n z w) true) (TreeIO.state (answer pos big z b) false)
      ((z+2)*unit n z) := by
  obtain ⟨a,e⟩ := finish pos big b z
  have c := prepare (z:=z) big h
  unfold resultCode at c
  have p := TreeIO.one c
  have roomOK : width (input n z w)+width (start z b).1+entryPrice n z ≤ introRoom n z := by
    rw [input,TreeIO.pair_width,TreeIO.pair_width]
    have := width_bits w
    have := width_num n
    have := width_num z
    unfold introRoom
    omega
  have lim := (TreeIO.each entry).choose_spec (input n z w) (start z b).1 (start z b).2 (entryPrice n z)
  have up := lim.trans (Nat.pow_le_pow_left (Nat.add_le_add_right roomOK 2) _)
  apply (p.seq e).mono
  unfold ticks unit TreeIO.fee
  rw [Nat.mul_add,Nat.mul_add,show z+1+1=z+2 by omega]
  have := Nat.le_mul_of_pos_left ((introRoom n z+2)^(TreeIO.each entry).choose) (show 0<z+2 by omega)
  omega

theorem polynomial {S : Type} {u n z : S → ℕ} (hn : Small u (fun s => (n s).size))
    (hz : Small u (fun s => (z s).size)) : Small u (fun s => unit (n s) (z s)) := by
  have hq : Small u (fun s => (z s+1).size) := (hz.add (.const 2)).mono (fun s => by
    have h := size_add (z s) 1
    rw [Nat.size_one] at h
    omega)
  have st : Small u (fun s => startCost (n s) (z s)) :=
    (((((hn.add (.const 2)).pow (BitYSeed.exp setup_fast)).add (report_small_fee hn)).add
      ((Small.const 15).mul hz)).add ((Small.const 310).mul hn)).add (.const 900)
  have hs : Small u (fun s => (n s).size.size) := hn.mono fun _ => Nat.size_le.mpr (Nat.lt_two_pow_self (n:=_))
  have d : Small u (fun s => digitPrice (n s).size) :=
    (((hn.mul (((Small.const 15).mul hs).add (.const 50))).add (.const 11)).add
      ((Small.const 30).mul hn)).add (.const 60)
  have tp : Small u (fun s => tuplePrice (n s).size 8) :=
    ((Small.const 8).mul ((d.add (.const (15*(8:ℕ).size))).add (.const 85))).add (.const 14)
  have ep := ((tp.add ((Small.const 38).mul hn)).add st).add (.const 80)
  have i := ((Small.const 100).mul (((hn.add hq).add hz).add (.const 1))).add ep
  have p : Small u (fun s => price (n s) (z s+1)) :=
    (((stage_small_fee hn hq).add (report_small_fee hn)).add ((Small.const 40).mul hq)).add (.const 300)
  have r := ((Small.const 120).mul ((hn.add hq).add (.const 1))).add p
  exact (((i.add (.const 2)).pow (TreeIO.each entry).choose).add
    ((r.add (.const 2)).pow (TreeIO.each code).choose)).add (.const 1)

end BitTape.Genus
#print axioms BitTape.Genus.run
#print axioms BitTape.Genus.polynomial
