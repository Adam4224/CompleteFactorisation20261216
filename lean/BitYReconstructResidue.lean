module

public import BitYReconstructQuotient
public import BitYScalarArithmetic

@[expose] public section

/-! Public reconstruction uses a fixed positive modulus. The signed
cast can have a long coefficient, so it is charged in that coefficient's
width separately from the bounded modular operations. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre BitYFeasible
open BitPublicLiftClock (divideTicks)
open BitPublicModularClock (unitTicks inverseRun natPowerRun)
open BitPublicOrderClock (width)

set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

def residueInt (N X : T) := zmodIntCastBody N X
def plusMod (N X Y : T) : T := .app (.app (.app zmodAddCode N) X) Y
def timesMod (N X Y : T) : T := .app (.app (.app zmodMulCode N) X) Y

theorem residue_int {N X ρ : T} {n A i j : ℕ} {a : ℤ} (pos : 0<n)
    (nm : Within N ρ (num n) i) (x : Within X ρ (integer a) j) :
    Within (residueInt N X) ρ (residue n (a:ZMod n)) (i+i+j+20*divideTicks A a (n:ℤ)+4) := by
  have wrapped : Within (.mk (.literal (.bit false)) N) ρ (integer (n:ℤ)) (1+i+1) := Within.mk Within.literal nm
  letI : NeZero n := ⟨pos.ne'⟩
  have actual := mod_int x wrapped
  rw [←ZMod.val_intCast] at actual
  have rhs : Within (.snd (modInt X (.mk (.literal (.bit false)) N))) ρ (num (a:ZMod n).val)
      (j+(1+i+1)+BitYArithmetic.intDivCost a.natAbs.size (n:ℤ).natAbs.size+1) :=
    Within.right actual
  have work := Within.positive (a:=X) nm pos rhs
  have cap := int_div_fee A a (n:ℤ)
  exact within_value (work.mono (by omega)) (zmodIntCast_body nm.value x.value)

def unitDebit (M N : T) : T :=
  let w := suc (sz N)
  times (times (natural 32) (suc M)) (times w w)

theorem unit_width (A n : ℕ) : n.size+1≤unitTicks A n := by
  let w := n.size+1
  change w≤32*(A+1)*w^2
  rw [pow_two]
  exact (Nat.le_mul_of_pos_right w (by unfold w; omega)).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem unit_debit {M N ρ : T} {A B n i j : ℕ}
    (m : Within M ρ (num A) i) (nm : Within N ρ (num n) j)
    (fit : (unitTicks A n).size≤B) :
    Within (unitDebit M N) ρ (num (unitTicks A n)) (i+j+j+76*n.size+feeBook B) := by
  let w := n.size+1
  let base := 32*(A+1)
  have pos : 0<w := by unfold w; omega
  have aw : w≤unitTicks A n := unit_width A n
  have base' : base≤unitTicks A n := Nat.le_mul_of_pos_right _ (pow_pos pos 2)
  have asq : w*w≤unitTicks A n := by
    change w*w≤base*w^2
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (by unfold base; positivity)
  have size {x : ℕ} (h : x≤unitTicks A n) : x.size≤B := (Nat.size_le_size h).trans fit
  have pa : A+1≤base := Nat.le_mul_of_pos_left _ (by decide)
  have p32 : 32≤base := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ A)
  have hx := times_small (Within.literal (y:=num 32))
    (suc_small m (size ((Nat.le_succ _).trans (pa.trans base')))) (size (p32.trans base')) (size (pa.trans base'))
  have hy := suc_small (size_apply nm) (size ((Nat.le_succ _).trans aw))
  have sq := times_small hy hy (size aw) (size aw)
  have all := times_small hx sq (size base') (size asq)
  unfold unitTicks
  rw [pow_two]
  exact all.mono (by unfold feeBook; nlinarith)

variable {S : Type} {env : S → T} {w n A : S → ℕ}

theorem residue_int_fast {a : S → ℤ} (pos : ∀ s,0<n s) (N : Num env w n)
    (large : Small w (fun s=>(a s).natAbs.size)) (X : Fast env w (fun s=>integer (a s))) :
    Fast env w (fun s=>residue (n s) (a s:ZMod (n s))) := by
  obtain ⟨p,_,hp,ep⟩ := N.fast
  obtain ⟨x,_,hx,ex⟩ := X
  let widths := (large.add N.width).add (.const 3)
  let fee := ((Small.const 320).mul (widths.pow 2)).add (.const 4)
  refine ⟨residueInt p x,_,((hp.add hp).add hx).add fee,?_⟩
  intro s ρ
  have all := residue_int (A:=0) (pos s) (ep s ρ) (ex s ρ)
  refine all.mono ?_
  simp only [divideTicks,Int.natAbs_natCast,BitPublicOrderClock.width,Nat.zero_add]
  have eq : (a s).natAbs.size+1+((n s).size+1)+1=(a s).natAbs.size+(n s).size+3 := by omega
  rw [eq]
  omega

theorem inverse_fast {a : ∀ s,ZMod (n s)} (m : Modulus env w n) (a' : Coeff env w n a)
    (clock : Num env w A) :
    Fast env w (fun s => runTree (residue (n s)) (inverseRun (A s) (a s))) := by
  have fee := (BitYProbeCount.gcd_fee (a'.val m) m.num).add (.const 1)
  have hn := m.num.size.add (.const 1)
  have mult := ((Num.const 64).mul (clock.add (.const 1))).mul (hn.power 4)
  have out := (Coeff.inv m a').fast.pair (fee.mul mult).fast
  exact out.output_eq (fun s => by
    unfold runTree
    rw [BitPublicModularClock.inverse_value _ (m.pos s)]
    rfl)

end BitYReconstruct
