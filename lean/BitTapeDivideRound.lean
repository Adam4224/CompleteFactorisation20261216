module

public import BitTapeDivideRule

@[expose] public section

/-! A single decreasing-index cancellation. The high coefficient is read
by scanning the low-first working dividend and restoring it, even if
that coefficient happens to be zero. -/
namespace BitTape.Divide.Round
open BitTape.Field (word poly literal)
open SparseRecoveryCodec (Code PolyTape degree? inverseCode shift plus)
open SparseRecoveryDivision (loop eliminate steps divide)
open SparseRecoveryEuclid (trim)
open SparseBitField (seedWord)
open SparseSequentialBits (prod)
open SparseSolverField (Seed)
set_option maxRecDepth 32000
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 6000000
variable {k : ℕ}

def charge (k n : ℕ) := (n+1)*(4000*(k+1)^3)

theorem priced (k d j n : ℕ) (room : d+(j+1) ≤ n) :
    Seek.price k (d+j)+1+FieldMul.price k+1+
      (FieldScale.price k (d+1)+1+Shift.price k j+1+
       (PolyPlus.price k n (j+(d+1))+1+
        (n*(k+1)+(k+1)+(j+(d+1))*(k+1)+2*(n*(k+1))+2*(k+1)+5))) ≤ charge k n := by
  calc
    _ ≤ Seek.price k n+1+FieldMul.price k+1+
        (FieldScale.price k n+1+Shift.price k n+1+
         (PolyPlus.price k n n+1+
          (n*(k+1)+(k+1)+n*(k+1)+2*(n*(k+1))+2*(k+1)+5))) := by
            unfold Seek.price FieldScale.price Shift.price PolyPlus.price
            gcongr <;> omega
    _ ≤ _ := by
      unfold charge Seek.price FieldScale.price FieldMul.price Shift.price PolyPlus.price
      nlinarith only [Nat.zero_le k,Nat.zero_le n,Nat.zero_le (k*k),Nat.zero_le (k*k*k),
        Nat.zero_le (n*k),Nat.zero_le (n*k*k),Nat.zero_le (n*k*k*k)]

theorem width (s : Seed k) (b : PolyTape k) (inv : Code k) (d j : ℕ)
    (x : PolyTape k) (len : b.length=d+1) (room : d+(j+1) ≤ x.length) :
    (eliminate (seedWord s) d j b inv x).2.length = x.length := by
  simp only [eliminate,BitSparseRecovery.plus_length,shift,List.length_append,
    List.length_replicate,BitSparseRecovery.scale_length,len]
  omega

theorem run (s : Seed k) (a orig b : PolyTape k) (inv : Code k)
    (d j : ℕ) (x q : PolyTape k) (len : b.length=d+1) (room : d+(j+1) ≤ x.length) :
    let out := eliminate (seedWord s) d j b inv x
    Runs rule start (bank (frame s a orig b inv d (j+1) x q))
      done (bank (frame s a orig b inv d j out.2 (out.1::q))) (charge k x.length) := by
  let f := seedWord s
  let z := x.getD (d+j) 0
  let c := prod f z inv
  let v := SparseRecoveryCodec.scale f c b
  let t := shift j v
  let u := plus x t
  let m := frame s a orig b inv d j x q
  let w := {m with sel:=word z,c:=word c}
  have h := Seek.run m x j (d+j) (by omega)
  have i := (FieldMul.run s z inv).wire multPort (bank m)
  rw [mult_put,mult_put] at i
  have v₁ := (FieldScale.run s c b).wire scalePort (bank w)
  rw [scale_put,scale_put] at v₁
  have v₂ := Shift.run w z v j
  have t₁ := (PolyPlus.run x t).wire addPort (bank w)
  rw [add_put,add_put] at t₁
  have t₂ := Commit.run m (poly x) (word z) (poly t) (poly u) (word c) (poly q)
  have lenT : t.length=j+(d+1) := by
    simp only [t,v,shift,List.length_append,List.length_replicate,BitSparseRecovery.scale_length,len]
  have lenU : u.length=x.length := width s b inv d j x len room
  simp only [Field.poly_length,Field.word_length,lenT,lenU] at t₂
  have one := h.follow Seek.stopped i
  have two := v₁.follow (scalePort.stopped FieldScale.stopped) v₂
  have three := t₁.follow (addPort.stopped PolyPlus.stopped) t₂
  have last := two.follow (chain_stopped _ _ _ Shift.stopped) three
  have all := one.follow (chain_stopped _ _ _ (multPort.stopped FieldMul.stopped)) last
  rw [len,lenT] at all
  exact all.mono (priced k d j x.length room)

end BitTape.Divide.Round
#print axioms BitTape.Divide.Round.run
