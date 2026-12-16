module

public import BitTapePackArchive
public import BitTapePackScale
public import BitTapeRationalWidth

@[expose] public section

/-! Uniform computation of every term in the declared rational
archive radix from the external index, input and reached row count. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYBackend (Final)
open BitYSparse (atomBits factorsBits pairBits budget auxScale auxBits auxWord mainBits mainWord rowBits)
open BitAuxiliaryNumberSchedule (table)
open BitYFlagPhysical (heights)

noncomputable section
namespace Header

variable {S : Type} {e : S→T} {w a b k m n : S→ℕ}

theorem atom (u : Num e w b) : Num e w (fun s=>atomBits (b s)) := by
  have p : Num e w (fun s=>pairBits (b s)) := ((u.add (.const 1)).add (u.add (.const 1))).add (.const 1)
  have f : Num e w (fun s=>factorsBits (b s)) := (u.mul (p.add (.const 1))).add (.const 1)
  exact (p.add ((f.add ((p.add f).add (.const 1))).add (.const 1))).add (.const 1)

theorem word (u : Num e w n) (r : Num e w b) (v : Num e w a) (low : Small w a) :
    Num e w (fun s=>budget (n s) (b s) (a s)) :=
  ((u.size.add (.const 2)).pow v low).mul (((atom r).add r).add (.const 10))

theorem main (u : Num e w n) : Num e w (fun s=>mainWord (n s)) :=
  word u (((Num.const 4).mul u.size).add (.const 8)) (u.size.size.add (.const 1))
    (u.width.bits.add (.const 1))

theorem auxiliary (p : Num e w k) (u : Num e w n)
    (fee : Small w (fun s=>Scale.fee (k s))) (sc : Small w (fun s=>auxScale (k s)))
    (sz : Small w (fun s=>(table (k s)).length)) :
    Num e w (fun s=>auxWord (k s) (n s)) := by
  have stats : Fast e w (fun s=>T.pair (num (auxScale (k s))) (num (table (k s)).length)) := by
    obtain ⟨q,_,le,run⟩ := p.fast
    exact ⟨.app (.literal Scale.code) q,_,(((Small.const 1).add le).add fee).add (.const 1),
      fun s c=>(Scale.run (k s)).run .literal (run s c)⟩
  have v : Num e w (fun s=>auxBits (k s) (n s)) :=
    (((Num.of_small sc (first stats)).mul (u.size.mul u.size)).add (.const 1)).add
      ((Num.const 3).mul u.size)
  exact word u v (Num.of_small sz (second stats)) sz

theorem archive (p : Num e w k) (u : Num e w n)
    (fee : Small w (fun s=>Scale.fee (k s))) (sc : Small w (fun s=>auxScale (k s)))
    (sz : Small w (fun s=>(table (k s)).length)) :
    Num e w (fun s=>BitYBackend.bound (k s) (n s)) := by
  have v := (main u).add (auxiliary p u fee sc sz)
  have d := u.size
  have r : Num e w (fun s=>rowBits (n s).size (BitYBackend.width (k s) (n s))) :=
    (d.mul ((((d.add (.const 1)).add v).add (.const 1)).add (.const 1))).add (.const 1)
  exact (v.add r).add (.const 5)

def radix (k N m : ℕ) :=
  let b := BitYBackend.bound k N
  let u := BitYBackend.ratWidth k N
  2*(N.size.size+1+b+1)+N.size.size+(m*(u*(u*(u+2)))).size+2*u+heights k N+3

theorem radix_eq {k N : ℕ} (x : BitYBackend.Call k N) :
    radix k N x.rows = BitTape.Rational.Build.Live.width x := rfl

theorem compute (p : Num e w k) (low : Small w k) (u : Num e w n) (r : Num e w m)
    (fee : Small w (fun s=>Scale.fee (k s))) (sc : Small w (fun s=>auxScale (k s)))
    (sz : Small w (fun s=>(table (k s)).length)) :
    Num e w (fun s=>radix (k s) (n s) (m s)) := by
  have b := archive p u fee sc sz
  have a := (b.add u.size).add (.const 3)
  have t := (r.mul (a.mul (a.mul (a.add (.const 2))))).size
  have d := u.size.size
  have v := ((Num.const 2).mul (((d.add (.const 1)).add b).add (.const 1))).add d
  have h := (BitYSeed.mainSize u).size.add (BitYSeed.auxSize p low u).size
  exact (((v.add t).add ((Num.const 2).mul a)).add h).add (.const 3)

theorem remainder (u : Num e w a) (v : Num e w b) :
    Num e w (fun s=>a s % b s) := by
  have p := u.sub (v.mul (u.div v))
  simpa only [Nat.mod_eq_sub_mul_div] using p

end Header
end
end BitTape.Packing
#print axioms BitTape.Packing.Header.compute
