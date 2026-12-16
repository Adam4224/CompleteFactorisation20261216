module

public import BitTapeEuclidScans

@[expose] public section

/-! Rotate both live polynomial rows after division. Explicitly charge
the old row and both copies. Only the visible remainder and Bézout
denominator enter the next update. -/
namespace BitTape.Euclid
open SparseRecoveryCodec (Code PolyTape degree? natDegree plus times)
open SparseRecoveryEuclid (trim Row first second)
open SparseRecoveryDivision (divide)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Degree (tally peak)
open BitTape.Field (word poly literal)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 12288
variable {k : ℕ}

def staged (f m x y a b r u : L) : Frame := {f,m,x,y,a,b,r,u}

def rotate : Block Stack :=
  (((Block.clear .x).seq (Block.clear .a)).seq (Block.move .y .x (by decide))).seq
    (Block.move .b .a (by decide))

def rotatePrice (x y a b : L) := x.length+a.length+4*y.length+4*b.length+21

theorem rotate_run (f m x y a b r u : L) :
    rotate.Exec (bank (staged f m x y a b r u)) (bank (staged f m y [] b [] r u))
      (rotatePrice x y a b) := by
  have h := clear (staged f m x y a b r u) .x
  have i := clear (staged f m [] y a b r u) .a
  have j := move (staged f m [] y [] b r u) .y .x (by decide) rfl
  have l := move (staged f m y [] [] b r u) .b .a (by decide) rfl
  apply (((h.seq i).seq j).seq l).mono
  simp only [staged,bank,rotatePrice]
  omega

def cleanPrice (k n : ℕ) := 20*(n+1)*(k+2)

theorem clean_bound (p : PolyTape k) :
    Degree.price k p.length + 1 + ((peak p).length+2) + 1 + ((tally (trim p).length).length+2)
      + 1 + ((poly p).length+2) ≤ cleanPrice k p.length := by
  have h := peak_bound p
  have l := BitSparseRecovery.trim_le p
  simp only [tally,List.length_replicate,Field.poly_length,cleanPrice,Degree.price]
  ring_nf
  omega

def remClean : Block Stack :=
  ((remScan.seq (Block.clear .lead)).seq (Block.clear .cnt)).seq (Block.clear .r)

theorem remClean_run (v : Frame) (p : PolyTape k) (inp : v.r = poly p)
    (e : v.y = []) (c : v.cnt = []) (l : v.lead = []) :
    remClean.Exec (bank v)
      (bank {v with y := poly (trim p), r := [], cnt := [], lead := []})
      (cleanPrice k p.length) := by
  let w := {v with y := poly (trim p), cnt := tally (trim p).length, lead := peak p}
  have a := remScan_run v p inp e c l
  have b := clear w .lead
  have d := clear {w with lead := []} .cnt
  have g := clear {w with lead := [], cnt := []} .r
  apply (((a.seq b).seq d).seq g).mono
  simp only [w,bank,inp]
  exact clean_bound p

def denClean : Block Stack :=
  ((denScan.seq (Block.clear .lead)).seq (Block.clear .cnt)).seq (Block.clear .u)

theorem denClean_run (v : Frame) (p : PolyTape k) (inp : v.u = poly p)
    (e : v.b = []) (c : v.cnt = []) (l : v.lead = []) :
    denClean.Exec (bank v)
      (bank {v with b := poly (trim p), u := [], cnt := [], lead := []})
      (cleanPrice k p.length) := by
  let w := {v with b := poly (trim p), cnt := tally (trim p).length, lead := peak p}
  have a := denScan_run v p inp e c l
  have b := clear w .lead
  have d := clear {w with lead := []} .cnt
  have g := clear {w with lead := [], cnt := []} .u
  apply (((a.seq b).seq d).seq g).mono
  simp only [w,bank,inp]
  exact clean_bound p

def finish : Block Stack := (rotate.seq remClean).seq denClean

theorem finish_run (f m x y a b : L) (r u : PolyTape k) :
    finish.Exec (bank (staged f m x y a b (poly r) (poly u)))
      (bank (frame f m y (poly (trim r)) b (poly (trim u))))
      (rotatePrice x y a b + 1 + cleanPrice k r.length + 1 + cleanPrice k u.length) := by
  have h := rotate_run f m x y a b (poly r) (poly u)
  have g := remClean_run (staged f m y [] b [] (poly r) (poly u)) r rfl rfl rfl rfl
  have t := denClean_run (staged f m y (poly (trim r)) b [] [] (poly u)) u rfl rfl rfl rfl
  exact (h.seq g).seq t

end BitTape.Euclid
#print axioms BitTape.Euclid.finish_run
