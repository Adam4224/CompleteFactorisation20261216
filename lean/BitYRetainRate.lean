module

public import BitYRetain
public import BitYBackendRate

@[expose] public section

/-! The factored-draw price scales with the upper endpoint's binary
length and the block and chain limits. The lower bound need not fit. -/
noncomputable section
namespace BitYRetain
open BitXCode BitYCost BitYPre
open BitXCode (index)
open KalaiBinaryClassCursor (FactorList factored)
open KalaiFactoredBits (executeTape readIndex readIndex_lt retainTape readIndex_asCoin asCoin)
open BitYClassIndex (draw)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {M m lo b t a j k u i l : ℕ} {ρ x y z : T} {w : List Bool}

open BitYBackend (Rate Cost)
open Filter
variable {X : ℕ→Type} {A B D : Cost X}

theorem draws (h : Rate 0 (fun N x=>(A N x).size)) (hb : Rate 0 B) :
    Rate 0 (fun N x=>BitYClassIndex.price (A N x) (B N x)) := by
  have c := Rate.c (X:=X)
  have k : Rate 0 (fun N x=>Nat.clog 2 (A N x)) :=
    h.mono (Eventually.of_forall fun N x =>
      (Nat.clog_le_iff_le_pow (by decide : 1<(2:ℕ))).mpr (Nat.lt_size_self _).le)
  have rd := (k.left (((c 15).left k.size).add (c 50))).add (c 11)
  have d := (rd.add ((c 30).left k)).add (c 60)
  have u := ((d.add ((c 38).left h)).add ((c 15).left hb.size)).add (c 160)
  have p := (hb.left u).add (c 10)
  have z := ((h.add (c 3)).left (((c 160).left h).add (c 300))).add ((c 100).left h)
  have root := (h.add (c 1)).left (z.add (c 200))
  exact ((p.add root).add ((c 30).left h)).add (c 120)

theorem rate (h : Rate 0 (fun N x=>(A N x).size)) (hb : Rate 0 B) (ht : Rate 0 D) :
    Rate 0 (fun N x=>price (A N x) (B N x) (D N x)) := by
  have c := Rate.c (X:=X)
  have r := (c 2).left (draws (A:=A) h hb)
  have p := (c mult).left ((h.add (c 1)).pow 8)
  have mul := (c 2).left (h.left (((c 64).left h).add (c 60)))
  have u := ((((r.add p).add mul).add ((c 300).left h)).add ((c 15).left ht.size)).add (c 1200)
  exact ((ht.add (c 1)).left u).add (c 100)

end BitYRetain
#print axioms BitYRetain.rate
