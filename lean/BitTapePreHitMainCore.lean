module

public import BitTapePreHitMainFinal
public import BitTapePreHitScan
public import BitTapePickPattern
public import BitTapeLaw

@[expose] public section

/-! Identify the actual sampled mark and the entire field packet
of a winning paid sparse call, with the exact untouched suffix. -/
noncomputable section
namespace BitTape.PreHit.Main.Exact
open BitYBackend (Call Final)
open BitSparseCoreMounted (run solvePacket field load load_decode)
open SparseSupportTranspose (Table)
open SparseSolverField (width Seed)
open BitSparseLiveReserve (Mounted)
open BitSparseIndexed (tabulate get_tabulate)
open BitSparseCost (front back canonical)
open BitTape.Pick.Live (pattern actual Proper)
open KalaiExactCoin (encode Word readWord value)
open LiteralSparsePacket (write packet)
open SparsePrintedIteration (Pattern)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 80000
variable {k N m n j : ℕ} {w tail : List Bool} {marks : List (ℕ×ZMod 2)}

def read (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
    (j : ℕ) (w : List Bool) : Option (Option (List (ℕ×ZMod 2))×List Bool) :=
  let q := j+(3*m+n)*width m
  match readWord q w with
  | none => none
  | some (a,v) => some ((run fw bw j (encode q a)).1,v)

theorem eta {V : Type} (c : Table m V) : tabulate c.get = c := by
  obtain ⟨a,rfl⟩ := c
  unfold tabulate Table.get
  congr 1
  apply Array.ext
  · simp
  · intro i hi hj
    simp

theorem recode {m' n' : ℕ} (hm : m'=m) (hn : n'=n) (c : Mounted m n)
    (j : ℕ) (w : List Bool) :
    BitSparseLiveReserve.solve c j w =
      read (tabulate (fun i : Fin m' => (c.forward.get (finCongr hm i)).map (finCongr hn.symm)))
        (tabulate (fun i : Fin n' => (c.backward.get (finCongr hn i)).map (finCongr hm.symm))) j w := by
  subst m'
  subst n'
  simp only [finCongr,Equiv.coe_fn_mk,Fin.cast_refl,List.map_id_fun,id_eq,eta]
  rfl

theorem replay (x : Call k N) (h : Stage.Paid x j tail) :
    read (front (actual x)) (back (actual x)) j x.tail = some (some x.payload,tail) := by
  change (BitSparsePaidMounted.solve x.chart.2 j x.tail).value = _ at h
  rw [BitSparsePaidFold.Paid.agrees,recode (Fintype.card_fin _) (Fintype.card_fin _)] at h
  exact h

theorem split_packet {fw : Table m (List (Fin n))} {bw : Table n (List (Fin m))}
    (h : read fw bw j w=some (some marks,tail)) :
    ∃ (b : Word j) (t : Law.Input m n (width m)), w = encode j b ++ write t ++ tail ∧
      solvePacket fw bw (packet (b,t.2))=some marks := by
  let q := j+(3*m+n)*width m
  unfold read at h
  dsimp only at h
  cases e : readWord q w with
  | none => rw [e] at h; cases h
  | some pair =>
    obtain ⟨a,v⟩ := pair
    rw [e] at h
    obtain ⟨hit,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨⟨b,y⟩,enc⟩ := (LiteralSparseFair.fair j m n (width m)).surjective
      ⟨encode q a,LiteralSparsePacket.encode_length q a⟩
    have hw : write (b,y) = encode q a := congrArg Subtype.val enc
    refine ⟨b,((),y),?_,?_⟩
    · rw [word_prefix e,← hw]
      simp only [write,encode,List.nil_append,List.append_assoc]
    · have hr := LiteralSparsePacket.roundtrip (b,y) []
      rw [List.append_nil,hw] at hr
      rw [run,hr] at hit
      exact hit

end BitTape.PreHit.Main.Exact
#print axioms BitTape.PreHit.Main.Exact.replay
#print axioms BitTape.PreHit.Main.Exact.split_packet
