module

public import BitTapePrivateBootFull
public import BitTapePrivateChronologyWidth

@[expose] public section

/-! Close the book layout for the pivot queue. A factor can arrive
before the walk, in the endpoint test, or while screening a retained
row. The middle suffix on the rows branch is exactly the pivot input. -/
noncomputable section
namespace BitTape.Private.Capture.Boot
open BitXCode (T num)
open BitYCost (Call Within)
open TreeIO (state width tape)
open BitTape.Compact (bin)
open KalaiClassLaw (Reduced)
open BitTape.Probe.Cache (Load)
open BitPublicAttempt (mainIndex auxiliaryIndex)
open BitPrivateInitializedSlot (raw caps columns)
open MainPrivateScreenScan (zeroCounts)
open PrivateCanonicalProduct (PairCode)
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 120000
set_option autoImplicit false
variable {k N : ℕ} [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)

open BitTape.Private.Chronology (gain total bound)
open ReachedVerifiedFactorOutput (Factor)
open BitTape.PreHit.Main (Stage)
variable {l x u} {R : Draw.Block Port} {B W L : ℕ} {w t : List Bool}
  {P : Draw.Block Pair.Port}

def block (R : Draw.Block Port) := (body R).seq bookRewind.draw
def cost (B L : ℕ) := B+1+(5*L+29)

theorem rewind {p : T} {a : PairCode} {d exit : List Cell} {logs : Books} {v : List Bool}
    (run : (body R).Exec (entry p) (closed p a d exit logs) v B)
    (fit : logs.cells ≤ L) :
    (block R).Exec (entry p) (closed p a d exit logs.reverse) v (cost B L) := by
  have e := run.seq (rewind_exec p (bin a.a) d [] [] [] [] exit logs).draw
  rw [List.append_nil] at e
  exact e.mono (by unfold cost;omega)

theorem finish {d : Factor N} {a : PairCode} {v : List Bool} {p : T} {logs : Books}
    (run : (body R).Exec (entry p) (closed p a (bin d.val) [.bit false] logs) v B)
    (len : a.a.size ≤ N.size+3) (fit : logs.cells ≤ L) (eq : w=v++t) :
    Direct (block R) p d w t L (cost B L) := by
  refine ⟨v,a.a,logs.reverse,eq,len,?_,rewind run fit⟩
  simpa only [Books.cells,Books.reverse,List.length_reverse] using fit

theorem reverse_rows {o : List (ℕ×ℕ)} {ks : List (ℕ×PrivateWordProduct.Records)}
    {ss : List (ℕ×PrivateChronological.Row N)} :
    (Books.blank.add (pack o ks ss)).reverse=⟨Log.obs o,Log.kept ks,Log.scalars ss⟩ := by
  simp [Books.reverse,Books.blank,Books.add,pack]

theorem length_rows {o : List (ℕ×ℕ)} {ks : List (ℕ×PrivateWordProduct.Records)}
    {ss : List (ℕ×PrivateChronological.Row N)} :
    (Books.blank.add (pack o ks ss)).cells=(Log.obs o).length+(Log.kept ks).length+(Log.scalars ss).length := by
  simp [Books.cells,Books.blank,Books.add,pack]

theorem direct (served : Entry.Served P (ctx l x u) N W (BitYSparse.privateTrial l.D l.rh l.grh l.table))
    (replay : Replay l x u R (gain k N W) B w) {d : Factor N}
    (hit : (l.stage x w).Guard d t ∨ (l.stage x w).Screen d t) :
    Direct (block R) (ctx l x u) d w t (total k N W) (cost B (total k N W)) := by
  rcases hit with ⟨a,seen,h⟩|⟨a,o,ks,ss,h⟩
  · obtain ⟨v,m,I,eq,_,⟨logs,rfl⟩,fit,run⟩ := replay a _ t h
    apply finish run (Class.class_width I).1 _ eq
    change logs.cells≤ Books.blank.cells + total k N W at fit
    simpa only [Books.blank,Books.cells,List.length_nil,zero_add] using fit
  · have fit := Chronology.fits (bits:=w) (pos:=l.pos) (reason:=.factor d) (shared:=a)
      (o:=o) (ks:=ks) (ss:=ss) served (congrArg Prod.fst h)
    obtain ⟨v,m,I,eq,_,endp,_,run⟩ := replay a _ t h
    change m=closed (ctx l x u) (.ofAccepted I) (bin d.val) [.bit false] (Books.blank.add (pack o ks ss)) at endp
    subst m
    exact finish run (Class.class_width I).1 (length_rows.le.trans fit.cells) eq

theorem panel (served : Entry.Served P (ctx l x u) N W (BitYSparse.privateTrial l.D l.rh l.grh l.table))
    (replay : Replay l x u R (gain k N W) B w) (p : (l.stage x w).Panel) :
    Panel (block R) (ctx l x u) p w (bound k N W) (total k N W) (cost B (total k N W)) := by
  have fit := Chronology.panel p served
  obtain ⟨v,m,I,eq,shared,endp,_,run⟩ := replay _ _ _ p.hit
  change m=closed (ctx l x u) (.ofAccepted I) [] [.bit true] (Books.blank.add (pack p.obs p.kept p.scalars)) at endp
  subst m
  have e := rewind run (length_rows.le.trans fit.cells)
  rw [reverse_rows] at e
  refine ⟨v,eq,?_,by rw [shared]; exact (Class.class_width I).1,fit.cells,fit.kept_width,fit.scalar_width,fit.kept_count⟩
  unfold rows
  rw [shared]
  exact e

end BitTape.Private.Capture.Boot
#print axioms BitTape.Private.Capture.Boot.direct
#print axioms BitTape.Private.Capture.Boot.panel
