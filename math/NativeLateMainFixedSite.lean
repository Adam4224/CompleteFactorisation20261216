module

public import NativeLateMainFixedTag

@[expose] public section

/-! Astra 6.2. Arithmetic site data for the exact fixed-tag rational
population at modulus one. -/
noncomputable section
namespace NativeLateMainFixedSite

open Finset FifthIncoming FifthWindowCase
open FifthOwnRationalPopulation (points nums dens physical fieldHeight rationalCutoff)
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth Gates)
open NativeLateMainFixedTag (rationalPoints)
open MainRoutedRational (lowEdge)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem pointData {k N p Q r s : ℕ} {i : Fin 5}
    (g : Gates k N i s) (pr : p.Prime)
    (tag : p∈Ioc (2^(s-1)) (2^s)) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    {v : ℕ×ℕ} (hv : v∈rationalPoints k N i p Q r) :
    FifthChildAlgebra.PointData 1 (2*lowEdge s) (M N) (sourceWidth k N i) Q r (0:ZMod 1) v := by
  let V := sourceWidth k N i
  dsimp only [rationalPoints] at hv
  have phys := @physical (rationalCutoff N) (fieldHeight N) (sourceWidth k N i) p Q r pr.pos hQ hr v hv
  obtain ⟨a,b,d,strip,bv,m,hm,eq⟩ := phys
  have q := (@sourcePrimeData (lowEdge s) p (@MainRoutedOwnNative.tagMembership p s pr tag)).2.2
  have num := @tagData 1 (rationalCutoff N) (fieldHeight N) (sourceWidth k N i) p m pr.pos hm
  obtain ⟨m0,lo,hi,sm,_⟩ := num
  let h := FifthSourceIdealPair.rationalHeight Q r v
  have value : h=p*m := by
    change r*v.2-Q*v.1=p*m
    rw [←eq,Nat.add_sub_cancel_left]
  have hp : 0<h := value.symm ▸ Nat.mul_pos pr.pos m0
  have we : Q*v.1+h=r*v.2 := value.symm ▸ eq
  have yB : y N≤2*lowEdge s := g.tagAboveSmooth.trans (Nat.le_mul_of_pos_left _ (by decide))
  have pS : SmoothIntervals.smooth (2*lowEdge s) p :=
    Nat.mem_smoothNumbers'.mpr (fun l lp ld=>by
      rcases (Nat.dvd_prime pr).mp ld with one|same
      · exact (lp.ne_one one).elim
      · exact same ▸ Nat.lt_succ_of_le q)
  have mS : SmoothIntervals.smooth (2*lowEdge s) m :=
    Nat.mem_smoothNumbers'.mpr (fun l lp ld=>(Nat.mem_smoothNumbers'.mp sm l lp ld).trans_le (Nat.succ_le_succ yB))
  refine ⟨a,b,d,strip,bv,Subsingleton.elim _ _,hp,we,?_ ,?_ ,?_⟩
  · change M N*V≤16*h
    rw [value];exact lo
  · change 8*h≤M N*V
    rw [value];exact hi
  · change SmoothIntervals.smooth (2*lowEdge s) h
    rw [value];exact Nat.mul_mem_smoothNumbers pS mS

end NativeLateMainFixedSite
