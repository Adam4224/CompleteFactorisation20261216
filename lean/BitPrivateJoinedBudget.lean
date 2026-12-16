module

public import BitReachedDescentCharge

@[expose] public section

/-! Astra 6.2. A single private epoch charges screen reads and descendant
launch reservations on the same reached slots and same remaining coins. -/
noncomputable section
namespace BitPrivateJoinedBudget
open BitPrivateScreenEpoch MainPrivateScreenScan FairStoppedSuffix
open scoped BigOperators

def addMeter {N : ℕ} (s t : Meter N) : Meter N := fun b c a w=>
  ⟨(s b c a w).result,(s b c a w).work+(t b c a w).work⟩

theorem conserves {N : ℕ} {s t : Meter N} {v u : Counts → Prop} {p q : Counts → ℕ}
    (exactRead : ∀b c a w,(s b c a w).result=(t b c a w).result)
    (left : Conserves s v p) (right : Conserves t u q) :
    Conserves (addMeter s t) (fun c=>v c ∧ u c) (fun c=>p c+q c) where
  stop b c a w ok := Nat.add_le_add (left.stop b c a w ok.1) (right.stop b c a w ok.2)
  advance b c a w reply tail next ok hit continued := by
    have hs : (s b c a w).result=some (reply,tail) := hit
    have ht := (exactRead b c a w).symm.trans hs
    obtain ⟨vl,pl⟩ := left.advance b c a w reply tail next ok.1 hs continued
    obtain ⟨vr,pr⟩ := right.advance b c a w reply tail next ok.2 ht continued
    exact ⟨⟨vl,vr⟩,by change _+_+(_+_)≤_+_; omega⟩

theorem actual {k N n Q r raw pub : ℕ} [NeZero N] (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d L : ℕ) (caps : Caps)
    (draw : FairCursorLaw.Cursor (Option (KalaiClassLaw.Reduced N)))
    (afterRows : NativePhysicalPrepared.Returned raw → Reader (ReachedPublicCursor.Public N pub)) (w : List Bool) :
    let s := screenMeter (native (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps)
    let t := BitReachedDescentCharge.chargeSlot (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d L caps
    let out := epoch draw (addMeter s t) caps afterRows w
    out.1=ReachedVerifiedFactorOutput.execute draw (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps) caps afterRows w ∧
    out.2≤(∑i : Fin 5,caps.visits i*BitScreenTraffic.price k N i)+caps.launches*L := by
  let s := screenMeter (native (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps)
  let t := BitReachedDescentCharge.chargeSlot (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d L caps
  let ref := ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps
  have hx : ∀b c a w,(s b c a w).result=(ref b c a).read w :=
    fun _ c a bits=>BitScreenTraffic.actual_exact (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps c a bits
  have hy : ∀b c a w,(t b c a w).result=(ref b c a).read w :=
    BitReachedDescentCharge.charge_exact (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d L caps
  have law := conserves (s:=s) (t:=t) (fun b c a x=>(hx b c a x).trans (hy b c a x).symm)
    (screen_conserves (native_sound rh grh f xs bad C d caps)) (BitReachedDescentCharge.launch_budget rh grh f xs bad C d L caps)
  simpa only [reserve,zeroCounts,Nat.sub_zero] using
    epoch_budget draw ref (measure:=addMeter s t) hx caps law ⟨fun _=>Nat.zero_le _,Nat.zero_le _⟩ afterRows w

end BitPrivateJoinedBudget
