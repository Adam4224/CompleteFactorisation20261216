module

public import BitTapePrivateCaptureSlotData
public import BitTapePrivateCaptureGeometry
public import BitTapePrivateCaptureSemantic

@[expose] public section

/-! Local widths for the bounded slot packet. Each component of the
suspended call has this common envelope. The long logs stay off-packet. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open MainPrivateScreenScan (Caps Counts ScanResult)
open PrivateWordProduct (Records)
open KalaiClassLaw (Reduced)
open TreeIO (width)
open BitYPrivate (joinedInvariant rowTree)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 22000

variable {k N W V : ℕ} {ctx x : T} {cap : Caps}
  {c : Counts} {row : PrivateChronological.Row N}

def span (k N W V : ℕ) :=
  15*(Screens.packetWidth k N W + FactorScan.bound N V + W + N.size + 10)

theorem span_rate {X : ℕ→Type} (k : ℕ) {w v : Cost X} (h : Rate 0 w) (p : Rate 0 v) :
    Rate 0 (fun N x=>span k N (w N x) (v N x)) :=
  (Rate.c 15).left (((((packet_rate k h).add (FactorScan.bound_rate p)).add h).add Rate.bits).add (.c 10))

theorem small_packet (k N W V : ℕ) : W ≤ span k N W V := by unfold span; omega
theorem screen_room (k N W V : ℕ) : Screens.packetWidth k N W ≤ span k N W V := by unfold span; omega
theorem source_room (k N W V : ℕ) : FactorScan.bound N V ≤ span k N W V := by unfold span; omega

theorem spent_width (k N V : ℕ) (old : width x≤W) :
    width (depletedRows x) ≤ span k N W V ∧ width (exhausted x) ≤ span k N W V := by
  simp only [depletedRows,exhausted,closed,T.tag,TreeIO.pair_width,TreeIO.nil_width,span]
  omega

theorem returned_width (g : Geometry k N ctx cap W) (J : Reduced N) :
    width (Class.returned (some J)) ≤ span k N W V := by
  have := Class.width_returned (some J)
  have h := g.bits
  unfold span
  omega

theorem class_input_width (g : Geometry k N ctx cap W) :
    width (.pair (num k) (num N)) ≤ span k N W V := by
  have h := g.key
  have a := Genus.width_num k
  have b := Genus.width_num N
  rw [TreeIO.pair_width]
  unfold span
  omega

theorem divisor_le {d : ℕ} {I J : Reduced N} (pos : 0<N) (e : Endpoint.result I J=.factor d) :
    d ≤ N := by
  unfold Endpoint.result PrivateChronological.step PrivateChronological.stepCore at e
  dsimp only at e
  unfold PrivateChronological.guard at e
  dsimp only at e
  split_ifs at e <;> simp only [PrivateChronological.Slot.factor.injEq,reduceCtorEq] at e
  all_goals first | contradiction | subst d;exact Nat.le_of_dvd pos (Nat.gcd_dvd_right _ _)

theorem discovered_width {d : ℕ} (k V : ℕ) (old : width x≤W) (hd : d≤N) :
    width (discovered x d) ≤ span k N W V := by
  have h := Genus.width_num d
  have s := Nat.size_le_size hd
  simp only [discovered,closed,T.tag,TreeIO.pair_width,TreeIO.nil_width,span]
  omega

theorem accepted_width (g : Geometry k N ctx cap W) (old : width x≤W)
    (endpt : ∃ J : Reduced N,row.endpoint=.ofAccepted J) :
    width (accept x row) ≤ span k N W V := by
  have h := g.row row endpt
  simp only [accept,closed,T.tag,TreeIO.pair_width,TreeIO.nil_width,span]
  omega

theorem factor_input_width {fs : SmallPart.Factors} (g : Geometry k N ctx cap W)
    (legal : ∀ pe∈fs,pe.1.Prime ∧ 0<pe.2) (prod : SmallPart.value fs≤N) :
    width (FactorScan.input ctx fs) ≤ span k N W V := by
  have t := FactorScan.first legal prod V
  have fit := FactorScan.cost_factors (W:=V) t.valid
  have count : fs.length ≤ N.size := by simpa using t.size
  have paid := Nat.mul_le_mul_right (FactorScan.item N V) count
  have w := g.context
  simp only [FactorScan.input,TreeIO.pair_width,span,FactorScan.bound]
  omega

theorem interrupted_width (g : Geometry k N ctx cap W) (old : width x≤W)
    (endpt : ∃ J : Reduced N,row.endpoint=.ofAccepted J) :
    width (interrupted x row) ≤ span k N W V := by
  have h := g.row row endpt
  simp only [interrupted,closed,T.tag,TreeIO.pair_width,TreeIO.nil_width,span]
  omega

theorem reported_width {d : ℕ} (g : Geometry k N ctx cap W) (old : width x≤W)
    (endpt : ∃ J : Reduced N,row.endpoint=.ofAccepted J) (hd : d≤N) :
    width (reported x row d) ≤ span k N W V := by
  have h := g.row row endpt
  have dn := Genus.width_num d
  have sz := Nat.size_le_size hd
  simp only [reported,closed,T.tag,TreeIO.pair_width,TreeIO.nil_width,span]
  omega

theorem advanced_width {keep : Option Records} (g : Geometry k N ctx cap W) (old : width x≤W)
    (endpt : ∃ J : Reduced N,row.endpoint=.ofAccepted J)
    (paid : width (counts c) ≤ W)
    (records : ∀ rs, keep=some rs → width (Log.recordsTree rs) ≤ FactorScan.bound N V) :
    width (advanced x row c keep) ≤ span k N W V := by
  have h := g.row row endpt
  cases keep with
  | none =>
    simp only [advanced,closed,T.tag,Option.map_none,Option.getD_none,TreeIO.pair_width,TreeIO.nil_width,span]
    omega
  | some rs =>
    have hr := records rs rfl
    simp only [advanced,closed,T.tag,Option.map_some,Option.getD_some,TreeIO.pair_width,TreeIO.nil_width,span]
    omega

theorem launched_width {fs : SmallPart.Factors} (g : Geometry k N ctx cap W) (old : width x≤W)
    (endpt : ∃ J : Reduced N,row.endpoint=.ofAccepted J)
    (paid : width (counts c) ≤ W)
    (legal : ∀ pe∈fs,pe.1.Prime ∧ 0<pe.2) (prod : SmallPart.value fs≤N) :
    width (launched x row c fs) ≤ span k N W V := by
  have h := g.row row endpt
  have t := FactorScan.first legal prod V
  have fit := FactorScan.cost_factors (W:=V) t.valid
  have count : fs.length ≤ N.size := by simpa using t.size
  have room := Nat.mul_le_mul_right (FactorScan.item N V) count
  simp only [launched,closed,T.tag,TreeIO.pair_width,TreeIO.nil_width,span,FactorScan.bound]
  omega

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.divisor_le
#print axioms BitTape.Private.Capture.Slot.span_rate
#print axioms BitTape.Private.Capture.Slot.advanced_width
