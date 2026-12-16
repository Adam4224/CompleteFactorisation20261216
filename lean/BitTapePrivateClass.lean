module

public import BitTapePrivateClassCheck
public import BitTapePrivateObserve
public import BitClassTraffic

@[expose] public section

/-! The physical class call consumes exactly the reached draw prefix.
It discards the local observation buffer, including deterministic padding,
and has rate zero uniformly at every fixed schedule. -/
noncomputable section
namespace BitTape.Private.Class
open BitXCode (T)
open BitTape.Private.DrawCode (cursor limits)
open BitTape.Pair (Port)
open BitTape.ScanReader (waiting state)
open TreeIO (width)
open BitYBackend (Rate)
open KalaiClassLaw (Reduced)
open FairStoppedSuffix (Reader)
open FairCursorLaw (fits)
open Filter

def ceiling (N : ℕ) := 20*(N.size+5)

def input (k N : ℕ) := waiting (header k N) []
def output {N : ℕ} (out : Option (Reduced N)) := TreeIO.state (returned out) false
def block := (Observe.process code).seq (Block.clear Port.arg).draw

def price (k N : ℕ) := Observe.work code (width (header k N)) (bill k N (horizon k N))
  (horizon k N) (ceiling N)+horizon k N+3

theorem ready {k N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {r : Reader (Option (Reduced N))} (odd : Odd N) (same : fits r (cursor rh grh k N)) :
    Observe.Ready r code (header k N) (bill k N (horizon k N)) (horizon k N) (ceiling N) (fun a t=>t=returned a) := by
  intro w len
  have h := check odd same w
  have hm : bill k N w.length≤bill k N (horizon k N) := by unfold bill Sentinel.bill; omega
  cases e : r.read w with
  | none =>
    rw [e] at h
    exact ⟨_,h.mono hm,by unfold ceiling; rw [TreeIO.nil_width]; omega,rfl⟩
  | some pair =>
    rw [e] at h
    refine ⟨_,h.mono hm,width_returned pair.1,?_,rfl⟩
    cases pair with
    | mk a tail =>
      cases a <;> simp [returned, e]

theorem exec_stopped {k N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {r : Reader (Option (Reduced N))} (odd : Odd N) (same : fits r (cursor rh grh k N))
    {w : List Bool} {a : Option (Reduced N)} (hit : r.read w=some (a,[])) :
    block.Exec (input k N) (output a) w (price k N) := by
  have len := consumed same hit
  obtain ⟨t,rfl,p⟩ := Observe.run (ready odd same) hit len
  have clear : (Block.clear Port.arg).Exec (state w (returned a) false) (output a)
      ((bits w.reverse).length+2) := by
    apply Block.clear_exec _ rfl rfl
    intro i e
    cases i <;> first | rfl | exact (e rfl).elim
  have path := p.seq clear.draw
  rw [List.append_nil] at path
  refine path.mono ?_
  unfold price
  simp only [Verify.bits_length,List.length_reverse]
  omega

theorem exec {k N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (odd : Odd N) {w tail : List Bool} {a : Option (Reduced N)}
    (margin : BitXUncut.margin N≤tail.length) (hit : cursor rh grh k N w=(a,tail)) :
    ∃ used, w=used++tail ∧ block.Exec (input k N) (output a) used (price k N) := by
  obtain ⟨r,fit⟩ := reader rh grh k N
  have e := (BitXUncut.guarded_iff (BitXUncut.Blocks.class_safe rh grh N (limits k N))
    (BitXCursor.of_fits fit) margin).mp (congrArg some hit)
  obtain ⟨u,eq,ret,_⟩ := BitTape.Observe.trace e
  exact ⟨u,eq,exec_stopped odd fit ret⟩

theorem horizon_rate {X : ℕ→Type} {k : ℕ} (late : 15≤k) :
    Rate (X:=X) 0 (fun N _=>horizon k N) := by
  have c := Rate.c (X:=X)
  have s := Rate.bits (X:=X)
  refine ((c (10^25)).left ((s.add (c 1)).pow 14)).mono ?_
  filter_upwards [BitClassTraffic.horizon_polynomial late,eventually_gt_atTop (0:ℕ)] with N h pos
  intro _
  unfold horizon limits
  rw [BitPrivateCachedOutput.draw_limits_eq pos]
  exact h

theorem margin_rate {X : ℕ→Type} : Rate (X:=X) 0 (fun N _=>BitXUncut.margin N) :=
  (((Rate.c 4).left (Rate.bits.add (Rate.c 2))).add (Rate.c 2))

theorem bill_rate {X : ℕ→Type} {k : ℕ} (late : 15≤k) :
    Rate (X:=X) 0 (fun N _=>bill k N (horizon k N)) := by
  let c := Rate.c (X:=X)
  have h := horizon_rate (X:=X) late
  exact ((((DrawCode.visits_rate k).add ((c 20).left (h.add (c 1)))).add
    ((c 24).left (margin_rate.add (c 1)))).add (c 40)).add (c 50)

theorem price_rate {X : ℕ→Type} {k : ℕ} (late : 15≤k) :
    Rate (X:=X) 0 (fun N _=>price k N) := by
  let c := Rate.c (X:=X)
  have s := Rate.bits (X:=X)
  have h := horizon_rate (X:=X) late
  have w : Rate (X:=X) 0 (fun N _=>width (header k N)) :=
    (((c 4).left ((s.add (BitYPrivate.raw_width_rate k)).add margin_rate)).add (c 5)).mono
      (Eventually.of_forall fun N _=>width_header k N)
  have m : Rate (X:=X) 0 (fun N _=>ceiling N) := (c 20).left (s.add (c 5))
  exact ((Observe.rate code w (bill_rate late) h m).add h).add (c 3)

end BitTape.Private.Class
#print axioms BitTape.Private.Class.exec
