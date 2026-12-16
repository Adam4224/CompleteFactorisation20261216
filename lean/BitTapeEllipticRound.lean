module

public import BitTapeEllipticInit
import all BitYPrivateFastPrice

@[expose] public section

/-! A counted trial updates the binary schedule. Exact hits and
exhausted schedules return the corresponding dispatcher tree. -/
noncomputable section
namespace BitTape.Elliptic
open BitXCode BitYCost BitYPre BitYPrivate
open TreeIO (width state)
open BitScreenArithmeticCursor (trialInput firstInput first_outcome)
open NativeLiteralPrimeTest (test)
open SmallFactorDispatcher (Outcome)
open BitScreenArithmeticCursor (finishNode)
set_option maxHeartbeats 2800000
set_option maxRecDepth 23000

def turns (x : FastArgs) := FastEllipticSchedule.trials x.n x.y x.L
def span (x : FastArgs) := FastEllipticSchedule.width x.y
def cache (x : FastArgs) (c : ℕ) := saved x.n x.y (span x) (x.B^4) c
def full (x : FastArgs) (c : ℕ) := before x.n (x.B^4) (cache x c)
def empty : T := .pair (.tag 4) (.pair .nil .nil)
def startAt (x : FastArgs) (c : ℕ) : T × Bool :=
  if c=0 then (empty,false) else (full x c,true)
def dispatch (x : FastArgs) (c : ℕ) (d : Option (SmallFactorBranch.Divisor x.n)) : T × Bool :=
  match d with
  | none => startAt x c
  | some a => (outcomeTree (.divide a),false)

def startBody : T :=
  let cfg := T.fst (.snd .arg)
  let ready := T.mk (.literal .nil) (.mk cfg .arg)
  .branch (.fst .arg) (.mk (.literal empty) (.literal .nil)) (.mk ready (.literal (.bit true)))

def againBody : T :=
  let old := T.fst .arg
  let rep := T.snd .arg
  let rest := T.mk (.app predCode (.fst old)) (.snd old)
  .branch rep (.app (.lam startBody) rest) (.mk (.mk (.literal (.tag 2)) rep) (.literal .nil))
def nextCode := T.pair againBody .nil

theorem start_call (x : FastArgs) (c : ℕ) (ρ : T) :
    let u := startAt x c
    Within startBody (TreeIO.frame startBody (cache x c) ρ) (.pair u.1 (.bit u.2)) 20 := by
  intro u
  let env := TreeIO.frame startBody (cache x c) ρ
  have a : Within .arg env (cache x c) 2 := Within.arg
  have cc : Within (.fst .arg) env (num c) 3 := a.left
  cases c with
  | zero =>
    rw [num_zero] at cc
    exact (cc.no (Within.literal.mk Within.literal)).mono (by decide)
  | succ c =>
    have ready := (Within.literal (y:=.nil)).mk (a.right.left.mk a)
    exact (Within.positive cc (Nat.succ_pos c) (ready.mk Within.literal)).mono (by decide)

def decCost (c : ℕ) := 15*(c+1).size+70

theorem update_call (x : FastArgs) (c : ℕ) (d : Option (SmallFactorBranch.Divisor x.n)) :
    let u := dispatch x c d
    Call nextCode (answer (cache x (c+1)) d) (.pair u.1 (.bit u.2)) (decCost c) := by
  intro u
  let env := TreeIO.frame againBody (answer (cache x (c+1)) d) .nil
  have a : Within .arg env (answer (cache x (c+1)) d) 2 := Within.arg
  cases d with
  | some d =>
    refine Call.body ((a.right.yes ((Within.literal.mk a.right).mk Within.literal)).mono ?_)
    unfold decCost
    omega
  | none =>
    have pred := pred_visit a.left.left
    rw [Nat.add_sub_cancel] at pred
    refine Call.body ((a.right.no (Within.app Within.lam (pred.mk a.left.right)
      (start_call x c _))).mono ?_)
    unfold decCost
    omega

def decRoom (x : FastArgs) (c : ℕ) :=
  width (cache x (c+1))+4*x.n.size+4+(width (full x c)+4*x.n.size+36)+decCost c

theorem width_dispatch (x : FastArgs) (c : ℕ) (d : Option (SmallFactorBranch.Divisor x.n)) :
    width (dispatch x c d).1 ≤ width (full x c)+4*x.n.size+36 := by
  cases d with
  | none =>
    rw [dispatch,startAt]
    split
    · have small : width empty≤36 := by decide
      exact small.trans (by omega)
    · exact by change width (full x c)≤_; omega
  | some d =>
    have tag : width (.tag 2)≤30 := by decide
    have := Genus.width_num d.val
    have := Nat.size_le_size d.property.2.1.le
    simp only [dispatch,outcomeTree,TreeIO.pair_width,TreeIO.nil_width]
    omega

def round := trial.seq ((wake.seq (TreeIO.body nextCode)).draw)
def roundPrice (x : FastArgs) (c : ℕ) :=
  trialPrice x.n x.y (span x) (x.B^4) (c+1)+1+(1+1+TreeIO.fee nextCode (decRoom x c))+2

theorem round_exec (x : FastArgs) [NeZero x.n] (big : 1<x.n)
    (c : ℕ) {l t : List Bool} {d : Option (SmallFactorBranch.Divisor x.n)}
    (h : trialInput x.n test x.y (span x) (x.B^4) l=some (d,t)) :
    let u := dispatch x c d
    ∃ z, l=z++t ∧ round.Travel .second (state (full x (c+1)) true)
      (state u.1 u.2) z (roundPrice x c) := by
  intro u
  obtain ⟨z,e,used⟩ := trial_exec big x.y (span x) (x.B^4) (c+1) h
  have g := fire (update_call x c d)
    (show _ ≤ decRoom x c from Nat.add_le_add_right
      (Nat.add_le_add (answer_width _ d) (width_dispatch x c d)) _)
  have y := used.seq ((wake_exec _).seq g).draw
  rw [List.append_nil] at y
  exact ⟨z,e,Draw.Block.Exec.travel (i:=BitTape.Pair.Port.second) y (by nofun)⟩


def loop := round.again .second

theorem many (x : FastArgs) [NeZero x.n] (big : 1<x.n)
    (m : ℕ) (bounded : ∀ c < turns x, roundPrice x c ≤ m)
    (c : ℕ) (hc : c ≤ turns x) {l t : List Bool} {d : Option (SmallFactorBranch.Divisor x.n)}
    (h : firstInput (trialInput x.n test x.y (span x) (x.B^4)) c l=some (d,t)) :
    ∃ z, l=z++t ∧ round.Travel .second (state (startAt x c).1 (startAt x c).2)
      (state (outcomeTree (finishNode big d)) false) z (c*m) := by
  induction c generalizing l with
  | zero =>
    change some (none,l) = some (d,t) at h
    cases h
    rw [zero_mul]
    exact ⟨[],rfl,Draw.Runs.refl _ _⟩
  | succ c ih =>
    rw [first_outcome] at h
    cases e : trialInput x.n test x.y (span x) (x.B^4) l with
    | none => rw [e] at h;cases h
    | some a =>
      obtain ⟨v,u⟩ := a
      obtain ⟨z,ez,body⟩ := round_exec x big c e
      rw [e] at h
      have b := bounded c hc
      rw [Nat.succ_mul]
      cases v with
      | none =>
        obtain ⟨r,er,rest⟩ := ih (by omega) h
        refine ⟨z++r,by rw [ez,er,List.append_assoc],?_⟩
        exact (Draw.Block.Travel.trans body rest).mono (by omega)
      | some d' =>
        change some (some d',u)=some (d,t) at h
        cases h
        exact ⟨z,ez,Draw.Block.Travel.mono body (by omega)⟩

end BitTape.Elliptic
#print axioms BitTape.Elliptic.many

/-! Only two counters scale with the arithmetic schedule. All scratch
sizes, heaps, serializations, prefix probes and visits in a single
integer scan are polynomial in the remaining widths. -/
namespace BitTape.Elliptic
open BitXCode BitYPre BitYPrivate BitYFeasible
open TreeIO (width)
open GuardedEllipticStages (upper)
open private draw_small native_small round_small from BitYPrivateFastPrice
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

section Local
variable {S : Type} {w f : S → ℕ}

theorem fee_small (p : T) (h : Small w f) : Small w (fun s => TreeIO.fee p (f s)) :=
  (h.add (.const 2)).pow _

theorem cubic_small (p : T) (h : Small w f) : Small w (fun s => TreeIO.cubic p (f s)) := by
  have ct (i : ℕ) : Small w (fun _ => i) := .const i
  have g : Small w (fun s => TreeIO.gas p (f s)) :=
    ((((((ct _).add ((ct 9).mul h)).add (ct _)).add (ct _)).add (ct _)).add (ct _)).add
      (((ct 93).mul h).add (ct _))
  have total := h.add (ct (BitYBatch.pack 0 0).size)
  have price := (ct 100).mul ((((total.add g).add (ct 2))).pow 2)
  have boot := (ct 12).mul ((total.add (ct 1)).pow 2)
  have segment := (boot.add (g.mul (price.add (ct 1)))).add (ct 5)
  have extract := (((h.add (ct 1)).add (ct 1)).mul ((ct 20).mul price)).add g
  exact (((((ct (3+1)).add ((ct (Pack.price 0 0+1)).add ((segment.add (ct 1)).add extract))).add
    (ct 1)).add (h.add (ct 2))).add (ct 1)).add (((ct 4).mul h).add (ct 7))

theorem num_small (h : Small w (fun s => (f s).size)) :
    Small w (fun s => width (num (f s))) :=
  (((Small.const 4).mul h).add (.const 1)).mono (fun _ => Genus.width_num _)

theorem pair_small {a b : S → T} (x : Small w (fun s => width (a s))) (y : Small w (fun s => width (b s))) :
    Small w (fun s => width (.pair (a s) (b s))) :=
  ((x.add y).add (.const 1)).mono (by intro s;rw [TreeIO.pair_width])

theorem triple_small {n r : S → ℕ} (hn : Small w (fun s => (n s).size)) (hr : Small w r) :
    Small w (fun s => width (tripleConfig (n s) (n s).size (r s))) :=
  pair_small (num_small hn) (pair_small (num_small hn.bits) (num_small hr.bits))

theorem read_small {n r : S → ℕ} {t : S → T} (hn : Small w (fun s => (n s).size))
    (hr : Small w r) (hz : Small w (fun s => width (t s))) :
    Small w (fun s => drawPrice (n s) (r s) (t s)) := by
  have ct (i : ℕ) : Small w (fun _ => i) := .const i
  have z := pair_small (triple_small hn hr) hz
  have c := ((ct 6).mul (hr.mul (draw_small hn hn hr.bits))).add (ct 650)
  have l := ((ct 10).mul c).add (ct 1)
  have y := (hz.add ((ct 12).mul hn)).add (ct 10)
  have d := (((((ct 80).mul ((((ct 4).mul l).add z).add (ct 2))).add
    ((ct 40).mul y)).add c).add ((ct 24).mul l)).add (ct 130)
  have q := cubic_small (Private.Observe.code probe) d
  have p := (q.add (ct 1)).add ((l.mul (q.add (ct 9))).add (ct 1))
  exact (p.add (ct 1)).add (((l.add (ct 2)).add (ct 1)).add (ct 1))

end Local

def localFee (x : FastArgs) (c : ℕ) :=
  let ctx := cache x (c+1)
  let z := width ctx
  drawPrice x.n (x.B^4) ctx + TreeIO.fee introCode (introRoom x.n x.y (span x) z) +
    TreeIO.fee nextCode (decRoom x c) + 25 + unit x.n x.y (span x) z

theorem factor (x : FastArgs) (c : ℕ) :
    roundPrice x c ≤ (span x+2)*localFee x c := by
  let ctx := cache x (c+1)
  let z := width ctx
  let rest := drawPrice x.n (x.B^4) ctx + TreeIO.fee introCode (introRoom x.n x.y (span x) z) +
    TreeIO.fee nextCode (decRoom x c) + 25
  let tick := unit x.n x.y (span x) z
  have h := Nat.le_mul_of_pos_left rest (show 0<span x+2 by omega)
  change drawPrice x.n (x.B^4) ctx + 1 + (TreeIO.fee introCode (introRoom x.n x.y (span x) z)+1+
    ((span x+2)*tick+1))+1+(1+1+TreeIO.fee nextCode (decRoom x c))+2 ≤ (span x+2)*(rest+tick)
  rw [Nat.mul_add]
  unfold rest at h ⊢
  omega

section Size
variable {S : Type} {w : S → ℕ} {x : S → FastArgs} {c : S → ℕ}
theorem terms_small (h : Small w (fun s => fastWeight (x s))) :
    Small w (fun s => (turns (x s)).size) := by
  apply (((Small.const 4).mul h).add (.const 6)).mono
  intro s
  exact (fast_trials_size _ _ _).trans (by unfold fastWeight;omega)

theorem width_small (h : Small w (fun s => fastWeight (x s))) :
    Small w (fun s => (span (x s)+1).size) := by
  apply (h.add (.const 3)).mono
  intro s
  exact (fast_width_size _).trans (by unfold fastWeight;omega)

theorem saved_small (h : Small w (fun s => fastWeight (x s))) (hc : Small w (fun s => (c s).size)) :
    Small w (fun s => width (cache (x s) (c s))) := by
  have hn : Small w (fun s => (x s).n.size) := h.mono fun s => by unfold fastWeight; omega
  have hy : Small w (fun s => (x s).y.size) := h.mono fun s => by unfold fastWeight; omega
  have hb : Small w (fun s => (x s).B^4) := (h.mono (g:=fun s => (x s).B)
    (fun s => by unfold fastWeight; omega)).pow 4
  have hw : Small w (fun s => (span (x s)).size) :=
    (width_small h).mono (fun s => Nat.size_le_size (Nat.le_succ _))
  have hu : Small w (fun s => (upper (x s).y).size) := (hy.add (.const 5)).mono fun _ => upper_size _
  exact pair_small (num_small hc) (pair_small (triple_small hn hb)
    (pair_small (num_small hn) (pair_small (num_small hw) (num_small hu))))

theorem full_small (h : Small w (fun s => fastWeight (x s))) (hc : Small w (fun s => (c s).size)) :
    Small w (fun s => width (full (x s) (c s))) := by
  have hn : Small w (fun s => (x s).n.size) := h.mono fun s => by unfold fastWeight; omega
  have hb : Small w (fun s => (x s).B^4) := (h.mono (g:=fun s => (x s).B)
    (fun s => by unfold fastWeight; omega)).pow 4
  exact pair_small (Small.const (width .nil)) (pair_small (triple_small hn hb) (saved_small h hc))

theorem local_small (h : Small w (fun s => fastWeight (x s)))
    (fit : ∀ s, c s < turns (x s)) : Small w (fun s => localFee (x s) (c s)) := by
  have ct (i : ℕ) : Small w (fun _ => i) := .const i
  have hn : Small w (fun s => (x s).n.size) := h.mono fun _ => by unfold fastWeight;omega
  have hy : Small w (fun s => (x s).y.size) := h.mono fun _ => by unfold fastWeight;omega
  have hb : Small w (fun s => (x s).B^4) := (h.mono (g:=fun s => (x s).B)
    (fun s => by unfold fastWeight;omega)).pow 4
  have hc : Small w (fun s => (c s+1).size) := (terms_small h).mono (fun s => Nat.size_le_size (fit s))
  have hd : Small w (fun s => (c s).size) := hc.mono (fun _ => Nat.size_le_size (Nat.le_succ _))
  have z := saved_small h hc
  have fullW := full_small h hd
  have draw := read_small hn hb z
  have hr := width_small h
  have hw : Small w (fun s => (span (x s)).size) :=
    hr.mono (fun _ => Nat.size_le_size (Nat.le_succ _))
  have ht : Small w (fun s => (span (x s)+1+1).size) := (hr.add (ct 2)).mono (fun s => by
    have := BitYArithmetic.size_add (span (x s)+1) 1
    rw [Nat.size_one] at this
    omega)
  have hu : Small w (fun s => (upper (x s).y).size) := (hy.add (ct 5)).mono fun _ => upper_size _
  have reserve := (((z.add ((ct 20).mul hn)).add ((ct 8).mul hr)).add ((ct 4).mul hu)).add (ct 20)
  have d := (z.add ((ct 12).mul hn)).add (ct 10)
  have report := report_small_fee hn
  have prep := ((((hn.add (ct 2)).pow (BitYSeed.exp discriminant_fast)).add report).add
    ((ct 15).mul hw)).add (ct 230)
  have init := fee_small introCode ((d.add reserve).add prep)
  have endFee := ((ct 15).mul hc).add (ct 70)
  have output := (z.add ((ct 4).mul hn)).add (ct 4)
  have start := (fullW.add ((ct 4).mul hn)).add (ct 36)
  have last := fee_small nextCode ((output.add start).add endFee)
  have prime := round_small hn hr ht hu (native_small hr)
  have localVisits := ((prime.add report).add ((ct 30).mul hr)).add (ct 140)
  have each := fee_small program (((ct 2).mul reserve).add localVisits)
  exact ((((draw.add init).add last).add (ct 25)).add each)
end Size

theorem lap_bound : ∃ d : ℕ, ∀ x : FastArgs, ∀ c < turns x,
    roundPrice x c ≤ (span x + 2)*(fastWeight x+2)^d := by
  let S := (x : FastArgs) × Fin (turns x)
  have h : Small (fun p : S => fastWeight p.1) (fun p => localFee p.1 p.2.val) :=
    local_small (x:=fun p : S => p.1) (c:=fun p => p.2.val) Small.scale (fun p => p.2.isLt)
  obtain ⟨d,e⟩ := h
  exact ⟨d,fun x c hc => (factor x c).trans (Nat.mul_le_mul_left _ (e ⟨x,⟨c,hc⟩⟩))⟩

def perTrial (x : FastArgs) := (span x + 2)*(fastWeight x+2)^lap_bound.choose

end BitTape.Elliptic
#print axioms BitTape.Elliptic.lap_bound
