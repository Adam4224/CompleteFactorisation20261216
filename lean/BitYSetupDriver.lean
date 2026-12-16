module

public import BitYSetupFinish

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)


def get (ρ : T) (n : ℕ) := ((fun t : T => t.right.right)^[n] ρ).left

structure Layout (N n m : ℕ) (r : T) (A : ℕ) (bits : List Bool) (next ρ : T) : Prop where
  input : get ρ 17 = num N
  main : get ρ 16 = num n
  aux : get ρ 15 = num m
  records : get ρ 4 = r
  address : get ρ 2 = num A
  tape : get ρ 1 = .bits bits
  rest : get ρ 0 = next

open BitXCode (index)
def packet (d : ℕ) : T := .mk (index (17+d)) (.mk (index (16+d))
  (.mk (index (15+d)) (index (4+d))))

def callback : T :=
  let o := T.fst (.fst .arg)
  .app (.app (.app (.app (.app (.app (.app (index 1) (.fst (.fst o)))
    (capture metadata (packet 1))) (.literal .nil)) (capture form (packet 1)))
    (.literal .nil)) (.literal .nil)) (.snd o)

theorem sizeFast : BitYSeed.Unary Nat.size := BitYSeed.natural.size.fast

def query := probe (index 17) (.app (BitYSeed.unary sizeFast) (index 17))
  (packet 0) (index 2) (index 1)

def body := T.app (.lam (finish callback)) query
def program := lambdas 19 body

variable {k N n m A L K : ℕ} {r t ρ : T} {bits : List Bool}
variable (h : Layout N n m r A bits t ρ)
include h

theorem prepare {z : ℕ} {v : T} (run : Within (driver reportProgram) (ctx N n m r ρ A bits) v z) :
    Within query ρ v (z+(N.size+2)^BitYSeed.exp sizeFast+650) := by
  have a := exact_cost (BitYTrie.frame_counted _ _ h.input)
  have b := exact_cost (BitYTrie.frame_counted _ _ h.main)
  have c := exact_cost (BitYTrie.frame_counted _ _ h.aux)
  have d := exact_cost (BitYTrie.frame_counted _ _ h.records)
  have e := exact_cost (BitYTrie.frame_counted _ _ h.address)
  have f := exact_cost (BitYTrie.frame_counted _ _ h.tape)
  have s : Within (packet 0) ρ (σ N n m r) 115 := a.mk (b.mk (c.mk d))
  exact (invoke a (BitYSeed.unary_count sizeFast a) s e f run).mono (by omega)

theorem pack (u : T) :
    Within (packet 1) (chargedEnv u callback ρ) (σ N n m r) 123 := by
  have a := exact_cost (BitYTrie.frame_counted 18 (num N) (ρ:=chargedEnv u callback ρ) h.input)
  have b := exact_cost (BitYTrie.frame_counted 17 (num n) (ρ:=chargedEnv u callback ρ) h.main)
  have c := exact_cost (BitYTrie.frame_counted 16 (num m) (ρ:=chargedEnv u callback ρ) h.aux)
  have d := exact_cost (BitYTrie.frame_counted 5 r (ρ:=chargedEnv u callback ρ) h.records)
  exact a.mk (b.mk (c.mk d))

variable [NeZero N] {D : Data k N n m} {p : Records n m}
  {next : Runtime D (Option (Factor N) × List Bool)}
  (size : p.2.length=N.size) (same : ∀ i, recordForm p size i=(D.P i).form)
  (aux : ∃ fs,D.auxResult=.row fs)

def runNext {k N n m : ℕ} [NeZero N] {D : Data k N n m} {p : Records n m}
    (size : p.2.length=N.size) (same : ∀ i, recordForm p size i=(D.P i).form)
    (aux : ∃ fs,D.auxResult=.row fs) (next : Runtime D (Option (Factor N) × List Bool))
    (x : D.Probes) (xs : List Bool) :=
  next x (cache N (recordForm p size) (width N))
    (BitPrivateInitializedSlot.cache_eq D.P _ same (width N)) (recordForm p size) same aux xs

theorem after (tab : Installed p size r L K) (hn : RNext D next t)
    (x : D.Probes) (xs : List Bool) (u w : T) (hu : Lookups (Q D.P) (access N.size+15) x u)
    (hw : RL RB xs w) (fee : ℕ) :
    Realizes (RAnswer N) (runNext size same aux next x xs) callback
      (chargedEnv (accepted u w fee) callback ρ) := by
  let z := accepted u w fee
  let v := chargedEnv z callback ρ
  have s := (pack h z).value
  have eq : Realizes (RNext D) next (index 1) v := ⟨t,lookup_frame 1 t h.rest,hn⟩
  have used := eq.app (a:=x) (d:=.fst (.fst (.fst (.fst .arg))))
    ⟨u,Eval.left (Eval.left (Eval.left (Eval.left .arg))),hu.value⟩
  obtain ⟨hf,hy⟩ := form_table (N:=N) (d:=levels n m) tab
  have withY := used.app (a:=cache N (recordForm p size) (width N))
    (d:=capture metadata (packet 1)) ⟨_,.mk .literal s,hy⟩
  have cert := BitPrivateInitializedSlot.cache_eq D.P _ same (width N)
  have withF := (withY.app (erased cert v)).app (a:=recordForm p size)
    (d:=capture form (packet 1)) ⟨_,.mk .literal s,hf⟩
  exact ((withF.app (erased same v)).app (erased aux v)).app (a:=xs)
    (d:=.snd (.fst (.fst .arg))) ⟨w,Eval.right (Eval.left (Eval.left .arg)),hw⟩

theorem result (installed : reportProgram=reportCode) (hr : Rows n m p r) (hn : RNext D next t)
    (ok : Correct) :
    let F := recordForm p size
    let a := cache N F (width N)
    let cert := BitPrivateInitializedSlot.cache_eq D.P F same (width N)
    Realizes (RCharge N) (post (BitProbePaidCursor.family D.P F same a cert ok A bits)
      (runNext size same aux next)) body ρ := by
  obtain ⟨v,z,L,K,tab,run,hv⟩ := every installed size hr D.P same ok A bits ρ
  obtain ⟨y,e,hy⟩ := finish_realizes hv
    (fun x xs u w hx hw => after h size same aux tab hn x xs u w hx hw _)
  exact ⟨y,.app .lam (prepare h run).value e,hy⟩

end
end BitYSetup
#print axioms BitYSetup.result
