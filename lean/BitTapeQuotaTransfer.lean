module

public import BitTapeQuotaEngine
public import BitYWork

@[expose] public section

/-! Transfer a finite comparison-word estimate directly. Only credited
wins on sufficiently long words need a successful stack trace. The
word length need not fit the budget, and no random word is mounted. -/
noncomputable section
namespace BitTape.Quota
open BitTape.Compact (Stack)
open BitZFair (law readPrefix)
open BitXHeap (Safe encode)
open BitZPrice (index)
open PrintedDovetailRound (Factor)
open BitYCutoff (f)
open FairStoppedSuffix.Reader (uniform)
open BitSeededSuccess (scoreRun)
open MeasureTheory
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {N k : ℕ}

def Credit (B : Draw.Block Stack) (N k : ℕ) (w : List Bool) :=
  ∃ s xs d, Draw.Runs B.rule B.start (entry B N (index k N) (f k N)) B.done s xs (f k N) ∧
    xs <+: w ∧ Safe N d ∧ s (.inl .d)=bits (encode N.size d)

def Fits (B : Draw.Block Stack) (N k : ℕ) (ref : List Bool → BitSeededFactor.Phase N) : Prop :=
  ∃ D : ℕ, ∀ (w : List Bool) (d : Factor N) (tail : List Bool), D ≤ w.length →
    ref w=some (some d,tail) → Credit B N k w

def hit (z : BitSeededFactor.Phase N) : Bool :=
  match z with
  | some (some _,_) => true
  | _ => false

theorem score (z : BitSeededFactor.Phase N) : scoreRun z = if hit z then 1 else 0 := by
  rcases z with _|⟨_|d,t⟩ <;> rfl

theorem transfer {B : Draw.Block Stack} {ref : List Bool → BitSeededFactor.Phase N}
    {q : ℝ} {L₀ : ℕ}
    (floor : ∀ L : ℕ, L₀ ≤ L → q ≤ uniform L (fun w => scoreRun (ref w)))
    (fits : Fits B N k ref) : q ≤ (engine B).chance N k := by
  obtain ⟨D,h⟩ := fits
  let L := max L₀ D
  let S := {w : Stream | hit (ref (readPrefix L w))=true}
  have b : q ≤ law.real S := by
    rw [Epoch.law_word L S (fun w => hit (ref w)) (fun _ => Iff.rfl)]
    simpa only [score] using floor L (le_max_left _ _)
  refine b.trans (measureReal_mono ?_)
  intro w hw
  change hit (ref (readPrefix L w))=true at hw
  cases eq : ref (readPrefix L w) with
  | none => rw [eq] at hw; cases hw
  | some z =>
    rcases z with ⟨_|d,t⟩
    · rw [eq] at hw; cases hw
    have long : D ≤ (readPrefix L w).length := by simp [readPrefix,L]
    obtain ⟨s,xs,a,run,⟨ys,e⟩,ok,out⟩ := h _ d t long eq
    have c := Panel.covers w L
    rw [←e] at c
    exact includes B N k w ⟨s,xs,a,run,(Draw.covers_append.mp c).1,ok,out⟩

end BitTape.Quota
#print axioms BitTape.Quota.transfer
