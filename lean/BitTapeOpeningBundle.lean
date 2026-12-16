module

public import BitTapeOpeningRows
public import BitTapePreHitMainBundleFit

@[expose] public section

/-! Opening a physical main attempt before a field-parameter-carrying
row producer. Only the row case requires a producer obligation. -/
noncomputable section
namespace BitTape.Opening.Carry
open BitTape.Compact (Stack bin)
open BitTape.PreHit.Main
open BitTape.PreHit.Main.Front (Wide Mem bank)
open BitTape.PreHit
open BitPublicAttempt (Ready)
open BitXHeap (Safe)
open BitYBackend (Final Rate)
open ReachedVerifiedFactorOutput (Factor)
open FifthIncomingNormalization (M)
open BitYCutoff (f)
open BitZPrice (index)
open Filter
set_option maxHeartbeats 3800000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 200000
variable {k N n : ℕ} {u w t : List Bool}

open Post (parsed program time Direct Opens mounted bypass direct forward)
open BitYDispatch (ceiling)
open BitYBackend (Cost)

variable (B : Draw.Block Wide)
def Enter (k N : ℕ) (u t : List Bool) (n : ℕ) (data : Final k N → List Cell) [NeZero N] : Prop :=
  ∃ (z : Final k N) (c : Store Stack Cell) (xs tail : List Bool) (d : Factor N),
    B.Exec (parsed k N 0 u) (bank c (Joined.initial z)) xs n ∧ c .d=[] ∧
    c .clock=data z ∧ xs++z.call.tail <+: t ∧ (z.scalars.map Prod.fst).Pairwise (·<·) ∧
    Stage.Paid z.call z.call.mark tail ∧ Stage.Completed z d

theorem enter [NeZero N] {data : Final k N → List Cell} (run : Opens k N 0 u) (h : Enter B k N u t n data) :
    Bundle.Enter (program B) k N (u++t) (time k N n) data := by
  obtain ⟨z,c,x,l,d,p,no,params,⟨y,e⟩,rest⟩ := h
  exact ⟨z,c,_,l,d,forward B run p,no,params,⟨y,by simpa only [List.append_assoc] using congrArg (fun l : List Bool => u ++ l) e⟩,rest⟩

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

def Rows (k : ℕ) (s : ℕ → ℕ) (data : Bundle.Data k) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N → 16≤M N →
    ∀ [NeZero N], ∃ D : ℕ, ∀ u t : List Bool, D≤t.length → u.length≤limit k N →
      ∀ (r : Ready k N) p, Main.setup r u=some (.row p,[]) →
      ∀ e : Main.setup r (u++t)=some (.row p,t), ∀ d tail,
        (Main.load r rh grh e).Win d tail → Direct B k N u t (s N) ∨ Enter B k N u t (s N) (data N)

theorem runs {s : ℕ → ℕ} {data : Bundle.Data k} (h : Rows B rh grh k s data) :
    Bundle.Runs (program B) k rh grh (fun N => time k N (s N)) data := by
  filter_upwards [h] with N paid
  intro test good big nz
  obtain ⟨D,g⟩ := paid test good big
  refine ⟨D+limit k N,?_⟩
  intro w len r d tail win
  rcases win with hit|⟨p,t,e,q⟩
  · obtain ⟨u,rfl,_,_,v⟩ := mounted r hit
    exact Or.inl (bypass B v d.property tail _)
  · obtain ⟨u,rfl,l,p',v⟩ := mounted r e
    rw [List.length_append] at len
    rcases g u t (by omega) l r p p' e d tail q with f|f
    · exact Or.inl (direct B v f)
    · exact Or.inr (enter B v f)

variable (P : Block Bundle.Slot)

def Funded (k : ℕ) : Prop :=
  ∃ (data : Bundle.Data k) (a : ℝ) (s : ℕ → ℕ) (q : Cost (Final k)), a<ceiling k ∧ 2*LateAuxiliarySchedule.base k≤a ∧
    Rate (X:=fun _ => Unit) a (fun N _ => s N) ∧ Rate (2*LateAuxiliarySchedule.base k) q ∧
    Rows B rh grh k s data ∧ Bundle.Fields P k q data

theorem certified (region : BitProbeZeroFree.ZeroFree)
    (often : ∃ᶠ k : ℕ in atTop, Funded B rh grh P k) :
    DFS.Certified (Node.block (Mix.engine (Bundle.producer (program B) P) Pre.block))
      ((64/9:ℝ)^(1/3:ℝ)) := by
  apply Bundle.certified region
  apply (often.and_eventually (eventually_ge_atTop 15)).mono
  rintro j ⟨⟨data,a,s,q,gap,le,h,g,u,v⟩,late⟩
  exact ⟨data,a,_,q,gap,le,Post.rate late h,g,runs B rh grh u,v⟩

end BitTape.Opening.Carry
#print axioms BitTape.Opening.Carry.certified
