module

public import BitTapeProbeFit
public import BitTapeOpeningBundle

@[expose] public section

/-! Remove both setup and probe sampling from the front obligation.
Each later success needs only a prefix of the unread suffix. -/
noncomputable section
namespace BitTape.Probe.Rest
open BitTape.Compact (Stack bin)
open BitTape.PreHit.Main
open BitTape.PreHit.Main.Front (Wide Mem bank)
open BitTape.PreHit
open BitPublicAttempt (Ready)
open BitXHeap (Safe)
open BitYBackend (Final Rate Cost)
open ReachedVerifiedFactorOutput (Factor)
open FifthIncomingNormalization (M)
open BitYDispatch (ceiling)
open LateAuxiliarySchedule (base)
open Filter
set_option maxHeartbeats 4800000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 200000
variable {k N n K q : ℕ} {u w t v : List Bool}
open BitTape.Opening.Post (mount parsed)

def observed (k N : ℕ) (u v : List Bool) :=
  bank (stage₃ k N u v) (fun _ => [])

variable (B : Draw.Block Wide)

def produce := (Opening.Post.mount.drawSub block).seq B
def price (k K q N n : ℕ) := time k K q N+1+n

def Direct (k N : ℕ) (u v t : List Bool) (n : ℕ) : Prop :=
  ∃ (m : Mem) (xs : List Bool) (d : ℕ), B.Exec (observed k N u v) m xs n ∧ xs <+: t ∧ Safe N d ∧
    m (.inl .x)=bin N ∧ m (.inl .d)=bin d

def Enter (k N : ℕ) (u v t : List Bool) (n : ℕ) (data : Final k N → List Cell) [NeZero N] : Prop :=
  ∃ (z : Final k N) (c : Store Stack Cell) (xs tail : List Bool) (d : Factor N),
    B.Exec (observed k N u v) (bank c (Joined.initial z)) xs n ∧ c .d=[] ∧
    c .clock=data z ∧ xs++z.call.tail <+: t ∧ (z.scalars.map Prod.fst).Pairwise (·<·) ∧
    Stage.Paid z.call z.call.mark tail ∧ Stage.Completed z d

abbrev Scanned (k K q N : ℕ) (u v : List Bool) :=
  (Opening.Post.mount.drawSub block).Exec (parsed k N 0 u) (observed k N u v) v (time k K q N)

theorem direct (run : Scanned k K q N u v) (h : Direct B k N u v t n) :
    Opening.Post.Direct (produce B) k N u (v++t) (price k K q N n) := by
  obtain ⟨m,x,d,p,⟨y,e⟩,safe,a,b⟩ := h
  exact ⟨m,_,d,run.seq p,⟨y,by rw [List.append_assoc,e]⟩,safe,a,b⟩

theorem enter [NeZero N] {data : Final k N → List Cell} (run : Scanned k K q N u v)
    (h : Enter B k N u v t n data) :
    Opening.Carry.Enter (produce B) k N u (v++t) (price k K q N n) data := by
  obtain ⟨z,c,x,l,d,p,no,params,⟨y,e⟩,rest⟩ := h
  exact ⟨z,c,_,l,d,run.seq p,no,params,⟨y,by simpa only [List.append_assoc] using congrArg (fun l : List Bool => v ++ l) e⟩,rest⟩

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

def Capture (k : ℕ) (s : ℕ → ℕ) (data : Bundle.Data k) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N → 16≤M N →
    ∀ [NeZero N], ∃ D : ℕ, ∀ u v t : List Bool, D≤t.length → u.length≤Opening.limit k N →
      ∀ (r : Ready k N) p, Main.setup r u=some (.row p,[]) →
      ∀ e : Main.setup r (u++(v++t))=some (.row p,v++t),
        let l := Main.load r rh grh e
        ∀ x, (family l).read v=some (some x,[]) → l.probes=some (some x,t) →
          ∀ d tail, (l.stage x t).Win d tail →
          Direct B k N u v t (s N) ∨ Enter B k N u v t (s N) (data N)

theorem rows {s : ℕ → ℕ} {data : Bundle.Data k} (valid : ∀ᶠ N in atTop, Valid k K q N)
    (h : Capture B rh grh k s data) :
    Opening.Carry.Rows (produce B) rh grh k (fun N => price k K q N (s N)) data := by
  filter_upwards [h,valid] with N paid ok
  intro test good big nz
  obtain ⟨D,g⟩ := paid test good big
  refine ⟨D+bound k K q N,?_⟩
  intro u w len small r p hit e d tail win
  obtain ⟨x,t,f,z⟩ := win
  obtain ⟨v,eq,l,y,run⟩ := received ok r hit (Main.load r rh grh e) rfl small f
  change w=v++t at eq
  subst w
  rw [List.length_append] at len
  have sc : Scanned k K q N u v :=
    Opening.Post.mount.drawRun run (fun _ => rfl) (fun _ => rfl) (by rintro (i|i) h;cases h;rfl)
  rcases g u v t (by omega) small r p hit e x y f d tail z with a|a
  · exact .inl (direct B sc a)
  · exact .inr (enter B sc a)

end BitTape.Probe.Rest
#print axioms BitTape.Probe.Rest.rows
