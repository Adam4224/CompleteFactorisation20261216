module

public import BitTapeOpeningPost

@[expose] public section

noncomputable section
namespace BitTape.Opening.Post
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

variable (B : Draw.Block Wide) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

def Rows (k : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N → 16≤M N →
    ∀ [NeZero N], ∃ D : ℕ, ∀ u t : List Bool, D≤t.length → u.length≤limit k N →
      ∀ (r : Ready k N) p, Main.setup r u=some (.row p,[]) →
      ∀ e : Main.setup r (u++t)=some (.row p,t), ∀ d tail,
        (Main.load r rh grh e).Win d tail → Direct B k N u t (s N) ∨ Enter B k N u t (s N)

theorem mounted [NeZero N] (r : Ready k N) {o : MainInternalChildLoop.Outcome N (record k N)}
    (h : Main.setup r w=some (o,t)) :
    ∃ u,w=u++t ∧ u.length≤limit k N ∧ Main.setup r u=some (o,[]) ∧
      Opens k N (SmallDivisor.out (divisor o)) u := by
  obtain ⟨u,e,l,p,v⟩ := setup_run r h
  refine ⟨u,e,l,p,?_⟩
  exact mount.drawRun v (fun _ => rfl) (fun _ => rfl)
    (by rintro (i|i) h;cases h;rfl)

theorem runs {s : ℕ → ℕ} (h : Rows B rh grh k s) :
    Front.Runs (program B) k rh grh (fun N => time k N (s N)) := by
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

theorem rate {a : ℝ} {s : ℕ → ℕ} (late : 15≤k) (h : Rate (X:=fun _ => Unit) a (fun N _ => s N)) :
    Rate (X:=fun _ => Unit) a (fun N _ => time k N (s N)) :=
  (((price_rate late).add (.c 1)).widen h.sign).add (h.add ((Rate.c 3).widen h.sign))

end BitTape.Opening.Post
#print axioms BitTape.Opening.Post.runs
