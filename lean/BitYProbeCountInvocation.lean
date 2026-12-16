module

public import BitYProbeCountAdapter
public import BitYPreAuto

@[expose] public section

/-! Counted invocation of the installed field program on every input
stream, with the report call boundary stated explicitly. -/
namespace BitYProbeCount
open BitXCode BitYCost
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers)
open BitIntegerProbeCursor (Exact)
open BitProbePaidCursor (field)
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

noncomputable abbrev reportProgram := YPrograms.code.BitProbePaidCursor.report

theorem report_init (env : T) :
    ∃ u, Within (reportTerm reportProgram) env u 220 := by
  have hw := within_eval% (reportTerm reportProgram) at env using []
  exact ⟨_,hw.mono (by decide)⟩

def ReportReady {N n : ℕ} (P : Proposal N n) (w : ℕ) (correct : Correct)
    (A : ℕ) (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (a : ProbeNumbers) (ok : Exact P w a) (p f y ρ : T) (K : ℕ) :=
  ∀ (bits : List Bool) (u : T), Within (reportTerm reportProgram)
    (fieldEnv reportProgram N n p w A f y ρ bits) u 220 →
    ReportCalls P w correct A F same a ok u K

theorem invoke {N n w A : ℕ} {P : Proposal N n} {correct : Correct}
    {F : FieldIncidences.Form (n+2)} {same : F=P.form}
    {a : ProbeNumbers} {ok : Exact P w a}
    {p f y ρ : T} {bits : List Bool} {K : ℕ}
    {N' n' p' w' c' A' F' s' a' o' b' : T}
    {i j k l m o r s t u v : ℕ}
    (hN : Within N' ρ (num N) i) (hn : Within n' ρ (num n) j)
    (hp : Within p' ρ p k) (hw : Within w' ρ (num w) l)
    (hc : Within c' ρ .nil m) (hA : Within A' ρ (num A) o)
    (hf : Within F' ρ f r) (hs : Within s' ρ .nil s)
    (ha : Within a' ρ y t) (ho : Within o' ρ .nil u) (hb : Within b' ρ (.bits bits) v)
    (hy : RNumbers a y) (reports : ReportReady P w correct A F same a ok p f y ρ K) :
    ∃ z, Within
        (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app
          YPrograms.code.BitProbePaidCursor.field N') n') p') w') c') A') F') s') a') o') b') ρ z
        (i+j+k+l+m+o+r+s+t+u+v+fieldPrice N n A F a 220 K+22) ∧
      RRun (Arrow (RF (NativeProbeIdealField.count P)) (fun _ => RPopulation P w))
        (field P w correct A F same a ok bits) z := by
  obtain ⟨g,hg⟩ := report_init (fieldEnv reportProgram N n p w A f y ρ bits)
  obtain ⟨z,hz,rz⟩ := field_call P w correct A F same a ok hy hg (reports bits g hg)
  refine ⟨z,?_,rz⟩
  exact (hz.run (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app (Within.app (Within.app (Within.app (Within.app .lam hN .lam)
      hn .lam) hp .lam) hw .lam) hc .lam) hA .lam) hf .lam) hs .lam) ha .lam)
        ho .lam) hb).mono (by omega)

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.invoke
