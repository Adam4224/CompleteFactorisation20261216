module

public import BitYProbeCountInvocation

@[expose] public section

/-! Keep the inner FinCalls receipt supplied by the physical sequence
driver, including through the count cast. -/
namespace BitYFlag
open BitXCode BitYCost BitYProbeCount BitProbePaidLoops
open NativeInitializedField (Proposal)
open NativeProbeIdealField (Population)
open RoughReachedSetupData (ProbeNumbers)
open BitIntegerProbeCursor (Exact)
open BitProbePaidCursor (report field packet proposalCap report_bound)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
set_option maxRecDepth 24000
set_option maxHeartbeats 700000
noncomputable section

abbrev Indexed {N n : ℕ} (P : Proposal N n) (w : ℕ) :=
  FinCalls (m:=NativeProbeIdealField.count P) (fun _=>RPopulation P w)
    (access (NativeProbeIdealField.count P))

abbrev PricedProbe {N m : ℕ} {n : FieldSlot m→ℕ}
    (P : ∀ i,Proposal N (n i)) (i : FieldSlot m) := Indexed (P i) (width N)

theorem retain {α : Type} {m k : ℕ} (Q : Rel α) (e : m=k) (r : Run (Fin m → α))
    {z : T} (h : RRun (FinCalls (m:=m) (fun _ => Q) (access m)) r z) :
    RRun (FinCalls (m:=k) (fun _ => Q) (access k))
      (r.1.map (fun (o,tail) =>
        (o.map (fun f i => f ⟨i.val,by rw [e]; exact i.isLt⟩),tail)),r.2) z := by
  subst k
  rcases r with ⟨_|⟨_|f,tail⟩,c⟩ <;> exact h


section
variable {N n : ℕ} (P : Proposal N n) (w : ℕ) (correct : Correct) (A : ℕ)
  (F : FieldIncidences.Form (n+2)) (same : F=P.form)
  (a : ProbeNumbers) (ok : Exact P w a)


theorem probe_count (p z c : T) (bits : List Bool) (r : T) (K : ℕ)
    (hr : ReportCalls P w correct A F same a ok r K) :
    ∃ v, Within repeatBody (repeatFrame a.count bits a.cap (rawClosure N n p w a.precision z)
        (packet A N (n+2) a.precision) r c) v (blockPrice N n A F a K) ∧
      RRun (Indexed P w)
        (field P w correct A F same a ok bits) v := by
  obtain ⟨v,hv,rv⟩ := repeat_count (trial P w correct A F same a ok p z r K hr)
    (report_bound P w correct A F same a.precision ok.precision)
    a.count a.cap (packet A N (n+2) a.precision) bits c
  exact ⟨v,hv,retain _ ok.count _ rv⟩

end

theorem probe_call {N n : ℕ} {r p f y ρ : T} {bits : List Bool} (P : Proposal N n) (w : ℕ) (correct : Correct) (A : ℕ)
    (F : FieldIncidences.Form (n+2)) (same : F=P.form) (a : ProbeNumbers) (ok : Exact P w a)
    {B K : ℕ} {u : T} (hy : RNumbers a y)
    (init : Within (reportTerm r) (fieldEnv r N n p w A f y ρ bits) u B)
    (hr : ReportCalls P w correct A F same a ok u K) :
    ∃ v, Call (fieldClosure r N n p w A f y ρ) (.bits bits) v (fieldPrice N n A F a B K) ∧
      RRun (Indexed P w)
        (field P w correct A F same a ok bits) v := by
  let env := fieldEnv r N n p w A f y ρ bits
  have pos : 0 < a.precision^8 := ok.precision.symm ▸ NativeProbeArrayBits.positive P w
  obtain ⟨read,bill⟩ := load_count r p f ρ N n w A bits hy pos
  have args := pre_count (r:=r) (N:=N) (n:=n) (p:=p) (w:=w) (A:=A) (f:=f) (ρ:=ρ) (bits:=bits) hy
  obtain ⟨out,ev,hv⟩ := probe_count P w correct A F same a ok p env (.pair repeatBody env) bits u K hr
  refine ⟨out,Call.body ?_,hv⟩
  exact (Within.app .lam (args.2.1.mk (Within.arg.mk
    (args.2.2.mk (read.mk (bill.mk init))))) ev).mono (by unfold fieldPrice; omega)


theorem probe_invoke {N n w A : ℕ} {P : Proposal N n} {correct : Correct}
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
      RRun (Indexed P w)
        (field P w correct A F same a ok bits) z := by
  obtain ⟨g,hg⟩ := report_init (fieldEnv reportProgram N n p w A f y ρ bits)
  obtain ⟨z,hz,rz⟩ := probe_call P w correct A F same a ok hy hg (reports bits g hg)
  refine ⟨z,?_,rz⟩
  exact (hz.run (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app (Within.app (Within.app (Within.app (Within.app .lam hN .lam)
      hn .lam) hp .lam) hw .lam) hc .lam) hA .lam) hf .lam) hs .lam) ha .lam)
        ho .lam) hb).mono (by omega)


end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.probe_invoke
