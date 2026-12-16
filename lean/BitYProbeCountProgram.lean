module

public import BitYProbeCountField

@[expose] public section

/-! The ten-argument field specialization and its final bit-stream call.
The only unpriced component in this module is the supplied numerical
report code, whose invocation cost is a separate parameter. -/
namespace BitYProbeCount
open BitXCode BitYCost
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers)
open BitIntegerProbeCursor (Exact)
open BitProbePaidCursor (report field packet)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def pre := T.fst (.snd (.snd (.snd (BitXCode.index 2))))
def draws := T.fst (.snd (.snd (.snd (.snd (BitXCode.index 2)))))
def limit := T.fst (.snd (.snd (.snd (.snd (.snd (BitXCode.index 2))))))

open BitXCode (index) in
def reportTerm (r : T) : T :=
  .app (.app (.app (.app (.app (.app (.app (.app (.app (.app r
    (index 10)) (index 9)) (index 8)) (index 7)) (.literal .nil))
    (index 5)) (index 4)) (.literal .nil)) pre) (.literal .nil)

open BitXCode (index) in
noncomputable def readerTerm : T :=
  .app (.app (.app (.app (.app (.app rawCode (index 10)) (index 9)) (index 8))
    (index 7)) pre) (.literal .nil)

open BitXCode (index) in
noncomputable def billTerm : T :=
  .app (.lam billCode) (.mk (.mk (index 10) (.mk (index 9) pre)) (index 5))

noncomputable def fieldBody (r : T) : T :=
  .app (.lam repeatBody) (.mk draws (.mk .arg
    (.mk limit (.mk readerTerm (.mk billTerm (reportTerm r))))))

noncomputable def fieldCode (r : T) := lambdas 11 (fieldBody r)

noncomputable def fieldClosure (r : T) (N n : ℕ) (p : T) (w A : ℕ) (f y ρ : T) :=
  let z := fieldBody r
  T.pair z (frame .nil (lambdas 1 z) (frame y (lambdas 2 z)
    (frame .nil (lambdas 3 z) (frame f (lambdas 4 z) (frame (num A) (lambdas 5 z)
      (frame .nil (lambdas 6 z) (frame (num w) (lambdas 7 z) (frame p (lambdas 8 z)
        (frame (num n) (lambdas 9 z) (frame (num N) (lambdas 10 z) ρ))))))))))

noncomputable def fieldEnv (r : T) (N n : ℕ) (p : T) (w A : ℕ) (f y ρ : T)
    (bits : List Bool) := T.pair (.bits bits) (fieldClosure r N n p w A f y ρ)

variable {N n w A : ℕ} {P : Proposal N n} {correct : Correct}
  {F : FieldIncidences.Form (n+2)} {same : F=P.form}
  {a : ProbeNumbers} {ok : Exact P w a}
  {r p f y ρ : T} {bits : List Bool}

theorem pre_count (hy : RNumbers a y) :
    Within pre (fieldEnv r N n p w A f y ρ bits) (num a.precision) 10 ∧
    Within draws (fieldEnv r N n p w A f y ρ bits) (num a.count) 11 ∧
    Within limit (fieldEnv r N n p w A f y ρ bits) (num a.cap) 12 := by
  have z := exact_cost (BitYTrie.frame_counted 2 y (ρ:=fieldEnv r N n p w A f y ρ bits) rfl)
  exact ⟨hy.2.2.2.1 ▸ z.snd.snd.snd.fst,hy.2.2.2.2.1 ▸ z.snd.snd.snd.snd.fst,
    hy.2.2.2.2.2.1 ▸ z.snd.snd.snd.snd.snd.fst⟩

theorem load_count (r p f ρ : T) (N n w A : ℕ) (bits : List Bool) (hy : RNumbers a y)
    (pos : 0 < a.precision^8) :
    let env := fieldEnv r N n p w A f y ρ bits
    Within readerTerm env (rawClosure N n p w a.precision env) 100 ∧
    Within billTerm env (num (packet A N (n+2) a.precision)) (billPrice N n A a.precision+70) := by
  let env := fieldEnv r N n p w A f y ρ bits
  have x := exact_cost (BitYTrie.frame_counted 10 (num N) (ρ:=env) rfl)
  have d := exact_cost (BitYTrie.frame_counted 9 (num n) (ρ:=env) rfl)
  have z := exact_cost (BitYTrie.frame_counted 8 p (ρ:=env) rfl)
  have v := exact_cost (BitYTrie.frame_counted 7 (num w) (ρ:=env) rfl)
  have u := exact_cost (BitYTrie.frame_counted 5 (num A) (ρ:=env) rfl)
  have h : Within pre env (num a.precision) 10 := (pre_count hy).1
  have receipt := Within.app .lam ((x.mk (d.mk h)).mk u) (bill_count N n A a.precision pos (.pair billCode env))
  refine ⟨raw_partial w a.precision x d z v h .literal,receipt.mono ?_⟩
  omega

theorem report_rule (rr : ∀ c, Realizes RReport (@report) r c)
    (hp : RProposal N n P p) (hf : Arrow (RF (n+2+1)) (fun _ => RI) F f)
    (hy : RNumbers a y) (correct : Correct) (same : F=P.form) (ok : Exact P w a)
    (A : ℕ) (bits : List Bool) (ρ : T) :
    Realizes (RRep P w) (report P w correct A F same a.precision ok.precision)
      (reportTerm r) (fieldEnv r N n p w A f y ρ bits) := by
  let env := fieldEnv r N n p w A f y ρ bits
  have h : Within pre env (num a.precision) 10 := (pre_count hy).1
  have t := (rr env).app (a:=N) (d:=BitXCode.index 10) ⟨_,lookup_frame 10 (num N) rfl,rfl⟩
  have d := t.app (a:=n) (d:=BitXCode.index 9) ⟨_,lookup_frame 9 (num n) rfl,rfl⟩
  have z := d.app (a:=P) (d:=BitXCode.index 8) ⟨_,lookup_frame 8 p rfl,hp⟩
  have v := z.app (a:=w) (d:=BitXCode.index 7) ⟨_,lookup_frame 7 (num w) rfl,rfl⟩
  have u := (v.app (erased correct env)).app (a:=A) (d:=BitXCode.index 5)
    ⟨_,lookup_frame 5 (num A) rfl,rfl⟩
  have l := u.app (a:=F) (d:=BitXCode.index 4) ⟨_,lookup_frame 4 f rfl,hf⟩
  exact ((l.app (erased same env)).app (a:=a.precision) (d:=pre)
    ⟨_,h.value,rfl⟩).app (erased ok.precision env)


theorem field_realizes (rr : ∀ c, Realizes RReport (@report) r c) (z : T) :
    Realizes RField (@field) (fieldCode r) z := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro P p hp
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  rintro correct _ rfl
  apply Realizes.lam
  rintro A _ rfl
  apply Realizes.lam
  intro F f hf
  apply Realizes.lam
  rintro same _ rfl
  apply Realizes.lam
  intro a y hy
  apply Realizes.lam
  rintro ok _ rfl
  apply Realizes.lam
  intro bits b hb
  rw [input_eq hb]
  let env := fieldEnv r N n p w A f y z bits
  obtain ⟨u,eu,hu⟩ := report_rule rr hp hf hy correct same ok A bits z
  have pos : 0 < a.precision^8 := ok.precision.symm ▸ NativeProbeArrayBits.positive P w
  obtain ⟨read,bill⟩ := load_count r p f z N n w A bits hy pos
  have args := pre_count (r:=r) (N:=N) (n:=n) (p:=p) (w:=w) (A:=A) (f:=f) (ρ:=z) (bits:=bits) hy
  obtain ⟨out,ev,hv⟩ := field_run P w correct A F same a ok p env (.pair repeatBody env) bits u hu
  exact ⟨out,.app .lam (.mk args.2.1.value
    (.mk .arg (.mk args.2.2.value (.mk read.value (.mk bill.value eu))))) ev,hv⟩

noncomputable def fieldPrice (N n A : ℕ) (F : FieldIncidences.Form (n+2)) (a : ProbeNumbers)
    (B K : ℕ) :=
  B + billPrice N n A a.precision + blockPrice N n A F a K + 210

theorem field_call (P : Proposal N n) (w : ℕ) (correct : Correct) (A : ℕ)
    (F : FieldIncidences.Form (n+2)) (same : F=P.form) (a : ProbeNumbers) (ok : Exact P w a)
    {B K : ℕ} {u : T} (hy : RNumbers a y)
    (init : Within (reportTerm r) (fieldEnv r N n p w A f y ρ bits) u B)
    (hr : ReportCalls P w correct A F same a ok u K) :
    ∃ v, Call (fieldClosure r N n p w A f y ρ) (.bits bits) v (fieldPrice N n A F a B K) ∧
      RRun (Arrow (RF (NativeProbeIdealField.count P)) (fun _ => RPopulation P w))
        (field P w correct A F same a ok bits) v := by
  let env := fieldEnv r N n p w A f y ρ bits
  have pos : 0 < a.precision^8 := ok.precision.symm ▸ NativeProbeArrayBits.positive P w
  obtain ⟨read,bill⟩ := load_count r p f ρ N n w A bits hy pos
  have args := pre_count (r:=r) (N:=N) (n:=n) (p:=p) (w:=w) (A:=A) (f:=f) (ρ:=ρ) (bits:=bits) hy
  obtain ⟨out,ev,hv⟩ := field_count P w correct A F same a ok p env (.pair repeatBody env) bits u K hr
  refine ⟨out,Call.body ?_,hv⟩
  exact (Within.app .lam (args.2.1.mk (Within.arg.mk
    (args.2.2.mk (read.mk (bill.mk init))))) ev).mono (by unfold fieldPrice; omega)

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.field_call
set_option linter.hashCommand false in
#print axioms BitYProbeCount.field_realizes
