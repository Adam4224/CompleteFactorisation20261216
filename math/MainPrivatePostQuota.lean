module

public import MainPrivatePublicTapeAverage

@[expose] public section

/-! Astra 6.2. The stopped public program can return a verified divisor
during its pivot or reconstruction stage. This reply and the checked
certificate have different success probabilities on the private fibre. -/
noncomputable section
namespace MainPrivatePostQuota
open Finset KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiPhysicalPrivateRow KalaiAdaptiveTranscript MainPrivateStoppedDriver
open MainPrivateObservedLedger MainPrivateStoppedClassLaw MainPrivateJointSign
open RamifiedTranslation
open scoped Classical BigOperators
set_option maxRecDepth 15500
set_option maxHeartbeats 2000000

inductive Reply (N : ℕ) (Cert : Type*) where
  | factor (d : {d : ℕ // proper N d})
  | certificate (c : Cert)
  | failure

def Reply.divisor {N : ℕ} {C : Type*} : Reply N C → Option {d : ℕ // proper N d}
  | .factor d => some d
  | _ => none

def Reply.output {N : ℕ} {C : Type*} : Reply N C → Option C
  | .certificate c => some c
  | _ => none

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
variable {FieldIndex Aux B Payload : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]
variable {n : ℕ}
abbrev Continuation (n : ℕ) :=
  ∀ L : PublicLog u v n Payload, Reply (u*v)
    (ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) L)

variable (post : Continuation (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux) (B:=B)
  (K:=K) (Atom:=Atom) (Probe:=Probe) n)

def terminal (L : PublicLog u v n Payload) :
    Reply (u*v) (ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K)
      (Atom:=Atom) (Probe:=Probe) L) :=
  match L.result with
  | .factor d => .factor d
  | .rows => post L
  | _ => .failure

variable (caps : MainPrivateScreenScan.Caps) (tapes : PublicTapes u v Payload)

def execute (I : Classes u v) (t : Fin n → Classes u v) : Option {d : ℕ // proper (u*v) d} :=
  let L := recorded n caps tapes I (endpointClasses I t)
  match (terminal post L).divisor with
  | some d => some d
  | none => actual I (exactObservedSelector (start n caps tapes I) (fun l => (terminal post l).output)) t

theorem fibre {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v)) (I : Classes u v) :
    let reply := fun t : Fin n → Classes u v => terminal post (recorded n caps tapes I (endpointClasses I t))
    physicalEventMass hK (fun t => (reply t).divisor.isSome) +
        physicalEventMass hK (fun t => (reply t).output.isSome)/2 ≤
      physicalEventMass hK (fun t => (execute post caps tapes I t).isSome) := by
  let D := start n caps tapes I
  let E := Fin n → Classes u v
  let reply (t : E) := terminal post (recorded n caps tapes I (endpointClasses I t))
  let F (t : E) : Prop := (reply t).divisor.isSome
  let C (t : E) : Prop := (reply t).output.isSome
  let select := exactObservedSelector D (fun l => (terminal post l).output)
  let W (t : E) : Prop := C t ∧ (actual I select t).isSome
  have apart (t : E) (f : F t) (c : C t) : False := by
    change (reply t).divisor.isSome = true at f
    change (reply t).output.isSome = true at c
    cases e : reply t <;> simp [e,Reply.divisor,Reply.output] at f c
  have sel (t : E) : C t ↔ (select (endpointClasses I t)).isSome := by
    dsimp only [C,reply,select,exactObservedSelector,selectorFromDriver,recorded,D]
    cases (terminal post (run (start n caps tapes I) (canonical ∘ endpointClasses I t))).output <;> rfl
  have half : physicalEventMass hK C/2≤physicalEventMass hK W := by
    have law := (adaptive_physical_success hK cop I D
      (fun ends => ((terminal post (run D (canonical ∘ ends))).output).map (fromObserved D ends))
      (fun _ => True)).2
    let yes (t : E) : Prop := (select (endpointClasses I t)).isSome ∧ True
    have before : physicalEventMass hK C≤physicalEventMass hK yes :=
      mass_mono hK (fun t c => ⟨(sel t).mp c,trivial⟩)
    have after : physicalEventMass hK (fun t => yes t ∧ (actual I select t).isSome)≤physicalEventMass hK W :=
      mass_mono hK (fun t h => ⟨(sel t).mpr h.1.1,h.2⟩)
    exact ((div_le_div_of_nonneg_right before (by norm_num)).trans law).trans after
  have includeWin (t : E) (h : F t ∨ W t) : (execute post caps tapes I t).isSome := by
    change (match (reply t).divisor with | some d => some d | none => actual I select t).isSome
    cases e : (reply t).divisor with
    | some d => rfl
    | none =>
      rcases h with f | w
      · change (reply t).divisor.isSome = true at f
        simp [e] at f
      · exact w.2
  exact (add_le_add_right half _).trans
    ((mass_disjoint hK F W (fun t f w => apart t f w.1)).symm.le.trans (mass_mono hK includeWin))

theorem fixed_shared_reply {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v)) (I : Classes u v) :
    physicalEventMass hK (fun t =>
      let r := terminal post (recorded n caps tapes I (endpointClasses I t))
      r.divisor.isSome ∨ r.output.isSome)/2 ≤
      physicalEventMass hK (fun t => (execute post caps tapes I t).isSome) := by
  let R := fun t : Fin n → Classes u v => terminal post (recorded n caps tapes I (endpointClasses I t))
  let F := fun t => (R t).divisor.isSome = true
  let C := fun t => (R t).output.isSome = true
  have apart (t) (f : F t) (c : C t) : False := by
    change (R t).divisor.isSome = true at f
    change (R t).output.isSome = true at c
    cases e : R t <;> simp [e,Reply.divisor,Reply.output] at f c
  change physicalEventMass hK (fun t => F t ∨ C t)/2 ≤ _
  rw [mass_disjoint hK F C apart]
  have a := fibre post caps tapes hK cop I
  change physicalEventMass hK F + physicalEventMass hK C/2 ≤ _ at a
  linarith only [a,mass_nonneg hK F]

end MainPrivatePostQuota
