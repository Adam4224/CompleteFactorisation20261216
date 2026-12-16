module

public import RoughSourcedProbeCursor
public import LiteralPublicSquare

@[expose] public section

/-! Astra 6.2. The reached schedule from the accepted integer coefficient
word. The stopped reference consumes the same packed prefix. -/
namespace BitIntegerProbeCursor

open NativeInitializedField NativeMixedLedger RoughInitializedSetupPacket
open MainInternalChildLoop (Outcome)
open Polynomial LiteralPublicOrder
open scoped BigOperators Polynomial

set_option maxHeartbeats 6500000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 6000

/-- Integer first-row expansion. This is evaluated once per field. -/
def determinant : (d : ℕ) → Matrix (Fin d) (Fin d) ℤ → ℤ
  | 0, _ => 1
  | d+1, M => (List.ofFn fun j : Fin (d+1) =>
      (-1 : ℤ)^j.val * M 0 j * determinant d (fun i t => M i.succ (j.succAbove t))).sum

theorem determinant_value (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) :
    determinant d M = M.det := by
  induction d with
  | zero => simp [determinant]
  | succ d ih =>
    rw [determinant, List.sum_ofFn, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun z : ℤ => (-1 : ℤ)^j.val * M 0 j * z)
      (ih (M.submatrix Fin.succ j.succAbove))

def coefficient {d : ℕ} (F : FieldIncidences.Form d) (j : ℕ) : ℤ :=
  if h : j < d+1 then F ⟨j,h⟩ else 0

private theorem coefficient_value {d : ℕ} (F : FieldIncidences.Form d) (j : ℕ) :
    coefficient F j = (NativeSampledPolynomial.ofForm F).coeff j := by
  by_cases h : j<d+1
  · exact (dif_pos h).trans (NativeSampledPolynomial.coeff_at F ⟨j,h⟩).symm
  · exact (dif_neg h).trans (NativeSampledPolynomial.coeff_above F (by omega)).symm

def sylvester (n : ℕ) (F : FieldIncidences.Form (n+2)) :
    Matrix (NativeSylvester.Index n) (NativeSylvester.Index n) ℤ :=
  fun i j =>
    let col : Fin (n+1) ⊕ Fin (n+2) := finSumFinEquiv.symm j
    if i.val=(n+1)+(n+1) then
      col.elim (fun t => if t.val=n then 1 else 0)
        (fun t => if t.val=n+1 then (n+2:ℕ) else 0)
    else
      col.elim (fun t => if t.val≤ i.val then coefficient F (i.val-t.val) else 0)
        (fun t => if t.val≤ i.val then
          coefficient F (i.val-t.val+1)*((i.val-t.val+1:ℕ):ℤ) else 0)

private theorem sylvester_value (n : ℕ) (F : FieldIncidences.Form (n+2)) :
    sylvester n F = NativeSylvester.normalized n (NativeSampledPolynomial.ofForm F) := by
  funext i j
  unfold NativeSylvester.normalized
  by_cases h : i=NativeSylvester.top n
  · subst i
    rw [Matrix.updateRow_self]
    simp [sylvester, NativeSylvester.top, NativeSylvester.topNormalized, NativeSylvester.splitIndex]
  · have h' : i.val≠(n+1)+(n+1) := fun v => h (Fin.ext v)
    rw [Matrix.updateRow_ne h]
    simp only [sylvester, if_neg h', NativeSylvester.matrix, NativeSylvester.column,
      NativeSylvester.splitIndex]
    cases e : (finSumFinEquiv.symm j : Fin (n+1) ⊕ Fin (n+2)) <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr, coeff_mul_X_pow', coeff_derivative,
        coefficient_value, Nat.cast_add, Nat.cast_one]

def low (n : ℕ) (F : FieldIncidences.Form (n+2)) : List ℤ :=
  List.ofFn (fun i : Fin (n+2) => F i.castSucc * F (Fin.last (n+2))^(n+1-i.val))

private theorem low_value {N n : ℕ} (P : Proposal N n) :
    low n P.form = LiteralPhysicalFieldData.low P := rfl

def orderMatrix (l : List ℤ) : Matrix (Fin l.length) (Fin l.length) ℤ :=
  fun i j => (multiply l (LiteralPublicSquare.derivativeWord l)
    (List.replicate j.val 0 ++ [1])).getD i.val 0

private theorem orderEntry (l : List ℤ) (pos : 0<l.length) (i j : Fin l.length) :
    orderMatrix l i j = ((derivative (modulus l)*X^j.val) %ₘ modulus l).coeff i.val := by
  let a := LiteralPublicSquare.derivativeWord l
  let b := List.replicate j.val (0:ℤ) ++ [1]
  have vb : value b=X^j.val := by
    simp only [b,value_append,value_zeros,List.length_replicate,C_1,mul_one,zero_add]
  have h : inOrder l (multiply l a b)=AdjoinRoot.mk (modulus l) (derivative (modulus l)*X^j.val) := by
    rw [multiply_order l a b pos]
    simp only [inOrder,←map_mul,a,LiteralPublicSquare.derivative_value,vb]
  have v := congrArg (AdjoinRoot.modByMonicHom (modulus_lead l).2) h
  rw [reduced_poly l _ (multiply_length l a b pos),AdjoinRoot.modByMonicHom_mk] at v
  change (multiply l a b).getD i.val 0=_
  rw [← coeff_value, v]

private theorem orderDetValue (l : List ℤ) (pos : 0<l.length) :
    determinant l.length (orderMatrix l) =
      (NativeProbeOrderDiscriminant.derivativeMatrix (modulus l)).det := by
  let e : Fin l.length ≃ Fin (modulus l).natDegree := finCongr (modulus_degree l).symm
  rw [determinant_value, ← Matrix.det_submatrix_equiv_self e
    (NativeProbeOrderDiscriminant.derivativeMatrix (modulus l))]
  congr 1
  funext i j
  exact orderEntry l pos i j

def bits (x : ℕ) : ℕ := Nat.log 2 x+1

def numbers (N n : ℕ) (F : FieldIncidences.Form (n+2)) (w : ℕ) :
    RoughReachedSetupData.ProbeNumbers :=
  let d := n+2
  let A := F (Fin.last d)
  let sign := (-1:ℤ)^(d*(d-1)/2)
  let bad := A * (sign * determinant ((n+1)+(n+2)) (sylvester n F))
  let D := bad.natAbs
  let l := low n F
  let G := (sign * determinant l.length (orderMatrix l)).natAbs
  let v := (1+A.natAbs)^d * (1+(List.ofFn fun i : Fin (d+1)=>(F i).natAbs).sum) * (1+w)^d
  let root := if G=0 then 0 else (G-1).sqrt+1
  let h := 2^d*D^d*root*(1+bits root)^(d-1)
  let delta := G^2*8^d*D^d
  let T := 10+N.size+d+bits (2*h)+bits (2*delta)+bits (2*D)+bits (2*G)+bits (2*v)+bits (2*(N.size+1))
  let count := 20*d*(bits (2*h)+Nat.clog 2 (64*(N.size+1))+1)
  ⟨bad,G,v,T,count,N.size^2*d*d.factorial*T^8*(1+bits (64*count))⟩

theorem numbers_value {N n : ℕ} (P : Proposal N n) (w : ℕ) :
    numbers N n P.form w = RoughReachedSetupData.numbers P w := by
  have len : (low n P.form).length=n+2 := List.length_ofFn
  have order := orderDetValue (LiteralPhysicalFieldData.low P) (by
    rw [LiteralPhysicalFieldData.width]; omega)
  have detS : determinant ((n+1)+(n+2)) (sylvester n P.form) =
      (NativeSylvester.normalized n P.f).det :=
    (determinant_value _ _).trans (congrArg (fun M => M.det) (sylvester_value n P.form))
  have ordDeg : (modulus (LiteralPhysicalFieldData.low P)).natDegree=n+2 := by
    rw [←low_value,modulus_degree,len]
  have natSub : n+2-1=n+1 := by omega
  simp only [numbers, RoughReachedSetupData.numbers, detS,
    low_value, order, NativeSylvester.bad, NativeSylvester.discriminant, one_mul, P.leading,
    NativeProbeOrderDiscriminant.discriminantInteger, NativeProbeOrderDiscriminant.ceilingSqrt,
    NativeProbePrintedBudget.precisionInteger, NativeProbePrintedBudget.HInteger,
    NativeProbePrintedBudget.printedCount, NativeProbePrintedBudget.proposalCap,
    NativeProbeHeight.printedNormHeight, NativeProbeHeight.coefficientMass,
    ProbePrintedWindow.precision, List.sum_ofFn, bits, ProbeClassAllowance.bits, ordDeg, natSub]

noncomputable section
open RoughReachedSetupData (ProbeNumbers numbers_exact)

structure Exact {N n : ℕ} (P : Proposal N n) (w : ℕ) (a : ProbeNumbers) : Prop where
  precision : a.precision = NativeProbeParameters.precision P w
  count : a.count = NativeProbeIdealField.count P
  cap : a.cap = NativeProbeIdealField.cap P w

theorem numbers_exact_form {N n : ℕ} (P : Proposal N n) (w : ℕ)
    (F : FieldIncidences.Form (n+2)) (same : F=P.form) :
    Exact P w (numbers N n F w) := by
  rw [same,numbers_value]
  obtain ⟨_,_,_,hp,hc,hq⟩ := numbers_exact P w
  exact ⟨hp,hc,hq⟩

section Field
variable {N n : ℕ} (P : Proposal N n) (w : ℕ)
  (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)

theorem exponent_positive (T : ℕ) (h : T=NativeProbeParameters.precision P w) :
    0<T^8 := h.symm ▸ NativeProbeArrayBits.positive P w

/-- The prefix width comes from the numerical precision. Type transport
identifies the selected tape with the reference population's tape. -/
def raw (T : ℕ) (h : T=NativeProbeParameters.precision P w) (input : List Bool) :
    Option (NativeProbeLiteralField.Raw P w × List Bool) :=
  let b := NativeProbeLiteralField.cycles N
  let packing := (NativeProbePackedBits.packed (T^8) (n+2) b (by omega)).symm.trans
    (NativeProbeFairBits.literal (T^8) (n+2) b (exponent_positive P w T h))
  (RoughRationalPacketPrefix.readBits (NativeProbePackedBits.bitCap (T^8) (n+2) b) input).map
    fun (r,tail) => ((show NativeProbeLiteralField.Raw P w from by
      change NativeProbeLiteralProposal.Tape (2^((NativeProbeParameters.precision P w)^8)) (n+2) b
      rw [← h]
      exact packing r),tail)

theorem raw_value (T : ℕ) (h : T=NativeProbeParameters.precision P w) :
    raw P w T h = RoughProbeTrialReader.rawCursor P w := by
  subst T
  rfl

/-- Use the numerical endpoint in the root and prime code. Proof arguments
tag its result with membership in the prescribed population. -/
def reported (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (T : ℕ) (h : T=NativeProbeParameters.precision P w) (t : NativeProbeLiteralField.Raw P w) :
    Option (NativeProbeIdealField.Population P w) := by
  let f := NativeSampledPolynomial.ofForm F
  let x := 2^(T^8)
  let b := NativeProbeLiteralField.cycles N
  let tape : NativeProbeLiteralProposal.Tape x (n+2) b := by
    rw [show x=NativeProbeIdealField.window P w by simp only [x,h,NativeProbeIdealField.window,
      NativeProbeIdealField.prec,ProbePrintedWindow.xNat]]
    exact t
  have guard : NativeProbeLiteralProposal.Guard f x (n+2) := by
    simpa only [f,same,x,h,NativeProbeIdealField.window,NativeProbeIdealField.prec,ProbePrintedWindow.xNat]
      using NativeProbeLiteralField.physical_guard P w
  let out := NativeProbeOperationalRoots.withPrime f x (n+2) b test correct guard tape
  let out' : Option (SignedCertificates.Probe P.f) := by
    rw [show P.f=f by
      change NativeSampledPolynomial.ofForm P.form=NativeSampledPolynomial.ofForm F
      rw [same]]
    exact out
  refine NativeProbeCappedDraw.tag (fun q=>q∈NativeProbeInitializedTuple.pop P w) out' ?_
  subst F
  subst T
  exact NativeProbeOperational.trial_sound test correct P w t

theorem reported_value (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (T : ℕ) (h : T=NativeProbeParameters.precision P w) :
    reported P w test correct F same T h = RoughProbeTrialReader.reported P w test correct := by
  subst F
  subst T
  rfl

def field (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (a : ProbeNumbers) (ok : Exact P w a) (input : List Bool) :
    Option (Option (NativeProbeIdealField.Tuple P w) × List Bool) :=
  let attempt := RoughProbeTrialReader.firstCursor (raw P w a.precision ok.precision)
    (reported P w test correct F same a.precision ok.precision) a.cap
  (RoughProbeFamilyReader.seqCursor a.count (fun _ => attempt) input).map fun (out,tail) =>
    (out.map (fun x i => x (Fin.cast ok.count.symm i)),tail)

theorem field_value (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (a : ProbeNumbers) (ok : Exact P w a) (input : List Bool) :
    field P w test correct F same a ok input =
      RoughProbeFamilyReader.fieldCursor P w test correct input := by
  rcases a with ⟨bad,G,V,T,c,q⟩
  rcases ok with ⟨hp,hc,hq⟩
  dsimp only at hp hc hq
  subst T
  subst c
  subst q
  simp only [field,raw_value,reported_value,RoughProbeFamilyReader.fieldCursor,
    RoughProbeTrialReader.blockCursor]
  generalize RoughProbeFamilyReader.seqCursor (NativeProbeIdealField.count P)
    (fun _ => RoughProbeTrialReader.firstCursor (RoughProbeTrialReader.rawCursor P w)
      (RoughProbeTrialReader.reported P w test correct) (NativeProbeIdealField.cap P w)) input = a
  rcases a with _ | ⟨out,tail⟩
  · rfl
  · cases out <;> rfl

end Field

def family {N k : ℕ} {n : FieldSlot k→ℕ} (P : (i : FieldSlot k)→Proposal N (n i))
    (F : (i : FieldSlot k)→FieldIncidences.Form (n i+2)) (same : ∀i,F i=(P i).form)
    (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) :=
  RoughProbeFamilyReader.optionCursor k (fun i =>
    let w := LateUniformProbeFamily.width N
    let a := numbers N (n i) (F i) w
    field (P i) w test correct (F i) (same i) a (numbers_exact_form (P i) w (F i) (same i)))

theorem family_value {N k : ℕ} {n : FieldSlot k→ℕ} (P : (i : FieldSlot k)→Proposal N (n i))
    (F : (i : FieldSlot k)→FieldIncidences.Form (n i+2)) (same : ∀i,F i=(P i).form)
    (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) (input : List Bool) :
    family P F same test correct input=RoughProbeFamilyReader.runCursor P test correct input := by
  unfold family RoughProbeFamilyReader.runCursor
  have step : (fun (i : FieldSlot k) bs =>
      field (P i) (LateUniformProbeFamily.width N) test correct (F i) (same i)
        (numbers N (n i) (F i) (LateUniformProbeFamily.width N))
        (numbers_exact_form (P i) _ (F i) (same i)) bs) =
      (fun i => RoughProbeFamilyReader.fieldCursor (P i) (LateUniformProbeFamily.width N) test correct) := by
    funext i bs
    exact field_value (P i) _ test correct _ _ _ _ bs
  rw [← step]

section Reached
open RoughFieldProbeComposition (Records)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)

def recordForm {N n m : ℕ} (p : Records n m) (size : p.2.length=N.size) :
    (i : FieldSlot N.size) → FieldIncidences.Form (LateOpenedFamilyBudget.levels n m i+2)
  | none => p.1.field
  | some j => (p.2.get (Fin.cast size.symm j)).field

variable {k N n m : ℕ} [NeZero N] (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
  (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
  (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N))
  (pool : 0<envSize (fieldHeight k N))
  (widths : ∀i : FieldSlot N.size,
    NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)

theorem recordForm_value (p : Records n m)
    (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p) (i : FieldSlot N.size) :
    recordForm p ok.size i=((RoughSourcedProbeCursor.data S T large jp env pool widths p ok).P i).form := by
  let ordered (j : Fin N.size) := p.2.get (Fin.cast ok.size.symm j)
  have member (j : Fin N.size) : ordered j∈p.2 :=
    List.get_mem _ _
  have forms := RoughReachedSetupData.actual_forms S T large jp env pool p.1 ordered
    ok.mainSupport (fun j=>ok.auxSupport _ (member j)) ok.mainField widths
    (fun j=>ok.auxField _ (member j))
  cases i with
  | none => exact forms.1.symm
  | some j => exact (forms.2 j).symm

def stage {α : Type*} (failed : α) (p : Records n m)
    (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p)
    (after : (D : LateOpenedProbePayoff.Data k N n m) → D.Probes → List Bool →
      RoughSourcedProbeCursor.Phase α) (input : List Bool) : RoughSourcedProbeCursor.Phase α :=
  let D := RoughSourcedProbeCursor.data S T large jp env pool widths p ok
  (family D.P (recordForm p ok.size)
    (recordForm_value S T large jp env pool widths p ok) test correct input).bind fun (out,tail) =>
    out.elim (some (failed,tail)) (fun table => after D table tail)

theorem stage_value {α : Type*} (failed : α) (p : Records n m)
    (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p)
    (after : (D : LateOpenedProbePayoff.Data k N n m) → D.Probes → List Bool →
      RoughSourcedProbeCursor.Phase α) (input : List Bool) :
    stage test correct S T large jp env pool widths failed p ok after input =
      RoughSourcedProbeCursor.probeStage test correct S T large jp env pool widths failed p ok after input := by
  simp only [stage, family_value, RoughSourcedProbeCursor.probeStage]

def dispatch {α : Type*} (failed : α) (found : {d : ℕ // 1<d ∧ d<N ∧ d∣N} → α)
    (after : (D : LateOpenedProbePayoff.Data k N n m) → D.Probes → List Bool →
      RoughSourcedProbeCursor.Phase α) (input : List Bool) : RoughSourcedProbeCursor.Phase α :=
  RoughSourcedProbeCursor.dispatchReached test S T failed found input fun p tail seen =>
    stage test correct S T large jp env pool widths failed p
      (RoughSourcedProbeCursor.certify test correct S T large jp env pool seen) after tail

theorem dispatch_value {α : Type*} (failed : α) (found : {d : ℕ // 1<d ∧ d<N ∧ d∣N} → α)
    (after : (D : LateOpenedProbePayoff.Data k N n m) → D.Probes → List Bool →
      RoughSourcedProbeCursor.Phase α) (input : List Bool) :
    dispatch test correct S T large jp env pool widths failed found after input =
      RoughSourcedProbeCursor.dispatch test correct S T large jp env pool widths failed found after input := by
  simp only [dispatch, RoughSourcedProbeCursor.dispatch, stage_value]

end Reached

end
end BitIntegerProbeCursor

set_option linter.hashCommand false in
#print axioms BitIntegerProbeCursor.numbers_value
set_option linter.hashCommand false in
#print axioms BitIntegerProbeCursor.dispatch_value
