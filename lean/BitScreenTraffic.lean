module

public import BitScreenPrice
public import ReachedChargedPrivateSlot

@[expose] public section

/-! Astra 6.2. Record exactly the screen reads at the actual private-slot
dispatch. A failed report and a partially read final report are charged.
The source descent is outside the screen record. -/
noncomputable section
namespace BitScreenTraffic
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
open PrivateWordProduct (Records)
open Filter IntegerInputScales
open scoped Classical BigOperators
set_option maxHeartbeats 2900000
set_option maxRecDepth 15000

private theorem none_ne_some {R : Type*} (value : R) : (none : Option R)≠some value :=
  (Option.some_ne_none value).symm

structure Receipt (R : Type*) where
  result : Option (R × List Bool)
  visits : List (Fin 5 × ℕ)

def Receipt.bits {R : Type*} (r : Receipt R) : ℕ := (r.visits.map Prod.snd).sum

def useCount (i : Fin 5) : List (Fin 5 × ℕ) → ℕ
  | [] => 0
  | (j,_)::rest => (if j=i then 1 else 0)+useCount i rest

def Receipt.uses {R : Type*} (r : Receipt R) (i : Fin 5) : ℕ := useCount i r.visits

def Receipt.suffixLength {R : Type*} (r : Receipt R) : ℕ :=
  (r.result.map (fun x=>x.2.length)).getD 0

def receipt {N a : ℕ} (caps : Caps) (gate : ReachedFiveScreenScan.Gate N) :
    List (Fin 5) → Counts → State a → List Bool → Receipt (ScanResult N a)
  | [], used, st, w => ⟨some (ReachedFiveScreenScan.finish caps used st,w),[]⟩
  | i::is, used, st, w =>
    if used.visits i<caps.visits i then
      match (gate i st.remaining st.remaining_pos).read w with
      | none => ⟨none,[(i,w.length)]⟩
      | some (report,rest) =>
        let next := advance st report
        let count := bumpVisit used i
        let item := (i,w.length-rest.length)
        if passes N i next then
          let tail := receipt caps gate is count next rest
          ⟨tail.result,item::tail.visits⟩
        else ⟨some (.discarded count,rest),[item]⟩
    else ⟨some (.stopped (.visit i),w),[]⟩

theorem reader_exact {N a : ℕ} (caps : Caps) (gate : ReachedFiveScreenScan.Gate N)
    (is : List (Fin 5)) (used : Counts) (st : State a) (w : List Bool) :
    (receipt caps gate is used st w).result=(ReachedFiveScreenScan.reached caps gate is used st).read w := by
  induction is generalizing used st w with
  | nil => rfl
  | cons i is ih =>
    by_cases room : used.visits i<caps.visits i
    · simp only [receipt,ReachedFiveScreenScan.reached,if_pos room,Reader.execute_bind]
      cases (gate i st.remaining st.remaining_pos).read w with
      | none => rfl
      | some z =>
        obtain ⟨report,rest⟩ := z
        by_cases good : passes N i (advance st report)
        · simp only [if_pos good,ih]
        · simp only [if_neg good,Reader.read]
    · simp only [receipt,ReachedFiveScreenScan.reached,if_neg room,Reader.read]

private theorem remain_le {A : Type*} (r : Reader A) (w tail : List Bool) (a : A)
    (seen : r.read w = some (a,tail)) : tail.length≤w.length := by
  induction r generalizing w with
  | done _v =>
    have same : w=tail := congrArg Prod.snd (Option.some.inj seen)
    rw [←same]
  | draw _l _r ihL ihR =>
    cases w with
    | nil => simp only [Reader.read,none_ne_some] at seen
    | cons b w =>
      cases b
      · exact (ihL w seen).trans (Nat.le_succ _)
      · exact (ihR w seen).trans (Nat.le_succ _)

private theorem interrupted_le {A : Type*} (r : Reader A) (w : List Bool)
    (seen : r.read w = none) : w.length≤r.depth := by
  induction r generalizing w with
  | done _v => simp only [Reader.read,Option.some_ne_none] at seen
  | draw _l _r ihL ihR =>
    cases w with
    | nil => exact Nat.zero_le _
    | cons b w =>
      cases b
      · exact Nat.succ_le_succ ((ihL w seen).trans (le_max_left _ _))
      · exact Nat.succ_le_succ ((ihR w seen).trans (le_max_right _ _))

theorem bits_exact {N a : ℕ} (caps : Caps) (gate : ReachedFiveScreenScan.Gate N)
    (is : List (Fin 5)) (used : Counts) (st : State a) (w : List Bool) :
    let r := receipt caps gate is used st w
    r.bits+r.suffixLength=w.length := by
  induction is generalizing used st w with
  | nil => simp only [receipt,Receipt.bits,Receipt.suffixLength,Option.map,List.map_nil,List.sum_nil,Option.getD,zero_add]
  | cons i is ih =>
    by_cases room : used.visits i<caps.visits i
    · simp only [receipt,if_pos room]
      cases seen : (gate i st.remaining st.remaining_pos).read w with
      | none => simp only [Receipt.bits,Receipt.suffixLength,Option.map,Option.getD,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,Prod.snd,add_zero]
      | some z =>
        obtain ⟨report,rest⟩ := z
        have len := remain_le _ _ _ _ seen
        by_cases good : passes N i (advance st report)
        · have work := ih (bumpVisit used i) (advance st report) rest
          simp only [if_pos good,Receipt.bits,Receipt.suffixLength,List.map_cons,List.sum_cons,Prod.snd] at work ⊢
          omega
        · simp only [if_neg good,Receipt.bits,Receipt.suffixLength,Option.map,Option.getD,List.map_cons,List.map_nil,
            List.sum_cons,List.sum_nil,Prod.snd,add_zero]
          omega
    · simp only [receipt,if_neg room,Receipt.bits,Receipt.suffixLength,Option.map,Option.getD,List.map_nil,
        List.sum_nil,zero_add]

private theorem bump (used : Counts) (i j : Fin 5) :
    (bumpVisit used i).visits j=used.visits j+(if i=j then 1 else 0) := by
  by_cases same : i=j
  · subst j
    simp [bumpVisit]
  · simp [bumpVisit,same,Ne.symm same]

private theorem bump_allowed (caps : Caps) (used : Counts) (i : Fin 5)
    (before : ∀j,used.visits j≤caps.visits j) (room : used.visits i<caps.visits i) :
    ∀j,(bumpVisit used i).visits j≤caps.visits j := by
  intro j
  rw [bump]
  by_cases same : i=j
  · subst j
    simpa using room
  · simpa only [if_neg same,add_zero] using before j

theorem caps_hold {N a : ℕ} (caps : Caps) (gate : ReachedFiveScreenScan.Gate N)
    (is : List (Fin 5)) (used : Counts) (st : State a) (w : List Bool)
    (before : ∀j,used.visits j≤caps.visits j) :
    ∀j,used.visits j+(receipt caps gate is used st w).uses j≤caps.visits j := by
  induction is generalizing used st w with
  | nil => simpa only [receipt,Receipt.uses,useCount,add_zero] using before
  | cons i is ih =>
    intro j
    by_cases room : used.visits i<caps.visits i
    · have allowed := bump_allowed caps used i before room
      simp only [receipt,if_pos room]
      cases (gate i st.remaining st.remaining_pos).read w with
      | none => simpa only [Receipt.uses,useCount,add_zero,bump] using allowed j
      | some z =>
        obtain ⟨report,rest⟩ := z
        by_cases good : passes N i (advance st report)
        · have later := ih (bumpVisit used i) (advance st report) rest allowed j
          simp only [if_pos good,Receipt.uses,useCount]
          simpa only [Receipt.uses,bump,Nat.add_assoc] using later
        · simpa only [if_neg good,Receipt.uses,useCount,add_zero,bump] using allowed j
    · simpa only [receipt,if_neg room,Receipt.uses,useCount,add_zero] using before j

def scanVisits {N a : ℕ} : ScanResult N a→Option (Fin 5→ℕ)
  | .discarded c | .launch c _ _ => some c.visits
  | .stopped _ => none

/-- Continuing branches commit exactly the recorded number of visits.
Terminal branches still have a charged receipt, even though they do
not return a counter to the next slot. -/
theorem commit {N a : ℕ} (caps : Caps) (gate : ReachedFiveScreenScan.Gate N)
    (is : List (Fin 5)) (used : Counts) (st : State a) (w : List Bool) (after : Fin 5→ℕ)
    (seen : ((receipt caps gate is used st w).result.bind (fun z=>scanVisits z.1))=some after) :
    ∀i,after i=used.visits i+(receipt caps gate is used st w).uses i := by
  induction is generalizing used st w with
  | nil =>
    intro i
    simp only [receipt,Receipt.uses,useCount,add_zero]
    simp only [receipt,Option.bind_some,ReachedFiveScreenScan.finish] at seen
    split at seen
    · split at seen
      · have equal := Option.some.inj seen
        simpa only [bumpLaunch] using (congrFun equal i).symm
      · simp only [scanVisits,none_ne_some] at seen
    · exact (congrFun (Option.some.inj seen) i).symm
  | cons j is ih =>
    intro i
    by_cases room : used.visits j<caps.visits j
    · simp only [receipt,if_pos room] at seen ⊢
      cases readGate : (gate j st.remaining st.remaining_pos).read w with
      | none => simp only [readGate,Option.bind_none,none_ne_some] at seen
      | some pair =>
        obtain ⟨report,rest⟩ := pair
        by_cases good : passes N j (advance st report)
        · have next := ih (bumpVisit used j) (advance st report) rest
            (by simpa only [readGate,if_pos good] using seen) i
          simpa only [readGate,if_pos good,Receipt.uses,useCount,bump,Nat.add_assoc] using next
        · simp only [readGate,if_neg good,Option.bind_some,scanVisits] at seen
          simpa only [readGate,if_neg good,Receipt.uses,useCount,add_zero,bump] using
            (congrFun (Option.some.inj seen) i).symm
    · simp only [receipt,if_neg room,Option.bind_some,scanVisits,none_ne_some] at seen

theorem each_visit {N a : ℕ} (caps : Caps) (gate : ReachedFiveScreenScan.Gate N)
    (price : Fin 5→ℕ) (bounded : ∀i b ap,(gate i b ap).depth≤price i)
    (is : List (Fin 5)) (used : Counts) (st : State a) (w : List Bool) :
    ∀p∈(receipt caps gate is used st w).visits,p.2≤price p.1 := by
  induction is generalizing used st w with
  | nil => simp only [receipt,List.not_mem_nil,false_implies,implies_true]
  | cons i is ih =>
    by_cases room : used.visits i<caps.visits i
    · simp only [receipt,if_pos room]
      cases seen : (gate i st.remaining st.remaining_pos).read w with
      | none =>
        intro p mem
        have eq : p=(i,w.length) := List.mem_singleton.mp mem
        subst p
        exact (interrupted_le _ _ seen).trans (bounded i st.remaining st.remaining_pos)
      | some z =>
        obtain ⟨report,rest⟩ := z
        have len := LiteralIntervalRetry.consumed _ _ _ _ seen
        have spent : w.length-rest.length≤(gate i st.remaining st.remaining_pos).depth := by omega
        have own := spent.trans (bounded i st.remaining st.remaining_pos)
        by_cases good : passes N i (advance st report)
        · intro p mem
          simp only [if_pos good,List.mem_cons] at mem
          rcases mem with same|tail
          · subst p; exact own
          · exact ih (bumpVisit used i) (advance st report) rest p tail
        · intro p mem
          have eq : p=(i,w.length-rest.length) := by simpa only [if_neg good,List.mem_singleton] using mem
          subst p
          exact own
    · simp only [receipt,if_neg room,List.not_mem_nil,false_implies,implies_true]

private theorem sums_by_count (price : Fin 5→ℕ) (visits : List (Fin 5×ℕ)) :
    (visits.map (fun p=>price p.1)).sum=∑i : Fin 5,useCount i visits*price i := by
  induction visits with
  | nil => simp only [List.map_nil,List.sum_nil,useCount,zero_mul,Finset.sum_const_zero]
  | cons p rest ih =>
    obtain ⟨j,b⟩ := p
    have one : (∑i : Fin 5,(if j=i then 1 else 0)*price i)=price j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _mem ne
        simp only [if_neg (Ne.symm ne),zero_mul]
      · intro absent
        exact (absent (Finset.mem_univ j)).elim
    simp only [List.map_cons,List.sum_cons,Prod.fst,useCount,ih,Nat.add_mul,Finset.sum_add_distrib,one]

private theorem sum_le_bill (price : Fin 5→ℕ) (visits : List (Fin 5×ℕ))
    (bounded : ∀p∈visits,p.2≤price p.1) :
    (visits.map Prod.snd).sum≤(visits.map (fun p=>price p.1)).sum := by
  induction visits with
  | nil => exact le_rfl
  | cons p rest ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (bounded p (List.mem_cons_self ..))
      (ih (fun q mem=>bounded q (List.mem_cons_of_mem _ mem)))

theorem bits_le_visits {N a : ℕ} (caps : Caps) (gate : ReachedFiveScreenScan.Gate N)
    (price : Fin 5→ℕ) (bounded : ∀i b ap,(gate i b ap).depth≤price i)
    (is : List (Fin 5)) (used : Counts) (st : State a) (w : List Bool) :
    (receipt caps gate is used st w).bits≤∑i : Fin 5,(receipt caps gate is used st w).uses i*price i :=
  (sum_le_bill price _ (each_visit caps gate price bounded is used st w)).trans_eq (sums_by_count price _)

def price (k N : ℕ) (i : Fin 5) : ℕ :=
  (2*N.size)*(SmallFactorFairTree.bitsPerNode N (LatePrivateCutoffs.baseCutoff k N i) N.size+
    FastEllipticSchedule.trials N (BitScreenPrice.target N i) N.size*(3*(N.size^4*N.size)))

theorem native_depth (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ)
    (i : Fin 5) (a : ℕ) (ap : 0<a) :
    (ReachedNativeFiveScreens.gate rh grh k N i a ap).depth≤price k N i := by
  unfold ReachedNativeFiveScreens.gate
  by_cases fit : a≤N
  · rw [if_pos fit]
    exact (SmallFactorFairBlocks.depth_map _ _).trans (BitScreenPrice.five_depth rh grh k N a i ap fit)
  · rw [if_neg fit]
    exact Nat.zero_le _

/-- The actual prechecks, actual native screen reader, and actual charged
source selector used by the private slot. The copied receipt only bills
screen draws, including the final screen before a rejected slot. -/
def actual {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) (used : Counts) (a : ℕ) (w : List Bool) : Receipt (SlotReply N Records) :=
  if a.Coprime N then
    if ap : 0<a then
      let first := receipt caps (ReachedNativeFiveScreens.gate rh grh k N) printedOrder used (initial a ap) w
      let source := ReachedChargedPrivateSlot.readSource rh grh k N n Q r f xs bad C d
      ⟨first.result.bind (fun z=>(ReachedNumericalSlot.after source z.1).read z.2),first.visits⟩
    else ⟨some (.halted .invalidNorm,w),[]⟩
  else ⟨some (.halted (checkNorm N a),w),[]⟩

theorem actual_exact {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) (used : Counts) (a : ℕ) (w : List Bool) :
    (actual (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps used a w).result=
      (ReachedNumericalSlot.run caps (ReachedNativeFiveScreens.gate rh grh k N)
        (ReachedChargedPrivateSlot.readSource rh grh k N n Q r f xs bad C d) used a).read w := by
  by_cases cop : a.Coprime N
  · by_cases ap : 0<a
    · simp only [actual,ReachedNumericalSlot.run,if_pos cop,dif_pos ap,Reader.execute_bind,reader_exact]
      cases (ReachedFiveScreenScan.reached caps (ReachedNativeFiveScreens.gate rh grh k N)
        printedOrder used (initial a ap)).read w with
      | none => rfl
      | some out => cases out; rfl
    · simp only [actual,ReachedNumericalSlot.run,if_pos cop,dif_neg ap,Reader.read]
  · simp only [actual,ReachedNumericalSlot.run,if_neg cop,Reader.read]

theorem actual_bounds {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) (used : Counts) (a : ℕ) (w : List Bool)
    (before : ∀i,used.visits i≤caps.visits i) :
    let out := actual (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps used a w
    out.bits≤(∑i : Fin 5,out.uses i*price k N i) ∧
      ∀i,used.visits i+out.uses i≤caps.visits i := by
  by_cases cop : a.Coprime N
  · by_cases ap : 0<a
    · simp only [actual,if_pos cop,dif_pos ap]
      exact ⟨bits_le_visits caps _ (price k N) (native_depth rh grh k N) printedOrder used (initial a ap) w,
        caps_hold caps _ printedOrder used (initial a ap) w before⟩
    · simpa only [actual,if_pos cop,dif_neg ap,Receipt.bits,Receipt.uses,useCount,List.map_nil,List.sum_nil,
        add_zero,zero_mul,Finset.sum_const_zero,true_and,le_rfl] using before
  · simpa only [actual,if_neg cop,Receipt.bits,Receipt.uses,useCount,List.map_nil,List.sum_nil,
      add_zero,zero_mul,Finset.sum_const_zero,true_and,le_rfl] using before

def slotVisits {N : ℕ} {R : Type*} : SlotReply N R→Option (Fin 5→ℕ)
  | .retained c _ | .discarded c => some c.visits
  | .halted _ => none

private theorem source_preserves_visits {k N n Q r a : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (result : ScanResult N a) (w : List Bool) (v : Fin 5→ℕ)
    (seen : ((ReachedNumericalSlot.after (ReachedChargedPrivateSlot.readSource rh grh k N n Q r f xs bad C d)
      result).read w).bind (fun z=>slotVisits z.1)=some v) : scanVisits result=some v := by
  cases result with
  | discarded c => exact seen
  | stopped _reason => simp only [ReachedNumericalSlot.after,Reader.read,Option.bind_some,slotVisits,none_ne_some] at seen
  | launch c st _cert =>
    by_cases fit : a≤N
    · simp only [ReachedNumericalSlot.after,if_pos fit,ReachedChargedPrivateSlot.readSource,Reader.execute_bind] at seen
      cases reached : (ReachedPrivateMeterDraft.execute rh grh k N n Q r f xs bad C d st.factors).read w with
      | none => simp only [reached,Option.bind_none,none_ne_some] at seen
      | some answer =>
        obtain ⟨⟨_charge,out⟩,_tail⟩ := answer
        simp only [reached,Reader.read,Option.bind_some,Prod.fst,Prod.snd] at seen
        cases out with
        | failed => exact seen
        | factor _d _proper => simp only [ReachedNativeSourceSlot.verify,Reader.read,Option.bind_some,slotVisits,
            none_ne_some] at seen
        | row rows =>
          change slotVisits (ReachedNativeSourceSlot.verify N Q r a st.factors c (.row rows))=some v at seen
          by_cases fault : PrivateCheckedPhysicalRow.defect N Q r a st.factors (.row rows)
          · simp only [ReachedNativeSourceSlot.verify,if_pos fault,slotVisits] at seen
            exact seen
          · simp only [ReachedNativeSourceSlot.verify,if_neg fault,slotVisits,bumpRow] at seen
            exact seen
    · simpa only [ReachedNumericalSlot.after,if_neg fit,Reader.read,Option.bind_some,slotVisits,scanVisits] using seen

theorem actual_commits {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) (used : Counts) (a : ℕ) (w : List Bool) (v : Fin 5→ℕ)
    (seen : ((actual (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps used a w).result.bind
      (fun z=>slotVisits z.1))=some v) :
    ∀i,v i=used.visits i+(actual (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps used a w).uses i := by
  by_cases cop : a.Coprime N
  · by_cases ap : 0<a
    · let first := receipt caps (ReachedNativeFiveScreens.gate rh grh k N) printedOrder used (initial a ap) w
      simp only [actual,if_pos cop,dif_pos ap] at seen ⊢
      cases got : first.result with
      | none => simp only [first] at got; simp only [got,Option.bind_none,none_ne_some] at seen
      | some pair =>
        obtain ⟨result,rest⟩ := pair
        simp only [first] at got
        simp only [got,Option.bind_some] at seen
        have aligned := source_preserves_visits (k:=k) (Q:=Q) (r:=r) rh grh f xs bad C d result rest v seen
        exact commit caps _ printedOrder used (initial a ap) w v (by simpa only [got,Option.bind_some] using aligned)
    · simp only [actual,if_pos cop,dif_neg ap,Option.bind_some,slotVisits,none_ne_some] at seen
  · simp only [actual,if_neg cop,Option.bind_some,slotVisits,none_ne_some] at seen

private theorem target_size {N : ℕ} (pos : 0<N) (i : Fin 5) : (BitScreenPrice.target N i).size≤N.size := by
  have ratio := (MainRoutedSchedule.xfracRange i).2.trans (by norm_num : (25/36:ℝ)≤1)
  have scaled := mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg (FifthWindowCase.topBits N))
  have le : MainRoutedSchedule.tagBits N i≤FifthWindowCase.topBits N := by
    exact_mod_cast (MainRoutedSchedule.tagApprox (N:=N) i).2.trans (scaled.trans_eq (one_mul _))
  simpa only [BitScreenPrice.target,MainPrivateScreenReports.cutoff,Nat.size_pow] using
    (Nat.add_le_add_right le 1).trans (LateInternalCutoffCost.topPlus pos)

theorem price_stage {k N : ℕ} (pos : 0<N) (i : Fin 5) :
    (price k N i:ℝ)≤24*((N.size:ℝ)+1)^9*BitScreenPrice.stages k N i := by
  let x : ℝ := N.size
  let Y := LatePrivateCutoffs.baseCutoff k N i
  let Z := BitScreenPrice.target N i
  let G : ℝ := LateInternalGatePrices.genus Y
  let E : ℝ := LateInternalGatePrices.elliptic Z
  have x0 : 0≤x := Nat.cast_nonneg _
  have G0 : 0≤G := Nat.cast_nonneg _
  have E0 : 0≤E := Nat.cast_nonneg _
  have x1 : 1≤x+1 := le_add_of_nonneg_left x0
  have size : (Z.size:ℝ)≤x := Nat.cast_le.mpr (target_size pos i)
  have gen : (SmallPart.trials (GuardedCantorRecognition.cutoffBits Y) N.size:ℝ)≤G*x := by
    have width : 0<GuardedCantorRecognition.cutoff Y := Nat.pow_pos (by decide : 0<2)
    have le := Nat.le_mul_of_pos_left (SmallPart.trials (GuardedCantorRecognition.cutoffBits Y) N.size) width
    rw [LateInternalGatePrices.genusExact] at le
    dsimp only [G,x]
    exact_mod_cast le
  have elliptic : (FastEllipticSchedule.trials N Z N.size:ℝ)≤(x+Z.size+1)^2*x*E := by
    have width : 0<FastEllipticSchedule.width Z := Nat.pow_pos (by decide : 0<2)
    have le := Nat.le_mul_of_pos_left (FastEllipticSchedule.trials N Z N.size) width
    rw [LateInternalGatePrices.ellipticExact] at le
    dsimp only [E,x]
    exact_mod_cast le
  have baseBill : (SmallFactorFairTree.bitsPerNode N Y N.size:ℝ)≤8*x*x*G := by
    simp only [SmallFactorFairTree.bitsPerNode,Nat.cast_mul,Nat.cast_ofNat]
    change (SmallPart.trials (GuardedCantorRecognition.cutoffBits Y) N.size:ℝ)*(8*x)≤_
    have width : (0:ℝ)≤8*x := mul_nonneg (by norm_num) x0
    calc
      _ ≤ (G*x)*(8*x) := mul_le_mul_of_nonneg_right gen width
      _ = _ := by ring
  have center : (x+(Z.size:ℝ)+1)^2≤4*(x+1)^2 := by
    have lin : x+(Z.size:ℝ)+1≤2*(x+1) := by linarith only [size]
    have basePos : 0≤x+(Z.size:ℝ)+1 := add_nonneg (add_nonneg x0 (Nat.cast_nonneg _)) zero_le_one
    exact (pow_le_pow_left₀ basePos lin 2).trans_eq (by ring)
  have fastBill : (FastEllipticSchedule.trials N Z N.size:ℝ)*(3*(x^4*x))≤
      (4*(x+1)^2*x*E)*(3*(x^4*x)) :=
    mul_le_mul_of_nonneg_right (elliptic.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right center x0) E0))
        (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg x0 _) x0))
  have p3 : x^3≤(x+1)^9 := (pow_le_pow_left₀ x0 (by linarith : x≤x+1) 3).trans (by
    rw [show (9:ℕ)=3+6 by decide,pow_add]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans x1) 3) (one_le_pow₀ (n := 6) x1))
  have p7 : x^7≤(x+1)^7 := pow_le_pow_left₀ x0 (by linarith) 7
  have baseScaled : (2*x)*(8*x*x*G)≤24*(x+1)^9*G := by
    have mix := mul_le_mul_of_nonneg_left p3 (by norm_num : (0:ℝ)≤16)
    have other := mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ)≤24) (pow_nonneg (zero_le_one.trans x1) 9)
    calc
      _ = (16*x^3)*G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mix.trans other) G0
  have fastScaled : (2*x)*((4*(x+1)^2*x*E)*(3*(x^4*x)))≤24*(x+1)^9*E := calc
    _ = (24*(x+1)^2*x^7)*E := by ring
    _ ≤ (24*(x+1)^2*(x+1)^7)*E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p7
        (mul_nonneg (by norm_num) (sq_nonneg (x+1)))) E0
    _ = _ := by rw [show (9:ℕ)=2+7 by decide,pow_add]; ring
  calc
    _ = (2*x)*((SmallFactorFairTree.bitsPerNode N Y N.size:ℝ)+
        (FastEllipticSchedule.trials N Z N.size:ℝ)*(3*(x^4*x))) := by
      unfold price
      push_cast
      rfl
    _ ≤ (2*x)*(8*x*x*G+(4*(x+1)^2*x*E)*(3*(x^4*x))) :=
      mul_le_mul_of_nonneg_left (add_le_add baseBill fastBill) (mul_nonneg (by norm_num) x0)
    _ ≤ _ := by
      change _≤24*(x+1)^9*(G+E)
      rw [mul_add,mul_add]
      exact add_le_add baseScaled fastScaled

theorem actual_pivot_bound {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ n Q r : ℕ,∀ f : FieldIncidences.Form (n+2),
      ∀ (xs : List (Option ℤ)) (bad : ℤ) (C d columns : ℕ) (used : Counts) (a : ℕ) (w : List Bool),
      (∀i,used.visits i≤(LatePrivateCutoffs.caps k N columns).visits i) →
      ((actual (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d
        (LatePrivateCutoffs.caps k N columns) used a w).bits:ℝ) ≤
        Real.exp ((PrintedScheduleCoefficient.pivot k-1/2000)*H N) := by
  filter_upwards [BitScreenPrice.aggregate late 24 (by norm_num) 9,eventually_gt_atTop (0:ℕ)] with N total pos
  intro n Q r f xs bad C d columns used a w before
  let caps := LatePrivateCutoffs.caps k N columns
  let out := actual (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps used a w
  have path := actual_bounds (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d caps used a w before
  have fits (i : Fin 5) : out.uses i≤caps.visits i := (Nat.le_add_left _ _).trans (path.2 i)
  calc
    _ ≤ ∑i : Fin 5,(out.uses i:ℝ)*(price k N i:ℝ) := by exact_mod_cast path.1
    _ ≤ ∑i : Fin 5,(out.uses i:ℝ)*(24*((N.size:ℝ)+1)^9*BitScreenPrice.stages k N i) :=
      Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (price_stage pos i) (Nat.cast_nonneg _))
    _ = 24*((N.size:ℝ)+1)^9*(∑i : Fin 5,(out.uses i:ℝ)*BitScreenPrice.stages k N i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := total columns out.uses fits

end BitScreenTraffic

set_option linter.hashCommand false in
#print axioms BitScreenTraffic.reader_exact
set_option linter.hashCommand false in
#print axioms BitScreenTraffic.bits_exact
set_option linter.hashCommand false in
#print axioms BitScreenTraffic.caps_hold
set_option linter.hashCommand false in
#print axioms BitScreenTraffic.bits_le_visits
set_option linter.hashCommand false in
#print axioms BitScreenTraffic.actual_exact
set_option linter.hashCommand false in
#print axioms BitScreenTraffic.actual_bounds
set_option linter.hashCommand false in
#print axioms BitScreenTraffic.actual_commits
set_option linter.hashCommand false in
#print axioms BitScreenTraffic.actual_pivot_bound
