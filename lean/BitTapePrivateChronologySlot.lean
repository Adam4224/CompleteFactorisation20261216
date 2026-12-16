module

public import BitTapePrivateChronologyData
public import BitTapePrivateChronologyRun

@[expose] public section

/-! Hard bounds on consumed coins for the private screening and descent
of a single accepted endpoint. No asymptotic estimate of the input
padding is required. -/
noncomputable section
namespace BitTape.Private.Chronology
open BitXCode (T)
open BitPrivateInitializedSlot (raw)
open PrivateWordProduct (Records)
open MainPrivateScreenScan (Counts Caps ScanResult printedOrder)
open MainPrivateScreenReports (Report)
open BitDirectPrivateSlots (primes)
open BitReachedDescentCharge (perLaunchBudget)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 850000

variable {k N W : ℕ} {P : Draw.Block Pair.Port} {ctx : T} {src : BitDirectPrivateSlots.Trial N}
  {w t : List Bool} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

theorem coins {I Q : Type} {rule : Draw.Rule I Cell Q} {q r : Q} {m n : Store I Cell}
    {h : ℕ} (run : Draw.Runs rule q m r n w h) : w.length≤h := by
  induction run with
  | refl => exact le_rfl
  | single b e =>
    have z := congrArg (fun v=>v.2.2) e
    simp only [Draw.step] at z
    rw [←z]
    split <;> simp
  | trans _ _ ih ik => exact List.length_append.trans_le (Nat.add_le_add ih ik)
  | mono _ h ih => exact ih.trans h

theorem primes_spend {fs : SmallPart.Factors} {o}
    (entry : Entry.Served P ctx N W src) (legal : FactorScan.Legal N fs)
    (hit : primes src fs w=some (o,t)) :
    w.length ≤ fs.length*perLaunchBudget N+t.length := by
  induction fs generalizing w o t with
  | nil =>
    simp only [primes,Option.some.injEq,Prod.mk.injEq] at hit
    rw [hit.2]
    omega
  | cons p ps ih =>
    obtain ⟨hp,hn,_⟩ := legal p List.mem_cons_self
    simp only [primes] at hit
    rcases e : src p.1 w with _ | ⟨a,x⟩
    · rw [e] at hit; contradiction
    obtain ⟨u,rfl,_,paid⟩ := entry _ hp hn e
    have h := coins paid
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    rw [e] at hit
    cases a with
    | failed | factor =>
      have eq : x=t := (Prod.mk.inj (Option.some.inj hit)).2
      subst t
      omega
    | row z =>
      simp only [Option.bind_some] at hit
      obtain ⟨⟨o',s⟩,g,r⟩ := Option.map_eq_some_iff.mp hit
      have sub := ih (fun q hq=>legal q (List.mem_cons_of_mem p hq)) g
      have eq : s=t := (Prod.mk.inj r).2
      subst t
      omega

def gateRoom (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) :=
  ∑ z : Fin 5 × Fin (4*N+1),
    if h : 0<z.2.val then (ReachedNativeFiveScreens.gate rh grh k N z.1 z.2.val h).depth else 0

theorem gate_spend (pos : 0<N) {j : Fin 5} {a : ℕ} {ha : 0<a} {r : Report N j a}
    (fit : a≤4*N) (hit : BitPrivatePaidScreen.gate rh grh k N j a ha w=some (r,t)) :
    w.length ≤ gateRoom rh grh k N+t.length := by
  rw [BitPrivatePaidScreen.gate_eq rh grh k N pos] at hit
  have h := LiteralIntervalRetry.consumed _ w t r hit
  have b : (ReachedNativeFiveScreens.gate rh grh k N j a ha).depth ≤ gateRoom rh grh k N := by
    let z : Fin 5 × Fin (4*N+1) := (j,⟨a,Nat.lt_succ_of_le fit⟩)
    let f := fun z : Fin 5 × Fin (4*N+1) =>
      if h : 0<z.2.val then (ReachedNativeFiveScreens.gate rh grh k N z.1 z.2.val h).depth else 0
    have hz : f z ≤ ∑ y,f y := Finset.single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) (Finset.mem_univ z)
    simpa only [gateRoom,f,z,dite_eq_left ha] using hz
  omega

theorem scan_spend {pos : 0<N} {a : ℕ} {cap : Caps} {c : Counts} {js : List (Fin 5)}
    {s : MainPrivateScreenReports.State a} {o : ScanResult N a} (fit : a≤4*N)
    (hit : BitLiteralWindowScan.run pos cap (BitPrivatePaidScreen.gate rh grh k N) js c s w=some (o,t)) :
    w.length ≤ js.length*gateRoom rh grh k N+t.length := by
  induction js generalizing w c s with
  | nil =>
    have eq : w=t := (Prod.mk.inj (Option.some.inj hit)).2
    subst t
    omega
  | cons j js ih =>
    rw [List.length_cons,Nat.succ_mul]
    rw [BitLiteralWindowScan.run] at hit
    split at hit
    · obtain ⟨⟨r,u⟩,e,h⟩ := Option.bind_eq_some_iff.mp hit
      have spent := gate_spend pos ((BitYScreen.limits s).2.2.trans fit) e
      dsimp only at h
      split at h
      · have small := ih h
        omega
      · have eq : u=t := (Prod.mk.inj (Option.some.inj h)).2
        subst t
        omega
    · have eq : w=t := (Prod.mk.inj (Option.some.inj hit)).2
      subst t
      omega

def screenRoom (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) :=
  printedOrder.length*gateRoom rh grh k N + N.size*perLaunchBudget N

theorem slot_spend {pos : 0<N} {a : ℕ} {cap : Caps} {c : Counts}
    {Q r : ℕ} {o} (entry : Entry.Served P ctx N W src) (fit : a≤4*N)
    (hit : BitPrivateSlotInput.slotInput pos cap (BitPrivatePaidScreen.gate rh grh k N)
      (BitPrivateSlotInput.sourceInput Q r src) c a w=some (o,t)) :
    w.length ≤ screenRoom rh grh k N+t.length := by
  unfold screenRoom
  unfold BitPrivateSlotInput.slotInput at hit
  split at hit
  · split at hit
    · obtain ⟨⟨reply,u⟩,e,h⟩ := Option.bind_eq_some_iff.mp hit
      have spent := scan_spend fit e
      cases reply with
      | discarded | stopped =>
        have eq : u=t := (Prod.mk.inj (Option.some.inj h)).2
        subst t
        omega
      | launch count state ready =>
        dsimp only at h
        split at h
        · rename_i small
          have v := (Nat.le_mul_of_pos_right (SmallPart.value state.factors) state.remaining_pos).trans
            (state.product.le.trans small)
          have fs := FactorScan.first state.valid v W
          obtain ⟨⟨result,b⟩,sub,r⟩ := Option.map_eq_some_iff.mp h
          have fees := primes_spend entry fs.valid sub
          have bound := Nat.mul_le_mul_right (perLaunchBudget N) fs.size
          simp only [List.length_nil,Nat.add_zero] at bound
          have eq : b=t := (Prod.mk.inj r).2
          subst t
          omega
        · have eq : u=t := (Prod.mk.inj (Option.some.inj h)).2
          subst t
          omega
    · have eq : w=t := (Prod.mk.inj (Option.some.inj hit)).2
      subst t
      omega
  · have eq : w=t := (Prod.mk.inj (Option.some.inj hit)).2
    subst t
    omega

end BitTape.Private.Chronology
#print axioms BitTape.Private.Chronology.slot_spend
