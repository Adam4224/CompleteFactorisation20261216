module

public import MainPrivateScreenRepresented
public import Mathlib.Data.Nat.Size
public import MainInternalChildLoop

@[expose] public section

/-! Astra 6.2. Run the source transactions for the actual verified
private factor list. Words retain the prime and its exponent. The tape
for each invocation has the size selected for that very prime. -/
noncomputable section
namespace PrivateFactorSearchLoop
open Finset MainInternalChildLoop
open MainRoutedSchedule (Tagged)
open MainPrivateScreenReports (State launchable)
open scoped Classical
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

def slot (N p : ℕ) : Fin 5 :=
  if Tagged N 0 p then 0 else if Tagged N 1 p then 1 else if Tagged N 2 p then 2
  else if Tagged N 3 p then 3 else 4

theorem slotTagged {N p : ℕ} (known : ∃j, Tagged N j p) : Tagged N (slot N p) p := by
  unfold slot
  split_ifs with h0 h1 h2 h3
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · obtain ⟨i,hi⟩:=known
    fin_cases i <;> simp_all

def Coins (T : ℕ→Type) : SmallPart.Factors→Type
  | [] => PUnit
  | pe::ps => T pe.1×Coins T ps

instance finiteCoins (T : ℕ→Type) [∀p,Fintype (T p)] : ∀s,Fintype (Coins T s)
  | [] => inferInstanceAs (Fintype PUnit)
  | pe::ps =>
    letI : Fintype (Coins T ps) := finiteCoins T ps
    inferInstanceAs (Fintype (T pe.1×Coins T ps))

instance liveCoins (T : ℕ→Type) [∀p,Nonempty (T p)] : ∀s,Nonempty (Coins T s)
  | [] => ⟨PUnit.unit⟩
  | pe::ps =>
    letI : Nonempty (Coins T ps) := liveCoins T ps
    inferInstanceAs (Nonempty (T pe.1×Coins T ps))

def consReturned {N : ℕ} {W : Type} (e : ℕ×ℕ) (w : W) :
    Outcome N (List ((ℕ×ℕ)×W))→Outcome N (List ((ℕ×ℕ)×W))
  | .failed => .failed
  | .factor d ok => .factor d ok
  | .row ws => .row ((e,w)::ws)

def run {N : ℕ} {W : Type} (T : ℕ→Type) (search : (p : ℕ)→T p→Outcome N W) :
    (fs : SmallPart.Factors)→Coins T fs→Outcome N (List ((ℕ×ℕ)×W))
  | [],_ => .row []
  | pe::ps,(x,xs) =>
    match search pe.1 x with
    | .failed => .failed
    | .factor d ok => .factor d ok
    | .row w => consReturned pe w (run T search ps xs)

theorem recorded {N : ℕ} {W : Type} (T : ℕ→Type) (search : (p : ℕ)→T p→Outcome N W)
    (fs : SmallPart.Factors) : ∀bits ws,run T search fs bits=.row ws → ws.map Prod.fst=fs := by
  induction fs with
  | nil => intro _ ws result;cases result;rfl
  | cons pe ps ih =>
    rintro ⟨x,xs⟩ ws result
    cases h : search pe.1 x with
    | failed => simp [run,h] at result
    | factor d ok => simp [run,h] at result
    | row w =>
      cases tail : run T search ps xs with
      | failed => simp [run,h,tail,consReturned] at result
      | factor d ok => simp [run,h,tail,consReturned] at result
      | row out =>
        simp only [run,h,tail,consReturned,Outcome.row.injEq] at result
        subst ws
        simp only [List.map_cons,ih xs out tail]

theorem debit {N : ℕ} {W : Type} (T : ℕ→Type) [∀p,Fintype (T p)]
    (search : (p : ℕ)→T p→Outcome N W) (s : ℕ) (fs : SmallPart.Factors)
    (price : ∀pe∈fs,s*((univ : Finset (T pe.1)).filter (fun x=>(search pe.1 x).failedFlag=true)).card≤
      Fintype.card (T pe.1)) :
    s*((univ : Finset (Coins T fs)).filter (fun x=>(run T search fs x).failedFlag=true)).card≤
      fs.length*Fintype.card (Coins T fs) := by
  induction fs with
  | nil => simp [run,Outcome.failedFlag]
  | cons pe ps ih =>
    classical
    let bad := (univ : Finset (T pe.1)).filter (fun x=>(search pe.1 x).failedFlag=true)
    let tail := (univ : Finset (Coins T ps)).filter (fun x=>(run T search ps x).failedFlag=true)
    have head := price pe (List.mem_cons_self ..)
    have rest := ih (fun e he=>price e (List.mem_cons_of_mem _ he))
    let fails := (univ : Finset (T pe.1×Coins T ps)).filter
      (fun t=>(run T search (pe::ps) t).failedFlag=true)
    have sub : fails⊆(bad×ˢuniv)∪(univ×ˢtail) := by
      rintro ⟨x,xs⟩ hf
      have hh := (mem_filter.mp hf).2
      cases eq : search pe.1 x with
      | failed => exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [eq];rfl⟩,mem_univ _⟩)
      | factor d ok => simp [run,eq,Outcome.failedFlag] at hh
      | row w =>
        have tailFail : (run T search ps xs).failedFlag=true := by
          cases t : run T search ps xs <;> simp_all only [run,eq,t,consReturned,Outcome.failedFlag,Bool.false_eq_true]
        exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,tailFail⟩⟩)
    have count : fails.card ≤ (bad ×ˢ (univ : Finset (Coins T ps))).card + ((univ : Finset (T pe.1)) ×ˢ tail).card :=
      (card_le_card sub).trans (card_union_le _ _)
    simp only [card_product,card_univ] at count
    change s*bad.card≤_ at head
    change s*tail.card≤_ at rest
    change s*fails.card≤(pe::ps).length*Fintype.card (T pe.1×Coins T ps)
    rw [Fintype.card_prod,List.length_cons,Nat.succ_mul]
    calc
      s*fails.card ≤ s*(bad.card*Fintype.card (Coins T ps)+Fintype.card (T pe.1)*tail.card) :=
        Nat.mul_le_mul_left _ count
      _ = (s*bad.card)*Fintype.card (Coins T ps)+Fintype.card (T pe.1)*(s*tail.card) := by ring
      _ ≤ Fintype.card (T pe.1)*Fintype.card (Coins T ps)+Fintype.card (T pe.1)*(ps.length*Fintype.card (Coins T ps)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ head) (Nat.mul_le_mul_left _ rest)
      _ = _ := by ring

theorem lengthPrice (fs : SmallPart.Factors) (ok : ∀pe∈fs,pe.1.Prime ∧ 0<pe.2) :
    2^fs.length≤SmallPart.value fs := by
  induction fs with
  | nil => exact le_rfl
  | cons pe ps ih =>
    obtain ⟨pr,m⟩:=ok pe (List.mem_cons_self ..)
    have two : 2≤pe.1^pe.2 := pr.two_le.trans (by simpa using Nat.pow_le_pow_right pr.pos (show 1≤pe.2 from m))
    change 2^(ps.length+1)≤pe.1^pe.2*SmallPart.value ps
    rw [pow_succ']
    exact Nat.mul_le_mul two (ih (fun e he=>ok e (List.mem_cons_of_mem _ he)))

theorem launchedLength {N a : ℕ} (s : State a) (ready : launchable N s) : s.factors.length≤a.size := by
  have h := lengthPrice s.factors s.valid
  rw [ready.1] at h
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h.trans_lt (Nat.lt_size_self a))).le

end PrivateFactorSearchLoop
#print axioms PrivateFactorSearchLoop.debit
#print axioms PrivateFactorSearchLoop.recorded
