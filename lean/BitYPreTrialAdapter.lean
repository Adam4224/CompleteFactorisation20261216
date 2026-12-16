module

public import BitYPreTrial

@[expose] public section

/-! Accept the compiler's eight selector calls, then run the compact
checked packet computation on the resulting dense list. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost GuardedCantorArithmetic
open GenusTwoCompositeDraw (Bits)
open scoped BigOperators

set_option maxRecDepth 12000

def packBits (B : T) : List (Fin 8) → T
  | [] => .literal .nil
  | i::is => .mk (.app B (.literal (num i.val))) (packBits B is)

def PricedSelectors {n : ℕ} (b : Bits n) (f : T) (c : ℕ) : Prop :=
  ∀ i : Fin 8, Call f (num i.val) (num (b i).val) c

theorem pack_counted {n : ℕ} {b : Bits n} {B ρ f : T} {p c : ℕ}
    (h : Within B ρ f p) (calls : PricedSelectors b f c) (is : List (Fin 8)) :
    Within (packBits B is) ρ (rawPacket (is.map fun i => (b i).val)) (is.length*(p+c+3)+1) := by
  induction is with
  | nil => exact (Within.literal (y := .nil)).mono (by simp)
  | cons i is ih =>
    refine (Within.mk ((calls i).run h Within.literal) ih).mono ?_
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

noncomputable def executeBody : T :=
  .app (.mk (.literal checkedTrialBody) (.mk (index 4) (index 3))) (packBits .arg (List.finRange 8))

noncomputable def executeCode : T := .lam (.lam (.lam (.lam (.lam executeBody))))

abbrev callFrame (x body ρ : T) := T.pair x (.pair body ρ)

noncomputable def executeEnv (n z : ℕ) (f ρ : T) : T :=
  callFrame f executeBody (callFrame .nil (.lam executeBody)
    (callFrame .nil (.lam (.lam executeBody)) (callFrame (num z) (.lam (.lam (.lam executeBody)))
      (callFrame (num n) (.lam (.lam (.lam (.lam executeBody)))) ρ))))

theorem execute_body_counted {n z c : ℕ} {b : Bits n} {f ρ : T}
    (pos : 0<n) (big : 1<n) (calls : PricedSelectors b f c) :
    Within executeBody (executeEnv n z f ρ) (reportedTree (BitCantorBudgetedTrial.execute n z pos big b))
      (8*(c+5)+trialCap n z+28) := by
  let env := executeEnv n z f ρ
  have nRep : Within (index 4) env (num n) 10 := indexed 4 rfl
  have zRep : Within (index 3) env (num z) 8 := indexed 3 rfl
  have fn : Within .arg env f 2 := Within.arg
  have eq : (List.finRange 8).map (fun i => (b i).val) = packetValues b := by
    simp only [List.finRange,packetValues,List.map_ofFn,Function.comp_def]
  have packet := pack_counted fn calls (List.finRange 8)
  rw [eq,List.length_finRange] at packet
  exact (Within.app (Within.mk (Within.literal (y := checkedTrialBody)) (Within.mk nRep zRep)) packet
    (trial_body_counted (z := z) pos big b)).mono (by omega)

theorem selector_cost {n : ℕ} {b : Bits n} {f : T}
    (spec : Arrow (RF 8) (fun _ => RF (2^n.size)) b f) : ∃ c, PricedSelectors b f c := by
  classical
  have each (i : Fin 8) : ∃ c, Call f (num i.val) (num (b i).val) c := by
    obtain ⟨x,⟨body,cap,eq,work⟩,rfl⟩ := spec i (num i.val) rfl
    obtain ⟨c,run⟩ := BitXHeap.Tree.counted work
    exact ⟨c,⟨body,cap,eq,exact_cost run⟩⟩
  choose c receipt using each
  refine ⟨∑ i, c i,fun i => (receipt i).mono ?_⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

abbrev ExecuteRel : Rel BitScreenArithmeticGenusPrefix.Trial :=
  Arrow RN (fun n => Arrow RN (fun _ => Arrow (BitXCode.Erased (0<n)) (fun _ => Arrow (BitXCode.Erased (1<n)) (fun _ =>
    Arrow (Arrow (RF 8) (fun _ => RF (2^n.size))) (fun _ => RO (RS RN (proper n)))))))

theorem execute_rule (ρ : T) : Realizes ExecuteRel BitCantorBudgetedTrial.execute executeCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro z _ rfl
  apply Realizes.lam
  rintro pos _ rfl
  apply Realizes.lam
  rintro big _ rfl
  apply Realizes.lam
  intro b f spec
  obtain ⟨c,priced⟩ := selector_cost spec
  refine ⟨_,(execute_body_counted (ρ := ρ) (z := z) pos big priced).value,?_⟩
  cases BitCantorBudgetedTrial.execute n z pos big b with
  | none => rfl
  | some d => exact ⟨num d.val,rfl,rfl⟩

end BitYPre
