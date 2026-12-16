module

public import FairTonelliSearch
public import FairCursorProduct

@[expose] public section

/-! Astra 6.2. Original-law probability of obtaining all the physical
prime-power tables, including ramified and binary primes. A zero-size
table is a valid outcome of preparation. -/
namespace LiteralRootTables
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiLocalRootProgram KalaiLocalRootCRT KalaiRamifiedRoots KalaiTonelli
open KalaiTonelliSearch

private theorem unit_reader (p : ℕ) [Fact p.Prime] (odd : p≠2) (D : ℤ)
    (unit : ¬(p:ℤ)∣D) (k b t : ℕ) :
    ∃r,fits r (prepareUnit p odd D unit k b t) := by
  by_cases he : fastPow (D:ZMod p) (p/2)=1
  · let convert := fun z : Option (ZMod p) =>
      z.bind fun x=>(baseRoot p D x).map (fun a=>signCode odd unit a k)
    refine ⟨mapped (FairTonelliSearch.reader p b t) convert,
      t*(b*Nat.clog 2 (p-1)),fun w room=>?_⟩
    rw [mapped,execute_bind,FairTonelliSearch.concrete p b t w room]
    cases hx : search p b t w with
    | mk z tail => cases z <;> simp only [prepareUnit,dif_pos he,hx,Reader.read,convert] <;> rfl
  · refine ⟨.done ((prepareUnit p odd D unit k b t []).1),0,fun w _=>?_⟩
    simp [prepareUnit,he,Reader.read]

theorem realizes (p : ℕ) [Fact p.Prime] (D : ℤ) (e b t : ℕ) :
    ∃r, fits r (prepare p D e b t) := by
  by_cases hp : p=2
  · subst p
    exact ⟨.done (some (binaryCode D e)),0,fun _ _=>rfl⟩
  let v:=strip p e D
  obtain ⟨ve,eqn,u⟩:=strip_spec p e D
  by_cases full : v.1=e
  · refine ⟨.done ((prepare p D e b t []).1),0,fun w _=>?_⟩
    simp only [prepare,dif_neg hp,show (strip p e D).1=e from full,dif_pos,Reader.read]
  by_cases odd : v.1%2=1
  · refine ⟨.done ((prepare p D e b t []).1),0,fun w _=>?_⟩
    simp only [prepare,dif_neg hp,show (strip p e D).1≠e from full,dif_neg,
      show (strip p e D).1%2=1 from odd,dif_pos,Reader.read,dite_false]
  have lt : v.1<e := lt_of_le_of_ne ve full
  let j:=v.1/2
  let k:=e-v.1-1
  have dup : 2*j=v.1 := by dsimp [j];omega
  have height : k+1+2*j=e := by dsimp [k];omega
  have factor : D=(p:ℤ)^(2*j)*v.2 := by rw [dup];exact eqn
  let extend := fun c : Code v.2 (p^(k+1)) =>
    height ▸ liftCode (Fact.out : p.Prime) factor c
  obtain ⟨r,B,hr⟩:=unit_reader p hp v.2 (u lt) k b t
  refine ⟨mapped r (Option.map extend),B,fun w room=>?_⟩
  rw [mapped,execute_bind,hr w room]
  simp only [prepare,dif_neg hp,show (strip p e D).1≠e from full,dif_neg,
    show (strip p e D).1%2≠1 from odd,Reader.read]
  rfl

noncomputable def chance (b t : ℕ) : ℝ := max 0 (1-2*(1/2:ℝ)^b-(1/2:ℝ)^t)

theorem chance_bounds (b t : ℕ) : 0≤chance b t ∧ chance b t≤1 := by
  refine ⟨le_max_left _ _,max_le zero_le_one ?_⟩
  linarith only [pow_nonneg (by norm_num : (0:ℝ)≤1/2) b,pow_nonneg (by norm_num : (0:ℝ)≤1/2) t]

theorem single (p : ℕ) [Fact p.Prime] (D : ℤ) (e b t : ℕ) :
    ∃r, fits r (prepare p D e b t) ∧ chance b t≤r.mean FairCursorProduct.live := by
  by_cases hp : p=2
  · subst p
    exact ⟨.done (some (binaryCode D e)),⟨0,fun _ _=>rfl⟩,(chance_bounds b t).2⟩
  obtain ⟨r,fit⟩:=realizes p D e b t
  refine ⟨r,fit,max_le (FairTonelliSearch.bounds r).1 ?_⟩
  apply (FairTonelliSearch.lower p hp b t).trans
  apply compare (r:=FairTonelliSearch.reader p b t) ⟨_,FairTonelliSearch.concrete p b t⟩ fit
  intro w
  obtain h:=prepare_none p D e b t w
  cases h1 : (search p b t w).1 with
  | none => cases (prepare p D e b t w).1 <;> norm_num [FairTonelliSearch.success,FairCursorProduct.live]
  | some x =>
    cases h2 : (prepare p D e b t w).1 with
    | none => rw [h1] at h;exact False.elim (Option.some_ne_none _ ((h.mp h2).2.2.2.2))
    | some y => exact le_rfl

theorem all (D : ℤ) (b t : ℕ) (fs : List PrimePower) :
    ∃r, fits r (prepareAll D b t fs) ∧ (chance b t)^fs.length≤r.mean FairCursorProduct.live := by
  induction fs with
  | nil =>
    refine ⟨.done (some ()),⟨0,fun _ _=>rfl⟩,?_⟩
    simp [FairCursorProduct.live,mean,Option.elim]
  | cons f fs ih =>
    letI : Fact f.p.Prime := ⟨f.prime⟩
    obtain ⟨a,ha,pa⟩:=single f.p D f.e b t
    obtain ⟨s,hs,ps⟩:=ih
    refine ⟨FairCursorProduct.pair a s,?_,?_⟩
    · have same : prepareAll D b t (f::fs) = FairCursorProduct.run (prepare f.p D f.e b t) (prepareAll D b t fs) := by
        funext w
        cases step : prepare f.p D f.e b t w with
        | mk z rest => cases z <;> simp [prepareAll,FairCursorProduct.run,FairCursorLaw.chain,FairCursorLaw.pureValue,step] <;> rfl
      rw [same]
      exact FairCursorProduct.connected ha hs
    · erw [FairCursorProduct.success,List.length_cons,pow_succ,mul_comm ((chance b t)^fs.length)]
      exact mul_le_mul pa ps (pow_nonneg (chance_bounds b t).1 _) (FairTonelliSearch.bounds a).1

end LiteralRootTables
set_option linter.hashCommand false in
#print axioms LiteralRootTables.all
