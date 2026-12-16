module

public import BitSparsePaidUpdate

@[expose] public section

/-! Astra 6.2. Sum the costs of the actual Euclidean iterations over the
reached frames. Only the quotient lengths of the updates executed enter
this sum. The frame proofs and shift log are specification indices. -/
namespace BitSparsePaidEuclid
open BitSparsePaidFold
open BitSparsePaidDivision (frame fit)
open BitSparsePaidUpdate (Fits)
open BitSparseCorePrice.Recovery (Tape Row steps natDegree reached shiftLog)
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem first_mem {w : ℕ} (f : Word) (m n : ℕ) (x y : Row w) : x∈reached f m n x y := by
  cases n with
  | zero => exact List.mem_cons_self
  | succ n => unfold reached; split <;> exact List.mem_cons_self

theorem second_mem {w : ℕ} (f : Word) (m n : ℕ) (x y : Row w) : y∈reached f m n x y := by
  cases n with
  | zero => simp [reached]
  | succ n =>
    unfold reached; split
    · simp
    · exact List.mem_cons_of_mem _ (first_mem _ _ _ _ _)

def run {w W : ℕ} (f : Word) (wp : 0<w) (hf : f.length≤w+1) (m n : ℕ) (x y : Row w)
    (fits : ∀z∈reached f m n x y,Fits W z) :
    Paid (BitSparseCorePrice.Recovery.run f m n x y)
      (((shiftLog f m n x y).sum+3*(n+1))*(80*frame W w)) :=
  match n with
  | 0 => by
    let p := BitSparsePaidScan.degree y.rem
    have fy := fits y (second_mem f m 0 x y)
    refine ⟨if p.value.getD 0<m then some y else none,p.work+4,?_,?_⟩
    · rw [p.agrees]; rfl
    · have h := p.fits.trans (fit w fy.1)
      have pos := BitSparsePaidDivision.scan w (Nat.zero_le W)
      simp only [shiftLog,List.sum_nil,zero_add,mul_one]; omega
  | n+1 => by
    let p := BitSparsePaidScan.degree y.rem
    have fy := fits y (second_mem f m (n+1) x y)
    have hd := p.fits.trans (fit w fy.1)
    have pos := BitSparsePaidDivision.scan w (Nat.zero_le W)
    by_cases h : p.value.getD 0<m
    · have stop : natDegree y.rem<m := by simpa only [natDegree,←p.agrees] using h
      refine ⟨some y,p.work+4,by simp [BitSparseCorePrice.Recovery.run,stop],?_⟩
      simp only [shiftLog,if_pos stop,List.sum_nil,zero_add]
      nlinarith only [hd,pos,Nat.zero_le (n*frame W w)]
    · have go : ¬natDegree y.rem<m := by simpa only [natDegree,←p.agrees] using h
      let q := BitSparsePaidUpdate.update f wp hf x y (fits x (first_mem _ _ _ _ _)) fy
      have tailFit : ∀z∈reached f m n y q.value,Fits W z := by
        intro z hz
        apply fits z
        rw [reached,if_neg go,←q.agrees]
        exact List.mem_cons_of_mem _ hz
      let r := run f wp hf m n y q.value tailFit
      refine ⟨r.value,p.work+q.work+r.work+5,?_,?_⟩
      · exact r.agrees.trans (by rw [q.agrees,BitSparseCorePrice.Recovery.run,if_neg go])
      · have hq := q.fits
        have hr := r.fits
        have hr' := hr.trans_eq (congrArg
          (fun z=>((shiftLog f m n y z).sum+3*(n+1))*(80*frame W w)) q.agrees)
        rw [shiftLog,if_neg go,List.sum_cons]
        nlinarith only [hd,hq,hr',pos,Nat.zero_le (steps x.rem (natDegree y.rem)*frame W w)]

theorem returned_mem {w : ℕ} (f : Word) (m n : ℕ) (x y z : Row w)
    (hit : BitSparseCorePrice.Recovery.run f m n x y=some z) : z∈reached f m n x y := by
  induction n generalizing x y with
  | zero =>
    simp only [BitSparseCorePrice.Recovery.run] at hit
    split at hit
    · cases hit; exact second_mem _ _ _ _ _
    · contradiction
  | succ n ih =>
    simp only [BitSparseCorePrice.Recovery.run] at hit
    split at hit
    · cases hit; exact second_mem _ _ _ _ _
    · rename_i go
      rw [reached,if_neg go]
      exact List.mem_cons_of_mem _ (ih _ _ hit)

end BitSparsePaidEuclid
set_option linter.hashCommand false in
#print axioms BitSparsePaidEuclid.run
