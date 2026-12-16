module

public import FairKalaiRelativeAtoms
public import KalaiBinaryClassCursor

@[expose] public section

/-! Astra 6.2. Interval restriction and retry are applied to the actual
prime-tested list on the next unread bit. Each allowed product has the
same retry multiplier, regardless of the interval and available fuel. -/
namespace FairFactoredInterval
open FairStoppedSuffix FairStoppedSuffix.Reader KalaiPhysicalFactored KalaiBinaryClassCursor
open FairKalaiRelativeAtoms KalaiProductLaw
open scoped BigOperators

def restrict (lo : ℕ) (x : Option (List ℕ)) := x.bind fun xs=>if lo≤xs.prod then some xs else none
def trial (lo M b t : ℕ) : Reader (Option (List ℕ)) := (FairKalaiRetention.retain M b t).bind fun z=>.done (restrict lo z)

def erased (x : Option FactorList × List Bool) := (x.1.map FactorList.values,x.2)

theorem concrete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lo M b t : ℕ) (w : List Bool)
    (room : (t+1)*(b*Nat.clog 2 M)≤w.length) :
    (trial lo M b t).read w=some (erased (factored rh grh lo M b t w)) := by
  rw [trial,execute_bind,FairKalaiRetention.concrete rh grh M b t w room]
  unfold factored erased KalaiNativePrimeClock.project
  dsimp only [Reader.read]
  split <;> rename_i e
  · simp [e,restrict,Reader.read]
  · rename_i fs
    by_cases good : lo≤fs.prod <;> simp [e,restrict,good,Reader.read]

def hit (k : ℕ) (z : Option (List ℕ)) : ℝ := if returnsProduct k z then 1 else 0
def miss (z : Option (List ℕ)) : ℝ := if z.isSome then 0 else 1

theorem interval (lo M b t k : ℕ) (atLeast : lo≤k) :
    (trial lo M b t).mean (hit k)=(FairKalaiRetention.retain M b t).mean (hit k) := by
  rw [trial,mean_bind]
  congr 1
  funext z
  cases z with
  | none => rfl
  | some fs =>
    by_cases h : fs.prod=k
    · simp [hit,restrict,mean,returnsProduct,h,atLeast]
    · by_cases good : lo≤fs.prod <;> simp [hit,restrict,mean,returnsProduct,h,good]

def trials (a : Reader (Option (List ℕ))) : ℕ → Reader (Option (List ℕ))
  | 0=>.done none
  | n+1=>a.bind fun z=>match z with | none=>trials a n | some _=>.done z

theorem retries (a : Reader (Option (List ℕ))) (k n : ℕ) :
    (trials a n).mean (hit k)=(a.mean (hit k))*(∑i∈Finset.range n,(a.mean miss)^i) := by
  induction n with
  | zero => simp [trials,mean,hit,returnsProduct]
  | succ n ih =>
    let C:=(trials a n).mean (hit k)
    have branch (z : Option (List ℕ)) : (match z with | none=>trials a n | some _=>Reader.done z).mean (hit k)=
        hit k z+miss z*C := by cases z <;> simp [hit,returnsProduct,miss,mean,C]
    rw [trials,mean_bind]
    simp_rw [branch,mean_add,mean_mul,Finset.sum_range_succ']
    dsimp only [C]
    rw [ih]
    simp only [pow_succ',←Finset.mul_sum,pow_zero]
    ring

theorem atoms (lo M r k n : ℕ) (a : lo≤k) (h : k∈Finset.Icc 1 M) :
    let f:=trial lo M (blocks M r) (visits M r)
    let scale:=∑i∈Finset.range n,(f.mean miss)^i
    (1-(1/2:ℝ)^r)^2*(constant M/M)*scale≤(trials f n).mean (hit k) ∧
    (trials f n).mean (hit k)≤constant M/M*scale := by
  intro f scale
  have nonnegative (t : Reader (Option (List ℕ))) : 0≤t.mean miss := by
    induction t with
    | done z => cases z <;> simp [mean,miss]
    | draw l r hl hr => exact div_nonneg (add_nonneg hl hr) (by norm_num)
  have nn : 0≤scale := Finset.sum_nonneg (fun i _=>pow_nonneg (nonnegative f) i)
  have bound:=relative M r k h
  rw [retries,show f.mean (hit k)=_ from interval lo M (blocks M r) (visits M r) k a]
  exact ⟨mul_le_mul_of_nonneg_right bound.1 nn,mul_le_mul_of_nonneg_right bound.2 nn⟩

end FairFactoredInterval
set_option linter.hashCommand false in
#print axioms FairFactoredInterval.atoms
