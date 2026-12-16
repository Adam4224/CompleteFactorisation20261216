module

public import CommonField
public import SmallPart

@[expose] public section

/-! Astra 6.2. Exact tape counts for bounded adaptive searches. -/
namespace Quotas
open CommonField

inductive Outcome where
  | skip | miss | win

-- Exhaust r marks before a success within t fresh blocks, retaining the
-- entire history in h. Unmarked blocks can change all subsequent decisions.
def exhausted (coins : List U) (out : H → U → Outcome) (step : H → U → H) :
    Nat → Nat → H → Nat
  | 0, 0, _ => 1
  | 0, _+1, _ => 0
  | t+1, 0, _ => coins.length^(t+1)
  | t+1, r+1, h => mass coins (fun u => match out h u with
      | .skip => exhausted coins out step t (r+1) (step h u)
      | .miss => exhausted coins out step t r (step h u)
      | .win => 0)

def rate (d : Nat) : Outcome → Nat
  | .skip => d
  | .miss => d+1
  | .win => 0

-- mass(rate) ≤ d*N is equivalent to misses ≤ d*wins. Thus the
-- probability of a win among marks is at least 1/(d+1) at every history.
theorem markedBound (coins : List U) (out : H → U → Outcome) (step : H → U → H) (d : Nat)
    (odds : ∀ h, mass coins (fun u => rate d (out h u)) ≤ d*coins.length) :
    ∀ t r h, (d+1)^r * exhausted coins out step t r h ≤ d^r * coins.length^t := by
  intro t
  induction t with
  | zero =>
    intro r h
    cases r <;> simp [exhausted]
  | succ t ih =>
    intro r h
    cases r with
    | zero => simp [exhausted]
    | succ r =>
      let n := coins.length
      have hu (u : U) :
          (d+1)^(r+1) * (match out h u with
          | .skip => exhausted coins out step t (r+1) (step h u)
          | .miss => exhausted coins out step t r (step h u)
          | .win => 0) ≤ (d^r * n^t) * rate d (out h u) := by
        cases out h u with
        | skip =>
          have a := ih (r+1) (step h u)
          simpa only [n, rate, Nat.pow_succ d r, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using a
        | miss =>
          have a := Nat.mul_le_mul_left (d+1) (ih r (step h u))
          simpa only [n, rate, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using a
        | win => simp [rate]
      have hs := mono coins (fun u _ => hu u)
      rw [scale, scale] at hs
      have ho := Nat.mul_le_mul_left (d^r*n^t) (odds h)
      exact Nat.le_trans hs (by simpa only [n, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ho)

-- Each completed block of d+1 marks halves the failure mass.
theorem manyMarks (coins : List U) (out : H → U → Outcome) (step : H → U → H) (d t blocks : Nat)
    (h : H) (odds : ∀ x, mass coins (fun u => rate d (out x u)) ≤ d*coins.length) :
    2^blocks * exhausted coins out step t ((d+1)*blocks) h ≤ coins.length^t := by
  let r := (d+1)*blocks
  change 2^blocks * exhausted coins out step t r h ≤ _
  have half := Nat.pow_le_pow_left (SmallPart.blockHalves d) blocks
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at half
  have hb := markedBound coins out step d odds t r h
  have h0 := Nat.mul_le_mul_left (2^blocks) hb
  have h1 := Nat.mul_le_mul_right (coins.length^t) half
  apply Nat.le_of_mul_le_mul_left (c := (d+1)^r) _ (Nat.pow_pos (by omega))
  calc
    _ = 2^blocks * ((d+1)^r * exhausted coins out step t r h) := by ac_rfl
    _ ≤ _ := h0
    _ = (2^blocks * d^r) * coins.length^t := by ac_rfl
    _ ≤ _ := h1

def shortage (coins : List U) (hit : H → U → Bool) (step : H → U → H) :
    Nat → Nat → H → Nat
  | 0, 0, _ => 0
  | 0, _+1, _ => 1
  | _+1, 0, _ => 0
  | t+1, r+1, h => mass coins (fun u => if hit h u then shortage coins hit step t r (step h u)
                                         else shortage coins hit step t (r+1) (step h u))

def rawRate (hit : Bool) : Nat := if hit then 1 else 2

theorem rawSupply (coins : List U) (hit : U → Bool) (E : Nat) (pos : 0 < E)
    (supply : coins.length ≤ E * mass coins (fun u => flag (hit u))) :
    (2*E) * mass coins (fun u => rawRate (hit u)) ≤ 2*((2*E-1)*coins.length) := by
  have hfun (u : U) : rawRate (hit u) + flag (hit u) = 2 := by cases hit u <;> rfl
  have idn := congrArg (mass coins) (funext hfun)
  rw [addMass, constMass] at idn
  have id2 := congrArg (fun k => E*k) idn
  simp only [Nat.mul_add] at id2
  have he : 2*E = 2*E-1+1 := by omega
  have id3 : E*(coins.length*2) = (2*E-1)*coins.length + coins.length := by
    calc
      _ = (2*E)*coins.length := by ac_rfl
      _ = _ := by conv => lhs; rw [he, Nat.succ_mul]
  rw [id3] at id2
  have hh : E * mass coins (fun u => rawRate (hit u)) ≤ (2*E-1)*coins.length := by omega
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hh

theorem shortageBound (coins : List U) (hit : H → U → Bool) (step : H → U → H) (d : Nat)
    (fresh : ∀ h, (d+1)*mass coins (fun u => rawRate (hit h u)) ≤ 2*(d*coins.length)) :
    ∀ t r h, (d+1)^t * shortage coins hit step t r h ≤ 2^r * (d*coins.length)^t := by
  intro t
  induction t with
  | zero =>
    intro r h
    cases r with
    | zero => simp [shortage]
    | succ r =>
      simp only [shortage, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      exact Nat.pow_pos (by decide)
  | succ t ih =>
    intro r h
    cases r with
    | zero => simp [shortage]
    | succ r =>
      let base := 2^r * (d*coins.length)^t
      have hu (u : U) :
          (d+1)^t * (if hit h u then shortage coins hit step t r (step h u)
                      else shortage coins hit step t (r+1) (step h u)) ≤ base * rawRate (hit h u) := by
        cases hit h u with
        | true => simpa only [base, rawRate, if_true, Nat.mul_one] using ih r (step h u)
        | false => simpa only [base, rawRate, Bool.false_eq_true, if_false, Nat.pow_succ 2 r,
                                Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using ih (r+1) (step h u)
      have hs := mono coins (fun u _ => hu u)
      rw [scale, scale] at hs
      have hh := Nat.mul_le_mul_left (d+1) hs
      have hf := Nat.mul_le_mul_left base (fresh h)
      calc
        _ = (d+1)*((d+1)^t * shortage coins hit step (t+1) (r+1) h) := by rw [Nat.pow_succ (d+1) t]; ac_rfl
        _ ≤ _ := hh
        _ = base*((d+1)*mass coins (fun u => rawRate (hit h u))) := by ac_rfl
        _ ≤ _ := hf
        _ = _ := by simp only [base, Nat.pow_succ]; ac_rfl

theorem rawBlocks (coins : List U) (hit : H → U → Bool) (step : H → U → H)
    (E blocks marks : Nat) (h : H) (pos : 0 < E)
    (fresh : ∀ x, coins.length ≤ E * mass coins (fun u => flag (hit x u))) :
    2^blocks * shortage coins hit step (2*E*blocks) marks h ≤ 2^marks * coins.length^(2*E*blocks) := by
  let d := 2*E-1
  let t := 2*E*blocks
  have eqD : d+1 = 2*E := by dsimp [d]; omega
  have hh := shortageBound coins hit step d (fun x => by rw [eqD]; exact rawSupply coins _ _ pos (fresh x)) t marks h
  have half := Nat.pow_le_pow_left (SmallPart.blockHalves d) blocks
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, eqD] at half
  have hp := Nat.mul_le_mul_left (2^blocks) hh
  have hlast := Nat.mul_le_mul_right (2^marks * coins.length^t) half
  rw [eqD, Nat.mul_pow d coins.length] at hp
  change 2^blocks * shortage coins hit step t marks h ≤ _
  apply Nat.le_of_mul_le_mul_left (c := (2*E)^t) _ (Nat.pow_pos (by omega))
  calc
    _ = 2^blocks * ((2*E)^t * shortage coins hit step t marks h) := by ac_rfl
    _ ≤ _ := hp
    _ = (2^blocks * d^t) * (2^marks * coins.length^t) := by ac_rfl
    _ ≤ _ := hlast

-- Exact dyadic quotas of E.39. a=1/pi_alg, b=1/pi_raw.
-- A,B count candidate- and invocation-exhaustion tapes, R the padded
-- raw-shortage tapes, and total the common count of complete random tapes.
theorem quotaUnion (K M L A B R total : Nat) (bits : 64*K*M ≤ 2^L)
    (marked : 2^(4*L) * A ≤ total) (invoked : 2^(512*L) * B ≤ total)
    (raw : 2^(4*(128*L+L)) * R ≤ 2^(128*L) * total) :
    16*K*M*(A+B+R) ≤ total := by
  have hb : 2^(4*L)*B ≤ total := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) invoked
  have hr : 2^(4*L)*R ≤ total := by
    apply Nat.le_of_mul_le_mul_left (c := 2^(128*L)) _ (Nat.pow_pos (by decide))
    calc
      _ = 2^(128*L+4*L)*R := by rw [Nat.pow_add, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 128*L+4*L ≤ 4*(128*L+L)))
      _ ≤ _ := raw
  have large : 64*K*M ≤ 2^(4*L) := Nat.le_trans bits
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have bigA := Nat.le_trans (Nat.mul_le_mul_right A large) marked
  have bigB := Nat.le_trans (Nat.mul_le_mul_right B large) hb
  have bigR := Nat.le_trans (Nat.mul_le_mul_right R large) hr
  simp only [Nat.mul_assoc] at bigA bigB bigR
  simp only [Nat.mul_add, Nat.mul_assoc]
  omega

theorem quotaSizes (a b L : Nat) :
    32*(4*L) = 128*L ∧ (8*a)*(512*L) = 4096*a*L ∧
    2*(512*b)*(4*(128*L+L)) = 4096*b*(128*L+L) := by
  constructor
  · omega
  constructor
  · calc
      _ = (8*512)*a*L := by ac_rfl
      _ = _ := rfl
  · calc
      _ = (2*512*4)*b*(128*L+L) := by ac_rfl
      _ = _ := rfl

theorem cleanTrial (clean gate1 gate2 children win : Nat)
    (ga : 16*gate1 ≤ clean) (gb : 16*gate2 ≤ clean) (gc : 8*children ≤ clean)
    (cover : clean ≤ win+gate1+gate2+children) : clean ≤ 2*win := by omega

-- Outside-eligible opportunities must be absorbing proper factors.
theorem opportunityOdds (k clean potential absorbed marked win : Nat) (pos : 0 < k)
    (density : potential ≤ k*clean) (upper : marked ≤ potential+absorbed)
    (lower : clean+2*absorbed ≤ 2*win) : marked ≤ (2*k)*win := by
  have a := Nat.mul_le_mul_left k lower
  rw [Nat.mul_add] at a
  have x : absorbed ≤ k*(2*absorbed) := by
    calc
      _ ≤ 2*absorbed := by omega
      _ = 1*(2*absorbed) := by rw [Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ pos
  calc
    _ ≤ potential+absorbed := upper
    _ ≤ k*clean+k*(2*absorbed) := Nat.add_le_add density x
    _ ≤ k*(2*win) := a
    _ = _ := by ac_rfl

theorem rawOdds (b full raw both clean hits : Nat)
    (half : full ≤ 2*raw) (supply : raw ≤ (4*b)*both) (frac : both ≤ 8*clean)
    (gates : clean ≤ 2*hits) : full ≤ (512*b)*hits := by
  have a := Nat.le_trans half (Nat.mul_le_mul_left 2 supply)
  have c := Nat.le_trans frac (Nat.mul_le_mul_left 8 gates)
  have hh := Nat.mul_le_mul_left (2*(4*b)) c
  rw [← Nat.mul_assoc] at a
  have result := Nat.le_trans a hh
  calc
    _ ≤ 2*(4*b)*(8*(2*hits)) := result
    _ = 128*(b*hits) := by
      calc
        _ = (2*4*8*2)*(b*hits) := by ac_rfl
        _ = _ := rfl
    _ ≤ 512*(b*hits) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := (Nat.mul_assoc _ _ _).symm

#print axioms cleanTrial
#print axioms opportunityOdds
#print axioms rawOdds
#print axioms quotaUnion
#print axioms quotaSizes
#print axioms rawSupply
#print axioms shortageBound
#print axioms rawBlocks
#print axioms markedBound
#print axioms manyMarks
end Quotas
