module

public import Lean

@[expose] public section

namespace CommonField

def mass (xs : List α) (v : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | a :: rest => v a + mass rest v

theorem mono (xs : List α) {f g : α → Nat} (h : ∀ a ∈ xs, f a ≤ g a) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem addMass (xs : List α) (f g : α → Nat) :
    mass xs (fun a => f a + g a) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [mass, ih]; omega

theorem scale (xs : List α) (k : Nat) (v : α → Nat) :
    mass xs (fun a => k * v a) = k * mass xs v := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih => simp only [mass, Nat.mul_add, ih]

theorem zeroMass (xs : List α) : mass xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [mass]

theorem swap (xs : List α) (ys : List β) (v : α → β → Nat) :
    mass xs (fun a => mass ys (v a)) = mass ys (fun b => mass xs (fun a => v a b)) := by
  induction xs with
  | nil => simp [mass, zeroMass]
  | cons a xs ih => simp only [mass, addMass, ih]

-- Counts of surviving candidates and child incidences in ONE realised field.
theorem deletion {mean total clean inc : Nat}
    (ordinary : mean ≤ 2 * total) (lost : total ≤ clean + inc)
    (insufficient : 4 * clean < mean) : mean ≤ 4 * inc := by omega

-- All weights can be scaled by common denominators. An entry can already
-- include field mass, parent weight, or the reciprocal of a reference count.
theorem sameField (fields : List F) (children : List C)
    (bad : F → C → Nat) (incoming : F → C → Nat) (cap : C → Nat)
    (own parent : F → Nat)
    (indicator : ∀ f c, bad f c ≤ 1)
    (debit : ∀ f, parent f ≤ own f + mass children (fun c => incoming f c * bad f c)) :
    mass fields parent ≤ mass fields own +
      mass children (fun c => cap c * mass fields (fun f => bad f c)) +
      mass fields (fun f => mass children (fun c => incoming f c - cap c)) := by
  have ht (f : F) (c : C) : incoming f c * bad f c ≤ cap c * bad f c + (incoming f c - cap c) := by
    have h := indicator f c
    cases he : bad f c with
    | zero => simp
    | succ b =>
      have hb : b = 0 := by omega
      simp [hb]; omega
  have hpoint (f : F) : parent f ≤ own f +
      mass children (fun c => cap c * bad f c) +
      mass children (fun c => incoming f c - cap c) := by
    have h := mono children (fun c _ => ht f c)
    rw [addMass] at h
    have := debit f
    omega
  have h := mono fields (fun f _ => hpoint f)
  simp only [addMass] at h
  rw [swap fields children (fun f c => cap c * bad f c)] at h
  simpa only [scale] using h

def flag (p : Bool) : Nat := if p then 1 else 0

theorem memberBound (xs : List α) (v : α → Nat) (a : α) (ha : a ∈ xs) :
    v a ≤ mass xs v := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with h | h
    · subst b; simp only [mass]; omega
    · have := ih h; simp only [mass]; omega

-- Usable fractions may differ by band. normalize b * size b = common.
-- No independence of bands and no resampling the field.
theorem simultaneous (fields : List F) (bands : List B) (law : F → Nat)
    (size normalize : B → Nat) (common : Nat) (unusable : F → B → Nat)
    (alarm : F → Bool) (alarmSpec : ∀ f, alarm f = true →
      ∃ b, b ∈ bands ∧ size b < 4 * unusable f b)
    (norm : ∀ b ∈ bands, normalize b * size b = common) :
    common * mass fields (fun f => law f * flag (alarm f)) ≤
      mass bands (fun b => (4 * normalize b) * mass fields (fun f => law f * unusable f b)) := by
  have h (f : F) : common * (law f * flag (alarm f)) ≤
      mass bands (fun b => (4 * normalize b) * (law f * unusable f b)) := by
    cases e : alarm f with
    | false => simp [flag]
    | true =>
      obtain ⟨b,hb,hlo⟩ := alarmSpec f e
      have hx := Nat.mul_le_mul_left (law f) (Nat.mul_le_mul_left (normalize b) (Nat.le_of_lt hlo))
      rw [norm b hb] at hx
      simp only [flag, if_true, Nat.mul_one]
      calc
        common * law f = law f * common := Nat.mul_comm _ _
        _ ≤ law f * (normalize b * (4 * unusable f b)) := hx
        _ = (4 * normalize b) * (law f * unusable f b) := by ac_rfl
        _ ≤ _ := memberBound bands (fun j => (4 * normalize j) * (law f * unusable f j)) b hb
  have ha := mono fields (fun f _ => h f)
  rw [scale, swap fields bands (fun f b => (4 * normalize b) * (law f * unusable f b))] at ha
  simpa only [scale] using ha

-- Number of length-t coin tapes with at least one failure before the horizon.
-- The state may contain the fixed field and the entire public transcript.
def failing (coins : List U) (bad : H → U → Bool) (step : H → U → H) : Nat → H → Nat
  | 0, _ => 0
  | t+1, h => mass coins (fun u => if bad h u then coins.length ^ t
      else failing coins bad step t (step h u))

theorem constMass (xs : List α) (k : Nat) : mass xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp [mass]
  | cons _ xs ih => simp [mass, ih, Nat.succ_mul, Nat.add_comm]

theorem adaptive (coins : List U) (bad : H → U → Bool) (step : H → U → H)
    (good : H → Prop) (D err : Nat)
    (fresh : ∀ h, good h → D * mass coins (fun u => flag (bad h u)) ≤ err * coins.length)
    (keep : ∀ h, good h → ∀ u ∈ coins, bad h u = false → good (step h u)) :
    ∀ t h, good h → D * failing coins bad step t h ≤ t * err * coins.length ^ t := by
  intro t
  induction t with
  | zero => simp [failing]
  | succ t ih =>
    intro h hg
    let n := coins.length
    let bound := t * err * n ^ t
    have hx (u : U) (hu : u ∈ coins) :
        D * (if bad h u then n ^ t else failing coins bad step t (step h u)) ≤
        (n ^ t * D) * flag (bad h u) + bound := by
      cases he : bad h u with
      | false => simpa [flag, bound, n] using ih (step h u) (keep h hg u hu he)
      | true => simp only [flag, if_true, Nat.mul_one, Nat.mul_comm D]; exact Nat.le_add_right _ _
    have hp := mono coins hx
    rw [scale, addMass, scale, constMass] at hp
    have hf := Nat.mul_le_mul_left (n ^ t) (fresh h hg)
    change D * mass coins _ ≤ (t+1) * err * n ^ (t+1)
    calc
      _ ≤ n ^ t * (D * mass coins (fun u => flag (bad h u))) + n * bound := by
        simpa only [Nat.mul_assoc] using hp
      _ ≤ n ^ t * (err * n) + n * bound := Nat.add_le_add_right hf _
      _ = _ := by simp only [bound, Nat.succ_mul, Nat.pow_succ, Nat.add_mul]; ac_rfl

-- Markov's inequality on the original finite law; outcomes may have repeats.
def gap (x y : Nat) := (x - y) + (y - x)

theorem splitDeviation (z proxy mu : Nat) (large : mu < 2 * gap z mu) :
    mu < 4 * gap proxy mu ∨ mu < 4 * gap z proxy := by
  simp only [gap] at *; omega

theorem momentTail (xs : List F) (law v : F → Nat) (threshold k : Nat) :
    threshold ^ k * mass xs (fun f => if threshold ≤ v f then law f else 0) ≤
    mass xs (fun f => law f * v f ^ k) := by
  rw [← scale]
  apply mono
  intro f _
  split
  next h =>
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)
  next => simp

-- A and R are bounds on the two tail masses, each in units of 1/(2*D^(3*B)).
-- The parameter den is arbitrary and can be instantiated at D^(3*B).
theorem concentration (xs : List F) (law z proxy : F → Nat) (mu den : Nat)
    (hp : (2*den) * mass xs (fun f => if mu < 4 * gap (proxy f) mu then law f else 0) ≤ mass xs law)
    (hr : (2*den) * mass xs (fun f => if mu < 4 * gap (z f) (proxy f) then law f else 0) ≤ mass xs law) :
    den * mass xs (fun f => if mu < 2 * gap (z f) mu then law f else 0) ≤ mass xs law := by
  have pt (f : F) :
      (if mu < 2 * gap (z f) mu then law f else 0) ≤
      (if mu < 4 * gap (proxy f) mu then law f else 0) +
      (if mu < 4 * gap (z f) (proxy f) then law f else 0) := by
    split
    next h =>
      rcases splitDeviation _ _ _ h with h' | h'
      · rw [if_pos h']; exact Nat.le_add_right _ _
      · rw [if_pos h']; exact Nat.le_add_left _ _
    next => exact Nat.zero_le _
  have hu := mono xs (fun f _ => pt f)
  rw [addMass] at hu
  have hs := Nat.mul_le_mul_left (2*den) hu
  rw [Nat.mul_add] at hs
  simp only [Nat.mul_assoc] at hp hr hs
  omega

-- A uniform principal term plus a small *unrestricted* L2 residual
-- forces uniform integrability on a rare rational-environment event.
theorem squareSum (a b : Nat) : (a+b)^2 ≤ 4*a^2+4*b^2 := by
  have sq (u v : Nat) (h : u ≤ v) : (u+v)^2 ≤ 4*v^2 := by
    have h' : u+v ≤ 2*v := by omega
    have hh := Nat.pow_le_pow_left h' 2
    simpa only [Nat.mul_pow, show (2:Nat)^2 = 4 by decide] using hh
  cases Nat.le_total a b with
  | inl h => exact Nat.le_trans (sq a b h) (Nat.le_add_left _ _)
  | inr h =>
    rw [Nat.add_comm a b]
    exact Nat.le_trans (sq b a h) (Nat.le_add_right _ _)

theorem exceptionalEnergy (xs : List F) (law count resid : F → Nat) (exc : F → Bool)
    (principal : Nat) (comparison : ∀ f, count f ≤ principal + resid f) :
    mass xs (fun f => if exc f then law f * (count f)^2 else 0) ≤
    4 * principal^2 * mass xs (fun f => if exc f then law f else 0) +
    4 * mass xs (fun f => law f * (resid f)^2) := by
  rw [← scale, ← scale, ← addMass]
  apply mono; intro f _
  cases exc f with
  | false => simp
  | true =>
    simp only [if_true]
    have hh := Nat.le_trans (Nat.pow_le_pow_left (comparison f) 2) (squareSum principal (resid f))
    have h := Nat.mul_le_mul_left (law f) hh
    rw [Nat.mul_add] at h
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

-- The ratio version needs a nonzero reference; a root condition alone
-- need not give any lattice points.
theorem emptyZeroResidue {a q V : Nat} (apos : 0 < a) (av : a ≤ V)
    (vq : V < q) : ¬ q ∣ a := by
  intro h
  have := Nat.le_of_dvd apos h
  omega

-- The root likelihood multiplies the original environment law. It is enough
-- to bound that likelihood above; the posterior need never be sampled.
theorem rootWeight (env : List G) (res : List S) (q K M : Nat)
    (root v : G → S → Nat) (flat : ∀ g s, q * root g s ≤ K * M) :
    q * mass env (fun g => mass res (fun s => root g s * v g s)) ≤
    (K*M) * mass env (fun g => mass res (v g)) := by
  simp only [← scale]
  apply mono; intro g _
  apply mono; intro s _
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (flat g s)

-- Count the same incidences first by parent, then by child in the fixed field.
theorem incomingSum (parents : List P) (children : List C) (weight : P → Nat)
    (inc : P → C → Nat) (bad : C → Nat) :
    mass parents (fun p => weight p * mass children (fun c => inc p c * bad c)) =
    mass children (fun c => mass parents (fun p => weight p * inc p c) * bad c) := by
  simp only [← scale]
  rw [swap]
  congr 1
  funext c
  rw [Nat.mul_comm _ (bad c), ← scale]
  congr 1
  funext p
  ac_rfl

-- Recover the half-mean tail from the actual two moment hypotheses.
theorem markQuarter (xs : List F) (law v : F → Nat) (mu k factor den : Nat)
    (pos : 0 < mu) (reserve : 2*den * 4^k ≤ factor)
    (moment : factor * mass xs (fun f => law f * v f ^ k) ≤ mu^k * mass xs law) :
    (2*den) * mass xs (fun f => if mu < 4*v f then law f else 0) ≤ mass xs law := by
  let tail := mass xs (fun f => if mu < 4*v f then law f else 0)
  let energy := mass xs (fun f => law f * v f ^ k)
  have t : mu^k * tail ≤ 4^k * energy := by
    dsimp only [tail, energy]
    rw [← scale, ← scale]
    apply mono; intro f _
    split
    next h =>
      have hx := Nat.mul_le_mul_left (law f) (Nat.pow_le_pow_left (Nat.le_of_lt h) k)
      simpa only [Nat.mul_pow, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hx
    next => simp
  have a := Nat.mul_le_mul_left (2*den) t
  have hbig : mu^k * ((2*den) * tail) ≤ mu^k * mass xs law := by
    calc
      _ = (2*den) * (mu^k * tail) := by ac_rfl
      _ ≤ (2*den * 4^k) * energy := by simpa only [Nat.mul_assoc] using a
      _ ≤ factor * energy := Nat.mul_le_mul_right _ reserve
      _ ≤ _ := moment
  exact Nat.le_of_mul_le_mul_left hbig (Nat.pow_pos pos)

theorem transferOne (xs : List F) (law z proxy : F → Nat) (mu D B K : Nat)
    (positive : 0 < mu) (large : 65536 ≤ D) (order : K < B)
    (proxyMoment : D^(250*B) * mass xs (fun f => law f * gap (proxy f) mu ^ (1000*B)) ≤
        mu^(1000*B) * mass xs law)
    (residual : D^(4*B-K) * mass xs (fun f => law f * gap (z f) (proxy f) ^ 2) ≤
        mu^2 * mass xs law) :
    D^(3*B) * mass xs (fun f => if mu < 2*gap (z f) mu then law f else 0) ≤ mass xs law := by
  have dp : 0 < D := by omega
  have pow4 : 4^(1000*B) ≤ D^(125*B) := by
    have hn : 1000*B = 8*(125*B) := by omega
    rw [hn, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega : 4^8 ≤ D) _
  have h2 : 2*D^(3*B) ≤ D^(125*B) := by
    calc
      _ ≤ D * D^(3*B) := Nat.mul_le_mul_right _ (by omega)
      _ = D^(3*B+1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right dp (by omega)
  have r1 : 2*D^(3*B)*4^(1000*B) ≤ D^(250*B) := by
    have hn : 250*B = 125*B+125*B := by omega
    rw [hn, Nat.pow_add]
    exact Nat.mul_le_mul h2 pow4
  have r2 : 2*D^(3*B)*4^2 ≤ D^(4*B-K) := by
    calc
      _ = D^(3*B)*32 := by simp only [show (4:Nat)^2 = 16 by decide]; rw [Nat.mul_comm 2, Nat.mul_assoc]
      _ ≤ D^(3*B)*D := Nat.mul_le_mul_left _ (by omega)
      _ = D^(3*B+1) := (Nat.pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right dp (by omega)
  apply concentration xs law z proxy mu (D^(3*B))
  · exact markQuarter xs law _ mu _ _ _ positive r1 proxyMoment
  · exact markQuarter xs law _ mu _ _ _ positive r2 residual

-- Expand one realised field's count twice, then average over fields.
theorem pairExpansion (points : List P) (fields : List F) (law : F → Nat) (value : F → P → Nat) :
    mass fields (fun f => law f * (mass points (value f))^2) =
    mass points (fun p => mass points (fun t => mass fields (fun f => law f * value f p * value f t))) := by
  have pt (f : F) : law f * (mass points (value f))^2 =
      mass points (fun p => mass points (fun t => law f * value f p * value f t)) := by
    simp only [scale, Nat.pow_two]
    calc
      _ = mass points (fun p => (law f * mass points (value f)) * value f p) := by
        rw [scale, Nat.mul_assoc]
      _ = _ := by
        congr 1
        funext p
        ac_rfl
  have eqn := funext pt
  rw [eqn, swap fields points]
  congr 1
  funext p
  exact swap fields points _

-- Join good- and exceptional-environment bounds before any field is selected.
-- All terms represent masses at a common scale; diag and pair cost are
-- already divided by the square of the deterministic reference.
theorem originalLaw (env : List G) (good : G → Bool) (weight energy diag pairs : G → Nat)
    (C K : Nat) (ordinary : ∀ g, good g = true → energy g ≤ C * weight g)
    (allAngle : ∀ g, good g = false → energy g ≤ diag g + K * pairs g) :
    mass env energy ≤ C * mass env weight +
    mass env (fun g => if good g then 0 else diag g) +
    K * mass env (fun g => if good g then 0 else pairs g) := by
  rw [← scale, ← scale, ← addMass, ← addMass]
  apply mono
  intro g _
  cases h : good g with
  | true => simpa using ordinary g h
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have hh := allAngle g h
    exact Nat.le_trans hh (Nat.add_le_add_right (Nat.le_add_left _ _) _)

-- One recurrence step with explicit child reciprocal weights (w), own
-- failures, and the incoming-tail mass, after a common scaling. Repeating
-- field entries implements an arbitrary rational proposal law.
theorem recurrenceStep (fs : List F) (ps : List P) (cs : List C)
    (wParent : P → Nat) (w : C → Nat) (inc : F → P → C → Nat)
    (bad : F → C → Nat) (parent own : F → Nat) (L exceptions : Nat)
    (indicator : ∀ f c, bad f c ≤ 1)
    (localLoss : ∀ f, parent f ≤ own f +
      mass ps (fun p => wParent p * mass cs (fun c => inc f p c * bad f c)))
    (errors : mass fs own + mass fs (fun f => mass cs (fun c =>
      mass ps (fun p => wParent p * inc f p c) - L*w c)) ≤ L * exceptions) :
    mass fs parent ≤ L*(mass cs (fun c => w c * mass fs (fun f => bad f c)) + exceptions) := by
  let incoming := fun f c => mass ps (fun p => wParent p * inc f p c)
  have debit (f : F) : parent f ≤ own f + mass cs (fun c => incoming f c * bad f c) := by
    have h := localLoss f
    rw [incomingSum] at h
    exact h
  have h := sameField fs cs bad incoming (fun c => L*w c) own parent indicator debit
  have capEq : mass cs (fun c => L*w c * mass fs (fun f => bad f c)) =
      L * mass cs (fun c => w c * mass fs (fun f => bad f c)) := by
    simp only [Nat.mul_assoc, scale]
  rw [capEq] at h
  dsimp only [incoming] at h
  rw [Nat.mul_add]
  omega

-- In a pair chart let m,X,L be the phase period, endpoint and interval
-- length after root division. The scalar error is m^(33/32) X^(17/32)/L.
-- Raising to power 32 clears its fractional exponents.
theorem rootScalar (q m x len : Nat) :
    (q*m)^33*(q*x)^17*len^32 = q^18*(m^33*x^17)*(q*len)^32 := by
  simp only [Nat.mul_pow]
  have h : q^33*q^17 = q^18*q^32 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
  calc
    _ = (q^33*q^17)*(m^33*x^17)*len^32 := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

-- Conditional to one eligible rational environment and one child root.
-- Complete dyadic bands share a coefficient law; correlate them arbitrarily.
theorem incomingCap (fields : List F) (bands : List B) (law : F → Nat)
    (count : F → B → Nat) (mu : B → Nat) (q ceiling tail : Nat)
    (meanCap : 2*q*mass bands mu ≤ ceiling)
    (bandTail : ∀ b ∈ bands, mass fields
      (fun f => if 2*mu b < count f b then law f else 0) ≤ tail) :
    mass fields (fun f => if ceiling < q*mass bands (count f) then law f else 0) ≤
      bands.length*tail := by
  have alarm (f : F) (above : ceiling < q*mass bands (count f)) :
      ∃ b, b ∈ bands ∧ 2*mu b < count f b := by
    apply Classical.byContradiction
    intro absent
    have each (b : B) (hb : b ∈ bands) : count f b ≤ 2*mu b := by
      apply Nat.le_of_not_lt
      intro h
      exact absent ⟨b,hb,h⟩
    have h := mono bands each
    rw [scale] at h
    have hq := Nat.mul_le_mul_left q h
    have he : q*(2*mass bands mu) = 2*q*mass bands mu := by ac_rfl
    rw [he] at hq
    exact Nat.not_lt_of_ge (Nat.le_trans hq meanCap) above
  have hu (f : F) :
      (if ceiling < q*mass bands (count f) then law f else 0) ≤
        mass bands (fun b => if 2*mu b < count f b then law f else 0) := by
    split
    next h =>
      obtain ⟨b,hb,hh⟩ := alarm f h
      have t := memberBound bands (fun j => if 2*mu j < count f j then law f else 0) b hb
      simpa only [if_pos hh] using t
    next => exact Nat.zero_le _
  have h := mono fields (fun f _ => hu f)
  rw [swap fields bands (fun f b => if 2*mu b < count f b then law f else 0)] at h
  have hsum := mono bands bandTail
  rw [constMass] at hsum
  exact Nat.le_trans h hsum

-- Delete each candidate at most once even when it has several bad children.
-- A child is numerical and is counted before cancellation of valuation parity.
theorem lostIncidences (points : List P) (children : List C) (live : P → Bool)
    (weight : P → Nat) (edge : P → C → Bool) (bad : C → Bool)
    (witness : ∀ p ∈ points, live p = false → ∃ c, c ∈ children ∧ edge p c = true ∧ bad c = true) :
    mass points weight ≤ mass points (fun p => if live p then weight p else 0) +
      mass children (fun c => mass points (fun p => if edge p c then weight p else 0) * flag (bad c)) := by
  have pt (p : P) (hp : p ∈ points) :
      weight p ≤ (if live p then weight p else 0) +
        mass children (fun c => (if edge p c then weight p else 0)*flag (bad c)) := by
    cases hh : live p with
    | true => exact Nat.le_add_right _ _
    | false =>
      obtain ⟨c,hc,he,hb⟩ := witness p hp hh
      have ht := memberBound children (fun c => (if edge p c then weight p else 0)*flag (bad c)) c hc
      simpa only [he,hb,flag,if_true,Nat.mul_one,Bool.false_eq_true,if_false,Nat.zero_add] using ht
  have h := mono points pt
  rw [addMass,swap points children] at h
  have heq (c : C) : mass points (fun p => (if edge p c then weight p else 0)*flag (bad c)) =
      mass points (fun p => if edge p c then weight p else 0)*flag (bad c) := by
    conv => lhs; arg 2; ext p; rw [Nat.mul_comm]
    rw [scale,Nat.mul_comm]
  simpa only [heq] using h

-- Exact scalar residue discrepancy for a mixture of uniform intervals.
-- Shifting a residue to zero counts multiples of q in (lo,lo+len].
structure Layer where
  lo : Nat
  len : Nat
  weight : Nat

def multiples (q lo len : Nat) := (lo+len)/q - lo/q

theorem intervalResidue (q lo len : Nat) (hq : 0 < q) :
    q*multiples q lo len ≤ len+q ∧ len ≤ q*multiples q lo len+q := by
  have h0 := Nat.div_add_mod lo q
  have h1 := Nat.div_add_mod (lo+len) q
  have r0 := Nat.mod_lt lo hq
  have r1 := Nat.mod_lt (lo+len) hq
  unfold multiples
  rw [Nat.mul_sub_left_distrib]
  omega

theorem scalarFlat (q shift : Nat) (layers : List Layer) (hq : 0 < q) :
    let hits := mass layers (fun l => l.weight*multiples q (l.lo+shift) l.len)
    let volume := mass layers (fun l => l.weight*l.len)
    let height := mass layers Layer.weight
    q*hits ≤ volume+q*height ∧ volume ≤ q*hits+q*height := by
  dsimp only
  have bounds (l : Layer) := intervalResidue q (l.lo+shift) l.len hq
  constructor
  · simp only [← scale, ← addMass]
    apply mono; intro l _
    have h := Nat.mul_le_mul_left l.weight (bounds l).1
    simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  · simp only [← scale, ← addMass]
    apply mono; intro l _
    have h := Nat.mul_le_mul_left l.weight (bounds l).2
    simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

#print axioms intervalResidue
#print axioms scalarFlat
#print axioms lostIncidences
#print axioms incomingCap
#print axioms rootScalar
#print axioms recurrenceStep
#print axioms originalLaw
#print axioms pairExpansion
#print axioms transferOne
#print axioms rootWeight
#print axioms incomingSum
#print axioms momentTail
#print axioms concentration
#print axioms exceptionalEnergy
#print axioms emptyZeroResidue
#print axioms deletion
#print axioms sameField
#print axioms simultaneous
#print axioms adaptive
end CommonField
