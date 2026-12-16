module

public import SmallFactorDispatcher
public import SmallFactorTreePrice

@[expose] public section

/-! Astra 6.2. A bounded recursive factor tree with independent addressed
blocks at each visit. The same interpreter can use either curve routine. -/
noncomputable section
namespace SmallFactorAdaptive
open Filter Finset SmallFactorPreparation SmallFactorDispatcher SmallFactorTreePrice
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

abbrev Local (K : ℕ→Type) (B : ℕ) := (i : Fin (B+1)) → K i.val

def Coins (K : ℕ→Type) (B : ℕ) : ℕ → Type
  | 0 => PUnit
  | h+1 => Local K B × (Coins K B h × Coins K B h)

instance coinsFintype (K : ℕ→Type) [∀a,Fintype (K a)] (B : ℕ) : (h : ℕ) → Fintype (Coins K B h)
  | 0 => inferInstanceAs (Fintype PUnit)
  | h+1 =>
    letI := coinsFintype K B h
    inferInstanceAs (Fintype (Local K B × (Coins K B h × Coins K B h)))

instance coinsNonempty (K : ℕ→Type) [∀a,Nonempty (K a)] (B : ℕ) : (h : ℕ) → Nonempty (Coins K B h)
  | 0 => ⟨PUnit.unit⟩
  | h+1 =>
    letI := coinsNonempty K B h
    inferInstanceAs (Nonempty (Local K B × (Coins K B h × Coins K B h)))

def run {K : ℕ→Type} (step : (a : ℕ)→0<a→K a→Outcome a) (B : ℕ) : (h : ℕ) → (a : ℕ) → 0<a → a≤B → Coins K B h → SmallPart.Tree a
  | 0,a,p,_,_ => leaf a p
  | h+1,a,p,le,(b,left,right) =>
    match step a p (b ⟨a,Nat.lt_succ_of_le le⟩) with
    | .one eq => eq ▸ SmallPart.Tree.one
    | .prime hp => .prime a (checkedPrime hp)
    | .exhausted ha => .exhausted a ha
    | .divide d =>
      let f := divideFacts d
      joined d (run step B h d.val (by have := d.property.1; omega) (d.property.2.1.le.trans le) left)
        (run step B h (a/d.val) (by omega) (f.2.1.le.trans le) right)
    | .compress w =>
      powered w (run step B h w.base (by have := w.base_ge; omega) (w.base_lt.le.trans le) left)

end SmallFactorAdaptive
