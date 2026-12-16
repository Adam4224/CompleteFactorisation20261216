module

public import BitYMetadataNat
public import BitYMetadataVector
public import BitYPreCoeff

@[expose] public section

/-! Polynomial evaluation of signed rational expressions. Store an
unreduced numerator and a strictly positive denominator. -/
namespace BitYRatio
open BitXCode BitYFeasible BitYMetadata BitYCost
set_option maxRecDepth 19000
set_option maxHeartbeats 3500000

variable {S U : Type} {e : S → T} {w n : S → ℕ} {a : S → ℤ} {x y : S → ℚ}

theorem positive (h : Signed e w a) : Num e w (fun s => (a s).toNat) := by
  refine ⟨h.width.mono (fun s => Nat.size_le_size (by omega)),?_⟩
  obtain ⟨p,_,hp,ep⟩ := h.fast
  refine ⟨.branch (.fst p) (.snd p) (.literal .nil),_,(hp.add hp).add (.const 4),?_⟩
  intro s c
  have ev := ep s c
  dsimp only at ev ⊢
  cases eq : a s with
  | ofNat z =>
    rw [eq] at ev
    exact (Within.no ev.left ev.right).mono (by omega)
  | negSucc z =>
    rw [eq] at ev
    exact (Within.yes ev.left .literal).mono (by omega)

def R (e : S → T) (w : S → ℕ) (f : S → ℚ) : Prop :=
  ∃ (a : S → ℤ) (d : S → ℕ), Signed e w a ∧ Num e w d ∧
    (∀ s, 0 < d s) ∧ ∀ s, f s = (a s:ℚ)/(d s:ℚ)

namespace R

theorem eq (h : R e w x) (same : ∀ s, x s = y s) : R e w y := funext same ▸ h

theorem bind {e' : U → T} (h : R e w x) (p : U → S)
    (i : Fast e' (fun u => w (p u)) (fun u => e (p u))) :
    R e' (fun u => w (p u)) (fun u => x (p u)) := by
  obtain ⟨a,d,ha,hd,pos,v⟩ := h
  exact ⟨_,_,ha.bind p i,hd.bind p i,fun u => pos _,fun u => v _⟩

theorem int (h : Signed e w a) : R e w (fun s => (a s:ℚ)) :=
  ⟨_,_,h,.const 1,fun _ => by decide,fun _ => by simp⟩

theorem nat (h : Num e w n) : R e w (fun s => (n s:ℚ)) :=
  (int (BitYMetadata.cast h)).eq (fun _ => by simp)

theorem const (q : ℚ) : R e w (fun _ => q) :=
  ⟨_,_,.const q.num,.const q.den,fun _ => q.den_pos,fun _ => (Rat.num_div_den q).symm⟩

theorem mul (h : R e w x) (k : R e w y) : R e w (fun s => x s * y s) := by
  obtain ⟨a,b,ha,hb,hp,he⟩ := h
  obtain ⟨c,d,hc,hd,dp,de⟩ := k
  refine ⟨_,_,ha.mul hc,hb.mul hd,fun s => Nat.mul_pos (hp s) (dp s),fun s => ?_⟩
  simp only [he,de,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]

theorem add (h : R e w x) (k : R e w y) : R e w (fun s => x s + y s) := by
  obtain ⟨a,b,ha,hb,hp,he⟩ := h
  obtain ⟨c,d,hc,hd,dp,de⟩ := k
  refine ⟨_,_,(ha.mul (BitYMetadata.cast hd)).add (hc.mul (BitYMetadata.cast hb)),
    hb.mul hd,fun s => Nat.mul_pos (hp s) (dp s),fun s => ?_⟩
  have h1 : (b s:ℚ) ≠ 0 := by exact_mod_cast (hp s).ne'
  have h2 : (d s:ℚ) ≠ 0 := by exact_mod_cast (dp s).ne'
  simp only [he,de,Int.cast_mul,Int.cast_add,Int.cast_natCast,Nat.cast_mul]
  field_simp

theorem neg (h : R e w x) : R e w (fun s => -x s) :=
  ((const (-1)).mul h).eq (fun _ => neg_one_mul _)

theorem sub (h : R e w x) (k : R e w y) : R e w (fun s => x s - y s) :=
  (h.add k.neg).eq (fun _ => (sub_eq_add_neg _ _).symm)

theorem pow (h : R e w x) (k : Num e w n) (low : Small w n) :
    R e w (fun s => x s ^ n s) := by
  obtain ⟨a,b,ha,hb,hp,he⟩ := h
  refine ⟨_,_,ha.pow k low,hb.pow k low,fun s => pow_pos (hp s) _,fun s => ?_⟩
  simp only [he,div_pow,Int.cast_pow,Nat.cast_pow]

theorem div (h : R e w x) (k : Num e w n) (pos : ∀ s, 0 < n s) :
    R e w (fun s => x s / (n s:ℚ)) := by
  obtain ⟨a,b,ha,hb,hp,he⟩ := h
  refine ⟨_,_,ha,hb.mul k,fun s => Nat.mul_pos (hp s) (pos s),fun s => ?_⟩
  simp only [he,div_div_eq_mul_div,Nat.cast_mul,div_div]

end R
end BitYRatio
#print axioms BitYRatio.R.add
